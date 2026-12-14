||| Logic for constructing specialisation tasks. Not part of the specialiser proper (yet).
module Deriving.SpecialiseData.TaskFormation

import public Language.Reflection
import public Language.Reflection.Compat.TypeInfo
import public Language.Reflection.Expr.VarSubst
import public Language.Reflection.Logging -- workaround for idris-lang/Idris2#2439
import public Language.Reflection.Syntax

import public Data.Hashable
import public Data.Hashable.Base

%default total

allQImpl : Monad m => NamesInfoInTypes => TTImp -> TTImp -> m TTImp
allQImpl (IPi {}) r = pure r
allQImpl (IApp {}) (IApp _ (Implicit {}) _) = pure `(?)
allQImpl (IApp {}) r@(IApp {}) = pure r
allQImpl (IApp {}) _ = pure `(?)
allQImpl v@(IVar _ n) _ =
  case lookupType n of
    Just _ => pure v
    Nothing => pure `(?)
allQImpl _ _ = pure `(?)

||| Replace every non-function sub-expression with a question mark
|||
||| (x -> (y -> z) -> q) becomes (? -> (? -> ?) -> ?)
allQuestions : NamesInfoInTypes => TTImp -> TTImp
allQuestions t = runIdentity $ mapMTTImp' allQImpl t

||| Information about a generator's argument extracted from GenSignature
public export
record GenArg where
  constructor MkGenArg
  ||| Formal argument beloging to a type constructor
  arg : Arg
  ||| Value of the actual/given argument (if present)
  given : Maybe TTImp

export
LogPosition GenArg where
  logPosition (MkGenArg a Nothing) = "\{fromMaybe "<unnamed arg>" a.name} : \{show a.type}"
  logPosition (MkGenArg a $ Just t) = "(\{fromMaybe "<unnamed arg>" a.name} : \{show a.type} := \{show t})"

unGA : List GenArg -> (List Arg, List (Maybe TTImp))
unGA [] = ([], [])
unGA (x :: xs) = let (ys, zs) = unGA xs in (x.arg :: ys, x.given :: zs)

(.isGenerated) : GenArg -> Bool
(.isGenerated) = isNothing . given

(.isGiven) : GenArg -> Bool
(.isGiven) = isJust . given

singleArg : NamesInfoInTypes => Nat -> GenArg -> (TTImp, List GenArg)
singleArg n (MkGenArg a v) = do
  let n : Name = fromString "lam^\{show n}"
  (IVar EmptyFC n, [MkGenArg (MkArg a.count a.piInfo (Just n) $ allQuestions a.type) v])

public export
data ArgDecision = Passthrough | SpecLit TTImp | SpecRec Name (List GenArg)

isPassthrough : ArgDecision -> Bool
isPassthrough Passthrough = True
isPassthrough _ = False

export
specDecideArg : NamesInfoInTypes => SortedMap Name TTImp -> GenArg -> (ArgDecision, String)
specDecideArg specd ga with (ga.given)
  specDecideArg specd ga | Nothing = (Passthrough, "No given value")
  specDecideArg specd ga | Just x = do
    let IType _ = snd $ unPi $ substituteVariables specd ga.arg.type
      | _ => (Passthrough, "Given a non-type expr")
    let (appLhs, appTerms) = unAppAny x
    let IVar _ tyName = appLhs
      | IPrimVal _ (PrT _) => (SpecLit x, "Given a primitive type invocation")
      | IPi {}  => (SpecLit x, "Given a function (pi) type")
      | IType _ => (SpecLit x, "Given a type of types")
      | ILam {} => (SpecLit x, "Given a type-lambda")
      | _ => (SpecLit x, "Given some other expression")
    case lookupType tyName of
      Just tyInfo => case appTerms of
        [] => (SpecLit x, "Given a type invocation w/o arguments")
        _ => do
          let givens = map (uncurry MkGenArg) $ zip tyInfo.args $ popArgVals tyInfo.args (mkAllApps appTerms)
          (SpecRec tyName givens, "Given a type invocation")
      Nothing => (Passthrough, "Given a non-global type expr")

processArgs :
  MonadLog m =>
  NamesInfoInTypes =>
  (SortedMap Name TTImp -> GenArg -> (ArgDecision, String)) ->
  Bool ->
  SortedMap Name TTImp ->
  Name ->
  Nat ->
  List GenArg ->
  m (List AnyApp, List GenArg, Bool)
processArgs dec allP specd tyName argIdx [] = pure ([], [], allP)
processArgs dec allP specd tyName argIdx (ga :: xs) = do
  let adec = dec specd ga
  (aT, l) : (TTImp, List GenArg) <- case adec of
    (Passthrough, s) =>
      logValue DetailedDebug "specialiseData.taskFormation" [tyName, ga]
        "\{s}, passing through" $ singleArg argIdx ga
    (SpecLit x, s) =>
      logValue DetailedDebug "specialiseData.taskFormation" [tyName, ga]
        "\{s}, specialising" (x, [])
    (SpecRec n givens, s) => do
      logPoint DetailedDebug "specialiseData.taskFormation" [tyName, ga]
        "\{s}, traversing arguments: \{show $ map (fromMaybe "" . name . arg) givens}"
      (apps, ll, _) <- assert_total $ processArgs dec allP specd n argIdx $ takeWhile (.isGiven) givens
      pure (reAppAny (IVar EmptyFC n) apps, ll)
  (recAA, l', allPOut) <- processArgs dec (allP && isPassthrough (fst adec)) (insert (fromMaybe "" ga.arg.name) aT specd) tyName (argIdx + length l) xs
  pure (appArg ga.arg aT :: recAA, l ++ l', allPOut)

export
argsToSpecTask :
  MonadLog m =>
  NamesInfoInTypes =>
  (SortedMap Name TTImp -> GenArg -> (ArgDecision, String)) ->
  Name ->
  List GenArg ->
  m $ Maybe (TTImp, List Arg, List $ Maybe TTImp)
argsToSpecTask dec tyName ga = do
  (apps, l, False) <- processArgs dec True empty tyName 0 ga
    | _ => pure Nothing
  pure $ Just (reAppAny (IVar EmptyFC tyName) apps, unGA l)

allAppsToGenArgs : List Arg -> AllApps -> List GenArg
allAppsToGenArgs [] aa = []
allAppsToGenArgs (x :: xs) aa = do
  let pav = popArgVal x aa
  let mr = fst <$> pav
  let aa = fromMaybe aa $ snd <$> pav
  MkGenArg x mr :: allAppsToGenArgs xs aa

export
exprToSpecTask :
  MonadLog m =>
  NamesInfoInTypes =>
  (SortedMap Name TTImp -> GenArg -> (ArgDecision, String)) ->
  TTImp ->
  m $ Maybe (TTImp, List Arg, List $ Maybe TTImp)
exprToSpecTask dec expr = do
  let (appHead, appTerms) = unAppAny expr
  let (IVar _ tyName) = appHead
    | _ => logValue DetailedDebug "specialiseData.taskFormation" []
              "Head of expression is not a variable: \{show appHead}"
              Nothing
  let (Just tyInfo) = lookupType tyName
    | _ => logValue DetailedDebug "specialiseData.taskFormation" [tyName]
              "\{tyName} is not a global type"
              Nothing
  let allApps = mkAllApps appTerms
  let genArgs = allAppsToGenArgs tyInfo.args allApps
  Just (apps, l, l') <- argsToSpecTask dec tyName genArgs
    | _ => logValue DetailedDebug "specialiseData.taskFormation" [tyName]
                "No non-passthrough arguments!"
                Nothing
  pure $ Just (apps, l, l')

export
specTaskToName : Monad m => TTImp -> m Name
specTaskToName t = do
  let (_, lamBody) = unLambda t
  let (callee, _) = unAppAny lamBody
  let vname =
    case callee of
         (IVar _ n) => show $ snd $ unNS n
         x => show x
  hash <- pure $ show $ hash t
  pure $ fromString "\{vname}^\{hash}"
