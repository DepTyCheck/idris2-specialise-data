module Deriving.SpecialiseData

import Control.Monad.Either
import Control.Monad.Trans
import public Data.DPair -- workaround for idris-lang/Idris2#2439
import Data.Either
import Data.Fin.Set
import Data.List
import public Data.List.Map -- workaround for idris-lang/Idris2#2439
import Data.List.Quantifiers
import Data.List1
import Data.Maybe
import Data.SnocList
import Data.SnocList.Quantifiers
import Data.SortedMap
import Data.SortedMap.Dependent
import Data.SortedSet
import Data.Vect
import Data.Vect.Quantifiers
import public Decidable.Decidable -- workaround for idris-lang/Idris2#2439
import public Decidable.Equality -- workaround for idris-lang/Idris2#2439
import Deriving.Show
import public Deriving.SpecialiseData.Codegen -- workaround for idris-lang/Idris2#2439
import public Deriving.SpecialiseData.Common
import public Deriving.SpecialiseData.Helpers -- workaround for idris-lang/Idris2#2439
import public Deriving.SpecialiseData.Task -- workaround for idris-lang/Idris2#2439
import public Deriving.SpecialiseData.TaskFormation -- workaround for idris-lang/Idris2#2439
import public Deriving.SpecialiseData.Unification -- workaround for idris-lang/Idris2#2439
import public Deriving.SpecialiseData.Utils.Quantifiers -- workaround for idris-lang/Idris2#2439
import public Deriving.SpecialiseData.Utils.TypeInfo -- workaround for idris-lang/Idris2#2439
import public Language.Mk -- used in generated code
import Language.Reflection.Compat
import Language.Reflection.Compat.Constr
import public Language.Reflection.Compat.TypeInfo -- workaround for idris-lang/Idris2#2439
import public Language.Reflection.Expr
import public Language.Reflection.Expr.VarSubst -- workaround for idris-lang/Idris2#2439
import Language.Reflection.Syntax
import Language.Reflection.Logging
import public Language.Reflection.Unify.Interface

%language ElabReflection

%default total

---------------------------
--- DATA SPECIALISATION ---
---------------------------

||| Perform a specialisation for a given type name, kind and content expressions
|||
||| In order to generate a specialised type declaration equivalent to the following type alias:
||| ```
||| VF : Nat -> Type
||| VF n = Fin n
||| ```
||| ...you may use this function as follows:
||| ```
||| specialiseDataRaw `{VF} `(Nat -> Type) `(\n => Fin n)
||| ```
export
specialiseDataRaw :
  Monad m =>
  (nsProvider : NamespaceProvider m) =>
  (unifier : CanUnify m) =>
  MonadLog m =>
  MonadError SpecialisationError m =>
  (namesInfo : NamesInfoInTypes) =>
  SpecialisationParams =>
  (resultName : Name) ->
  (resultKind : TTImp) ->
  (resultContent : TTImp) ->
  m (TypeInfo, List Decl)
specialiseDataRaw resultName resultKind resultContent = do
  task <- getTask resultName (cleanupNamedHoles resultKind) (cleanupNamedHoles resultContent)
  logPoint DetailedDebug "specialiseData" [task] "Specialising as \{show resultName}"
  logPoint DetailedDebug "specialiseData.task" [task] "Specialisation task: \{show task}"
  uniResults <- sequence $ mapCons task $ unifyCon task
  (Element specTy specTyNamed, specMeta) <- mkSpecTy task uniResults
  when (length specTy.cons == 0) $ do
    logPoint Warning "specialiseData" [task] "Specialised type \{show resultName} is empty"
  decls <- specDecls task uniResults specTy specMeta
  pure (specTy, decls)

export
specialiseDataArgs :
  Elaboration m =>
  (nsProvider : NamespaceProvider m) =>
  (unifier : CanUnify m) =>
  MonadLog m =>
  MonadError SpecialisationError m =>
  (namesInfo : NamesInfoInTypes) =>
  SpecialisationParams =>
  (resultName : Name) ->
  (lambdaArgs : List Arg) ->
  (lambdaRHS : TTImp) ->
  m (TypeInfo, List Decl)
specialiseDataArgs resultName fvArgs lambdaRHS =
  uncurry (specialiseDataRaw resultName) =<< normaliseTask fvArgs lambdaRHS

||| Perform a specialisation for a given type name and content lambda
|||
||| In order to generate a specialised type declaration equivalent to the following type alias:
||| ```
||| VF : Nat -> Type
||| VF n = Fin n
||| ```
||| ...you may use this function as follows:
||| ```
||| specialiseData `{VF} $ \n => Fin n
||| ```
export
specialiseDataLam :
  -- TaskLambda taskT =>
  Monad m =>
  Elaboration m =>
  (nsProvider : NamespaceProvider m) =>
  (unifier : CanUnify m) =>
  MonadError SpecialisationError m =>
  (namesInfo : NamesInfoInTypes) =>
  SpecialisationParams =>
  (resultName : Name) ->
  (0 task : taskT) ->
  m (TypeInfo, List Decl)
specialiseDataLam resultName task = do
  -- Quote spec lambda type
  resultKind <- quote taskT
  -- Quote spec lambda
  resultContent <- quote task
  specialiseDataRaw resultName resultKind resultContent


||| Perform a specialisation for a given type name and content lambda,
||| returning a list of declarations and failing on error
|||
||| In order to generate a specialised type declaration equivalent to the following type alias:
||| ```
||| VF : Nat -> Type
||| VF n = Fin n
||| ```
||| ...you may use this function as follows:
||| ```
||| specialiseDataLam'' `{VF} $ \n => Fin n
||| ```
export
specialiseDataLam'' :
  Elaboration m =>
  (nsProvider : NamespaceProvider m) =>
  (unifier : CanUnify m) =>
  SpecialisationParams =>
  -- TaskLambda taskT =>
  Name ->
  (0 task: taskT) ->
  m $ List Decl
specialiseDataLam'' resultName task = do
  tq <- quote task
  nit <- getNamesInfoInTypes' tq
  Right (specTy, decls) <-
    runEitherT {m} {e=SpecialisationError} $
      specialiseDataLam resultName task
  | Left err => fail "Specialisation error: \{show err}"
  pure decls

||| Perform a specialisation for a given type name and content lambda,
||| declaring the results and failing on error
|||
||| In order to declare a specialised type declaration equivalent to the following type alias:
||| ```
||| VF : Nat -> Type
||| VF n = Fin n
||| ```
||| ...you may use this function as follows:
||| ```
||| %runElab specialiseDataLam' `{VF} $ \n => Fin n
||| ```
export
specialiseDataLam' :
  Elaboration m =>
  (nsProvider : NamespaceProvider m) =>
  (unifier : CanUnify m) =>
  SpecialisationParams =>
  -- TaskLambda taskT =>
  Name ->
  (0 task: taskT) ->
  m ()
specialiseDataLam' resultName task =
  specialiseDataLam'' resultName task >>= declare
