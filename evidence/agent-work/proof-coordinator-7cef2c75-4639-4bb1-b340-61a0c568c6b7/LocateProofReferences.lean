import WreathPresentation.BinaryWreathCoordinates
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.WreathCommutatorSum
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.WreathConjugacyClassSum
import WreathPresentation.BinaryWreathTower
import WreathPresentation.InductionFiniteOrbitBasis
import WreathPresentation.CentralityCubicRelationAndCoefficients
import WreathPresentation.SwapSummandConjugation
import WreathPresentation.SquareExpansionAndConjugationFibres
import WreathPresentation.CubicCoefficientCount
import WreathPresentation.ClassSumAnnihilators
import WreathPresentation.InverseClassSumProduct
import WreathPresentation.ExactNormalFormKernel
import WreathPresentation.ScalarTorsionKernelWitness
import WreathPresentation.CentralPolynomialEvaluation
import WreathPresentation.PresentationAndExactModularObstruction
import WreathPresentation.CentralMonicDivision
import WreathPresentation.PowersIntegralAndFieldCoefficients
import WreathPresentation.FreeRootSwapOrbit
import WreathPresentation.TrivialGroupBoundary
import WreathPresentation.WreathGeneratorDiagramRealization
import WreathPresentation.RightMultiplicationAntihomomorphism
import Lean.Util.FoldConsts
import Lean.DeclarationRange

open Lean Elab Command
set_option maxHeartbeats 0

def supplierModule (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.allImportedModuleNames[idx.toNat]!
  | none => .anonymous

partial def expandLocal (env : Environment) (home : Name) (names : List Name)
    (seen : NameSet := {}) (out : Array (Name × Name) := #[]) : Array (Name × Name) :=
  match names with
  | [] => out
  | n :: todo =>
    if seen.contains n then expandLocal env home todo seen out else
    let seen := seen.insert n
    let mod := supplierModule env n
    if mod == home then
      let more := (env.find? n).map (fun ci =>
        ci.type.getUsedConstants.toList ++
          (ci.value? (allowOpaque := true)).toList.flatMap (·.getUsedConstants.toList))
      expandLocal env home (more.getD [] ++ todo) seen (out.push (mod, n))
    else
      expandLocal env home todo seen (out.push (mod, n))

run_cmd do
  let env ← getEnv
  let mut found : NameSet := {}
  for id in ["BinaryWreathCoordinates", "RootSwapOrbitSum", "WreathCommutatorSum", "WreathGeneratedAlgebra", "WreathNormalFormMap", "WreathConjugacyClassSum", "BinaryWreathTower", "InductionFiniteOrbitBasis", "CentralityCubicRelationAndCoefficients", "SwapSummandConjugation", "SquareExpansionAndConjugationFibres", "CubicCoefficientCount", "ClassSumAnnihilators", "InverseClassSumProduct", "ExactNormalFormKernel", "ScalarTorsionKernelWitness", "CentralPolynomialEvaluation", "PresentationAndExactModularObstruction", "CentralMonicDivision", "PowersIntegralAndFieldCoefficients", "FreeRootSwapOrbit", "TrivialGroupBoundary", "WreathGeneratorDiagramRealization", "RightMultiplicationAntihomomorphism"] do

    let decl := Name.mkSimple id
    let home := supplierModule env decl
    let some ci := env.find? decl | throwError "Missing declaration: {id}"
    let some value := ci.value? (allowOpaque := true) | throwError "Missing value: {id}"
    for (which, e) in [("type", ci.type), ("body", value)] do
      for (mod, n) in expandLocal env home e.getUsedConstants.toList do
        if !found.contains n then
          found := found.insert n
          if let some loc ← findDeclarationRanges? n then
            liftIO <| IO.println s!"LOC\t{mod}\t{n}\t{loc.selectionRange.pos.line}"
        liftIO <| IO.println s!"SUP	{id}	{which}	{mod}	{n}"
