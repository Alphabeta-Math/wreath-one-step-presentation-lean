import Proofs.FiniteOrbitSumDiagram
import Proofs.GroupElementDotCriterion
import WreathPresentation.BinaryWreathCoordinates
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.InductionFiniteOrbitBasis

section
variable {G : Type*} [Group G] (L : Subgroup G)
#check FiniteOrbitSumDiagram L (⊤ : Subgroup G) (1 : G) (1 : G)
  (fun _ => Subgroup.mem_top _) (fun _ => Subgroup.mem_top _)
#check GroupElementDotCriterion L (⊤ : Subgroup G) (1 : G) (1 : G)
  (fun _ => Subgroup.mem_top _) (fun _ => Subgroup.mem_top _)
#check InductionFiniteOrbitBasis L (⊤ : Subgroup G) (1 : G) (1 : G)
  (fun _ => Subgroup.mem_top _) (fun _ => Subgroup.mem_top _)
#check MonoidHom.ofInjective
#check MonoidAlgebra.domCongr_single
#check Equiv.sum_comp
end
