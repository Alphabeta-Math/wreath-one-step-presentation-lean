import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.BinaryWreathTower

noncomputable section

namespace TrivialGroupBoundaryAudit

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev swap : C₂ := Multiplicative.ofAdd (1 : ZMod 2)
private abbrev W (H : Type*) [Group H] := RegularWreathProduct H C₂

variable {H : Type*} [Group H] [Subsingleton H]

private theorem inl_rightHom (g : W H) :
    RegularWreathProduct.inl (RegularWreathProduct.rightHom g) = g := by
  apply RegularWreathProduct.ext
  · funext k
    exact Subsingleton.elim _ _
  · rfl

private def projection : W H ≃* C₂ :=
  { RegularWreathProduct.rightHom with
    invFun := RegularWreathProduct.inl
    left_inv := inl_rightHom
    right_inv := RegularWreathProduct.fun_id }

private def wreathIndex : Fin 2 ≃ W H :=
  ((ZMod.finEquiv 2).toEquiv.trans Multiplicative.ofAdd).trans
    (projection (H := H)).symm.toEquiv

private theorem wreathIndex_zero : wreathIndex (H := H) 0 = 1 :=
  show RegularWreathProduct.inl (1 : C₂) = 1 from map_one _

private theorem wreathIndex_one :
    wreathIndex (H := H) 1 = RegularWreathProduct.inl swap := rfl

variable {R : Type*} [CommRing R] [Nontrivial R] [Fintype H]

private theorem swap_sum :
    RootSwapOrbitSum (R := R) (H := H) =
      MonoidAlgebra.single (RegularWreathProduct.inl swap : W H) (1 : R) := by
  classical
  have huniv : (Finset.univ : Finset H) = {1} := by
    ext x
    simp [Subsingleton.elim x (1 : H)]
  rw [RootSwapOrbitSum, huniv, Finset.sum_singleton]
  congr 1
  apply RegularWreathProduct.ext
  · funext k
    exact Subsingleton.elim _ _
  · rfl

omit [Subsingleton H] in
private theorem swap_sum_mem :
    RootSwapOrbitSum (R := R) (H := H) ∈ WreathGeneratedAlgebra (R := R) (H := H) := by
  unfold WreathGeneratedAlgebra
  exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _))

private theorem generated_eq_top : WreathGeneratedAlgebra (R := R) (H := H) = ⊤ := by
  let D := WreathGeneratedAlgebra (R := R) (H := H)
  change D = ⊤
  apply top_unique
  intro x _
  refine MonoidAlgebra.induction_on (motive := fun y => y ∈ D) x ?_ ?_ ?_
  · intro g
    have hc : ∀ k : C₂, k = 1 ∨ k = swap := by decide
    change MonoidAlgebra.single g (1 : R) ∈ D
    rw [← inl_rightHom g]
    rcases hc (RegularWreathProduct.rightHom g) with h | h
    · rw [h, map_one, ← MonoidAlgebra.one_def]
      exact D.one_mem
    · rw [h, ← swap_sum]
      exact swap_sum_mem
  · exact fun _ _ hx hy => D.add_mem hx hy
  · exact fun a _ hy => D.smul_mem hy a

private def ambientEquiv (h : WreathGeneratedAlgebra (R := R) (H := H) = ⊤) :
    WreathGeneratedAlgebra (R := R) (H := H) ≃ₐ[R] MonoidAlgebra R (W H) :=
  (Subalgebra.equivOfEq _ _ h).trans Subalgebra.topEquiv

private theorem projection_alg (h : WreathGeneratedAlgebra (R := R) (H := H) = ⊤) :
    ∃ e : WreathGeneratedAlgebra (R := R) (H := H) ≃ₐ[R] MonoidAlgebra R C₂,
      ∀ d : WreathGeneratedAlgebra (R := R) (H := H),
        e d = MonoidAlgebra.mapDomainAlgHom R R RegularWreathProduct.rightHom d.val := by
  refine ⟨(ambientEquiv h).trans (MonoidAlgebra.domCongr R R projection), ?_⟩
  intro d
  rfl

private theorem ordered_basis :
    ∃ b : Module.Basis (Fin 2) R ↥(WreathGeneratedAlgebra (R := R) (H := H)),
      (b 0).val = 1 ∧ (b 1).val = RootSwapOrbitSum (R := R) (H := H) := by
  let b := (MonoidAlgebra.basis (W H) R).reindex (wreathIndex (H := H)).symm
  let e := ambientEquiv (R := R) (H := H) generated_eq_top
  refine ⟨b.map e.symm.toLinearEquiv, ?_, ?_⟩
  · rw [Module.Basis.map_apply]
    change b 0 = (1 : MonoidAlgebra R (W H))
    simp [b, Module.Basis.reindex_apply, wreathIndex_zero, MonoidAlgebra.one_def]
  · rw [Module.Basis.map_apply]
    change b 1 = RootSwapOrbitSum (R := R) (H := H)
    simp [b, Module.Basis.reindex_apply, wreathIndex_one, swap_sum]

end TrivialGroupBoundaryAudit

set_option linter.style.haveILetI false in
open TrivialGroupBoundaryAudit in
theorem boundary_audit_tower_rank {R : Type*} [CommRing R] [Nontrivial R] :
    (letI : Group (BinaryWreathTower 0) :=
      inferInstanceAs (Group (IteratedWreathProduct (Multiplicative (ZMod 2)) 0))
     letI : Fintype (BinaryWreathTower 0) := inferInstanceAs (Fintype PUnit)
     Module.finrank R ↥(WreathGeneratedAlgebra (R := R) (H := BinaryWreathTower 0)) = 2) := by
  letI : Group (BinaryWreathTower 0) :=
    inferInstanceAs (Group (IteratedWreathProduct (Multiplicative (ZMod 2)) 0))
  letI : Fintype (BinaryWreathTower 0) := inferInstanceAs (Fintype PUnit)
  letI : Subsingleton (BinaryWreathTower 0) := inferInstanceAs (Subsingleton PUnit)
  obtain ⟨b, _, _⟩ := ordered_basis (R := R) (H := BinaryWreathTower 0)
  exact (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)

#print axioms TrivialGroupBoundaryAudit.generated_eq_top
#print axioms TrivialGroupBoundaryAudit.ordered_basis
#print axioms TrivialGroupBoundaryAudit.projection_alg
#print axioms boundary_audit_tower_rank
