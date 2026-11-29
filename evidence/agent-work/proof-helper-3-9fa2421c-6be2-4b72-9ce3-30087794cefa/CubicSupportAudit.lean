import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group
import WreathPresentation.SquareExpansionAndConjugationFibres
import WreathPresentation.SwapSummandConjugation
import WreathPresentation.WreathCommutatorSum
import WreathPresentation.WreathNormalFormMap

/-!
Adapted from Alphabeta-Math/wreath-mixed-hom-lean,
bfb1560237b2512129b132ba1d547ec4d5765da7, Apache-2.0.
https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/compat/native4.36/StandaloneWreathMixedHom.lean#L2172-L2286
Original source WreathProofs.WreathCubicRelation. The branch map and ambient
type abbreviations are imported from WreathPresentation.WreathNormalFormMap.
-/

open scoped BigOperators

noncomputable section
namespace WreathCubic
def z : C2 := Multiplicative.ofAdd 1
lemma zz : z*z=1 := by decide
lemma zi : z⁻¹=z := by decide
lemma zn : z≠1 := by decide
lemma c2_cases (q : C2) : q=1 ∨ q=z := by
  have hv : (Multiplicative.toAdd q).val < 2 := (Multiplicative.toAdd q).val_lt
  have h : (Multiplicative.toAdd q).val=0 ∨ (Multiplicative.toAdd q).val=1 := by omega
  rcases h with h | h
  · left
    change Multiplicative.toAdd q = 0
    apply ZMod.val_injective 2
    simpa using h
  · right
    change Multiplicative.toAdd q = 1
    apply ZMod.val_injective 2
    simpa [ZMod.val_one_eq_one_mod] using h

variable {H : Type*} [Group H]
variable {k : Type*} [CommSemiring k]
def term (h : H) : W H := ⟨fun q => if q=1 then h else h⁻¹,z⟩
def comm (u v : H) : H := u*v*u⁻¹*v⁻¹

lemma triple_word (h u v : H) :
    term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹) =
      right (comm u v) * term h := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [term,right,comm,RegularWreathProduct.mul_left,zz,zi,zn] <;> group
  · simp [term,right,RegularWreathProduct.mul_right,zz]

def indexEquiv : (H × H × H) ≃ (H × H × H) where
  toFun x := (x.1*x.2.2,x.1*x.2.2*x.2.1,x.1*x.2.2*x.2.1*x.2.2⁻¹)
  invFun x :=
    let h := x.1*x.2.1⁻¹*x.2.2
    (h,x.1⁻¹*x.2.1,h⁻¹*x.1)
  left_inv x := by rcases x with ⟨h,u,v⟩; dsimp; ext <;> group
  right_inv x := by rcases x with ⟨a,b,c⟩; dsimp; ext <;> group

variable [Fintype H]
abbrev R := MonoidAlgebra k (W H)
def T : R (k:=k) (H:=H) := ∑ h : H, MonoidAlgebra.single (term h) 1
def K : R (k:=k) (H:=H) := ∑ u : H, ∑ v : H, MonoidAlgebra.single (right (comm u v)) 1
def kappa : MonoidAlgebra k H := ∑ u : H, ∑ v : H, MonoidAlgebra.single (comm u v) 1

lemma K_eq_rightAlg : K (k:=k) (H:=H) = rightAlg (kappa (k:=k) (H:=H)) := by
  simp [K,kappa,map_sum]

theorem cubic : T (k:=k) (H:=H)^3 = K (k:=k) (H:=H) * T (k:=k) (H:=H) := by
  classical
  have reindex :
      (∑ a : H, ∑ b : H, ∑ c : H,
        (MonoidAlgebra.single (term a * term b * term c) 1 : R (k:=k) (H:=H))) =
      (∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹)) 1 : R (k:=k) (H:=H))) := by
    have h := Equiv.sum_comp (indexEquiv (H:=H))
      (fun x : H × H × H => (MonoidAlgebra.single (term x.1 * term x.2.1 * term x.2.2) 1 : R (k:=k) (H:=H)))
    simpa [Fintype.sum_prod_type,indexEquiv] using h.symm
  calc
    T^3 = ∑ a : H, ∑ b : H, ∑ c : H,
        (MonoidAlgebra.single (term a * term b * term c) 1 : R (k:=k) (H:=H)) := by
      simp [T,pow_succ,Finset.sum_mul,Finset.mul_sum,MonoidAlgebra.single_mul_single]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹)) 1 : R (k:=k) (H:=H)) := reindex
    _ = ∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (right (comm u v) * term h) 1 : R (k:=k) (H:=H)) := by
      simp only [triple_word]
    _ = K*T := by
      simp only [K,T,Finset.sum_mul,Finset.mul_sum,MonoidAlgebra.single_mul_single,one_mul]

end WreathCubic

theorem WreathCubicRelation {k H : Type*} [CommSemiring k] [Group H] [Fintype H] :
    (WreathCubic.T (k:=k) (H:=H)) ^ 3 =
      WreathCubic.rightAlg (WreathCubic.kappa (k:=k) (H:=H)) * WreathCubic.T := by
  rw [← WreathCubic.K_eq_rightAlg]
  exact WreathCubic.cubic

section
variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

omit [Nontrivial H] in
private theorem audit_swap_sum :
    WreathCubic.T (k := R) (H := H) = RootSwapOrbitSum (R := R) (H := H) := rfl

private def audit_invert_swap (H : Type*) [Group H] : H × H ≃ H × H where
  toFun x := (x.2⁻¹, x.1⁻¹)
  invFun x := (x.2⁻¹, x.1⁻¹)
  left_inv := by rintro ⟨u, v⟩; simp
  right_inv := by rintro ⟨u, v⟩; simp

private theorem audit_commutator_sum :
    WreathCubic.kappa (k := R) (H := H) = WreathCommutatorSum R H := by
  let f : H × H → MonoidAlgebra R H :=
    fun x => MonoidAlgebra.single (WreathCubic.comm x.1 x.2) (1 : R)
  simpa [f, audit_invert_swap, Fintype.sum_prod_type,
    WreathCubic.kappa, WreathCubic.comm, WreathCommutatorSum] using
    (Equiv.sum_comp (audit_invert_swap H) f).symm

private theorem audit_reviewed_cubic :
    letI : DecidableEq H := Classical.decEq H
    let beta := WreathCubic.rightAlg (k := R) (H := H)
    let z := RootSwapOrbitSum (R := R) (H := H)
    let omega := WreathCommutatorSum R H
    z ^ 3 = beta omega * z := by
  dsimp only
  simpa only [audit_swap_sum, audit_commutator_sum] using
    (WreathCubicRelation (k := R) (H := H))

end
end

#print axioms WreathCubicRelation
#print axioms audit_swap_sum
#print axioms audit_commutator_sum
#print axioms audit_reviewed_cubic
