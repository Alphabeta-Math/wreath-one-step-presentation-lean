import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import WreathPresentation.WreathConjugacyClassSum

open scoped BigOperators

namespace InverseClassSumProductCheck

section Group

variable {H : Type*} [Group H]

private theorem inv_mem_inverse_class {h x : H}
    (hx : x ∈ (ConjClasses.mk h).carrier) :
    x⁻¹ ∈ (ConjClasses.mk h⁻¹).carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hx ⊢
  obtain ⟨g, hg⟩ := hx
  exact ⟨g, by rw [← conj_inv, hg]⟩

end Group

section Ring

variable {R H : Type*} [CommRing R]

private theorem sum_single_coeff_of_mem (s : Finset H) {a : H}
    (ha : a ∈ s) :
    (∑ x ∈ s, MonoidAlgebra.single x (1 : R)).coeff a = 1 := by
  classical
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem a ha]
  · simp
  · intro x _ hxa
    simp [hxa]

variable [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

private theorem classSum_coeff_of_mem (C : ConjClasses H) {a : H}
    (ha : a ∈ C.carrier) :
    ((WreathConjugacyClassSum (R := R) (H := H)).1 C).coeff a = 1 := by
  classical
  change (∑ x ∈ Finset.univ.filter (· ∈ C.carrier),
    MonoidAlgebra.single x (1 : R)).coeff a = 1
  exact sum_single_coeff_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)

theorem identityCoeff (h : H) :
    let classData := WreathConjugacyClassSum (R := R) (H := H)
    let classSum := classData.1
    let classOf := classData.2.1
    let C := classOf h
    let product := classSum C * classSum (classOf h⁻¹)
    let size : R := (Nat.card ↥(ConjClasses.carrier C) : R)
    product.coeff 1 = size := by
  classical
  let C := ConjClasses.mk h
  let s := Finset.univ.filter (· ∈ C.carrier)
  let inverse := (WreathConjugacyClassSum (R := R) (H := H)).1 (ConjClasses.mk h⁻¹)
  change ((∑ x ∈ s, MonoidAlgebra.single x (1 : R)) * inverse).coeff 1 =
    (Nat.card ↥C.carrier : R)
  have mem_s (x : H) : x ∈ s ↔ x ∈ C.carrier := by
    simp [s]
  have card_eq : Nat.card ↥C.carrier = s.card := Nat.subtype_card s mem_s
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, card_eq]
  calc
    _ = ∑ _x ∈ s, (1 : R) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [MonoidAlgebra.coeff_single_mul_apply, mul_one, one_mul]
      exact classSum_coeff_of_mem _ (inv_mem_inverse_class ((mem_s x).mp hx))
    _ = (s.card : R) := by simp

end Ring

end InverseClassSumProductCheck

#print axioms InverseClassSumProductCheck.identityCoeff
