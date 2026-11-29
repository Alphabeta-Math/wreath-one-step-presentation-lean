import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import WreathPresentation.WreathConjugacyClassSum

namespace SquareConjugationSupport

open scoped Classical

variable {H : Type*} [Group H]

private theorem mem_inverse_class_iff (p q : H) :
    q ∈ (ConjClasses.mk p⁻¹).carrier ↔ ∃ x : H, x⁻¹ * p⁻¹ * x = q := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a⁻¹, by simpa only [inv_inv] using ha⟩
  · rintro ⟨x, hx⟩
    exact ⟨x⁻¹, by simpa only [inv_inv] using hx⟩

private theorem fibre_translate_iff {p q x₀ : H}
    (hx₀ : x₀⁻¹ * p⁻¹ * x₀ = q) (s : H) :
    (s * x₀)⁻¹ * p⁻¹ * (s * x₀) = q ↔
      s ∈ Subgroup.centralizer ({p} : Set H) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  change _ ↔ Commute s p
  rw [← Commute.inv_right_iff (a := s) (b := p)]
  change _ ↔ s * p⁻¹ = p⁻¹ * s
  rw [← hx₀, mul_inv_rev]
  rw [show x₀⁻¹ * s⁻¹ * p⁻¹ * (s * x₀) =
    x₀⁻¹ * (s⁻¹ * (p⁻¹ * s)) * x₀ by simp only [mul_assoc]]
  rw [mul_left_inj x₀, mul_right_inj x₀⁻¹, inv_mul_eq_iff_eq_mul, eq_comm]

private def fibre_equiv_centralizer {p q x₀ : H} (hx₀ : x₀⁻¹ * p⁻¹ * x₀ = q) :
    {x : H // x⁻¹ * p⁻¹ * x = q} ≃ ↥(Subgroup.centralizer ({p} : Set H)) where
  toFun x := ⟨(x : H) * x₀⁻¹, (fibre_translate_iff hx₀ _).mp (by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using x.property)⟩
  invFun s := ⟨(s : H) * x₀, (fibre_translate_iff hx₀ _).mpr s.property⟩
  left_inv x := Subtype.ext (by simp [mul_assoc])
  right_inv s := Subtype.ext (by simp [mul_assoc])

variable {R : Type*} [CommRing R] [Nontrivial R] [Fintype H] [Nontrivial H]

theorem range_and_fibre_card (p : H) :
    let classData := WreathConjugacyClassSum (R := R) (H := H)
    let inverseClass := ConjClasses.carrier (classData.2.1 p⁻¹)
    Set.range (fun x : H => x⁻¹ * p⁻¹ * x) = inverseClass ∧
      ∀ q : H, q ∈ inverseClass →
        Nat.card {x : H // x⁻¹ * p⁻¹ * x = q} = classData.2.2 p := by
  constructor
  · ext q
    exact (mem_inverse_class_iff p q).symm
  · intro q hq
    obtain ⟨x₀, hx₀⟩ := (mem_inverse_class_iff p q).mp hq
    exact Nat.card_congr (fibre_equiv_centralizer hx₀)

omit [Group H] [Nontrivial R] [Fintype H] [Nontrivial H] in
private theorem coeff_sum_single (s : Finset H) (f : H → H) (q : H) :
    (∑ x ∈ s, MonoidAlgebra.single (f x) (1 : R)).coeff q =
      ∑ x ∈ s, if f x = q then (1 : R) else 0 := by
  classical
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem coeff_class_sum (C : ConjClasses H) (q : H) :
    ((WreathConjugacyClassSum (R := R) (H := H)).1 C).coeff q =
      if q ∈ C.carrier then (1 : R) else 0 := by
  classical
  change (∑ x ∈ Finset.univ.filter (fun x : H => x ∈ C.carrier),
    MonoidAlgebra.single (id x) (1 : R)).coeff q = _
  rw [coeff_sum_single]
  by_cases hq : q ∈ C.carrier
  · rw [Finset.sum_eq_single_of_mem q (by simp [hq])]
    · simp [hq]
    · intro x _ hx
      simp [hx]
  · rw [Finset.sum_eq_zero]
    · simp [hq]
    · intro x hx
      have hn : x ≠ q := fun he => hq (by simpa [he] using (Finset.mem_filter.mp hx).2)
      simp [hn]

omit [Nontrivial H] in
private theorem filter_fibre_card (p q : H) :
    (Finset.univ.filter (fun x : H => x⁻¹ * p⁻¹ * x = q)).card =
      Nat.card {x : H // x⁻¹ * p⁻¹ * x = q} := by
  classical
  exact (Nat.subtype_card _ (fun x => by simp)).symm

private theorem filter_card_eq (p q : H) :
    let classData := WreathConjugacyClassSum (R := R) (H := H)
    (Finset.univ.filter (fun x : H => x⁻¹ * p⁻¹ * x = q)).card =
      if q ∈ (ConjClasses.mk p⁻¹).carrier then classData.2.2 p else 0 := by
  let classData := WreathConjugacyClassSum (R := R) (H := H)
  change _ = if q ∈ (ConjClasses.mk p⁻¹).carrier then classData.2.2 p else 0
  by_cases hq : q ∈ (ConjClasses.mk p⁻¹).carrier
  · rw [ite_eq_left hq, filter_fibre_card]
    exact (range_and_fibre_card (R := R) p).2 q hq
  · have hne (x : H) : x⁻¹ * p⁻¹ * x ≠ q :=
      fun hx => hq ((mem_inverse_class_iff p q).mpr ⟨x, hx⟩)
    simp [hq, hne]

theorem conjugation_sum_eq (p : H) :
    let classData := WreathConjugacyClassSum (R := R) (H := H)
    (∑ x : H, MonoidAlgebra.single (x⁻¹ * p⁻¹ * x) (1 : R)) =
      (classData.2.2 p : R) • classData.1 (classData.2.1 p⁻¹) := by
  classical
  let classData := WreathConjugacyClassSum (R := R) (H := H)
  change _ = (classData.2.2 p : R) • classData.1 (ConjClasses.mk p⁻¹)
  ext q
  rw [coeff_sum_single, MonoidAlgebra.coeff_smul_apply, coeff_class_sum,
    Finset.sum_boole (R := R), filter_card_eq (R := R)]
  by_cases hq : q ∈ (ConjClasses.mk p⁻¹).carrier <;> simp [hq, classData]

theorem slice_eq (p : H) (c : MonoidAlgebra R H) :
    let classData := WreathConjugacyClassSum (R := R) (H := H)
    (∑ x : H, MonoidAlgebra.single (x⁻¹ * p⁻¹ * x) (1 : R)) * c =
      ((classData.2.2 p : R) • classData.1 (classData.2.1 p⁻¹)) * c := by
  rw [conjugation_sum_eq]

#print axioms range_and_fibre_card
#print axioms slice_eq

end SquareConjugationSupport
