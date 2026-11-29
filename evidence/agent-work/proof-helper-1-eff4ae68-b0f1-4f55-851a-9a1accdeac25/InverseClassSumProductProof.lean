import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import WreathPresentation.WreathConjugacyClassSum

set_option maxHeartbeats 2000000

/-!
Ian Xiao, A one-step wreath algebra, §1, p. 3, proof of Lemma 2.

Steps 1 and 2 of Alphabeta Math's sources/prior-art-and-kernel.md at
a8b0f80b5ff6f2b396350995639dec4b47042dcb motivate the conjugation argument
and coefficient extraction. The exact inverse-class product also appears in
the arbitrary-coefficient-ring paragraph there.
-/

namespace InverseClassSumProductProof
open scoped BigOperators

variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

private noncomputable abbrev classSum (R : Type*) {H : Type*} [CommRing R] [Nontrivial R]
    [Group H] [Fintype H] [Nontrivial H] (C : ConjClasses H) : MonoidAlgebra R H :=
  (WreathConjugacyClassSum (R := R) (H := H)).1 C

omit [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] in
private theorem coeff_sum_single_indicator (s : Finset H) (x : H) :
    (∑ y ∈ s, MonoidAlgebra.single y (1 : R)).coeff x =
      (by classical exact if x ∈ s then 1 else 0) := by
  classical
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact Finset.sum_ite_eq' s x (fun _ => (1 : R))

private theorem classSum_coeff (C : ConjClasses H) (x : H) :
    (classSum R C).coeff x =
      (by classical exact if ConjClasses.mk x = C then 1 else 0) := by
  classical
  unfold classSum WreathConjugacyClassSum
  dsimp only
  rw [coeff_sum_single_indicator]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq]

omit [Fintype H] [Nontrivial H] in
private theorem class_mk_shift (g x : H) :
    ConjClasses.mk (g⁻¹ * x) = ConjClasses.mk (x * g⁻¹) := by
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  exact isConj_iff.mpr ⟨g, by simp [← mul_assoc]⟩

private theorem classSum_center (C : ConjClasses H) :
    classSum R C ∈ Subring.center (MonoidAlgebra R H) := by
  classical
  apply Subring.mem_center_iff.mpr
  intro a
  refine MonoidAlgebra.induction_on (motive := fun z => z * classSum R C = classSum R C * z) a ?_ ?_ ?_
  · intro g
    change MonoidAlgebra.single g (1 : R) * classSum R C =
      classSum R C * MonoidAlgebra.single g (1 : R)
    ext x
    rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      one_mul, mul_one, classSum_coeff, classSum_coeff]
    exact congrArg (fun D : ConjClasses H => if D = C then (1 : R) else 0)
      (class_mk_shift g x)
  · intro x y hx hy
    rw [add_mul, mul_add, hx, hy]
  · intro r x hx
    rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Nontrivial R] [Fintype H] [Nontrivial H] in
private theorem coeff_eq_of_center {a : MonoidAlgebra R H}
    (ha : a ∈ Subring.center (MonoidAlgebra R H)) {x y : H}
    (hxy : ConjClasses.mk x = ConjClasses.mk y) : a.coeff x = a.coeff y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
  have hg := congrArg (fun z : MonoidAlgebra R H => z.coeff (g * x))
    (Subring.mem_center_iff.mp ha (MonoidAlgebra.single g (1 : R)))
  simpa only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
    one_mul, mul_one, inv_mul_cancel_left] using hg

omit [Fintype H] [Nontrivial H] in
private theorem class_mk_inv_iff (x h : H) :
    ConjClasses.mk x⁻¹ = ConjClasses.mk h⁻¹ ↔ ConjClasses.mk x = ConjClasses.mk h := by
  simp only [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, by simpa only [conj_inv, inv_inv] using congrArg Inv.inv hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, by simpa only [conj_inv] using congrArg Inv.inv hg⟩

omit [Nontrivial R] [Fintype H] [Nontrivial H] in
private theorem coeff_sum_single_mul_one (s : Finset H) (a : MonoidAlgebra R H) :
    ((∑ x ∈ s, MonoidAlgebra.single x (1 : R)) * a).coeff 1 =
      ∑ x ∈ s, a.coeff x⁻¹ := by
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single_mul_apply, one_mul, mul_one]

private theorem classProduct_coeff_one (h : H) :
    (classSum R (ConjClasses.mk h) * classSum R (ConjClasses.mk h⁻¹)).coeff 1 =
      (Nat.card ↥(ConjClasses.carrier (ConjClasses.mk h)) : R) := by
  classical
  let s := Finset.univ.filter (fun x : H => x ∈ ConjClasses.carrier (ConjClasses.mk h))
  have hs (x : H) : x ∈ s ↔ ConjClasses.mk x = ConjClasses.mk h := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq]
  have he : ↥s ≃ ↥(ConjClasses.carrier (ConjClasses.mk h)) :=
    Equiv.subtypeEquivRight fun x =>
      (hs x).trans ConjClasses.mem_carrier_iff_mk_eq.symm
  change ((∑ x ∈ s, MonoidAlgebra.single x (1 : R)) *
    classSum R (ConjClasses.mk h⁻¹)).coeff 1 = _
  rw [coeff_sum_single_mul_one, ← Nat.card_congr he, Nat.card_eq_finsetCard]
  calc
    _ = ∑ _x ∈ s, (1 : R) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [classSum_coeff, ite_eq_left ((class_mk_inv_iff x h).mpr ((hs x).mp hx))]
    _ = _ := by simp

private theorem classCombination_coeff (w : {D : ConjClasses H // D ≠ ConjClasses.mk 1} →₀ R)
    (x : H) :
    (Finsupp.linearCombination R (fun D => classSum R D.val) w).coeff x =
      (by classical exact
        if hx : ConjClasses.mk x = ConjClasses.mk 1 then 0 else w ⟨ConjClasses.mk x, hx⟩) := by
  classical
  let : Fintype {D : ConjClasses H // D ≠ ConjClasses.mk (1 : H)} := Fintype.ofFinite _
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype w (fun D (r : R) => r • classSum R D.val)
      (fun _ => zero_smul _ _),
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_smul_apply, classSum_coeff, smul_eq_mul]
  by_cases hx : ConjClasses.mk x = ConjClasses.mk 1
  · rw [dite_eq_left hx]
    apply Finset.sum_eq_zero
    intro D _
    rw [ite_eq_right (fun hD => D.property (hD.symm.trans hx)), mul_zero]
  · rw [dite_eq_right hx]
    let D₀ : {D : ConjClasses H // D ≠ ConjClasses.mk (1 : H)} := ⟨ConjClasses.mk x, hx⟩
    change _ = w D₀
    rw [Finset.sum_eq_single D₀]
    · simp [D₀]
    · intro D _ hD
      rw [ite_eq_right (fun h => hD (Subtype.ext h.symm)), mul_zero]
    · simp

private theorem center_decompose (a : MonoidAlgebra R H)
    (ha : ∀ x y : H, ConjClasses.mk x = ConjClasses.mk y → a.coeff x = a.coeff y) :
    ∃ w : {D : ConjClasses H // D ≠ ConjClasses.mk 1} →₀ R,
      a = a.coeff 1 • MonoidAlgebra.single (1 : H) (1 : R) +
        Finsupp.linearCombination R (fun D => classSum R D.val) w := by
  classical
  let rep (D : ConjClasses H) : H := Classical.choose (ConjClasses.mk_surjective D)
  have hrep (D : ConjClasses H) : ConjClasses.mk (rep D) = D :=
    Classical.choose_spec (ConjClasses.mk_surjective D)
  let w : {D : ConjClasses H // D ≠ ConjClasses.mk 1} →₀ R :=
    Finsupp.equivFunOnFinite.symm fun D => a.coeff (rep D.val)
  refine ⟨w, ?_⟩
  ext x
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, classCombination_coeff,
    MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : ConjClasses.mk x = ConjClasses.mk 1
  · have h : x = 1 := isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx)
    subst x
    simp
  · have h : (1 : H) ≠ x := fun he => hx (congrArg ConjClasses.mk he.symm)
    rw [ite_eq_right h, smul_zero, zero_add, dite_eq_right hx]
    change a.coeff x = a.coeff (rep (ConjClasses.mk x))
    exact ha x _ (hrep _).symm

end InverseClassSumProductProof

open InverseClassSumProductProof
theorem InverseClassSumProduct : (∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
  let classData := WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  ∀ (h : H), h ≠ 1 →
    let C := classOf h
    let product := classSum C * classSum (classOf h⁻¹)
    let size : R := (Nat.card ↥(ConjClasses.carrier C) : R)
    product ∈ Subring.center (MonoidAlgebra R H) ∧
      product.coeff 1 = size ∧
      (∀ x y : H, classOf x = classOf y → product.coeff x = product.coeff y) ∧
      ∃ weights : {D : ConjClasses H // D ≠ classOf 1} →₀ R,
        product = size • MonoidAlgebra.single (1 : H) (1 : R) +
          Finsupp.linearCombination R
            (fun D : {D : ConjClasses H // D ≠ classOf 1} => classSum D.val) weights) :=
(by
  intro R H _ _ _ _ _
  dsimp only
  intro h _
  change
    let p := classSum R (ConjClasses.mk h) * classSum R (ConjClasses.mk h⁻¹)
    let n : R := (Nat.card ↥(ConjClasses.carrier (ConjClasses.mk h)) : R)
    p ∈ Subring.center (MonoidAlgebra R H) ∧ p.coeff 1 = n ∧
      (∀ x y : H, ConjClasses.mk x = ConjClasses.mk y → p.coeff x = p.coeff y) ∧
      ∃ w : {D : ConjClasses H // D ≠ ConjClasses.mk 1} →₀ R,
        p = n • MonoidAlgebra.single (1 : H) (1 : R) +
          Finsupp.linearCombination R (fun D => classSum R D.val) w
  dsimp only
  have hp := (Subring.center (MonoidAlgebra R H)).mul_mem
    (classSum_center (R := R) (ConjClasses.mk h)) (classSum_center (R := R) (ConjClasses.mk h⁻¹))
  have hn := classProduct_coeff_one (R := R) h
  have hc (x y : H) (hxy : ConjClasses.mk x = ConjClasses.mk y) :=
    coeff_eq_of_center hp hxy
  refine ⟨hp, hn, hc, ?_⟩
  simpa only [hn] using center_decompose _ hc)

#print axioms InverseClassSumProduct
