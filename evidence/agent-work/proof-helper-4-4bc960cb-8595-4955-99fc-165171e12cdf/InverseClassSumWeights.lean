import WreathPresentation.WreathConjugacyClassSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open scoped BigOperators

section
variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

private theorem inverseClassSum_coeff (D : ConjClasses H) (x : H) :
    letI := Classical.decEq (ConjClasses H)
    ((WreathConjugacyClassSum (R := R) (H := H)).1 D).coeff x =
      if ConjClasses.mk x = D then 1 else 0 := by
  classical
  let members := Finset.univ.filter (fun y : H => y ∈ ConjClasses.carrier D)
  change (∑ y ∈ members, MonoidAlgebra.single y (1 : R)).coeff x = _
  have mem_members (y : H) : y ∈ members ↔ ConjClasses.mk y = D := by
    simp [members, ConjClasses.mem_carrier_iff_mk_eq]
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hx : ConjClasses.mk x = D
  · rw [ite_eq_left hx, Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hy]
    · exact fun h => (h ((mem_members x).2 hx)).elim
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro y hy
    have hyx : y ≠ x := by
      intro e
      exact hx ((mem_members x).1 (e ▸ hy))
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hyx]

private theorem inverseClassSum_weights (p : MonoidAlgebra R H) (size : R)
    (atOne : p.coeff 1 = size)
    (invariant : ∀ x y : H, ConjClasses.mk x = ConjClasses.mk y → p.coeff x = p.coeff y) :
    let data := WreathConjugacyClassSum (R := R) (H := H)
    ∃ weights : {D : ConjClasses H // D ≠ data.2.1 1} →₀ R,
      p = size • MonoidAlgebra.single (1 : H) (1 : R) +
        Finsupp.linearCombination R
          (fun D : {D : ConjClasses H // D ≠ data.2.1 1} => data.1 D.val) weights := by
  classical
  let I := {D : ConjClasses H // D ≠ ConjClasses.mk (1 : H)}
  let K := (WreathConjugacyClassSum (R := R) (H := H)).1
  change ∃ weights : I →₀ R,
    p = size • MonoidAlgebra.single (1 : H) (1 : R) +
      Finsupp.linearCombination R (fun D : I => K D.val) weights
  let : Finite (ConjClasses H) :=
    Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  let : Fintype I := Fintype.ofFinite I
  choose repr hrepr using (ConjClasses.mk_surjective (α := H))
  let weights : I →₀ R := Finsupp.equivFunOnFinite.symm
    (fun D : I => p.coeff (repr D.val))
  have weight_eq (D : I) (x : H) (hx : ConjClasses.mk x = D.val) :
      weights D = p.coeff x :=
    invariant _ _ ((hrepr D.val).trans hx.symm)
  have term (D : I) (x : H) :
      (weights D • K D.val).coeff x =
        if ConjClasses.mk x = D.val then weights D else 0 := by
    rw [MonoidAlgebra.coeff_smul_apply, inverseClassSum_coeff (R := R)]
    split <;> simp [smul_eq_mul]
  refine ⟨weights, ?_⟩
  ext x
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_fintype weights (fun D r => r • K D.val) (fun D => zero_smul R (K D.val)),
    MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_sum, Finset.sum_apply', MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : ConjClasses.mk x = ConjClasses.mk (1 : H)
  · have hx1 : x = 1 :=
      isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx)
    have hsum : (∑ D : I, (weights D • K D.val).coeff x) = 0 := by
      apply Finset.sum_eq_zero
      intro D _
      rw [term, ite_eq_right (fun h => D.property (h.symm.trans hx))]
    rw [hsum, add_zero, hx1, atOne]
    simp [smul_eq_mul]
  · have h1x : (1 : H) ≠ x := by
      rintro rfl
      exact hx rfl
    let D : I := ⟨ConjClasses.mk x, hx⟩
    have hsum : (∑ E : I, (weights E • K E.val).coeff x) = weights D := by
      rw [Finset.sum_eq_single D]
      · rw [term, ite_eq_left rfl]
      · intro E _ hED
        rw [term, ite_eq_right (fun h => hED (Subtype.ext h.symm))]
      · simp
    rw [ite_eq_right h1x, smul_zero, zero_add, hsum, weight_eq D x rfl]

private theorem inverseClassSum_weights_connection (h : H) :
    let classData := WreathConjugacyClassSum (R := R) (H := H)
    let classSum := classData.1
    let classOf := classData.2.1
    let C := classOf h
    let product := classSum C * classSum (classOf h⁻¹)
    let size : R := (Nat.card ↥(ConjClasses.carrier C) : R)
    product.coeff 1 = size →
    (∀ x y : H, classOf x = classOf y → product.coeff x = product.coeff y) →
    ∃ weights : {D : ConjClasses H // D ≠ classOf 1} →₀ R,
      product = size • MonoidAlgebra.single (1 : H) (1 : R) +
        Finsupp.linearCombination R
          (fun D : {D : ConjClasses H // D ≠ classOf 1} => classSum D.val) weights := by
  intro classData classSum classOf C product size hOne hInvariant
  exact inverseClassSum_weights product size hOne hInvariant

#print axioms inverseClassSum_weights_connection
end
