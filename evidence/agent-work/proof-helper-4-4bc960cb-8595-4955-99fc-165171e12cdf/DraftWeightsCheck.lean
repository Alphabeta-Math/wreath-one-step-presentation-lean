import WreathPresentation.WreathConjugacyClassSum


section

variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

private noncomputable abbrev inverseClassSum (R H : Type*) [CommRing R] [Nontrivial R]
    [Group H] [Fintype H] [Nontrivial H] : ConjClasses H → MonoidAlgebra R H :=
  (WreathConjugacyClassSum (R := R) (H := H)).1

private theorem inverseClassSum_coeff (C : ConjClasses H) (x : H) [Decidable (ConjClasses.mk x = C)] :
    (inverseClassSum R H C).coeff x = if ConjClasses.mk x = C then 1 else 0 := by
  classical
  change (∑ a ∈ Finset.univ.filter (fun a : H => a ∈ C.carrier),
    MonoidAlgebra.single a (1 : R)).coeff x = _
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq]

private theorem inverseClassSum_expand (u : MonoidAlgebra R H)
    (hu : ∀ x y : H, ConjClasses.mk x = ConjClasses.mk y → u.coeff x = u.coeff y) :
    ∃ weights : {D : ConjClasses H // D ≠ ConjClasses.mk 1} →₀ R,
      u = u.coeff 1 • MonoidAlgebra.single (1 : H) (1 : R) +
        Finsupp.linearCombination R (fun D : {D : ConjClasses H // D ≠ ConjClasses.mk 1} =>
          inverseClassSum R H D.val) weights := by
  classical
  let : Fintype (ConjClasses H) :=
    Fintype.ofSurjective ConjClasses.mk ConjClasses.mk_surjective
  let rep (D : ConjClasses H) : H := (ConjClasses.exists_rep D).choose
  have hrep (D : ConjClasses H) : ConjClasses.mk (rep D) = D :=
    (ConjClasses.exists_rep D).choose_spec
  let weight (D : {D : ConjClasses H // D ≠ ConjClasses.mk 1}) : R := u.coeff (rep D.val)
  refine ⟨(Finsupp.linearEquivFunOnFinite R R _).symm weight, ?_⟩
  rw [Finsupp.linearCombination_eq_fintype_linearCombination_apply,
    Fintype.linearCombination_apply]
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro x
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    inverseClassSum_coeff, smul_eq_mul]
  by_cases hx : x = 1
  · subst x
    rw [ite_eq_left rfl, mul_one, Finset.sum_eq_zero, add_zero]
    intro E _
    rw [ite_eq_right (Ne.symm E.property), mul_zero]
  · have hc : ConjClasses.mk x ≠ ConjClasses.mk 1 := by
      intro he
      exact hx (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he))
    let D : {D : ConjClasses H // D ≠ ConjClasses.mk 1} := ⟨ConjClasses.mk x, hc⟩
    rw [ite_eq_right (Ne.symm hx), mul_zero, zero_add, Finset.sum_eq_single D]
    · simpa [D, weight] using hu x (rep D.val) (hrep D.val).symm
    · intro E _ hED
      have he : ConjClasses.mk x ≠ E.val :=
        fun he => hED (Subtype.ext he.symm)
      rw [ite_eq_right he, mul_zero]
    · simp

end
#print axioms inverseClassSum_expand
section
variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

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
  change ∃ weights : {D : ConjClasses H // D ≠ ConjClasses.mk 1} →₀ R,
    product = size • MonoidAlgebra.single (1 : H) (1 : R) +
      Finsupp.linearCombination R (fun D : {D : ConjClasses H // D ≠ ConjClasses.mk 1} =>
        inverseClassSum R H D.val) weights
  rw [← hOne]
  exact inverseClassSum_expand product hInvariant

#print axioms inverseClassSum_weights_connection
end
