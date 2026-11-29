import WreathPresentation.WreathConjugacyClassSum

set_option maxHeartbeats 2000000

/-!
Xiao, §1, p. 3, Lemma 2, second paragraph. Step 1 in the Alphabeta Math
project notes (sources/prior-art-and-kernel.md) uses conjugation invariance
to prove centrality. Here this is checked on coefficients against group
basis elements and extended by linearity, using Mathlib's left and right
singleton-multiplication coefficient formulas. The coefficient calculation
follows the finite-sum method of Step 2, with inversion providing the
unique partner of each class element at 1. For the annihilation argument
of Step 3, the arbitrary-ring section of the notes uses the inverse-class
product. The complex proof's cancellation of |H| - 1 is unavailable, for
example over the field of two elements when |H| = 3. This endpoint gives
the class-product decomposition before any regularity assumption is used.
A finite set of quotient classes gives the finitely supported weights.
The identity coefficient is handled separately from those weights.
-/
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

private theorem inverseClassSum_center (C : ConjClasses H) :
    inverseClassSum R H C ∈ Subring.center (MonoidAlgebra R H) := by
  classical
  rw [Subring.mem_center_iff]
  intro u
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro x
    change (MonoidAlgebra.single g (1 : R) * inverseClassSum R H C).coeff x =
      (inverseClassSum R H C * MonoidAlgebra.single g (1 : R)).coeff x
    rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      one_mul, mul_one, inverseClassSum_coeff, inverseClassSum_coeff]
    have hclass : ConjClasses.mk (g⁻¹ * x) = ConjClasses.mk (x * g⁻¹) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, by simp⟩)
    simp only [hclass]
  | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  | smul r u hu => rw [smul_mul_assoc, mul_smul_comm, hu]

omit [Nontrivial R] [Fintype H] [Nontrivial H] in
private theorem inverseClassSum_coeff_eq_of_center
    {u : MonoidAlgebra R H} (hu : u ∈ Subring.center (MonoidAlgebra R H))
    {x y : H} (hxy : ConjClasses.mk x = ConjClasses.mk y) :
    u.coeff x = u.coeff y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
  have hg := (Subring.mem_center_iff.mp hu) (MonoidAlgebra.single g (1 : R))
  have h := congrArg (fun a : MonoidAlgebra R H => a.coeff (g * x)) hg
  simpa only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
    one_mul, mul_one, inv_mul_cancel_left] using h

private theorem inverseClassSum_product_one (h : H) :
    (inverseClassSum R H (ConjClasses.mk h) * inverseClassSum R H (ConjClasses.mk h⁻¹)).coeff 1 =
      (Nat.card ↥(ConjClasses.carrier (ConjClasses.mk h)) : R) := by
  classical
  let C := ConjClasses.mk h
  let s := Finset.univ.filter (fun a : H => a ∈ C.carrier)
  let : Fintype ↥C.carrier := Fintype.subtype s (fun a => by simp [s])
  have hcard : Nat.card ↥C.carrier = s.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype s (fun a => by simp [s])
  change ((∑ a ∈ s, MonoidAlgebra.single a (1 : R)) *
    inverseClassSum R H (ConjClasses.mk h⁻¹)).coeff 1 = (Nat.card ↥C.carrier : R)
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, hcard]
  calc
    _ = ∑ _a ∈ s, (1 : R) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hclass : ConjClasses.mk a = ConjClasses.mk h :=
        ConjClasses.mem_carrier_iff_mk_eq.mp (Finset.mem_filter.mp ha).2
      obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
      have hinv : ConjClasses.mk a⁻¹ = ConjClasses.mk h⁻¹ :=
        ConjClasses.mk_eq_mk_iff_isConj.mpr
          (isConj_iff.mpr ⟨g, by rw [← hg, conj_inv]⟩)
      simp only [MonoidAlgebra.coeff_single_mul_apply, mul_one, inverseClassSum_coeff,
        ite_eq_left hinv]
    _ = _ := by rw [Finset.sum_const, nsmul_one]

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

theorem InverseClassSumProduct : (
∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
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
            (fun D : {D : ConjClasses H // D ≠ classOf 1} => classSum D.val) weights
) :=
(by
  classical
  intro R H _ _ _ _ _
  dsimp only
  -- The coefficient identities apply to every representative.
  intro h _hne
  let C := ConjClasses.mk h
  let K := inverseClassSum R H
  let product := K C * K (ConjClasses.mk h⁻¹)
  have hcenter : product ∈ Subring.center (MonoidAlgebra R H) :=
    (Subring.center (MonoidAlgebra R H)).mul_mem
      (inverseClassSum_center C) (inverseClassSum_center (ConjClasses.mk h⁻¹))
  have hone : product.coeff 1 = (Nat.card ↥C.carrier : R) :=
    inverseClassSum_product_one h
  have hinvariant (x y : H) (hxy : ConjClasses.mk x = ConjClasses.mk y) :
      product.coeff x = product.coeff y :=
    inverseClassSum_coeff_eq_of_center hcenter hxy
  refine ⟨hcenter, hone, hinvariant, ?_⟩
  change ∃ weights : {D : ConjClasses H // D ≠ ConjClasses.mk 1} →₀ R,
    product = (Nat.card ↥C.carrier : R) • MonoidAlgebra.single (1 : H) (1 : R) +
      Finsupp.linearCombination R (fun D : {D : ConjClasses H // D ≠ ConjClasses.mk 1} =>
        K D.val) weights
  rw [← hone]
  exact inverseClassSum_expand product hinvariant)

#print axioms InverseClassSumProduct
