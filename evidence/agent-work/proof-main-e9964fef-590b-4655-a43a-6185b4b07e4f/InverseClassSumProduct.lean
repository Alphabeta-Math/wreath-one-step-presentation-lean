import WreathPresentation.WreathConjugacyClassSum

set_option maxHeartbeats 2000000

/-!
Ian Xiao, A one-step wreath algebra, §1, p. 3, proof of Lemma 2.
Alphabeta Math, sources/prior-art-and-kernel.md at
a8b0f80b5ff6f2b396350995639dec4b47042dcb, Steps 1–3 and the
arbitrary-coefficient-ring argument.

Step 1 uses stability under conjugation. Here the coefficient indicator
of the compiled class sum gives this stability, and basis multiplication
and linearity give centrality. The product then commutes with every basis
element. Evaluating that commutation at g * x recovers invariance
under x ↦ g * x * g⁻¹. The singleton indicator uses
MonoidAlgebra.coeff_single and Finsupp.single_apply, following the current
API for the coordinator's deprecated MonoidAlgebra.coeff_single_apply.

Step 2 isolates a unique group-basis partner when computing a coefficient.
At 1 the partner of a is a⁻¹, and inversion carries the conjugacy class of
h onto the class of h⁻¹. The filtered count is the carrier's Nat.card,
cast to R. The counting argument uses only ring operations.

Step 3 motivates separating the identity contribution. Its complex
cancellation of |H| - 1 requires a hypothesis absent here, as
R = 𝔽₂ and H = C₃ give |H| - 1 = 0 in R. We use the inverse-class
product from the arbitrary-coefficient-ring argument and form the
nonidentity weights from invariant coefficients on the finite quotient.
The identities hold for any h, including the supplied nonidentity h.

Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17, asserts the spanning set
consisting of the right branch and the swap orbit sum and an End tensor
decomposition. For H = C₂ with nonidentity element a and swap t, the
square of t + (a,a)t is 2(1 + (a,a)), outside that span over ℂ. The
first-branch centralizer has dimension six by counting the four even
singleton orbits and two odd orbits. The generated algebra contains all
six orbit sums, since the square yields (a,a) and right-branch
multiplication gives (a,1) and the other odd orbit sum. The proposed
tensor product with the two-dimensional center would have dimension
twelve. This coefficient calculation takes place in R[H], using the
class sums of Xiao's article directly.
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
  refine MonoidAlgebra.induction_on
    (motive := fun a => a * inverseClassSum R H C = inverseClassSum R H C * a)
    u ?_ ?_ ?_
  · intro g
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
  · intro a b ha hb
    rw [add_mul, mul_add, ha, hb]
  · intro r a ha
    rw [smul_mul_assoc, mul_smul_comm, ha]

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
  have hcard : Nat.card ↥C.carrier = s.card :=
    Nat.subtype_card s (fun a => by simp [s])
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
