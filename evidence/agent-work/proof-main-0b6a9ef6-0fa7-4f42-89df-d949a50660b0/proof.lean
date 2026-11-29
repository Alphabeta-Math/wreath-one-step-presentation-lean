by
  intro R H _ _ _ _ _
  let A := MonoidAlgebra R H
  let B := MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2)))
  let beta : A →ₐ[R] B := WreathCubic.rightAlg (k := R) (H := H)
  let z : B := RootSwapOrbitSum (R := R) (H := H)
  let omega := WreathCommutatorSum R H
  let D := WreathGeneratedAlgebra (R := R) (H := H)
  let N : R := Fintype.card H
  let regular := ∀ r : R, N * r = 0 → r = 0
  let psi := WreathNormalFormMap (R := R) (H := H)
  let classData := WreathConjugacyClassSum (R := R) (H := H)
  let annihilates (c : A) := ∀ h : H, h ≠ 1 →
    (classData.2.2 h : R) • (classData.1 (classData.2.1 h⁻¹) * c) = 0
  let P := Polynomial A
  let C : A →+* P := Polynomial.C
  let T : P := Polynomial.X
  let f : P := T ^ 3 - C omega * T
  let I : TwoSidedIdeal P := TwoSidedIdeal.span {f}
  let Q := I.ringCon.Quotient
  let mk : P →+* Q := I.ringCon.mk'
  /-
  Alphabeta Math Steps 1–2 give commutation and the cubic by reindexing
  finite sums. CentralPolynomialEvaluation and
  CentralityCubicRelationAndCoefficients give the evaluator's generator
  values and cubic for the given commutative R and finite H.
  Step 3 argues over ℂ using cancellation of N and N−1. Over F₂ with
  H = C₃, N is regular and N−1 vanishes. ExactNormalFormKernel uses
  class-sum annihilation and the scalar-torsion witness to prove the
  arbitrary-ring criterion.
  https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L15-L34
  -/
  obtain ⟨-, ⟨hcomm, hX, hC⟩, -, -, -⟩ :=
    CentralPolynomialEvaluation (R := R) (H := H)
  refine ⟨hcomm, ?_⟩
  let E : P →+* B := Polynomial.eval₂RingHom' beta.toRingHom z hcomm
  change E T = z at hX
  change ∀ a : A, E (C a) = beta a at hC
  have hcubic : z ^ 3 = beta omega * z :=
    (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.1
  have hf : E f = 0 := by
    simp only [f, map_sub, map_pow, map_mul, hX, hC, hcubic, sub_self]
  /-
  Step 4 and independent-exploration Step 6 use monic division before
  any regularity assumption. CentralMonicDivision gives the unique
  remainder modulo this very ideal, including zero. Coefficient
  extraction in degrees 0, 1 and 2 identifies it with a triple.
  https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/independent-exploration/route.md#L35
  -/
  have hforms := quotient_normal_forms I
    (CentralMonicDivision (R := R) (H := H)).2.2.2.2.2.2
  let F : (A × A × A) → Q := fun abc => mk (normal abc)
  have hF : Function.Bijective F :=
    ⟨fun a b hab => ((hforms (F b)).unique hab rfl), fun q => (hforms q).exists⟩
  have heval (abc : A × A × A) : E (normal abc) = psi abc :=
    eval_normal E beta.toRingHom z hX hC abc
  have hK (a b c : A) : psi (a, b, c) = 0 ↔
      b = 0 ∧ a = -(N • c) ∧ annihilates c :=
    (ExactNormalFormKernel (R := R) (H := H)).1 a b c
  have hrange : Set.range (⇑psi) = (D : Set B) :=
    (ExactNormalFormKernel (R := R) (H := H)).2.1
  have hpsi : Function.Injective (⇑psi) ↔ regular :=
    (ExactNormalFormKernel (R := R) (H := H)).2.2
  /-
  Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17 claims that the right-branch
  group together with z spans Dₙ,ₙ₊₁ and that the endomorphism algebra
  decomposes as Endₙ(Id) ⊗ Dₙ,ₙ₊₁. At n = 1, set H = C₂ = {1,a}
  over ℂ. The element z² = 2(1 + (a,a;0)) lies outside the claimed span.
  The four even singleton orbits and two odd orbits give a six-dimensional
  first-branch centralizer. The six right translates of 1, z and z²
  span it, so the claimed tensor product would have dimension twelve.
  The proof uses the generated subalgebra defined later on that page.
  https://arxiv.org/pdf/2106.07776v2#page=17
  -/
  have hmem (abc : A × A × A) : psi abc ∈ D := by
    change psi abc ∈ (D : Set B)
    rw [← hrange]
    exact ⟨abc, rfl⟩
  have hD : D = Algebra.adjoin R (Set.range ⇑beta ∪ {z}) := rfl
  have hgenC (a : A) : E (C a) ∈ D := by
    rw [hC, hD]
    exact Algebra.subset_adjoin (Set.mem_union_left _ ⟨a, rfl⟩)
  have hgenX : E T ∈ D := by
    rw [hX, hD]
    exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton z))
  have hED : ∀ p : P, E p ∈ D := eval_mem_subalgebra D E hgenC hgenX
  let ED : P →+* D := E.codRestrict D hED
  have hI : I ≤ TwoSidedIdeal.ker ED :=
    TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr
      ((TwoSidedIdeal.mem_ker ED).mpr (Subtype.ext hf)))
  have hlift : I.ringCon ≤ RingCon.ker ED := by
    intro p r hpr
    exact (TwoSidedIdeal.ker_ringCon ED).mp ((TwoSidedIdeal.ringCon_le_iff.mp hI) hpr)
  let Ebar : Q →+* D := I.ringCon.lift ED hlift
  have hfac (p : P) : (Ebar (mk p) : B) = E p :=
    congrArg (fun d : D => (d : B)) (RingCon.lift_mk' hlift p)
  have htriple (abc : A × A × A) : (Ebar (F abc) : B) = psi abc :=
    (hfac (normal abc)).trans (heval abc)
  have hsurj : Function.Surjective Ebar := by
    intro d
    have hd : (d : B) ∈ Set.range (⇑psi) := hrange.symm ▸ d.property
    obtain ⟨abc, habc⟩ := hd
    exact ⟨F abc, Subtype.ext ((htriple abc).trans habc)⟩
  -- Independent-exploration Step 4 writes coefficients on the left.
  -- ExactNormalFormKernel uses right coefficients and puts the class sum
  -- on the left of c. The constant coefficient is −(N • c) in that convention.
  have hker (q : Q) : q ∈ TwoSidedIdeal.ker Ebar ↔
      ∃ c : A, q = mk ((T ^ 2 - C (algebraMap R A N)) * C c) ∧ annihilates c := by
    constructor
    · intro hq
      obtain ⟨⟨a, b, c⟩, habc⟩ := hF.2 q
      have hz : psi (a, b, c) = 0 := by
        rw [← htriple, habc, (TwoSidedIdeal.mem_ker Ebar).mp hq]
        rfl
      obtain ⟨rfl, rfl, hc⟩ := (hK a b c).mp hz
      exact ⟨c, habc.symm.trans (congrArg mk (normal_scalar_kernel N c)), hc⟩
    · rintro ⟨c, rfl, hc⟩
      rw [← normal_scalar_kernel N c, TwoSidedIdeal.mem_ker]
      apply Subtype.ext
      exact (htriple (-(N • c), 0, c)).trans
        ((hK _ _ _).mpr ⟨rfl, rfl, hc⟩)
  have hinj : Function.Injective Ebar ↔ regular := by
    rw [← hpsi]
    constructor
    · intro he abc abc' h
      apply hF.1
      apply he
      exact Subtype.ext ((htriple abc).trans (h.trans (htriple abc').symm))
    · intro he q q' h
      obtain ⟨abc, rfl⟩ := hF.2 q
      obtain ⟨abc', rfl⟩ := hF.2 q'
      have habc := he ((htriple abc).symm.trans
        ((congrArg (fun d : D => (d : B)) h).trans (htriple abc')))
      exact congrArg F habc
  have hiso : (∃ e : Q ≃+* D, e.toRingHom = Ebar) ↔ regular := by
    rw [← hinj]
    exact ⟨fun ⟨e, he⟩ => he ▸ e.injective,
      fun hi => ⟨RingEquiv.ofBijective Ebar ⟨hi, hsurj⟩, rfl⟩⟩
  have hideal : TwoSidedIdeal.ker E = I ↔ regular :=
    (ideal_eq_iff_injective I E Ebar D.subtype Subtype.val_injective hfac).trans hinj
  refine ⟨Ebar, hfac, hsurj, hforms, hker, hiso, hideal, ?_⟩
  intro hregular
  let betaD : A →+* D := Ebar.comp (mk.comp C)
  let zD : D := Ebar (mk T)
  have hDcomm (a : A) : Commute (betaD a) zD :=
    ((Polynomial.commute_X (C a)).symm.map mk).map Ebar
  have hDform (abc : A × A × A) :
      Ebar (F abc) = betaD abc.1 + zD * betaD abc.2.1 + zD ^ 2 * betaD abc.2.2 := by
    simp only [F, normal, RingHom.comp_apply, betaD, zD, C, T, map_add, map_mul, map_pow]
  have hEF : Function.Bijective (Ebar ∘ F) :=
    (show Function.Bijective Ebar from ⟨hinj.mpr hregular, hsurj⟩).comp hF
  have hDbij : Function.Bijective (fun abc : A × A × A =>
      betaD abc.1 + zD * betaD abc.2.1 + zD ^ 2 * betaD abc.2.2) :=
    funext hDform ▸ hEF
  /-
  Step 4 uses centrality to switch coefficient sides. The two restriction
  of scalars instances use left multiplication and opposite-ring right
  multiplication. The R-linear normal form map transports three copies
  of the R-group basis to D.
  -/
  let L : (A × A × A) →ₗ[R] D := psi.codRestrict D.toSubmodule hmem
  have hL (abc : A × A × A) : Ebar (F abc) = L abc := Subtype.ext (htriple abc)
  have hLbij : Function.Bijective L := funext hL ▸ hEF
  exact ⟨left_right_bases betaD zD hDcomm hDbij, free_rank L hLbij⟩
