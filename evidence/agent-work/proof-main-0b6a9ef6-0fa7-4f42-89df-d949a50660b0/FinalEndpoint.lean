import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Congruence.Hom
import WreathPresentation.ExactNormalFormKernel
import WreathPresentation.CentralPolynomialEvaluation
import WreathPresentation.CentralMonicDivision
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.WreathConjugacyClassSum
import WreathPresentation.WreathCommutatorSum
import WreathPresentation.CentralityCubicRelationAndCoefficients
import WreathPresentation.WreathNormalFormMap

set_option maxHeartbeats 2000000

namespace WreathPresentationEndpoint

open scoped BigOperators

private noncomputable def normal {A : Type*} [Ring A] (abc : A × A × A) : Polynomial A :=
  Polynomial.C abc.1 + Polynomial.X * Polynomial.C abc.2.1 +
    Polynomial.X ^ 2 * Polynomial.C abc.2.2

private theorem normal_left {A : Type*} [Ring A] (abc : A × A × A) :
    normal abc = Polynomial.C abc.1 * Polynomial.X ^ 0 +
      Polynomial.C abc.2.1 * Polynomial.X ^ 1 +
      Polynomial.C abc.2.2 * Polynomial.X ^ 2 := by
  simp only [normal, pow_zero, mul_one, pow_one]
  rw [(Polynomial.commute_X (Polynomial.C abc.2.1)).eq,
    (Polynomial.commute_X_pow (Polynomial.C abc.2.2) 2).eq]

private theorem normal_injective {A : Type*} [Ring A] :
    Function.Injective (normal (A := A)) := by
  intro a b hab
  rw [normal_left, normal_left] at hab
  have h (i : ℕ) := congrArg (fun p : Polynomial A => p.coeff i) hab
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] using h 0
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] using h 1
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] using h 2

private theorem degree_normal_lt {A : Type*} [Ring A] (abc : A × A × A) :
    (normal abc).degree < 3 := by
  rw [normal_left]
  refine lt_of_le_of_lt (Polynomial.degree_add_le_of_le
    (Polynomial.degree_add_le_of_le (Polynomial.degree_C_mul_X_pow_le 0 _)
      (Polynomial.degree_C_mul_X_pow_le 1 _))
    (Polynomial.degree_C_mul_X_pow_le 2 _)) ?_
  decide

private theorem normal_of_degree_lt {A : Type*} [Ring A] (p : Polynomial A)
    (hp : p.degree < 3) : ∃ abc, normal abc = p := by
  by_cases hz : p = 0
  · exact ⟨(0, 0, 0), by simp [normal, hz]⟩
  have hn : p.natDegree < 3 :=
    (Polynomial.natDegree_lt_iff_degree_lt hz).2 hp
  refine ⟨(p.coeff 0, p.coeff 1, p.coeff 2), ?_⟩
  rw [normal_left]
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using
    (Polynomial.as_sum_range_C_mul_X_pow' p hn).symm

private theorem quotient_normal_forms {A : Type*} [Ring A] (I : TwoSidedIdeal (Polynomial A))
    (hdiv : ∀ p : Polynomial A, ∃! r : Polynomial A, r.degree < 3 ∧ p - r ∈ I) :
    ∀ q : I.ringCon.Quotient, ∃! abc : A × A × A, I.ringCon.mk' (normal abc) = q := by
  intro q
  obtain ⟨p, rfl⟩ := I.ringCon.mk'_surjective q
  -- Division returns p - r, whereas the representative equality has r on the left.
  have hmk (r : Polynomial A) : I.ringCon.mk' r = I.ringCon.mk' p ↔ p - r ∈ I := by
    rw [eq_comm]
    exact I.ringCon.eq.trans (I.rel_iff p r)
  obtain ⟨r, ⟨hdegree, hrem⟩, huniq⟩ := hdiv p
  obtain ⟨abc, habc⟩ := normal_of_degree_lt r hdegree
  refine ⟨abc, (hmk _).2 (habc ▸ hrem), ?_⟩
  intro abc' habc'
  apply normal_injective
  exact (huniq _ ⟨degree_normal_lt _, (hmk _).1 habc'⟩).trans habc.symm

private theorem eval_normal {A B : Type*} [Ring A] [Ring B]
    (E : Polynomial A →+* B) (beta : A →+* B) (z : B)
    (hX : E Polynomial.X = z) (hC : ∀ a, E (Polynomial.C a) = beta a)
    (abc : A × A × A) :
    E (normal abc) = beta abc.1 + z * beta abc.2.1 + z ^ 2 * beta abc.2.2 := by
  simp only [normal, map_add, map_mul, map_pow, hX, hC]

private theorem eval_mem_subalgebra {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R B] (D : Subalgebra R B) (E : Polynomial A →+* B)
    (hC : ∀ a : A, E (Polynomial.C a) ∈ D) (hX : E Polynomial.X ∈ D)
    (p : Polynomial A) : E p ∈ D := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact D.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact D.mul_mem (hC a) (D.pow_mem hX n)

private theorem normal_scalar_kernel {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (N : R) (c : A) :
    normal (-(N • c), 0, c) =
      (Polynomial.X ^ 2 - Polynomial.C (algebraMap R A N)) * Polynomial.C c := by
  rw [sub_mul, ← map_mul]
  simp only [normal, map_zero, mul_zero, add_zero, Algebra.smul_def, map_neg, sub_eq_add_neg]
  exact add_comm _ _

private theorem ideal_eq_iff_injective {P B D : Type*} [Ring P] [Ring B] [Ring D]
    (I : TwoSidedIdeal P) (E : P →+* B) (Ebar : I.ringCon.Quotient →+* D)
    (incl : D →+* B) (hincl : Function.Injective incl)
    (hfac : ∀ p, incl (Ebar (I.ringCon.mk' p)) = E p) :
    TwoSidedIdeal.ker E = I ↔ Function.Injective Ebar := by
  have hmem (p : P) : p ∈ I ↔ I.ringCon.mk' p = 0 := by
    exact (SetLike.ext_iff.mp (TwoSidedIdeal.ker_ringCon_mk' I) p).symm.trans
      (TwoSidedIdeal.mem_ker I.ringCon.mk')
  have hzero (p : P) : E p = 0 ↔ Ebar (I.ringCon.mk' p) = 0 := by
    rw [← hfac, ← map_zero incl, hincl.eq_iff]
  constructor
  · intro h
    apply (TwoSidedIdeal.ker_eq_bot Ebar).mp
    apply eq_bot_iff.mpr
    intro q hq
    obtain ⟨p, rfl⟩ := I.ringCon.mk'_surjective q
    rw [TwoSidedIdeal.mem_bot]
    have hp : p ∈ TwoSidedIdeal.ker E := (TwoSidedIdeal.mem_ker E).mpr
      ((hzero p).mpr ((TwoSidedIdeal.mem_ker Ebar).mp hq))
    exact (hmem p).mp (h ▸ hp)
  · intro hinj
    ext p
    rw [TwoSidedIdeal.mem_ker, hzero, hmem, ← map_zero Ebar, hinj.eq_iff]

private def tripleEquiv (A : Type*) : (Fin 3 → A) ≃ A × A × A :=
  (Fin.consEquiv (fun _ : Fin 3 => A)).symm.trans
    (Equiv.prodCongr (Equiv.refl A) (piFinTwoEquiv (fun _ => A)))

private theorem basis_of_bijective_sum {S M : Type*} [Semiring S] [AddCommMonoid M]
    [Module S M] (v : Fin 3 → M)
    (hb : Function.Bijective (fun a : Fin 3 → S => ∑ i, a i • v i)) :
    ∃ b : Module.Basis (Fin 3) S M, ∀ i, b i = v i := by
  let e := LinearEquiv.ofBijective (Fintype.linearCombination S v) hb
  refine ⟨Module.Basis.ofEquivFun e.symm, fun i => ?_⟩
  rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change Fintype.linearCombination S v (Pi.single i 1) = v i
  rw [Fintype.linearCombination_apply_single, one_smul]

private theorem left_right_bases {A D : Type*} [Ring A] [Ring D]
    (betaD : A →+* D) (zD : D) (hcomm : ∀ a, Commute (betaD a) zD)
    (hbij : Function.Bijective (fun abc : A × A × A =>
      betaD abc.1 + zD * betaD abc.2.1 + zD ^ 2 * betaD abc.2.2)) :
    letI : Module A D := Module.compHom D betaD
    letI : Module (MulOpposite A) D := Module.compHom D (RingHom.op betaD)
    ∃ lb : Module.Basis (Fin 3) A D, ∃ rb : Module.Basis (Fin 3) (MulOpposite A) D,
      ∀ i : Fin 3, lb i = zD ^ i.val ∧ rb i = zD ^ i.val := by
  let : Module A D := Module.compHom D betaD
  let : Module (MulOpposite A) D := Module.compHom D (RingHom.op betaD)
  let v (i : Fin 3) := zD ^ i.val
  have hleft (a : Fin 3 → A) :
      (∑ i, a i • v i) = betaD (a 0) + zD * betaD (a 1) + zD ^ 2 * betaD (a 2) := by
    rw [Fin.sum_univ_three]
    change betaD (a 0) * zD ^ 0 + betaD (a 1) * zD ^ 1 + betaD (a 2) * zD ^ 2 = _
    rw [pow_zero, mul_one, pow_one, (hcomm (a 1)).eq, ((hcomm (a 2)).pow_right 2).eq]
  have hright (a : Fin 3 → MulOpposite A) :
      (∑ i, a i • v i) = betaD (MulOpposite.unop (a 0)) +
        zD * betaD (MulOpposite.unop (a 1)) + zD ^ 2 * betaD (MulOpposite.unop (a 2)) := by
    rw [Fin.sum_univ_three]
    change zD ^ 0 * betaD (MulOpposite.unop (a 0)) +
      zD ^ 1 * betaD (MulOpposite.unop (a 1)) + zD ^ 2 * betaD (MulOpposite.unop (a 2)) = _
    rw [pow_zero, one_mul, pow_one]
  let unopFun : (Fin 3 → MulOpposite A) ≃ (Fin 3 → A) :=
    Equiv.piCongrRight (fun _ => MulOpposite.opEquiv.symm)
  obtain ⟨lb, hl⟩ := basis_of_bijective_sum (S := A) v
    (show Function.Bijective _ from (funext hleft : _ = _) ▸
      hbij.comp (tripleEquiv A).bijective)
  obtain ⟨rb, hr⟩ := basis_of_bijective_sum (S := MulOpposite A) v
    (show Function.Bijective _ from (funext hright : _ = _) ▸
      hbij.comp ((tripleEquiv A).bijective.comp unopFun.bijective))
  exact ⟨lb, rb, fun i => ⟨hl i, hr i⟩⟩

private theorem free_rank {R H M : Type*} [CommRing R] [Nontrivial R] [Group H]
    [Fintype H] [AddCommMonoid M] [Module R M]
    (L : (MonoidAlgebra R H × MonoidAlgebra R H × MonoidAlgebra R H) →ₗ[R] M)
    (hbij : Function.Bijective L) :
    Module.Free R M ∧ Module.finrank R M = 3 * Fintype.card H := by
  let b := MonoidAlgebra.basis H R
  let bM := (b.prod (b.prod b)).map (LinearEquiv.ofBijective L hbij)
  refine ⟨Module.Free.of_basis bM, (Module.finrank_eq_card_basis bM).trans ?_⟩
  simp only [Fintype.card_sum]
  omega

end WreathPresentationEndpoint

open WreathPresentationEndpoint

theorem PresentationAndExactModularObstruction : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let beta : _root_.AlgHom R A B := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega : A := _root_.WreathCommutatorSum R H
  let D := _root_.WreathGeneratedAlgebra (R := R) (H := H)
  let N : R := (_root_.Fintype.card H : R)
  let regular := ∀ r : R, N * r = 0 → r = 0
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let P := _root_.Polynomial A
  let C : _root_.RingHom A P := _root_.Polynomial.C
  let T : P := _root_.Polynomial.X
  let f : P := T ^ 3 - C omega * T
  let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
  let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
  ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
    let E : _root_.RingHom P B :=
      _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
    ∃ Ebar : _root_.RingHom Q D,
      (∀ p : P, (Ebar (mk p) : B) = E p) ∧
      _root_.Function.Surjective Ebar ∧
      (∀ q : Q, ∃! abc : A × A × A,
        mk (C abc.1 + T * C abc.2.1 + T ^ 2 * C abc.2.2) = q) ∧
      (∀ q : Q, q ∈ _root_.TwoSidedIdeal.ker Ebar ↔
        ∃ c : A, q = mk ((T ^ 2 - C (_root_.Algebra.algebraMap R A N)) * C c) ∧
          ∀ h : H, h ≠ 1 →
            (classData.2.2 h : R) • (classData.1 (classData.2.1 h⁻¹) * c) = 0) ∧
      ((∃ e : _root_.RingEquiv Q D, _root_.RingEquiv.toRingHom e = Ebar) ↔ regular) ∧
      (_root_.TwoSidedIdeal.ker E = I ↔ regular) ∧
      (regular →
        let betaD : _root_.RingHom A D :=
          _root_.RingHom.comp Ebar (_root_.RingHom.comp mk C)
        let zD : D := Ebar (mk T)
        letI : _root_.Module A D := _root_.Module.compHom D betaD
        letI : _root_.Module (_root_.MulOpposite A) D :=
          _root_.Module.compHom D (_root_.RingHom.op betaD)
        (∃ leftBasis : _root_.Module.Basis (_root_.Fin 3) A D,
          ∃ rightBasis : _root_.Module.Basis (_root_.Fin 3) (_root_.MulOpposite A) D,
            ∀ i : _root_.Fin 3,
              leftBasis i = zD ^ i.val ∧ rightBasis i = zD ^ i.val) ∧
        _root_.Module.Free R D ∧ _root_.Module.finrank R D = 3 * _root_.Fintype.card H)
) :=
(by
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
  exact ⟨left_right_bases betaD zD hDcomm hDbij, free_rank L hLbij⟩)

#print axioms PresentationAndExactModularObstruction
