import WreathPresentation.CentralityCubicRelationAndCoefficients
import WreathPresentation.PresentationAndExactModularObstruction
import WreathPresentation.ScalarTorsionKernelWitness
import WreathPresentation.FreeRootSwapOrbit
import WreathPresentation.BinaryWreathTower
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.WreathCommutatorSum
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.WreathNormalFormMap

set_option maxHeartbeats 2000000

-- Use direct instance inference across the reducible tower alias, as in
-- FreeRootSwapOrbit. This avoids the auxiliary instance wrappers generated
-- for dependent inferInstanceAs lets in Lean 4.36.0-rc2.
set_option backward.inferInstanceAs.wrap false

namespace WreathPowersEndpoint

/-
The numbered proof source gives Steps 1–4 and the arbitrary-ring extension.
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L17-L34
-/
private theorem regular_of_cast_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {N : Nat} (hN : (N : R) ≠ 0) : ∀ r : R, (N : R) * r = 0 → r = 0 :=
  fun _ hr => (mul_eq_zero.mp hr).resolve_left hN

private theorem complex : ∀ {H : Type*} [Group H] [Fintype H] [Nontrivial H],
    let A := _root_.MonoidAlgebra _root_.Complex H
    let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
    let B := _root_.MonoidAlgebra _root_.Complex G
    let beta : _root_.AlgHom _root_.Complex A B := _root_.WreathCubic.rightAlg (k := _root_.Complex) (H := H)
    let z : B := _root_.RootSwapOrbitSum (R := _root_.Complex) (H := H)
    let omega : A := _root_.WreathCommutatorSum _root_.Complex H
    let D := _root_.WreathGeneratedAlgebra (R := _root_.Complex) (H := H)
    let P := _root_.Polynomial A
    let C : _root_.RingHom A P := _root_.Polynomial.C
    let T : P := _root_.Polynomial.X
    let f : P := T ^ 3 - C omega * T
    let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
    let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
    let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
    _root_.Module.finrank _root_.Complex D = 3 * _root_.Fintype.card H ∧
    ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
      let E : _root_.RingHom P B :=
        _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
      ∃ e : _root_.RingEquiv Q D, ∀ p : P, (e (mk p) : B) = E p :=
by
  intro H _ _ _
  have hN : (Fintype.card H : Complex) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hregular := regular_of_cast_ne_zero hN
  obtain ⟨hcomm, Ebar, hfac, -, -, -, hiso, -, hbases⟩ :=
    PresentationAndExactModularObstruction (R := Complex) (H := H)
  obtain ⟨e, he⟩ := hiso.mpr hregular
  subst Ebar
  exact ⟨(hbases hregular).2.2, hcomm, e, hfac⟩

private theorem powers : (∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let beta : _root_.AlgHom R A B := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega : A := _root_.WreathCommutatorSum R H
  ∀ j : _root_.Nat,
    z ^ (2 * j + 1) = (beta omega) ^ j * z ∧
    z ^ (2 * j + 2) = (beta omega) ^ j * z ^ 2) :=
by
  intro R H _ _ _ _ _ A G B beta z omega j
  -- Alphabeta Math Steps 1–2 give the cubic by reindexing finite sums.
  -- The compiled cubic applies over R. Step 4's recurrence then uses
  -- associativity only, with each new factor of z² multiplied on the right.
  have hcubic : z ^ 3 = beta omega * z :=
    (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.1
  have hodd (j : Nat) : z ^ (2 * j + 1) = (beta omega) ^ j * z := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hindex : 2 * j.succ + 1 = (2 * j + 1) + 2 := by omega
      rw [hindex, pow_add, ih, mul_assoc, ← pow_succ' z 2,
        hcubic, ← mul_assoc, ← pow_succ]
  refine ⟨hodd j, ?_⟩
  calc
    z ^ (2 * j + 2) = z ^ (2 * j + 1) * z := pow_succ z (2 * j + 1)
    _ = (beta omega) ^ j * z ^ 2 := by rw [hodd, mul_assoc, pow_two]

private theorem integral : (∀ {H : Type*} [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra _root_.Int H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra _root_.Int G
  let beta : _root_.AlgHom _root_.Int A B := _root_.WreathCubic.rightAlg (k := _root_.Int) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := _root_.Int) (H := H)
  let omega : A := _root_.WreathCommutatorSum _root_.Int H
  let D := _root_.WreathGeneratedAlgebra (R := _root_.Int) (H := H)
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
    ∃ e : _root_.RingEquiv Q D,
      (∀ p : P, (e (mk p) : B) = E p) ∧
      _root_.TwoSidedIdeal.ker E = I ∧
      let Ebar := _root_.RingEquiv.toRingHom e
      let betaD : _root_.RingHom A D :=
        _root_.RingHom.comp Ebar (_root_.RingHom.comp mk C)
      let zD : D := Ebar (mk T)
      letI : _root_.Module A D := _root_.Module.compHom D betaD
      letI : _root_.Module (_root_.MulOpposite A) D :=
        _root_.Module.compHom D (_root_.RingHom.op betaD)
      (∃ leftBasis : _root_.Module.Basis (_root_.Fin 3) A D,
        ∃ rightBasis : _root_.Module.Basis (_root_.Fin 3) (_root_.MulOpposite A) D,
          ∀ i : _root_.Fin 3, leftBasis i = zD ^ i.val ∧ rightBasis i = zD ^ i.val) ∧
      _root_.Module.Free _root_.Int D ∧ _root_.Module.finrank _root_.Int D = 3 * _root_.Fintype.card H) :=
by
  intro H _ _ _
  -- Alphabeta Math Step 3 uses cancellation of both N and N−1 over ℂ.
  -- For the integral form use Theorem 4's checked criterion with N regular.
  have hN : (Fintype.card H : Int) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hregular := regular_of_cast_ne_zero hN
  obtain ⟨hcomm, Ebar, hfac, -, -, -, hiso, hker, hbases⟩ :=
    PresentationAndExactModularObstruction (R := Int) (H := H)
  obtain ⟨e, he⟩ := hiso.mpr hregular
  subst Ebar
  exact ⟨hcomm, e, hfac, hker.mpr hregular, hbases hregular⟩

private theorem field : (∀ {K H : Type*} [_root_.Field K] [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H]
    (p : _root_.Nat) [_root_.CharP K p],
  let A := _root_.MonoidAlgebra K H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra K G
  let beta : _root_.AlgHom K A B := _root_.WreathCubic.rightAlg (k := K) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := K) (H := H)
  let omega : A := _root_.WreathCommutatorSum K H
  let D := _root_.WreathGeneratedAlgebra (R := K) (H := H)
  let P := _root_.Polynomial A
  let C : _root_.RingHom A P := _root_.Polynomial.C
  let T : P := _root_.Polynomial.X
  let f : P := T ^ 3 - C omega * T
  let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
  let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
  let N := _root_.Fintype.card H
  let J : A := _root_.Finset.sum (_root_.Finset.univ : _root_.Finset H)
    (fun h => _root_.MonoidAlgebra.single h (1 : K))
  ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
    let E : _root_.RingHom P B :=
      _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
    ∃ Ebar : _root_.RingHom Q D,
      (∀ q : P, (Ebar (mk q) : B) = E q) ∧
      _root_.Function.Surjective Ebar ∧
      ((∃ e : _root_.RingEquiv Q D, _root_.RingEquiv.toRingHom e = Ebar) ↔ ¬ p ∣ N) ∧
      (_root_.TwoSidedIdeal.ker E = I ↔ ¬ p ∣ N) ∧
      (¬ p ∣ N →
        let betaD : _root_.RingHom A D :=
          _root_.RingHom.comp Ebar (_root_.RingHom.comp mk C)
        let zD : D := Ebar (mk T)
        letI : _root_.Module A D := _root_.Module.compHom D betaD
        letI : _root_.Module (_root_.MulOpposite A) D :=
          _root_.Module.compHom D (_root_.RingHom.op betaD)
        (∃ leftBasis : _root_.Module.Basis (_root_.Fin 3) A D,
          ∃ rightBasis : _root_.Module.Basis (_root_.Fin 3) (_root_.MulOpposite A) D,
            ∀ i : _root_.Fin 3, leftBasis i = zD ^ i.val ∧ rightBasis i = zD ^ i.val) ∧
        _root_.Module.Free K D ∧ _root_.Module.finrank K D = 3 * _root_.Fintype.card H) ∧
      (0 < p → p ∣ N →
        let witness := mk (T ^ 2 * C J)
        witness ≠ 0 ∧ Ebar witness = 0)) :=
by
  intro K H _ _ _ _ p _ A G B beta z omega D P C T f I Q mk N J
  have hcast : (N : K) = 0 ↔ p ∣ N := CharP.cast_eq_zero_iff K p N
  have hreg : (∀ r : K, (N : K) * r = 0 → r = 0) ↔ ¬ p ∣ N := by
    constructor
    · intro hr hp
      have hone : (1 : K) = 0 := hr 1 ((mul_one _).trans (hcast.mpr hp))
      exact one_ne_zero hone
    · intro hp
      exact regular_of_cast_ne_zero (fun h => hp (hcast.mp h))
  obtain ⟨hcomm, Ebar, hfac, hsurj, hforms, -, hiso, hker, hbases⟩ :=
    PresentationAndExactModularObstruction (R := K) (H := H)
  refine ⟨hcomm, Ebar, hfac, hsurj, hiso.trans hreg, hker.trans hreg,
    fun hp => hbases (hreg.mpr hp), ?_⟩
  -- Step 3's N−1 cancellation cannot give this criterion over arbitrary
  -- fields: F₂ and H = C₃ have N nonzero and N−1 zero. Theorem 4 instead
  -- uses regularity of N alone. This covers characteristic zero as well,
  -- since p = 0 divides only zero and Fintype.card H is positive.
  intro _ hp
  have htorsion : (N : K) * 1 = 0 := (mul_one _).trans (hcast.mpr hp)
  let psi := WreathNormalFormMap (R := K) (H := H)
  have ht : (0, 0, J) ≠ (0 : A × A × A) ∧
      (0, 0, J) ∈ LinearMap.ker psi := by
    simpa only [one_smul] using
      (ScalarTorsionKernelWitness (R := K) (H := H) 1 one_ne_zero htorsion)
  -- Step 4 reduces modulo the monic cubic before comparing coefficients.
  -- The supplier's unique representatives apply even in bad characteristic.
  have hnf : mk (C (0 : A) + T * C (0 : A) + T ^ 2 * C J) = mk (T ^ 2 * C J) := by
    simp
  constructor
  · intro hzero
    have hzeroForm : mk (C (0 : A) + T * C (0 : A) + T ^ 2 * C (0 : A)) = 0 := by
      simp
    exact ht.1 ((hforms (0 : Q)).unique (hnf.trans hzero) hzeroForm)
  · apply Subtype.ext
    change (Ebar (mk (T ^ 2 * C J)) : B) = 0
    rw [hfac]
    let E : P →+* B := Polynomial.eval₂RingHom' beta.toRingHom z hcomm
    change E (T ^ 2 * C J) = 0
    have hX : E T = z := Polynomial.eval₂_X _ _
    have hC : E (C J) = beta J := Polynomial.eval₂_C _ _
    rw [map_mul, map_pow, hX, hC]
    have hz : psi (0, 0, J) = 0 := LinearMap.mem_ker.mp ht.2
    change beta 0 + z * beta 0 + z ^ 2 * beta J = 0 at hz
    simpa only [map_zero, mul_zero, zero_add] using hz

private theorem tower : (∀ n : _root_.Nat, 1 ≤ n →
  let H := _root_.BinaryWreathTower n
  let C₂ := _root_.Multiplicative (_root_.ZMod 2)
  letI : _root_.Group H :=
    _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Finite H :=
    _root_.inferInstanceAs (_root_.Finite (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Fintype H := _root_.Fintype.ofFinite H
  ∃ hH : _root_.Nontrivial H,
    letI : _root_.Nontrivial H := hH
    let A := _root_.MonoidAlgebra _root_.Complex H
    let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
    let B := _root_.MonoidAlgebra _root_.Complex G
    let beta : _root_.AlgHom _root_.Complex A B := _root_.WreathCubic.rightAlg (k := _root_.Complex) (H := H)
    let z : B := _root_.RootSwapOrbitSum (R := _root_.Complex) (H := H)
    let omega : A := _root_.WreathCommutatorSum _root_.Complex H
    let D := _root_.WreathGeneratedAlgebra (R := _root_.Complex) (H := H)
    let P := _root_.Polynomial A
    let C : _root_.RingHom A P := _root_.Polynomial.C
    let T : P := _root_.Polynomial.X
    let f : P := T ^ 3 - C omega * T
    let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
    let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
    let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
    let coord := (_root_.BinaryWreathCoordinates (H := H)).1
    let left := fun h : H => coord (h, 1, 0)
    let right := fun h : H => coord (1, h, 0)
    let swap := coord (1, 1, 1)
    let towerGenerators : (m : _root_.Nat) → _root_.Set (_root_.BinaryWreathTower m) :=
      _root_.Nat.rec (motive := fun m => _root_.Set (_root_.BinaryWreathTower m))
        ∅ (fun m old =>
          letI : _root_.Group (_root_.BinaryWreathTower m) :=
            _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ m))
          let coords := (_root_.BinaryWreathCoordinates (H := _root_.BinaryWreathTower m)).1
          _root_.Set.image (fun h => coords (h, 1, 0)) old ∪ {coords (1, 1, 1)})
    let orbit := @_root_.Finset.image H G (_root_.Classical.decEq G)
      (fun h => left h * swap * (left h)⁻¹) _root_.Finset.univ
    let sourceSum := _root_.Finset.sum orbit
      (fun g => _root_.MonoidAlgebra.single g (1 : _root_.Complex))
    let sourceD := _root_.Algebra.adjoin _root_.Complex
      (_root_.Set.image (fun h => _root_.MonoidAlgebra.single (right h) (1 : _root_.Complex))
        (towerGenerators n) ∪ {sourceSum})
    sourceSum = z ∧ sourceD = D ∧
    _root_.Module.finrank _root_.Complex D = 3 * _root_.Fintype.card H ∧
    ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
      let E : _root_.RingHom P B :=
        _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
      ∃ e : _root_.RingEquiv Q D, ∀ p : P, (e (mk p) : B) = E p) :=
by
  intro n hn H C₂
  let _ : Group H := inferInstanceAs (Group (IteratedWreathProduct C₂ n))
  let _ : Finite H := inferInstanceAs (Finite (IteratedWreathProduct C₂ n))
  let _ : Fintype H := Fintype.ofFinite H
  -- Step 1 identifies the distinct root-swap orbit without a stabilizer
  -- factor. FreeRootSwapOrbit checks this and the source generators for
  -- finite nontrivial tower groups at n ≥ 1.
  -- Fix the universes of the unused first conjunct of FreeRootSwapOrbit.
  obtain ⟨-, hH, hsum, hD⟩ := FreeRootSwapOrbit.{0, 0}.2 n hn
  refine ⟨hH, ?_⟩
  let _ : Nontrivial H := hH
  -- Im–Oğuz, arXiv:2106.07776v2 §4.3, p. 17 claims that the second
  -- branch and z span D and asserts an endomorphism tensor factorization.
  -- At n = 1, H = C₂ = {1,a}, z² = 2(1 + (a,a;0)) lies outside that
  -- span. The first-branch centralizer has dimension six (four even
  -- singleton orbits and two odd orbits), and the right translates of
  -- 1, z, z² give six independent elements in D. The asserted product
  -- with the two-dimensional center would have dimension twelve.
  -- Use the generated subalgebra defined later on that page.
  -- https://arxiv.org/pdf/2106.07776v2#page=17
  -- Ryba, Stable centres of wreath products, Props. 7.6–7.8, gives
  -- the overlapping complex spectral description. Here the complex
  -- presentation is the regular-case specialization of Theorem 4.
  -- https://alco.centre-mersenne.org/item/10.5802/alco.264.pdf#page=34
  exact ⟨hsum, hD, complex (H := H)⟩

end WreathPowersEndpoint

theorem PowersIntegralAndFieldCoefficients : (∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let beta : _root_.AlgHom R A B := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega : A := _root_.WreathCommutatorSum R H
  ∀ j : _root_.Nat,
    z ^ (2 * j + 1) = (beta omega) ^ j * z ∧
    z ^ (2 * j + 2) = (beta omega) ^ j * z ^ 2) ∧
(∀ {H : Type*} [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra _root_.Int H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra _root_.Int G
  let beta : _root_.AlgHom _root_.Int A B := _root_.WreathCubic.rightAlg (k := _root_.Int) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := _root_.Int) (H := H)
  let omega : A := _root_.WreathCommutatorSum _root_.Int H
  let D := _root_.WreathGeneratedAlgebra (R := _root_.Int) (H := H)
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
    ∃ e : _root_.RingEquiv Q D,
      (∀ p : P, (e (mk p) : B) = E p) ∧
      _root_.TwoSidedIdeal.ker E = I ∧
      let Ebar := _root_.RingEquiv.toRingHom e
      let betaD : _root_.RingHom A D :=
        _root_.RingHom.comp Ebar (_root_.RingHom.comp mk C)
      let zD : D := Ebar (mk T)
      letI : _root_.Module A D := _root_.Module.compHom D betaD
      letI : _root_.Module (_root_.MulOpposite A) D :=
        _root_.Module.compHom D (_root_.RingHom.op betaD)
      (∃ leftBasis : _root_.Module.Basis (_root_.Fin 3) A D,
        ∃ rightBasis : _root_.Module.Basis (_root_.Fin 3) (_root_.MulOpposite A) D,
          ∀ i : _root_.Fin 3, leftBasis i = zD ^ i.val ∧ rightBasis i = zD ^ i.val) ∧
      _root_.Module.Free _root_.Int D ∧ _root_.Module.finrank _root_.Int D = 3 * _root_.Fintype.card H) ∧
(∀ {K H : Type*} [_root_.Field K] [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H]
    (p : _root_.Nat) [_root_.CharP K p],
  let A := _root_.MonoidAlgebra K H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra K G
  let beta : _root_.AlgHom K A B := _root_.WreathCubic.rightAlg (k := K) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := K) (H := H)
  let omega : A := _root_.WreathCommutatorSum K H
  let D := _root_.WreathGeneratedAlgebra (R := K) (H := H)
  let P := _root_.Polynomial A
  let C : _root_.RingHom A P := _root_.Polynomial.C
  let T : P := _root_.Polynomial.X
  let f : P := T ^ 3 - C omega * T
  let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
  let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
  let N := _root_.Fintype.card H
  let J : A := _root_.Finset.sum (_root_.Finset.univ : _root_.Finset H)
    (fun h => _root_.MonoidAlgebra.single h (1 : K))
  ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
    let E : _root_.RingHom P B :=
      _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
    ∃ Ebar : _root_.RingHom Q D,
      (∀ q : P, (Ebar (mk q) : B) = E q) ∧
      _root_.Function.Surjective Ebar ∧
      ((∃ e : _root_.RingEquiv Q D, _root_.RingEquiv.toRingHom e = Ebar) ↔ ¬ p ∣ N) ∧
      (_root_.TwoSidedIdeal.ker E = I ↔ ¬ p ∣ N) ∧
      (¬ p ∣ N →
        let betaD : _root_.RingHom A D :=
          _root_.RingHom.comp Ebar (_root_.RingHom.comp mk C)
        let zD : D := Ebar (mk T)
        letI : _root_.Module A D := _root_.Module.compHom D betaD
        letI : _root_.Module (_root_.MulOpposite A) D :=
          _root_.Module.compHom D (_root_.RingHom.op betaD)
        (∃ leftBasis : _root_.Module.Basis (_root_.Fin 3) A D,
          ∃ rightBasis : _root_.Module.Basis (_root_.Fin 3) (_root_.MulOpposite A) D,
            ∀ i : _root_.Fin 3, leftBasis i = zD ^ i.val ∧ rightBasis i = zD ^ i.val) ∧
        _root_.Module.Free K D ∧ _root_.Module.finrank K D = 3 * _root_.Fintype.card H) ∧
      (0 < p → p ∣ N →
        let witness := mk (T ^ 2 * C J)
        witness ≠ 0 ∧ Ebar witness = 0)) ∧
(∀ n : _root_.Nat, 1 ≤ n →
  let H := _root_.BinaryWreathTower n
  let C₂ := _root_.Multiplicative (_root_.ZMod 2)
  letI : _root_.Group H :=
    _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Finite H :=
    _root_.inferInstanceAs (_root_.Finite (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Fintype H := _root_.Fintype.ofFinite H
  ∃ hH : _root_.Nontrivial H,
    letI : _root_.Nontrivial H := hH
    let A := _root_.MonoidAlgebra _root_.Complex H
    let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
    let B := _root_.MonoidAlgebra _root_.Complex G
    let beta : _root_.AlgHom _root_.Complex A B := _root_.WreathCubic.rightAlg (k := _root_.Complex) (H := H)
    let z : B := _root_.RootSwapOrbitSum (R := _root_.Complex) (H := H)
    let omega : A := _root_.WreathCommutatorSum _root_.Complex H
    let D := _root_.WreathGeneratedAlgebra (R := _root_.Complex) (H := H)
    let P := _root_.Polynomial A
    let C : _root_.RingHom A P := _root_.Polynomial.C
    let T : P := _root_.Polynomial.X
    let f : P := T ^ 3 - C omega * T
    let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
    let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
    let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
    let coord := (_root_.BinaryWreathCoordinates (H := H)).1
    let left := fun h : H => coord (h, 1, 0)
    let right := fun h : H => coord (1, h, 0)
    let swap := coord (1, 1, 1)
    let towerGenerators : (m : _root_.Nat) → _root_.Set (_root_.BinaryWreathTower m) :=
      _root_.Nat.rec (motive := fun m => _root_.Set (_root_.BinaryWreathTower m))
        ∅ (fun m old =>
          letI : _root_.Group (_root_.BinaryWreathTower m) :=
            _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ m))
          let coords := (_root_.BinaryWreathCoordinates (H := _root_.BinaryWreathTower m)).1
          _root_.Set.image (fun h => coords (h, 1, 0)) old ∪ {coords (1, 1, 1)})
    let orbit := @_root_.Finset.image H G (_root_.Classical.decEq G)
      (fun h => left h * swap * (left h)⁻¹) _root_.Finset.univ
    let sourceSum := _root_.Finset.sum orbit
      (fun g => _root_.MonoidAlgebra.single g (1 : _root_.Complex))
    let sourceD := _root_.Algebra.adjoin _root_.Complex
      (_root_.Set.image (fun h => _root_.MonoidAlgebra.single (right h) (1 : _root_.Complex))
        (towerGenerators n) ∪ {sourceSum})
    sourceSum = z ∧ sourceD = D ∧
    _root_.Module.finrank _root_.Complex D = 3 * _root_.Fintype.card H ∧
    ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
      let E : _root_.RingHom P B :=
        _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
      ∃ e : _root_.RingEquiv Q D, ∀ p : P, (e (mk p) : B) = E p) :=
(⟨WreathPowersEndpoint.powers, WreathPowersEndpoint.integral,
  WreathPowersEndpoint.field, WreathPowersEndpoint.tower⟩)

#print axioms PowersIntegralAndFieldCoefficients
