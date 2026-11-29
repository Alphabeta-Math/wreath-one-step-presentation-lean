import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import WreathPresentation.CentralityCubicRelationAndCoefficients
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.WreathCommutatorSum

set_option maxHeartbeats 2000000

private theorem centralPolynomialEvaluation_commute_C {A : Type*} [Ring A]
    {a : A} (ha : a ∈ Subring.center A) (p : Polynomial A) :
    Commute p (Polynomial.C a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add_left hq
  | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hb : Commute b a := Subring.mem_center_iff.mp ha b
      exact (hb.map Polynomial.C).mul_left (Polynomial.commute_X_pow (Polynomial.C a) n)

private theorem centralPolynomialEvaluation_span_multiples {A : Type*} [Ring A]
    {f : A} (hf : f ∈ Subring.center A) (p : A) :
    p ∈ TwoSidedIdeal.span ({f} : Set A) ↔ ∃ q : A, p = q * f := by
  have hcomm := Subring.mem_center_iff.mp hf
  constructor
  · intro hp
    refine TwoSidedIdeal.span_induction (p := fun x _ => ∃ q : A, x = q * f)
      ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro x hx
      exact ⟨1, by rw [Set.mem_singleton_iff.mp hx, one_mul]⟩
    · exact ⟨0, (zero_mul f).symm⟩
    · rintro x y _ _ ⟨q, rfl⟩ ⟨r, rfl⟩
      exact ⟨q + r, (add_mul q r f).symm⟩
    · rintro x _ ⟨q, rfl⟩
      exact ⟨-q, (neg_mul q f).symm⟩
    · rintro a x _ ⟨q, rfl⟩
      exact ⟨a * q, (mul_assoc a q f).symm⟩
    · rintro b x _ ⟨q, rfl⟩
      exact ⟨q * b, by rw [mul_assoc q f b, ← hcomm b, ← mul_assoc]⟩
  · rintro ⟨q, rfl⟩
    have hgen : f ∈ TwoSidedIdeal.span ({f} : Set A) :=
      TwoSidedIdeal.subset_span (Set.mem_singleton f)
    exact TwoSidedIdeal.mul_mem_left _ q f hgen

theorem CentralPolynomialEvaluation : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let beta : _root_.AlgHom R A B := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega := _root_.WreathCommutatorSum R H
  let T : _root_.Polynomial A := _root_.Polynomial.X
  let f : _root_.Polynomial A := T ^ 3 - _root_.Polynomial.C omega * T
  let I : _root_.TwoSidedIdeal (_root_.Polynomial A) :=
    _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  T ∈ _root_.Subring.center (_root_.Polynomial A) ∧
  (∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
    let E : _root_.RingHom (_root_.Polynomial A) B :=
      _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
    E T = z ∧ ∀ a : A, E (_root_.Polynomial.C a) = beta a) ∧
  _root_.Polynomial.Monic f ∧
  f ∈ _root_.Subring.center (_root_.Polynomial A) ∧
  (∀ p : _root_.Polynomial A,
    (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = q * f) ∧
    (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = f * q))
) :=
(by
  intro R H _ _ _ _ _
  dsimp only
  /-
  Alphabeta Math, sources/prior-art-and-kernel.md, Step 1 supplies centrality
  by reindexing finite sums. The compiled CentralityCubicRelationAndCoefficients
  establishes this over the given R and H for the same z and omega. Use its
  first two conclusions to supply the commutation hypotheses in Step 4.
  -/
  let A := MonoidAlgebra R H
  let beta := WreathCubic.rightAlg (k := R) (H := H)
  let z := RootSwapOrbitSum (R := R) (H := H)
  let omega := WreathCommutatorSum R H
  let T : Polynomial A := Polynomial.X
  let f : Polynomial A := T ^ 3 - Polynomial.C omega * T
  have centrality := CentralityCubicRelationAndCoefficients (R := R) (H := H)
  have hz : z ∈ Subring.center _ := centrality.1
  have hω : omega ∈ Subring.center A := centrality.2.1
  have hcomm : ∀ a : A, Commute (beta a) z :=
    fun a => Subring.mem_center_iff.mp hz (beta a)
  have hT : T ∈ Subring.center (Polynomial A) :=
    Subring.mem_center_iff.mpr fun p => (Polynomial.commute_X p).symm.eq
  /-
  Step 4 is separated here into the construction of evaluation and the facts
  about its cubic relation, as in Xiao, §2, p. 3. Mathlib evaluation takes the
  verified pointwise commutation proof. A low-degree bound proves monicity
  even when omega = 0. Monomial induction lifts centrality from omega to C omega,
  and two-sided span induction makes both absorption steps explicit.
  -/
  have hf_monic : Polynomial.Monic f :=
    Polynomial.monic_X_pow_sub (n := 3)
      ((Polynomial.degree_C_mul_X_le omega).trans_lt
        (show (1 : WithBot ℕ) < ((3 : ℕ) : WithBot ℕ) by decide))
  have hf_center : f ∈ Subring.center (Polynomial A) := by
    refine Subring.mem_center_iff.mpr fun p => ?_
    exact ((Polynomial.commute_X_pow p 3).symm.sub_right
      ((centralPolynomialEvaluation_commute_C hω p).mul_right
        (Polynomial.commute_X p).symm)).eq
  refine ⟨hT, ⟨hcomm, ?_⟩, hf_monic, hf_center, ?_⟩
  · refine ⟨Polynomial.eval₂_X beta.toRingHom z, fun a => ?_⟩
    exact Polynomial.eval₂_C (a := a) beta.toRingHom z
  · intro p
    have hleft := centralPolynomialEvaluation_span_multiples hf_center p
    refine ⟨hleft, ?_⟩
    have hf_comm := Subring.mem_center_iff.mp hf_center
    constructor
    · intro hp
      obtain ⟨q, hq⟩ := hleft.mp hp
      exact ⟨q, hq.trans (hf_comm q)⟩
    · rintro ⟨q, hq⟩
      exact hleft.mpr ⟨q, hq.trans (hf_comm q).symm⟩
  /-
  Literature defect. Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17 describes the
  right-branch group together with the swap orbit sum as a spanning set and
  asserts End_n(Ind) ≅ End_n(Id) ⊗ D. For H = C₂ = {1,a}, the complex orbit sum
  satisfies z² = 2(1 + (a,a;0)), which has a basis term outside that span.
  The first-branch centralizer has dimension 6 (four even singleton orbits
  and two odd orbits). In the generated algebra D, the two
  right-branch elements and their products with z² span the four even basis
  elements, while the products with z give the two disjoint odd orbit sums.
  This gives dimension 6 for D and dimension 12 for the proposed tensor product.
  We use the actual
  generated subalgebra of the same paragraph and Xiao's §2 endpoint, which
  only concerns polynomial evaluation and the central cubic ideal.
  -/)

#print axioms CentralPolynomialEvaluation
