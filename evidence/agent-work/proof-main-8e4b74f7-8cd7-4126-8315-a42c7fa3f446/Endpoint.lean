import Mathlib.Algebra.Polynomial.Div
import WreathPresentation.CentralPolynomialEvaluation
import WreathPresentation.WreathCommutatorSum

theorem CentralMonicDivision : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let T : _root_.Polynomial A := _root_.Polynomial.X
  let f : _root_.Polynomial A := T ^ 3 - _root_.Polynomial.C (_root_.WreathCommutatorSum R H) * T
  let I : _root_.TwoSidedIdeal (_root_.Polynomial A) :=
    _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  T ∈ _root_.Subring.center (_root_.Polynomial A) ∧
  _root_.Polynomial.Monic f ∧
  _root_.Polynomial.degree f = 3 ∧
  f ∈ _root_.Subring.center (_root_.Polynomial A) ∧
  (∀ p : _root_.Polynomial A,
    (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = q * f) ∧
    (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = f * q)) ∧
  (∀ p : _root_.Polynomial A, p ∈ I → p ≠ 0 → 3 ≤ _root_.Polynomial.degree p) ∧
  (∀ p : _root_.Polynomial A,
    ∃! r : _root_.Polynomial A, _root_.Polynomial.degree r < 3 ∧ p - r ∈ I)
) :=
(by
  intro R H _ _ _ _ _
  dsimp only
  let A := MonoidAlgebra R H
  let T : Polynomial A := Polynomial.X
  let omega := WreathCommutatorSum R H
  let f := T ^ 3 - Polynomial.C omega * T
  let I : TwoSidedIdeal (Polynomial A) := TwoSidedIdeal.span {f}
  /-
  Alphabeta Math, sources/prior-art-and-kernel.md, Steps 1 and 4, and
  sources/independent-exploration/route.md, Step 6. CentralPolynomialEvaluation
  supplies the centrality, monicity and ideal characterizations at the given
  R and H, with the same ordered-pair sum omega. The degree calculation is
  separate because Mathlib states division's bound relative to the divisor.
  -/
  obtain ⟨hT, -, hmonic, hcentral, hmultiples⟩ :=
    CentralPolynomialEvaluation (R := R) (H := H)
  have hdeg : f.degree = 3 := by
    have hX : (T ^ 3).degree = (3 : WithBot ℕ) :=
      Polynomial.degree_X_pow (R := A) (n := 3)
    have hlow : (Polynomial.C omega * T).degree < (T ^ 3).degree := by
      rw [hX]
      exact (Polynomial.degree_C_mul_X_le omega).trans_lt (by decide)
    exact (Polynomial.degree_sub_eq_left_of_degree_lt hlow).trans hX
  have hlarge (p : Polynomial A) (hp : p ∈ I) (hne : p ≠ 0) :
      (3 : WithBot ℕ) ≤ p.degree := by
    obtain ⟨q, rfl⟩ := (hmultiples p).1.mp hp
    have hq : q ≠ 0 := by
      intro h
      exact hne (by simp [h])
    rw [hmonic.degree_mul, hdeg, Polynomial.degree_eq_natDegree hq]
    change (↑(3 : ℕ) : WithBot ℕ) ≤ ↑q.natDegree + ↑(3 : ℕ)
    rw [← Nat.cast_add]
    exact_mod_cast Nat.le_add_left 3 q.natDegree
  refine ⟨hT, hmonic, hdeg, hcentral, hmultiples, hlarge, ?_⟩
  /-
  Step 4 uses leading-term cancellation. Mathlib has already proved this
  recursion for an associative coefficient ring in its monic division API.
  Its identity puts f on the left of the quotient, so use that direction
  of the supplier. Both bounds are in WithBot ℕ to include zero remainders.
  Uniqueness uses the degree of a difference of congruent remainders.
  -/
  intro p
  let r := p %ₘ f
  have hrdeg : r.degree < (3 : WithBot ℕ) := by
    rw [← hdeg]
    exact Polynomial.degree_modByMonic_lt p hmonic
  have hrmem : p - r ∈ I := by
    apply (hmultiples (p - r)).2.mpr
    exact ⟨p /ₘ f, sub_eq_iff_eq_add'.mpr (Polynomial.modByMonic_add_div p f).symm⟩
  refine ⟨r, ⟨hrdeg, hrmem⟩, ?_⟩
  intro s hs
  have hsp : I.ringCon s p := ((I.rel_iff p s).mpr hs.2).symm
  have hpr : I.ringCon p r := (I.rel_iff p r).mpr hrmem
  have hmem : s - r ∈ I := (I.rel_iff s r).mp (hsp.trans hpr)
  have hsmall : (s - r).degree < (3 : WithBot ℕ) :=
    (Polynomial.degree_sub_le s r).trans_lt (max_lt hs.1 hrdeg)
  apply sub_eq_zero.mp
  by_contra hne
  exact (not_lt_of_ge (hlarge (s - r) hmem hne)) hsmall
  /-
  Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17 claims the second-branch
  group elements together with z linearly span D and gives a tensor
  decomposition of the endomorphism algebra with D. Over ℂ for
  H = C₂ = {1,a}, z² = 2(1 + (a,a;0)) lies outside that span.
  The generated algebra and the first-branch centralizer each have
  dimension six (four even basis elements and two odd orbit sums).
  The proposed tensor product with Z(ℂ[C₂]) has dimension twelve.
  Xiao's §2 polynomial division uses the actual generated algebra
  setting and is independent of both invalid claims.
  -/
)

#print axioms CentralMonicDivision
