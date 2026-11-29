import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.BinaryWreathCoordinates

theorem SwapSummandConjugation : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let basis := _root_.MonoidAlgebra.of R G
  let summand := fun x : H => basis (coord (x, x⁻¹, 1))
  let swap := coord (1, 1, 1)
  (∀ a b x : H,
    let even := coord (a, b, 0)
    basis even * summand x * basis even⁻¹ = summand (a * x * b⁻¹)) ∧
  (∀ x : H, basis swap * summand x * basis swap⁻¹ = summand x⁻¹)
) :=
by
  intro R H _ _ _ _ _
  let G := RegularWreathProduct H (Multiplicative (ZMod 2))
  let coordinates := BinaryWreathCoordinates (H := H)
  let coord := coordinates.1
  let basis := MonoidAlgebra.of R G
  let swap := coord (1, 1, 1)
  -- Step 1 of sources/prior-art-and-kernel.md and Xiao, §1, Lemma 1, p. 2:
  -- conjugation permutes the labels (x, x⁻¹, 1) of RootSwapOrbitSum.
  -- Unfolding the compiled RootSwapOrbitSum identifies each labelled term
  -- with basis (coord (x, x⁻¹, 1)) by definitional equality. Work over the
  -- reviewed coefficient ring R and apply basis after checking the group laws.
  -- A separate native4.36 check specialized even_odd and odd_odd at input
  -- (x, x⁻¹) and used conjugator (1, 1) for odd_odd. The coordinate maps
  -- agree definitionally. The proof below uses BinaryWreathCoordinates.2
  -- and derives the two inverses from its product laws.
  -- Alphabeta-Math, Apache-2.0, bfb1560237b2512129b132ba1d547ec4d5765da7.
  -- https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/compat/native4.36/StandaloneWreathMixedHom.lean#L3689-L3698
  have even_mul : ∀ (a b x y : H) (e : ZMod 2),
      coord (a, b, 0) * coord (x, y, e) = coord (a * x, b * y, e) :=
    coordinates.2.1
  have odd_mul : ∀ (a b x y : H) (e : ZMod 2),
      coord (a, b, 1) * coord (x, y, e) = coord (a * y, b * x, 1 + e) :=
    coordinates.2.2
  have coord_one : coord (1, 1, 0) = 1 := by
    apply mul_right_cancel (b := coord (1, 1, 0))
    simpa only [one_mul] using even_mul 1 1 1 1 0
  have even_inv (a b : H) : (coord (a, b, 0))⁻¹ = coord (a⁻¹, b⁻¹, 0) := by
    apply inv_eq_of_mul_eq_one_right
    rw [even_mul, mul_inv_cancel, mul_inv_cancel, coord_one]
  have parity_cancel : (1 : ZMod 2) + 1 = 0 := by decide
  have swap_inv : swap⁻¹ = swap := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [swap, one_mul, parity_cancel, coord_one] using odd_mul 1 1 1 1 1
  -- Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17 claims a span by the right
  -- branch and z, and a tensor decomposition of the induction endomorphisms.
  -- For H = C₂ = {1,a}, z² = 2(1 + (a,a)) over ℂ has a term outside that span.
  -- The six first-branch conjugation orbits give dimension six for the
  -- endomorphisms and for the generated algebra (the four even labels
  -- and two odd orbit sums are obtained from 1, z, z² and right translates).
  -- The proposed tensor product has dimension twelve. Only the group laws
  -- enter the proofs of the two individual conjugation identities.
  constructor
  · intro a b x
    change basis (coord (a, b, 0)) * basis (coord (x, x⁻¹, 1)) *
        basis ((coord (a, b, 0))⁻¹) =
      basis (coord (a * x * b⁻¹, (a * x * b⁻¹)⁻¹, 1))
    have conjugation :
        coord (a, b, 0) * coord (x, x⁻¹, 1) * (coord (a, b, 0))⁻¹ =
          coord (a * x * b⁻¹, (a * x * b⁻¹)⁻¹, 1) := by
      rw [even_inv, even_mul, odd_mul]
      simp only [add_zero, mul_inv_rev, inv_inv, mul_assoc]
    simpa only [map_mul] using congrArg basis conjugation
  · intro x
    change basis swap * basis (coord (x, x⁻¹, 1)) * basis (swap⁻¹) =
      basis (coord (x⁻¹, (x⁻¹)⁻¹, 1))
    have conjugation : swap * coord (x, x⁻¹, 1) * swap⁻¹ =
        coord (x⁻¹, (x⁻¹)⁻¹, 1) := by
      rw [swap_inv]
      change coord (1, 1, 1) * coord (x, x⁻¹, 1) * coord (1, 1, 1) = _
      rw [odd_mul, parity_cancel, even_mul]
      simp only [one_mul, mul_one, inv_inv]
    simpa only [map_mul] using congrArg basis conjugation

#print axioms SwapSummandConjugation
