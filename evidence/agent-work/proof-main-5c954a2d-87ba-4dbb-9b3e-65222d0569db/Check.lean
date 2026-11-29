import WreathPresentation.SquareExpansionAndConjugationFibres
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.WreathCommutatorSum
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

/-
Ian Xiao, A one-step wreath algebra, §1, Lemma 1, p. 2 gives the coefficient
calculation. Alphabeta Math's Step 1 identifies the distinct swap labels used
by RootSwapOrbitSum. Step 2 gives the square expansion, the forced last index
and the change of variables. We use the two projections of the compiled
SquareExpansionAndConjugationFibres at the reviewed instances for the square
and the odd coefficient of z * β b.
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L15-L24
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.tex#L69-L79

BinaryWreathCoordinates gives the product labels and distinguishes parities.
The square supplier uses the article's square reindexing. We call the retained
square index y in the cubic, keeping x for the third swap. The first coordinate
forces x = h⁻¹ * p, and right cancellation by p takes place in H. For the odd
coefficient of z * β ω the last square projection reduces the count to the
coefficient of WreathCommutatorSum. We restrict Step 2's pair equivalence to
the exact two fibres. Indicator sums are computed as natural counts cast to R,
so the argument applies to commutative rings of any characteristic.

For the even coefficient of z * β ω, WreathNormalFormMap supplies the pinned
native4.36 rightAlg_single declaration through its isolated compatible slice
(bfb1560237b2512129b132ba1d547ec4d5765da7, Apache-2.0). CommRing R supplies
CommSemiring R and its right label reduces to (1,r,0). The even coordinates
vanish by inspecting the parity of the product labels. The upstream global
cubic uses the word u * v * u⁻¹ * v⁻¹ and puts the right-branch commutator
sum on the left of z. The local calculation supplies both exact fibre counts.
https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/compat/native4.36/StandaloneWreathMixedHom.lean#L2204-L2222

Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17 claims that the right-branch
group and z span D and asserts a tensor decomposition of the induction
endomorphism algebra. For H = C₂ = {1,a} over ℂ, z = t + (a,a)t and
z² = 2(1 + (a,a;0)), whose (a,a;0) coefficient is outside that span.
There are four singleton even orbits and two odd orbits under first-branch
conjugation. The right-branch basis elements and their z and z² translates
give six independent elements, so D and the centralizer each have dimension
six. The center of ℂ[C₂] has dimension two, giving dimension twelve for the
proposed tensor product. The proof uses Xiao's orbit sum in the ambient
group algebra.
https://arxiv.org/pdf/2106.07776v2#page=17
-/
open scoped BigOperators

namespace CubicCoefficientCountAux

open MonoidAlgebra

variable {H R : Type*} [Group H] [CommRing R]

private noncomputable abbrev coord : (H × H × ZMod 2) ≃ WreathCubic.W H :=
  (BinaryWreathCoordinates (H := H)).1
local notation "β" => (WreathCubic.rightAlg (k := R) (H := H))
local notation "z" => (RootSwapOrbitSum (R := R) (H := H))
local notation "ω" => (WreathCommutatorSum R H)

private def cubicFibre (p q : H) (hy : H × H) : Prop :=
  hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p = q * p

private def commutator (uv : H × H) : H :=
  uv.2⁻¹ * uv.1⁻¹ * uv.2 * uv.1

private theorem sum_indicator_card {ι : Type*} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] :
    (∑ i : ι, if P i then (1 : R) else 0) = (Nat.card {i // P i} : R) := by
  rw [Finset.sum_boole]
  exact congrArg (fun n : ℕ => (n : R))
    (Nat.subtype_card (Finset.univ.filter P) (fun i => by simp)).symm

omit [Group H] in
private theorem sum_pair_indicator (P : H × H → Prop) [Fintype H] [DecidablePred P] :
    (∑ h : H, ∑ y : H, if P (h, y) then (1 : R) else 0) =
      (Nat.card {hy // P hy} : R) := by
  rw [← Fintype.sum_prod_type (fun hy : H × H => if P hy then (1 : R) else 0)]
  exact sum_indicator_card P

private def pairReindex (p : H) : (H × H) ≃ (H × H) where
  toFun hy := (p⁻¹ * hy.1 * p, p⁻¹ * hy.2)
  invFun uv := (p * uv.1 * p⁻¹, p * uv.2)
  left_inv := by rintro ⟨h, y⟩; simp [mul_assoc]
  right_inv := by rintro ⟨u, v⟩; simp [mul_assoc]

private theorem word_reindex (p : H) (hy : H × H) :
    commutator (pairReindex p hy) =
      hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p := by
  unfold commutator pairReindex
  change (p⁻¹ * hy.2)⁻¹ * (p⁻¹ * hy.1 * p)⁻¹ * (p⁻¹ * hy.2) * (p⁻¹ * hy.1 * p) = _
  simp [mul_inv_rev, mul_assoc]

private theorem reindex_card (p q : H) :
    Nat.card {hy // cubicFibre p q hy} =
      Nat.card {uv // commutator uv = q * p} := by
  apply Nat.card_congr
  exact (pairReindex p).subtypeEquiv fun hy => by
    rw [word_reindex]
    rfl

private theorem even_swap_mul (h y x : H) :
    coord (h, y⁻¹ * h⁻¹ * y, 0) * coord (x, x⁻¹, 1) =
      coord (h * x, y⁻¹ * h⁻¹ * y * x⁻¹, 1) :=
  (BinaryWreathCoordinates (H := H)).2.1 _ _ _ _ _

private theorem odd_right_mul (x r : H) :
    coord (x, x⁻¹, 1) * coord (1, r, 0) = coord (x * r, x⁻¹, 1) := by
  rw [(BinaryWreathCoordinates (H := H)).2.2]
  simp

private theorem odd_even_ne (a b p q : H) : coord (a, b, 1) ≠ coord (p, q, 0) := by
  intro heq
  have h := congrArg (fun x : H × H × ZMod 2 => x.2.2) ((coord (H := H)).injective heq)
  exact one_ne_zero h

private theorem square_swap_label_iff (h y x p q : H) :
    coord (h * x, y⁻¹ * h⁻¹ * y * x⁻¹, 1) = coord (p, q, 1) ↔
      x = h⁻¹ * p ∧ cubicFibre p q (h, y) := by
  rw [(coord (H := H)).injective.eq_iff]
  have first : h * x = p ↔ x = h⁻¹ * p :=
    ⟨fun heq => (inv_mul_eq_iff_eq_mul.mpr heq.symm).symm,
      fun heq => (inv_mul_eq_iff_eq_mul.mp heq.symm).symm⟩
  simp only [Prod.mk.injEq, and_true, first]
  constructor
  · rintro ⟨hx, hs⟩
    refine ⟨hx, ?_⟩
    rw [hx, mul_inv_rev, inv_inv] at hs
    change y⁻¹ * h⁻¹ * y * p⁻¹ * h * p = q * p
    calc
      y⁻¹ * h⁻¹ * y * p⁻¹ * h * p = (y⁻¹ * h⁻¹ * y * (p⁻¹ * h)) * p := by simp [mul_assoc]
      _ = q * p := by rw [hs]
  · rintro ⟨hx, hs⟩
    refine ⟨hx, ?_⟩
    rw [hx, mul_inv_rev, inv_inv]
    change y⁻¹ * h⁻¹ * y * p⁻¹ * h * p = q * p at hs
    apply mul_right_cancel (b := p)
    simpa only [mul_assoc] using hs

variable [Fintype H] [Nontrivial H] [Nontrivial R]

private theorem square_expansion :
    z ^ 2 =
      ∑ h : H, ∑ y : H, single (coord (h, y⁻¹ * h⁻¹ * y, 0)) (1 : R) :=
  (SquareExpansionAndConjugationFibres (R := R) (H := H)).1

private theorem square_odd (b : MonoidAlgebra R H) (p q : H) :
    (z * β b).coeff (coord (p, q, 1)) = b.coeff (q * p) :=
  (SquareExpansionAndConjugationFibres (R := R) (H := H)).2.2.2 b p q

-- Distribute the square sums first to keep the last swap index innermost.
private theorem cube_expansion :
    z ^ 3 = ∑ h : H, ∑ y : H, ∑ x : H,
      single (coord (h * x, y⁻¹ * h⁻¹ * y * x⁻¹, 1)) (1 : R) := by
  have cube : z ^ 3 = (z ^ 2) * z := pow_succ _ 2
  rw [cube, square_expansion]
  simp only [Finset.sum_mul]
  simp only [RootSwapOrbitSum, Finset.mul_sum, single_mul_single, mul_one, even_swap_mul]

omit [Nontrivial H] [Nontrivial R] in
private theorem sum_square_swap (h y p q : H)
    [Decidable (cubicFibre p q (h, y))]
    [DecidableEq (WreathCubic.W H)] :
    (∑ x : H, if coord (h * x, y⁻¹ * h⁻¹ * y * x⁻¹, 1) = coord (p, q, 1)
      then (1 : R) else 0) = if cubicFibre p q (h, y) then 1 else 0 := by
  classical
  simp only [square_swap_label_iff]
  rw [Finset.sum_eq_single_of_mem (h⁻¹ * p) (Finset.mem_univ _)]
  · simp
  · intro x _ hx
    simp [hx]

private theorem cube_odd (p q : H) :
    (z ^ 3).coeff (coord (p, q, 1)) = (Nat.card {hy // cubicFibre p q hy} : R) := by
  classical
  simp only [cube_expansion, coeff_sum, Finset.sum_apply', coeff_single,
    Finsupp.single_apply, sum_square_swap]
  exact sum_pair_indicator (R := R) (cubicFibre p q)

private theorem commutator_coeff (w : H) :
    (ω).coeff w = (Nat.card {uv // commutator uv = w} : R) := by
  classical
  simp only [WreathCommutatorSum, coeff_sum, Finset.sum_apply', coeff_single, Finsupp.single_apply]
  exact sum_pair_indicator (fun uv => commutator uv = w)

private theorem beta_omega_odd (p q : H) :
    (z * β ω).coeff (coord (p, q, 1)) = (Nat.card {hy // cubicFibre p q hy} : R) := by
  rw [square_odd, commutator_coeff, reindex_card]

private theorem cube_even (p q : H) :
    (z ^ 3).coeff (coord (p, q, 0)) = (0 : R) := by
  classical
  simp only [cube_expansion, coeff_sum, Finset.sum_apply', coeff_single,
    Finsupp.single_apply, odd_even_ne, ite_false, Finset.sum_const_zero]

omit [Fintype H] [Nontrivial H] [Nontrivial R] in
private theorem right_single (r : H) :
    β (single r (1 : R)) = single (coord (1, r, 0)) (1 : R) :=
  WreathCubic.rightAlg_single r 1

private theorem beta_omega_even (p q : H) :
    (z * β ω).coeff (coord (p, q, 0)) = (0 : R) := by
  classical
  simp only [RootSwapOrbitSum, WreathCommutatorSum, map_sum, right_single,
    Finset.sum_mul, Finset.mul_sum, single_mul_single, odd_right_mul, coeff_sum,
    Finset.sum_apply', coeff_single, Finsupp.single_apply, odd_even_ne, ite_false,
    Finset.sum_const_zero]

end CubicCoefficientCountAux

theorem CubicCoefficientCount : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let beta := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega := _root_.WreathCommutatorSum R H
  (∀ p q : H,
    let count : R := (_root_.Nat.card {hy : H × H //
      hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p = q * p} : R)
    _root_.MonoidAlgebra.coeff (z ^ 3) (coord (p, q, 1)) = count ∧
    _root_.MonoidAlgebra.coeff (z * beta omega) (coord (p, q, 1)) = count) ∧
  (∀ p q : H,
    _root_.MonoidAlgebra.coeff (z ^ 3) (coord (p, q, 0)) = 0 ∧
    _root_.MonoidAlgebra.coeff (z * beta omega) (coord (p, q, 0)) = 0)
) :=
(by
  intro R H _ _ _ _ _
  dsimp only
  exact ⟨fun p q => ⟨CubicCoefficientCountAux.cube_odd p q,
      CubicCoefficientCountAux.beta_omega_odd p q⟩,
    fun p q => ⟨CubicCoefficientCountAux.cube_even p q,
      CubicCoefficientCountAux.beta_omega_even p q⟩⟩)

#print axioms CubicCoefficientCount
