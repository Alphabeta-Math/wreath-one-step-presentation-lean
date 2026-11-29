import WreathPresentation.SquareExpansionAndConjugationFibres
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.WreathCommutatorSum
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

/-
Alphabeta Math's numbered source notes, Steps 1–2, give the distinct swap
labels, the square expansion and the cubic reindexing. The compiled square
endpoint supplies the expansion and the odd coefficient of z * beta b.
The local lemmas make the forced third label and the fibre equivalence in
Step 2 explicit. Counting is done in Nat before casting into R, so this
argument of Xiao's Lemma 1 works in arbitrary characteristic.

The compiled WreathNormalFormMap exports rightAlg_single from the pinned
native4.36 mixed-Hom source (Apache-2.0, bfb1560237b2512129b132ba1d547ec4d5765da7).
https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/compat/native4.36/StandaloneWreathMixedHom.lean#L2204-L2222
CommRing R supplies its CommSemiring hypothesis and the right label is
definitionally coord (1,r,0). The local count covers the exact fibre
cardinality requested by the endpoint.

Im–Oğuz, arXiv:2106.07776v2, §4.3 p. 17, states that the right-branch group
and z span D and asserts a tensor decomposition of the induction endomorphism
algebra. For H = C₂ = {1,a} over ℂ, z = t + (a,a)t and z² = 2(1 + (a,a;0)),
which lies outside the stated span. The first branch has four singleton
even orbits and two odd orbits. The right-branch basis elements, their z
translates and their z² translates are six independent vectors, so D and the
centralizer each have dimension six, whereas the proposed tensor product has
dimension twelve. The calculation uses Xiao's actual group-algebra sum.
-/
namespace CubicCoefficientCountAux

open scoped BigOperators
open MonoidAlgebra

variable {H R : Type*} [Group H] [CommRing R]

private noncomputable abbrev coord : (H × H × ZMod 2) ≃ WreathCubic.W H :=
  (BinaryWreathCoordinates (H := H)).1

private theorem label_coeff (a b : H × H × ZMod 2) [Decidable (a = b)] :
    (single (coord a) (1 : R)).coeff (coord b) = if a = b then 1 else 0 := by
  classical
  by_cases h : a = b <;> simp [coeff_single, h]

private theorem odd_single_even_coeff (a b p q : H) :
    (single (coord (a, b, 1)) (1 : R)).coeff (coord (p, q, 0)) = 0 := by
  classical
  rw [label_coeff]
  simp

private def cubeWord (p : H) (hy : H × H) : H :=
  hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p

private def commWord (uv : H × H) : H :=
  uv.2⁻¹ * uv.1⁻¹ * uv.2 * uv.1

private def reindex (p : H) : (H × H) ≃ (H × H) where
  toFun hy := (p⁻¹ * hy.1 * p, p⁻¹ * hy.2)
  invFun uv := (p * uv.1 * p⁻¹, p * uv.2)
  left_inv := by
    rintro ⟨h, y⟩
    simp [mul_assoc]
  right_inv := by
    rintro ⟨u, v⟩
    simp [mul_assoc]

private theorem fibre_card (p q : H) :
    Nat.card {hy : H × H // cubeWord p hy = q * p} =
      Nat.card {uv : H × H // commWord uv = q * p} := by
  apply Nat.card_congr ((reindex p).subtypeEquiv ?_)
  rintro ⟨h, y⟩
  change _ ↔ (p⁻¹ * y)⁻¹ * (p⁻¹ * h * p)⁻¹ * (p⁻¹ * y) * (p⁻¹ * h * p) = q * p
  simp [cubeWord, mul_inv_rev, mul_assoc]

private theorem indicator_card {ι : Type*} [Fintype ι] (P : ι → Prop)
    [DecidablePred P] :
    (∑ i, if P i then (1 : R) else 0) = (Nat.card {i // P i} : R) := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem odd_label (h y x : H) :
    coord (h, y⁻¹ * h⁻¹ * y, 0) * coord (x, x⁻¹, 1) =
      coord (h * x, y⁻¹ * h⁻¹ * y * x⁻¹, 1) :=
  (BinaryWreathCoordinates (H := H)).2.1 h (y⁻¹ * h⁻¹ * y) x x⁻¹ 1

private theorem cube_label_iff (h y x p q : H) :
    (h * x, y⁻¹ * h⁻¹ * y * x⁻¹, (1 : ZMod 2)) = (p, q, 1) ↔
      x = h⁻¹ * p ∧ cubeWord p (h, y) = q * p := by
  simp only [Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨hx, hq⟩
    have hx' : x = h⁻¹ * p := eq_inv_mul_iff_mul_eq.mpr hx
    subst x
    refine ⟨rfl, ?_⟩
    simpa [cubeWord, mul_inv_rev, mul_assoc] using congrArg (· * p) hq
  · rintro ⟨rfl, hq⟩
    refine ⟨by simp, ?_⟩
    apply mul_right_cancel (b := p)
    simpa [cubeWord, mul_inv_rev, mul_assoc] using hq

local notation "β" => (WreathCubic.rightAlg (k := R) (H := H))

private theorem beta_single (r : H) :
    β (single r (1 : R)) = single (coord (1, r, 0)) 1 :=
  WreathCubic.rightAlg_single r 1

private theorem swap_right_label (x r : H) :
    coord (x, x⁻¹, 1) * coord (1, r, 0) = coord (x * r, x⁻¹, 1) := by
  rw [(BinaryWreathCoordinates (H := H)).2.2]
  simp

variable [Fintype H] [Nontrivial R] [Nontrivial H]

local notation "z" => (RootSwapOrbitSum (R := R) (H := H))
local notation "ω" => (WreathCommutatorSum R H)

private theorem cube_expansion :
    z ^ 3 = ∑ h : H, ∑ y : H, ∑ x : H,
      single (coord (h * x, y⁻¹ * h⁻¹ * y * x⁻¹, 1)) (1 : R) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ,
    (SquareExpansionAndConjugationFibres (R := R) (H := H)).1]
  simp only [RootSwapOrbitSum, Finset.sum_mul]
  simp only [Finset.mul_sum, single_mul_single, one_mul, odd_label]

private theorem cube_odd (p q : H) :
    (z ^ 3).coeff (coord (p, q, 1)) =
      (Nat.card {hy : H × H // cubeWord p hy = q * p} : R) := by
  classical
  rw [← indicator_card (R := R) (fun hy : H × H => cubeWord p hy = q * p),
    Fintype.sum_prod_type]
  simp only [cube_expansion, coeff_sum, Finset.sum_apply', label_coeff, cube_label_iff]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single_of_mem (h⁻¹ * p) (Finset.mem_univ _)]
  · simp
  · intro x _ hx
    simp [hx]

private theorem cube_even (p q : H) : (z ^ 3).coeff (coord (p, q, 0)) = 0 := by
  classical
  simp only [cube_expansion, coeff_sum, Finset.sum_apply', odd_single_even_coeff,
    Finset.sum_const_zero]

private theorem omega_count (g : H) :
    (ω).coeff g = (Nat.card {uv : H × H // commWord uv = g} : R) := by
  classical
  rw [← indicator_card (R := R) (fun uv : H × H => commWord uv = g),
    Fintype.sum_prod_type]
  simp only [WreathCommutatorSum, coeff_sum, Finset.sum_apply', coeff_single,
    Finsupp.single_apply, commWord]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v⁻¹ * u⁻¹ * v * u = g <;> simp [h]

private theorem swap_beta_even (p q : H) : (z * β ω).coeff (coord (p, q, 0)) = 0 := by
  simp only [RootSwapOrbitSum, WreathCommutatorSum, map_sum, beta_single]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, single_mul_single, one_mul, swap_right_label, coeff_sum,
    Finset.sum_apply', odd_single_even_coeff, Finset.sum_const_zero]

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
  refine ⟨fun p q => ⟨CubicCoefficientCountAux.cube_odd p q, ?_⟩, fun p q => ⟨
    CubicCoefficientCountAux.cube_even p q, CubicCoefficientCountAux.swap_beta_even p q⟩⟩
  rw [(SquareExpansionAndConjugationFibres (R := R) (H := H)).2.2.2,
    CubicCoefficientCountAux.omega_count]
  exact congrArg (fun n : ℕ => (n : R)) (CubicCoefficientCountAux.fibre_card p q).symm)

#print axioms CubicCoefficientCount
