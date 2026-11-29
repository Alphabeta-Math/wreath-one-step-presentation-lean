import Mathlib.Algebra.MonoidAlgebra.Defs
import WreathPresentation.WreathNormalFormMap

/-!
The right-branch declarations originate in Alphabeta-Math/wreath-mixed-hom-lean
at bfb1560237b2512129b132ba1d547ec4d5765da7, Apache-2.0. The proof below
uses the compiled project import and follows the author's local coefficient
translation route. Steps 2 and 3 in the presentation repository's pinned
sources/prior-art-and-kernel.md motivate the square expansion and even slice.
-/
namespace SquareEvenSliceCheck

open scoped BigOperators
open MonoidAlgebra

variable {H R : Type*} [Group H] [CommRing R]

private noncomputable abbrev coord : (H × H × ZMod 2) ≃ WreathCubic.W H :=
  (BinaryWreathCoordinates (H := H)).1

local notation "β" => (WreathCubic.rightAlg (k := R) (H := H))
local notation "conj" => (fun p x : H => x⁻¹ * p⁻¹ * x)
local notation "z" => (RootSwapOrbitSum (R := R) (H := H))

private theorem right_single (r : H) (t : R) :
    β (single r t) = single (coord (1, r, 0)) t :=
  WreathCubic.rightAlg_single r t

private theorem right_coeff (c : MonoidAlgebra R H) (p q : H) [Decidable (p = 1)] :
    (β c).coeff (coord (p, q, 0)) = if p = 1 then c.coeff q else 0 := by
  classical
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add, coeff_add, Finsupp.add_apply, ha, hb]
      split <;> simp
  | single r t =>
      rw [right_single]
      have hinj := (coord (H := H)).injective
      by_cases hp : p = 1
      · subst p
        simp [coeff_single, Finsupp.single_apply, hinj.eq_iff]
      · simp [coeff_single, hinj.eq_iff, hp]

private theorem even_translate (a b p q : H) :
    (coord (a, b, 0))⁻¹ * coord (p, q, 0) = coord (a⁻¹ * p, b⁻¹ * q, 0) := by
  apply inv_mul_eq_iff_eq_mul.mpr
  rw [(BinaryWreathCoordinates (H := H)).2.1]
  simp

private theorem even_term (c : MonoidAlgebra R H) (h x p q : H)
    [Decidable (h = p)] :
    (single (coord (h, conj h x, 0)) (1 : R) * β c).coeff (coord (p, q, 0)) =
      if h = p then c.coeff (x⁻¹ * p * x * q) else 0 := by
  classical
  rw [coeff_single_mul_apply, one_mul, even_translate, right_coeff]
  have first : h⁻¹ * p = 1 ↔ h = p := by
    rw [inv_mul_eq_iff_eq_mul, mul_one, eq_comm]
  by_cases hp : h = p
  · subst h
    simp [mul_inv_rev, mul_assoc]
  · simp [first, hp]

private theorem slice_coeff [Fintype H] (c : MonoidAlgebra R H) (p q : H) :
    ((∑ x : H, single (conj p x) (1 : R)) * c).coeff q =
      ∑ x : H, c.coeff (x⁻¹ * p * x * q) := by
  simp only [Finset.sum_mul, coeff_sum, Finset.sum_apply', coeff_single_mul_apply,
    one_mul, mul_inv_rev, inv_inv, mul_assoc]

private theorem even_coeff [Nontrivial R] [Fintype H]
    (square : z ^ 2 = ∑ h : H, ∑ x : H, single (coord (h, conj h x, 0)) (1 : R))
    (c : MonoidAlgebra R H) (p q : H) :
    (z ^ 2 * β c).coeff (coord (p, q, 0)) = ∑ x : H, c.coeff (x⁻¹ * p * x * q) := by
  classical
  simp only [square, Finset.sum_mul, coeff_sum, Finset.sum_apply', even_term]
  rw [Finset.sum_comm]
  simp

private theorem endpoint_even_coefficients [Nontrivial R] [Fintype H]
    (square : z ^ 2 = ∑ h : H, ∑ x : H, single (coord (h, conj h x, 0)) (1 : R))
    (c : MonoidAlgebra R H) (p q : H) :
    let slice := (∑ x : H, single (conj p x) (1 : R)) * c
    (z ^ 2 * β c).coeff (coord (p, q, 0)) = slice.coeff q ∧
      slice.coeff q = ∑ x : H, c.coeff (x⁻¹ * p * x * q) :=
  ⟨(even_coeff square c p q).trans (slice_coeff c p q).symm, slice_coeff c p q⟩

#print axioms right_single
#print axioms even_term
#print axioms endpoint_even_coefficients

end SquareEvenSliceCheck
