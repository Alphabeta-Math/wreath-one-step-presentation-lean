import Mathlib.Algebra.MonoidAlgebra.Defs
import WreathPresentation.SquareExpansionAndConjugationFibres

namespace CubicCoefficientCountAux
open scoped BigOperators

variable {H : Type*} [Group H]

private noncomputable abbrev coord : (H × H × ZMod 2) ≃ WreathCubic.W H :=
  (BinaryWreathCoordinates (H := H)).1
local notation "conjTerm" => (fun h y : H => y⁻¹ * h⁻¹ * y)

private theorem thirdSwapLabel (h y x : H) :
    coord (h, conjTerm h y, 0) * coord (x, x⁻¹, 1) =
      coord (h * x, conjTerm h y * x⁻¹, 1) :=
  (BinaryWreathCoordinates (H := H)).2.1 h (conjTerm h y) x x⁻¹ 1

private theorem forcedSwapIndex (h x p : H) :
    h * x = p ↔ x = h⁻¹ * p := by
  constructor
  · intro hx
    calc
      x = h⁻¹ * (h * x) := by simp
      _ = h⁻¹ * p := congrArg (h⁻¹ * ·) hx
  · rintro rfl
    simp

private theorem forcedSwapSecond (h y p q : H) :
    conjTerm h y * (h⁻¹ * p)⁻¹ = q ↔
      y⁻¹ * h⁻¹ * y * p⁻¹ * h * p = q * p := by
  have appendP : (conjTerm h y * (h⁻¹ * p)⁻¹) * p =
      y⁻¹ * h⁻¹ * y * p⁻¹ * h * p := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [← appendP, mul_right_cancel_iff]

private theorem thirdSwapLabel_iff (h y x p q : H) :
    coord (h, conjTerm h y, 0) * coord (x, x⁻¹, 1) = coord (p, q, 1) ↔
      x = h⁻¹ * p ∧ y⁻¹ * h⁻¹ * y * p⁻¹ * h * p = q * p := by
  rw [thirdSwapLabel]
  constructor
  · intro heq
    have hcoords := coord.injective heq
    have hx := (forcedSwapIndex h x p).mp (congrArg Prod.fst hcoords)
    refine ⟨hx, (forcedSwapSecond h y p q).mp ?_⟩
    simpa only [hx] using (congrArg (fun t => t.2.1) hcoords)
  · rintro ⟨rfl, hq⟩
    rw [show h * (h⁻¹ * p) = p by simp, (forcedSwapSecond h y p q).mpr hq]

private theorem thirdSwapCoeffSum {R : Type*} [CommRing R] [Fintype H]
    (h y p q : H) [Decidable (y⁻¹ * h⁻¹ * y * p⁻¹ * h * p = q * p)] :
    (∑ x : H, (MonoidAlgebra.single (coord (h, conjTerm h y, 0)) (1 : R) *
        MonoidAlgebra.single (coord (x, x⁻¹, 1)) (1 : R)).coeff (coord (p, q, 1))) =
      if y⁻¹ * h⁻¹ * y * p⁻¹ * h * p = q * p then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single_of_mem (h⁻¹ * p) (Finset.mem_univ _)]
  · simp only [MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, thirdSwapLabel_iff, true_and]
  · intro x _ hx
    simp only [MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, thirdSwapLabel_iff, hx, false_and, ite_false]

private theorem cubicOddIndicatorSum {R : Type*} [CommRing R] [Nontrivial R]
    [Fintype H] [Nontrivial H] [DecidableEq H] (p q : H) :
    (RootSwapOrbitSum (R := R) (H := H) ^ 3).coeff (coord (p, q, 1)) =
      ∑ h : H, ∑ y : H,
        if y⁻¹ * h⁻¹ * y * p⁻¹ * h * p = q * p then (1 : R) else 0 := by
  classical
  have hsq := (SquareExpansionAndConjugationFibres (R := R) (H := H)).1
  rw [pow_succ, hsq]
  simp only [Finset.sum_mul]
  simp only [RootSwapOrbitSum, Finset.mul_sum, MonoidAlgebra.coeff_sum,
     Finset.sum_apply', thirdSwapCoeffSum]

private theorem cubicOddCount {R : Type*} [CommRing R] [Nontrivial R]
    [Fintype H] [Nontrivial H] (p q : H) :
    (RootSwapOrbitSum (R := R) (H := H) ^ 3).coeff (coord (p, q, 1)) =
      (Nat.card {hy : H × H // hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p = q * p} : R) := by
  classical
  let P (hy : H × H) := hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p = q * p
  rw [cubicOddIndicatorSum]
  change (∑ h : H, ∑ y : H, if P (h, y) then (1 : R) else 0) =
    (Nat.card {hy : H × H // P hy} : R)
  rw [← Fintype.sum_prod_type (fun hy : H × H => if P hy then (1 : R) else 0),
    Finset.sum_boole, Nat.subtype_card (Finset.univ.filter P) (fun x => by simp)]

end CubicCoefficientCountAux
