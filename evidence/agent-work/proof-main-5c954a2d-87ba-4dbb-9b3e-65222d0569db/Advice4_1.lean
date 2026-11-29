import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.SquareExpansionAndConjugationFibres
import WreathPresentation.WreathCommutatorSum

open scoped BigOperators
open MonoidAlgebra

namespace CubicEvenCheck

variable {R H : Type*} [CommRing R] [Group H]

private noncomputable abbrev coord : (H × H × ZMod 2) ≃ WreathCubic.W H :=
  (BinaryWreathCoordinates (H := H)).1
local notation "β" => (WreathCubic.rightAlg (k := R) (H := H))
local notation "z" => (RootSwapOrbitSum (R := R) (H := H))

theorem rightLabel (h : H) : WreathCubic.right h = coord (1, h, 0) := rfl

theorem rightSingle (h : H) (r : R) :
    β (single h r) = single (coord (1, h, 0)) r :=
  WreathCubic.rightAlg_single h r

private theorem oddCoeffZero (a b p q : H) (t : R) :
    (single (coord (a, b, 1)) t).coeff (coord (p, q, 0)) = 0 := by
  classical
  have h : coord (a, b, 1) ≠ coord (p, q, 0) := by
    intro e
    exact one_ne_zero (congrArg (fun x : H × H × ZMod 2 => x.2.2) (coord.injective e))
  simp only [coeff_single, Finsupp.single_apply, h, ite_false]

private theorem evenOddTerm (a b x p q : H) (s t : R) :
    (single (coord (a, b, 0)) s * single (coord (x, x⁻¹, 1)) t).coeff
      (coord (p, q, 0)) = 0 := by
  rw [single_mul_single, (BinaryWreathCoordinates (H := H)).2.1]
  exact oddCoeffZero _ _ p q _

private theorem oddRightTerm (x h p q : H) (s t : R) :
    (single (coord (x, x⁻¹, 1)) s * β (single h t)).coeff (coord (p, q, 0)) = 0 := by
  rw [rightSingle, single_mul_single, (BinaryWreathCoordinates (H := H)).2.2, add_zero]
  exact oddCoeffZero _ _ p q _

variable [Nontrivial R] [Fintype H]

theorem evenSwapRight (c : MonoidAlgebra R H) (p q : H) :
    (z * β c).coeff (coord (p, q, 0)) = 0 := by
  classical
  induction c using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, mul_zero, coeff_zero, Finsupp.zero_apply]
  | add a b ha hb =>
    rw [map_add, mul_add, coeff_add, Finsupp.add_apply, ha, hb, add_zero]
  | single h t =>
    simp only [RootSwapOrbitSum, Finset.sum_mul, coeff_sum, Finset.sum_apply',
      oddRightTerm, Finset.sum_const_zero]

theorem evenCubic [Nontrivial H] (p q : H) :
    (z ^ 3).coeff (coord (p, q, 0)) = 0 := by
  classical
  have hs := (SquareExpansionAndConjugationFibres (R := R) (H := H)).1
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hs]
  change ((∑ h : H, ∑ x : H, single (coord (h, x⁻¹ * h⁻¹ * x, 0)) (1 : R)) *
      (∑ y : H, single (coord (y, y⁻¹, 1)) (1 : R))).coeff (coord (p, q, 0)) = 0
  simp only [Finset.sum_mul, Finset.mul_sum, coeff_sum, Finset.sum_apply',
    evenOddTerm, Finset.sum_const_zero]

theorem evenProducts [Nontrivial H] (p q : H) :
    (z ^ 3).coeff (coord (p, q, 0)) = 0 ∧
    (z * β (WreathCommutatorSum R H)).coeff (coord (p, q, 0)) = 0 :=
  ⟨evenCubic p q, evenSwapRight (WreathCommutatorSum R H) p q⟩

end CubicEvenCheck

#print axioms CubicEvenCheck.rightLabel
#print axioms CubicEvenCheck.rightSingle
#print axioms CubicEvenCheck.evenProducts
