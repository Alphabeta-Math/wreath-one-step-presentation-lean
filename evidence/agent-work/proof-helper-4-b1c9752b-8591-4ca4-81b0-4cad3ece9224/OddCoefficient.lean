import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Finsupp.Basic
import WreathPresentation.WreathNormalFormMap

namespace SquareExpansionOddCheck

variable {H : Type*} [Group H]
variable {R : Type*} [CommRing R]

local notation "coord" => Subtype.val (BinaryWreathCoordinates (H := H))
local notation "β" => WreathCubic.rightAlg (k := R) (H := H)

private theorem right_label (r : H) : WreathCubic.right r = coord (1, r, 0) := rfl

private theorem odd_shift (x p q : H) :
    (coord (x, x⁻¹, 1))⁻¹ * coord (p, q, 1) = coord (x * q, x⁻¹ * p, 0) := by
  have odd_mul := (BinaryWreathCoordinates (H := H)).2.2
  have even_mul := (BinaryWreathCoordinates (H := H)).2.1
  have parity_cancel : (1 : ZMod 2) + 1 = 0 := by decide
  have coord_one : coord (1, 1, 0) = 1 := by
    apply mul_right_cancel (b := coord (1, 1, 0))
    simpa only [one_mul] using even_mul 1 1 1 1 0
  have inv_odd : (coord (x, x⁻¹, 1))⁻¹ = coord (x, x⁻¹, 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [odd_mul, mul_inv_cancel, inv_mul_cancel, parity_cancel, coord_one]
  rw [inv_odd, odd_mul, parity_cancel]

private theorem right_injective : Function.Injective (WreathCubic.right (H := H)) := by
  intro r s h
  rw [right_label, right_label] at h
  exact congrArg (fun t : H × H × ZMod 2 => t.2.1) ((coord).injective h)

private theorem right_coeff (b : MonoidAlgebra R H) (r : H) :
    (β b).coeff (coord (1, r, 0)) = b.coeff r := by
  rw [← right_label]
  change Finsupp.mapDomain (WreathCubic.right (H := H)) b.coeff (WreathCubic.right r) = _
  exact Finsupp.mapDomain_apply_of_injective right_injective _ _

private theorem off_right_coeff (b : MonoidAlgebra R H) (a r : H) (ha : a ≠ 1) :
    (β b).coeff (coord (a, r, 0)) = 0 := by
  change Finsupp.mapDomain (WreathCubic.right (H := H)) b.coeff (coord (a, r, 0)) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨s, hs⟩
  rw [right_label] at hs
  exact ha (congrArg Prod.fst ((coord).injective hs)).symm

private theorem shifted_coeff (b : MonoidAlgebra R H) (x p q : H) :
    (MonoidAlgebra.single (coord (x, x⁻¹, 1)) (1 : R) * β b).coeff (coord (p, q, 1)) =
      (β b).coeff (coord (x * q, x⁻¹ * p, 0)) := by
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, odd_shift]

variable [Nontrivial R] [Fintype H]

theorem odd_coefficient (b : MonoidAlgebra R H) (p q : H) :
    (RootSwapOrbitSum (R := R) (H := H) * β b).coeff (coord (p, q, 1)) =
      b.coeff (q * p) := by
  classical
  unfold RootSwapOrbitSum
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [shifted_coeff]
  rw [Finset.sum_eq_single_of_mem (q⁻¹) (Finset.mem_univ _)]
  · rw [inv_mul_cancel, inv_inv, right_coeff]
  · intro x _ hx
    apply off_right_coeff
    intro h
    exact hx (eq_inv_of_mul_eq_one_left h)

end SquareExpansionOddCheck

#print axioms SquareExpansionOddCheck.odd_coefficient

example :
    ∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
    let A := MonoidAlgebra R H
    let coord := (BinaryWreathCoordinates (H := H)).1
    let beta := WreathCubic.rightAlg (k := R) (H := H)
    let z := RootSwapOrbitSum (R := R) (H := H)
    ∀ (b : A) (p q : H), (z * beta b).coeff (coord (p, q, 1)) = b.coeff (q * p) := by
  intro R H _ _ _ _ _
  exact SquareExpansionOddCheck.odd_coefficient
