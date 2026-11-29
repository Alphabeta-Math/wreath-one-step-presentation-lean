import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import WreathPresentation.RootSwapOrbitSum

section

variable {H : Type*} [Group H]

private def squareReindex : (H × H) ≃ (H × H) where
  toFun u := (u.2, u.1⁻¹ * u.2)
  invFun v := (v.1 * v.2⁻¹, v.1)
  left_inv := by
    rintro ⟨h, x⟩
    simp
  right_inv := by
    rintro ⟨x, y⟩
    simp

private theorem swapProductLabel (h x : H) :
    let coord := (BinaryWreathCoordinates (H := H)).1
    coord (x, x⁻¹, (1 : ZMod 2)) *
      coord (h⁻¹ * x, (h⁻¹ * x)⁻¹, (1 : ZMod 2)) =
      coord (h, x⁻¹ * h⁻¹ * x, (0 : ZMod 2)) := by
  dsimp only
  rw [(BinaryWreathCoordinates (H := H)).2.2]
  have parity : (1 : ZMod 2) + 1 = 0 := by decide
  simp [parity, mul_assoc]

private theorem squareExpansion {R : Type*} [CommRing R] [Nontrivial R] [Fintype H] :
    let coord := (BinaryWreathCoordinates (H := H)).1
    RootSwapOrbitSum (R := R) (H := H) ^ 2 =
      ∑ h : H, ∑ x : H, MonoidAlgebra.single (coord (h, x⁻¹ * h⁻¹ * x, 0)) (1 : R) := by
  let coord := (BinaryWreathCoordinates (H := H)).1
  let s := fun x : H => MonoidAlgebra.single (coord (x, x⁻¹, (1 : ZMod 2))) (1 : R)
  change (∑ x : H, s x) ^ 2 =
    ∑ h : H, ∑ x : H, MonoidAlgebra.single (coord (h, x⁻¹ * h⁻¹ * x, 0)) (1 : R)
  rw [pow_two, Finset.sum_mul_sum]
  calc
    (∑ x : H, ∑ y : H, s x * s y) =
        ∑ v : H × H, s v.1 * s v.2 :=
      (Fintype.sum_prod_type' fun x y => s x * s y).symm
    _ = ∑ u : H × H, s (squareReindex u).1 * s (squareReindex u).2 :=
      (Equiv.sum_comp squareReindex (fun v : H × H => s v.1 * s v.2)).symm
    _ = ∑ h : H, ∑ x : H, MonoidAlgebra.single (coord (h, x⁻¹ * h⁻¹ * x, 0)) (1 : R) := by
      rw [Fintype.sum_prod_type (fun u : H × H => s (squareReindex u).1 * s (squareReindex u).2)]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => ?_
      change MonoidAlgebra.single (coord (x, x⁻¹, 1)) (1 : R) *
        MonoidAlgebra.single (coord (h⁻¹ * x, (h⁻¹ * x)⁻¹, 1)) (1 : R) = _
      rw [MonoidAlgebra.single_mul_single, one_mul, swapProductLabel]

#print axioms squareReindex
#print axioms swapProductLabel
#print axioms squareExpansion

end
