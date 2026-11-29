import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct

set_option maxHeartbeats 2000000

/-
Ian Xiao, "A one-step wreath algebra: integral presentation and modular
kernel", §1, p. 1 gives the two coordinate product laws. The Alphabeta Math
endpoint supplies these defining displays without numbered proof steps.

The inverse reads the function at the identity and swap and reads the right
coordinate as additive parity. There are exactly two top-group elements, so
these data recover the wreath element by extensionality. In the multiplication
law, the inverse of the left factor's parity translates the function argument.
Identity parity fixes both arguments and swap parity interchanges them. The
right coordinate adds the parities in ZMod 2. Both laws therefore hold for
every group H, including the trivial group.

Supplier: Mathlib's RegularWreathProduct multiplication instance, as expressed
by mul_left and mul_right. The checked connection uses definitional reduction
of that instance. The reviewed inverse already proves the required coordinate
reconstruction directly, so no mixed-Hom adapter is required.

Source context: Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17 asserts that the
right-branch elements and the swap orbit sum span D, and asserts a tensor
decomposition of the induction endomorphism algebra. For H = C₂ = {1,a},
write t for the swap. Then z = t + (a,a)t and z² = 2(1 + (a,a)) over ℂ.
The even basis element (a,a) is outside the claimed span. The four even
elements form singleton first-branch conjugation orbits and the four odd
elements form two orbits, so the endomorphism algebra has dimension six.
The generated D contains all six orbit sums, while ℂ[C₂] has center of
dimension two, giving dimension twelve for the claimed tensor product.
The project takes D from the generated-subalgebra definition on that page.
The coordinate calculation only uses the wreath group law.
-/

noncomputable def BinaryWreathCoordinates : (
{H : Type u} → [Group H] →
  { coords : (H × H × ZMod 2) ≃ RegularWreathProduct H (Multiplicative (ZMod 2)) //
    (∀ (p q a b : H) (δ : ZMod 2),
      coords (p, q, 0) * coords (a, b, δ) = coords (p * a, q * b, δ)) ∧
    (∀ (p q a b : H) (δ : ZMod 2),
      coords (p, q, 1) * coords (a, b, δ) = coords (p * b, q * a, 1 + δ)) }
) :=
(fun {H} [Group H] =>
  let swap : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have swap_ne_one : swap ≠ 1 := by decide
  have index_cases : ∀ k : Multiplicative (ZMod 2), k = 1 ∨ k = swap := by decide
  have swap_inv : swap⁻¹ = swap := by decide
  have swap_mul_swap : swap * swap = 1 := by decide
  let coords : (H × H × ZMod 2) ≃ RegularWreathProduct H (Multiplicative (ZMod 2)) :=
    { toFun := fun (p, q, e) => ⟨fun k => if k = 1 then p else q, Multiplicative.ofAdd e⟩
      invFun := fun g => (g.left 1, g.left swap, Multiplicative.toAdd g.right)
      left_inv := by
        rintro ⟨p, q, e⟩
        simp [swap_ne_one]
      right_inv := by
        intro g
        apply RegularWreathProduct.ext
        · funext k
          rcases index_cases k with rfl | rfl <;> simp [swap_ne_one]
        · rfl }
  ⟨coords,
    show
      (∀ (p q a b : H) (δ : ZMod 2),
        coords (p, q, 0) * coords (a, b, δ) = coords (p * a, q * b, δ)) ∧
      (∀ (p q a b : H) (δ : ZMod 2),
        coords (p, q, 1) * coords (a, b, δ) = coords (p * b, q * a, 1 + δ))
    from by
      constructor
      · intro p q a b δ
        apply RegularWreathProduct.ext
        · funext k
          change (if k = 1 then p else q) * (if 1⁻¹ * k = 1 then a else b) =
            (if k = 1 then p * a else q * b)
          by_cases h : k = 1 <;> simp [h]
        · exact congrArg Multiplicative.ofAdd (zero_add δ)
      · intro p q a b δ
        apply RegularWreathProduct.ext
        · funext k
          change (if k = 1 then p else q) * (if swap⁻¹ * k = 1 then a else b) =
            (if k = 1 then p * b else q * a)
          rcases index_cases k with rfl | rfl <;> simp [swap_inv, swap_mul_swap, swap_ne_one]
        · rfl⟩)

#print axioms BinaryWreathCoordinates
