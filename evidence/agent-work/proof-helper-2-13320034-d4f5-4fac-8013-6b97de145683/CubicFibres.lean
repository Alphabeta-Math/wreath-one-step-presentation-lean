import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
import WreathPresentation.WreathCommutatorSum

namespace CubicCoefficientCountAux

variable {H : Type*} [Group H]

private def cubicPairChange (p : H) : (H × H) ≃ (H × H) where
  toFun hy := (p⁻¹ * hy.1 * p, p⁻¹ * hy.2)
  invFun uv := (p * uv.1 * p⁻¹, p * uv.2)
  left_inv hy := by
    apply Prod.ext <;> dsimp <;> group
  right_inv uv := by
    apply Prod.ext <;> dsimp <;> group

private theorem cubicPairWord (p : H) (hy : H × H) :
    (cubicPairChange p hy).2⁻¹ * (cubicPairChange p hy).1⁻¹ *
        (cubicPairChange p hy).2 * (cubicPairChange p hy).1 =
      hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p := by
  change (p⁻¹ * hy.2)⁻¹ * (p⁻¹ * hy.1 * p)⁻¹ *
      (p⁻¹ * hy.2) * (p⁻¹ * hy.1 * p) = _
  group

private def cubicFibreEquiv (p q : H) :
    {hy : H × H // hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p = q * p} ≃
      {uv : H × H // uv.2⁻¹ * uv.1⁻¹ * uv.2 * uv.1 = q * p} :=
  (cubicPairChange p).subtypeEquiv (fun hy => by rw [cubicPairWord])

example (p q : H)
    (hy : {hy : H × H // hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p = q * p}) :
    (cubicFibreEquiv p q hy).val = (p⁻¹ * hy.val.1 * p, p⁻¹ * hy.val.2) :=
  rfl

example (p q : H) (uv : {uv : H × H // uv.2⁻¹ * uv.1⁻¹ * uv.2 * uv.1 = q * p}) :
    ((cubicFibreEquiv p q).symm uv).val = (p * uv.val.1 * p⁻¹, p * uv.val.2) :=
  rfl

private theorem cubicFibreCard (p q : H) :
    Nat.card {hy : H × H // hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p = q * p} =
      Nat.card {uv : H × H // uv.2⁻¹ * uv.1⁻¹ * uv.2 * uv.1 = q * p} :=
  Nat.card_congr (cubicFibreEquiv p q)

example {R : Type*} [CommRing R] (p q : H) :
    (Nat.card {uv : H × H // uv.2⁻¹ * uv.1⁻¹ * uv.2 * uv.1 = q * p} : R) =
      (Nat.card {hy : H × H // hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p = q * p} : R) :=
  congrArg (fun n : ℕ => (n : R)) (cubicFibreCard p q).symm

example {R : Type*} [CommRing R] [Nontrivial R] [Fintype H] [Nontrivial H] :
    WreathCommutatorSum R H =
      Finset.sum (Finset.univ : Finset H) (fun u =>
        Finset.sum (Finset.univ : Finset H) (fun v =>
          MonoidAlgebra.single (v⁻¹ * u⁻¹ * v * u) (1 : R))) :=
  rfl

#print axioms cubicFibreEquiv
#print axioms cubicFibreCard

end CubicCoefficientCountAux
