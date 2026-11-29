import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import MackeyDiagrams.Identities

theorem RightMultiplicationAntihomomorphism :
∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
  let G := RegularWreathProduct H (Multiplicative (ZMod 2))
  let A := MonoidAlgebra R G
  let rightMul := fun a : A => RingEquiv.moduleEndSelf (R := A) (MulOpposite.op a)
  (∀ a x : A, rightMul a x = x * a) ∧
  (∀ a b : A, LinearMap.comp (rightMul b) (rightMul a) = rightMul (a * b)) ∧
  (∀ (K : Subgroup G) (i : MackeyDiagrams.ConjEmbedding K (⊤ : Subgroup G)),
    let w := MackeyDiagrams.Word.up i
    let B := MonoidAlgebra Complex (⊤ : Subgroup G)
    let applyDiagram := fun (d : MackeyDiagrams.Diagram Complex w w) (x : B) =>
      MackeyDiagrams.Biset.Hom.toLinearMap (MackeyDiagrams.Diagram.eval d)
        (MonoidAlgebra.coeff x)
    ∀ (a b : B) (d e : MackeyDiagrams.Diagram Complex w w),
      (∀ x : B, applyDiagram d x = MonoidAlgebra.coeff (x * a)) →
      (∀ x : B, applyDiagram e x = MonoidAlgebra.coeff (x * b)) →
      ∀ x : B,
        applyDiagram (MackeyDiagrams.Diagram.vertical d e) x =
          MonoidAlgebra.coeff (x * (a * b))) := by
  intro R H _ _ _ _ _ G A rightMul
  refine ⟨?_, ?_, ?_⟩
  · intro a x
    rfl
  · intro a b
    change rightMul b * rightMul a = rightMul (a * b)
    exact (map_mul (RingEquiv.moduleEndSelf (R := A)) (MulOpposite.op b) (MulOpposite.op a)).symm
  · intro K i w B applyDiagram a b d e hd he x
    change (MackeyDiagrams.Diagram.vertical d e).eval.toLinearMap (MonoidAlgebra.coeff x) = _
    rw [MackeyDiagrams.Diagram.eval_vertical_apply]
    change e.eval.toLinearMap (applyDiagram d x) = _
    rw [hd x]
    change applyDiagram e (x * a) = _
    rw [he (x * a), mul_assoc]

#print axioms RightMultiplicationAntihomomorphism
