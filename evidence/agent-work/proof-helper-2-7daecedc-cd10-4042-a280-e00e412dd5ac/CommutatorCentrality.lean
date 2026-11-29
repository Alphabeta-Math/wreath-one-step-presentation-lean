import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.Subring.Basic
import WreathPresentation.WreathCommutatorSum

import WreathPresentation.SwapSummandConjugation
import WreathPresentation.SquareExpansionAndConjugationFibres
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.WreathConjugacyClassSum
import WreathPresentation.BinaryWreathCoordinates

open scoped BigOperators

/-
Alphabeta Math, sources/prior-art-and-kernel.md, Step 1
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L15
Simultaneous conjugation permutes the ordered pairs. The basis calculation
uses singleton products with coefficient 1, and extends by R-linearity.
-/
private lemma wreathCommWordTransport {H : Type*} [Group H] (h u v : H) :
    h * (v⁻¹ * u⁻¹ * v * u) =
      ((MulAut.conj h v)⁻¹ * (MulAut.conj h u)⁻¹ *
        MulAut.conj h v * MulAut.conj h u) * h := by
  have hword :
      MulAut.conj h (v⁻¹ * u⁻¹ * v * u) =
        (MulAut.conj h v)⁻¹ * (MulAut.conj h u)⁻¹ *
          MulAut.conj h v * MulAut.conj h u := by
    simp only [map_mul, map_inv]
  rw [← hword, MulAut.conj_apply]
  simp [mul_assoc]

private lemma wreathCommSumBasis {R H : Type*}
    [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] (h : H) :
    MonoidAlgebra.of R H h * WreathCommutatorSum R H =
      WreathCommutatorSum R H * MonoidAlgebra.of R H h := by
  let e := (MulAut.conj h).toEquiv
  let f (u v : H) : MonoidAlgebra R H :=
    MonoidAlgebra.single ((v⁻¹ * u⁻¹ * v * u) * h) 1
  calc
    _ = ∑ u : H, ∑ v : H, f (e u) (e v) := by
      simp only [WreathCommutatorSum, MonoidAlgebra.of_apply, Finset.mul_sum,
        MonoidAlgebra.single_mul_single, one_mul]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact congrArg (fun g => MonoidAlgebra.single g (1 : R))
        (wreathCommWordTransport h u v)
    _ = ∑ u : H, ∑ v : H, f u v := by
      calc
        _ = ∑ u : H, ∑ v : H, f (e u) v := by
          apply Finset.sum_congr rfl
          intro u _
          exact e.sum_comp (f (e u))
        _ = _ := e.sum_comp (fun u => ∑ v : H, f u v)
    _ = _ := by
      simp only [f, WreathCommutatorSum, MonoidAlgebra.of_apply, Finset.sum_mul,
        MonoidAlgebra.single_mul_single, mul_one]

private theorem wreathCommSum_mem_center {R H : Type*}
    [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] :
    WreathCommutatorSum R H ∈ Subring.center (MonoidAlgebra R H) := by
  rw [Subring.mem_center_iff]
  intro a
  induction a using MonoidAlgebra.induction_on with
  | of h => exact wreathCommSumBasis h
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a ha => rw [smul_mul_assoc, mul_smul_comm, ha]

#print axioms wreathCommSum_mem_center

set_option linter.unusedVariables false in
example : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  letI : _root_.DecidableEq H := _root_.Classical.decEq H
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let beta := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega := _root_.WreathCommutatorSum R H
  let psi := _root_.WreathNormalFormMap (R := R) (H := H)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  omega ∈ _root_.Subring.center A := by
  intro R H _ _ _ _ _
  exact wreathCommSum_mem_center (R := R) (H := H)
