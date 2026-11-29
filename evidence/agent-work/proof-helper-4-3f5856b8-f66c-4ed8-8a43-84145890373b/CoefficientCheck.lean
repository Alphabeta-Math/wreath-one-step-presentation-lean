import Mathlib.Algebra.MonoidAlgebra.Defs
import WreathPresentation.SquareExpansionAndConjugationFibres

namespace CentralityCoefficientsAux

open scoped BigOperators
open MonoidAlgebra

variable {H R : Type*} [Group H] [CommRing R]

private noncomputable abbrev coord : (H × H × ZMod 2) ≃ WreathCubic.W H :=
  (BinaryWreathCoordinates (H := H)).1

local notation "β" => (WreathCubic.rightAlg (H := H) (k := R))
local notation "z" => (RootSwapOrbitSum (H := H) (R := R))

private theorem rightBranchCoeff (c : MonoidAlgebra R H) (p q : H) (e : ZMod 2)
    [Decidable (p = 1 ∧ e = 0)] :
    (β c).coeff (coord (p, q, e)) = if p = 1 ∧ e = 0 then c.coeff q else 0 := by
  classical
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add, coeff_add, Finsupp.add_apply, ha, hb]
      split <;> simp
  | single r t =>
      have hr : β (single r t) = single (coord (1, r, 0)) t :=
        WreathCubic.rightAlg_single r t
      rw [hr]
      have hinj := (coord (H := H)).injective
      by_cases hs : p = 1 ∧ e = 0
      · obtain ⟨rfl, rfl⟩ := hs
        simp [coeff_single, Finsupp.single_apply, hinj.eq_iff]
      · have hn : coord (1, r, 0) ≠ coord (p, q, e) := by
          intro h
          have heq := hinj h
          exact hs ⟨(congrArg Prod.fst heq).symm, (congrArg (fun v => v.2.2) heq).symm⟩
        simp [hn, hs]

private theorem rightBranchOdd (c : MonoidAlgebra R H) (p q : H) :
    (β c).coeff (coord (p, q, 1)) = 0 := by
  classical
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simpa [h] using rightBranchCoeff c p q (1 : ZMod 2)

private theorem evenTranslateOdd (a b p q : H) :
    (coord (a, b, 0))⁻¹ * coord (p, q, 1) = coord (a⁻¹ * p, b⁻¹ * q, 1) := by
  apply inv_mul_eq_iff_eq_mul.mpr
  rw [(BinaryWreathCoordinates (H := H)).2.1]
  simp

private theorem oddTranslateEven (x p q : H) :
    (coord (x, x⁻¹, 1))⁻¹ * coord (p, q, 0) = coord (x * q, x⁻¹ * p, 1) := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  apply inv_mul_eq_iff_eq_mul.mpr
  rw [(BinaryWreathCoordinates (H := H)).2.2, h]
  simp

variable [Nontrivial R] [Fintype H]

private theorem swapEven (b : MonoidAlgebra R H) (p q : H) :
    (z * β b).coeff (coord (p, q, 0)) = 0 := by
  classical
  simp only [RootSwapOrbitSum, Finset.sum_mul, coeff_sum, Finset.sum_apply',
    coeff_single_mul_apply, one_mul, oddTranslateEven, rightBranchOdd, Finset.sum_const_zero]

variable [Nontrivial H]

private theorem squareOdd (c : MonoidAlgebra R H) (p q : H) :
    (z ^ 2 * β c).coeff (coord (p, q, 1)) = 0 := by
  classical
  rw [(SquareExpansionAndConjugationFibres (R := R) (H := H)).1]
  simp only [Finset.sum_mul, coeff_sum, Finset.sum_apply', coeff_single_mul_apply,
    one_mul, evenTranslateOdd, rightBranchOdd, Finset.sum_const_zero]

private theorem normalCoeffs (a b c : MonoidAlgebra R H) (p q : H) [Decidable (p = 1)] :
    (WreathNormalFormMap (a, b, c)).coeff (coord (p, q, 0)) =
      (if p = 1 then a.coeff q else 0) + ∑ x : H, c.coeff (x⁻¹ * p * x * q) ∧
    (WreathNormalFormMap (a, b, c)).coeff (coord (p, q, 1)) = b.coeff (q * p) := by
  classical
  rcases (SquareExpansionAndConjugationFibres (R := R) (H := H)).2.2 with ⟨slices, odd⟩
  have hSlice := (slices c p).2 q
  have hSquare := hSlice.1.trans hSlice.2
  have hBranch :
      (β a).coeff (coord (p, q, 0)) = if p = 1 then a.coeff q else 0 := by
    simpa only [and_true, eq_self] using rightBranchCoeff a p q (0 : ZMod 2)
  change
    (β a + z * β b + z ^ 2 * β c).coeff (coord (p, q, 0)) = _ ∧
    (β a + z * β b + z ^ 2 * β c).coeff (coord (p, q, 1)) = _
  exact ⟨by simp only [coeff_add, Finsupp.add_apply, hBranch, swapEven, add_zero, hSquare],
    by simp only [coeff_add, Finsupp.add_apply, rightBranchOdd, odd, squareOdd, zero_add, add_zero]⟩

end CentralityCoefficientsAux

private theorem checkedCoefficientTail : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  letI : _root_.DecidableEq H := _root_.Classical.decEq H
  let A := _root_.MonoidAlgebra R H
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let beta := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let psi := _root_.WreathNormalFormMap (R := R) (H := H)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  (∀ (a b c : A) (p q : H),
    _root_.MonoidAlgebra.coeff (psi (a, b, c)) (coord (p, q, 0)) =
      (if p = 1 then _root_.MonoidAlgebra.coeff a q else 0) +
        _root_.Finset.sum _root_.Finset.univ (fun x : H =>
          _root_.MonoidAlgebra.coeff c (x⁻¹ * p * x * q)) ∧
    _root_.MonoidAlgebra.coeff (psi (a, b, c)) (coord (p, q, 1)) =
      _root_.MonoidAlgebra.coeff b (q * p)) ∧
  (∀ (c : A) (p : H),
    let slice :=
      (_root_.Finset.sum _root_.Finset.univ (fun x : H =>
        _root_.MonoidAlgebra.single (x⁻¹ * p⁻¹ * x) (1 : R))) * c
    slice = ((centralizerOrder p : R) • classSum (classOf p⁻¹)) * c ∧
    ∀ q : H,
      _root_.MonoidAlgebra.coeff (z ^ 2 * beta c) (coord (p, q, 0)) =
        _root_.MonoidAlgebra.coeff slice q)
) := by
  intro R H _ _ _ _ _
  classical
  dsimp only
  exact ⟨fun a b c p q => CentralityCoefficientsAux.normalCoeffs a b c p q, fun c p =>
    let h := (SquareExpansionAndConjugationFibres (R := R) (H := H)).2.2.1 c p
    ⟨h.1, fun q => (h.2 q).1⟩⟩

#print axioms checkedCoefficientTail
