import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.ZMod.Basic
import WreathPresentation.CentralityCubicRelationAndCoefficients
import WreathPresentation.WreathGeneratedAlgebra

open scoped BigOperators

namespace ExactKernelAux

variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

local notation "A" => MonoidAlgebra R H
local notation "psi" => WreathNormalFormMap (R := R) (H := H)
private noncomputable abbrev wreathCoord {H : Type*} [Group H] :
    (H × H × ZMod 2) ≃ RegularWreathProduct H (Multiplicative (ZMod 2)) :=
  (BinaryWreathCoordinates (H := H)).1

local notation "coord" => wreathCoord (H := H)
local notation "cd" => WreathConjugacyClassSum (R := R) (H := H)
local notation "N" => (Fintype.card H : R)
local notation "beta" => WreathCubic.rightAlg (k := R) (H := H)
local notation "z" => RootSwapOrbitSum (R := R) (H := H)

private theorem parityCases : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide

private theorem normalFormApply (a b c : A) :
    psi (a, b, c) = beta a + z * beta b + z ^ 2 * beta c := rfl

private theorem evenAtOne (a b c : A) (q : H) :
    (psi (a, b, c)).coeff (coord (1, q, 0)) = a.coeff q + (N • c).coeff q := by
  classical
  have h := (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.2.1
  simpa only [eq_self, ite_true, mul_one, inv_mul_cancel, one_mul, Finset.sum_const,
    Finset.card_univ, MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul, smul_eq_mul]
    using (h a b c 1 q).1

private theorem evenAway (a b c : A) (p q : H) (hp : p ≠ 1) :
    (psi (a, b, c)).coeff (coord (p, q, 0)) =
      ((cd.2.2 p : R) • (cd.1 (cd.2.1 p⁻¹) * c)).coeff q := by
  classical
  obtain ⟨hcoeff, hslice⟩ :=
    (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.2
  have hsame : (psi (a, b, c)).coeff (coord (p, q, 0)) =
      (psi (0, 0, c)).coeff (coord (p, q, 0)) := by
    rw [(hcoeff a b c p q).1, (hcoeff 0 0 c p q).1]
    simp only [ite_eq_right hp]
  obtain ⟨hsliceEq, hsliceCoeff⟩ := hslice c p
  rw [hsame]
  rw [normalFormApply, map_zero, zero_add, mul_zero, zero_add,
    hsliceCoeff q, hsliceEq, smul_mul_assoc]

theorem kernelOfCoefficients (a b c : A) :
    psi (a, b, c) = 0 ↔
      b = 0 ∧ a = -(N • c) ∧
        ∀ h : H, h ≠ 1 → (cd.2.2 h : R) • (cd.1 (cd.2.1 h⁻¹) * c) = 0 := by
  classical
  have hcoeff := (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.2.1
  constructor
  · intro hzero
    refine ⟨?_, ?_, ?_⟩
    · apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro q
      simpa only [hzero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_one]
        using (hcoeff a b c 1 q).2.symm
    · apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro q
      have h := evenAtOne a b c q
      rw [hzero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
      rw [MonoidAlgebra.coeff_neg, Finsupp.neg_apply]
      exact eq_neg_of_add_eq_zero_left h.symm
    · intro p hp
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro q
      simpa only [hzero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        using (evenAway a b c p q hp).symm
  · rintro ⟨hb, ha, hann⟩
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    obtain ⟨⟨p, q, parity⟩, rfl⟩ := (coord).surjective g
    rcases parityCases parity with rfl | rfl
    · by_cases hp : p = 1
      · subst p
        rw [evenAtOne a b c q, ha, MonoidAlgebra.coeff_neg, Finsupp.neg_apply,
          neg_add_cancel, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · rw [evenAway a b c p q hp, hann p hp]
        simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · rw [(hcoeff a b c p q).2, hb]
      simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end ExactKernelAux

#print axioms ExactKernelAux.kernelOfCoefficients

-- Direct connection to the first conjunct of the supplied endpoint.
example : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let B := _root_.MonoidAlgebra R
    (_root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2)))
  let N : R := (_root_.Fintype.card H : R)
  let psi := _root_.WreathNormalFormMap (R := R) (H := H)
  let D := _root_.WreathGeneratedAlgebra (R := R) (H := H)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  (∀ a b c : A, psi (a, b, c) = 0 ↔
    b = 0 ∧ a = -(N • c) ∧
      (∀ h : H, h ≠ 1 →
        (centralizerOrder h : R) • (classSum (classOf h⁻¹) * c) = 0))
) := by
  intro R H _ _ _ _ _
  dsimp only
  exact ExactKernelAux.kernelOfCoefficients
