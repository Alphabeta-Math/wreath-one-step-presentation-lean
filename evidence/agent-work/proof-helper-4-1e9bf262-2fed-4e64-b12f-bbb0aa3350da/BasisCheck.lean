import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.FinCases
import WreathPresentation.ExactNormalFormKernel

open scoped BigOperators
open MulOpposite

namespace PresentationBasisCheck

private def finThreeCoordinates (S : Type*) : (Fin 3 → S) ≃ S × S × S where
  toFun x := (x 0, x 1, x 2)
  invFun x := Fin.cons x.1 (Fin.cons x.2.1 (Fin.cons x.2.2 Fin.elim0))
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv x := rfl

private theorem ofCombination {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    (v : Fin 3 → M) (hb : Function.Bijective (Fintype.linearCombination S v)) :
    ∃ b : Module.Basis (Fin 3) S M, ∀ i, b i = v i := by
  let e := LinearEquiv.ofBijective (Fintype.linearCombination S v) hb
  refine ⟨Module.Basis.ofEquivFun e.symm, fun i => ?_⟩
  rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change Fintype.linearCombination S v (Pi.single i 1) = v i
  rw [Fintype.linearCombination_apply_single, one_smul]

private theorem leftPowerBasis {A D : Type*} [Ring A] [Ring D]
    (β : A →+* D) (w : D) (hc : ∀ a, Commute (β a) w)
    (hb : Function.Bijective (fun x : A × A × A => β x.1 + w * β x.2.1 + w^2 * β x.2.2)) :
    letI : Module A D := Module.compHom D β
    ∃ b : Module.Basis (Fin 3) A D, ∀ i, b i = w ^ i.val := by
  let _ : Module A D := Module.compHom D β
  refine ofCombination (fun i => w ^ i.val) ?_
  have hcomp := hb.comp (finThreeCoordinates A).bijective
  convert hcomp using 1
  funext x
  rw [Fintype.linearCombination_apply, Fin.sum_univ_three]
  change β (x 0) * w^0 + β (x 1) * w^1 + β (x 2) * w^2 =
    β (x 0) + w * β (x 1) + w^2 * β (x 2)
  rw [pow_zero, mul_one, pow_one, (hc (x 1)).eq, ((hc (x 2)).pow_right 2).eq]

private theorem rightPowerBasis {A D : Type*} [Ring A] [Ring D]
    (β : A →+* D) (w : D)
    (hb : Function.Bijective (fun x : A × A × A => β x.1 + w * β x.2.1 + w^2 * β x.2.2)) :
    letI : Module Aᵐᵒᵖ D := Module.compHom D (RingHom.op β)
    ∃ b : Module.Basis (Fin 3) Aᵐᵒᵖ D, ∀ i, b i = w ^ i.val := by
  let _ : Module Aᵐᵒᵖ D := Module.compHom D (RingHom.op β)
  refine ofCombination (fun i => w ^ i.val) ?_
  let e : Aᵐᵒᵖ ≃ A := (opEquiv : A ≃ Aᵐᵒᵖ).symm
  have hcomp := hb.comp
    ((finThreeCoordinates Aᵐᵒᵖ).trans (e.prodCongr (e.prodCongr e))).bijective
  convert hcomp using 1
  funext x
  rw [Fintype.linearCombination_apply, Fin.sum_univ_three]
  change w^0 * β (unop (x 0)) + w^1 * β (unop (x 1)) + w^2 * β (unop (x 2)) =
    β (unop (x 0)) + w * β (unop (x 1)) + w^2 * β (unop (x 2))
  rw [pow_zero, one_mul, pow_one]

section Wreath

variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]
local notation "A" => MonoidAlgebra R H
local notation "B" => MonoidAlgebra R (WreathCubic.W H)
local notation "D" => WreathGeneratedAlgebra (R := R) (H := H)
local notation "beta" => WreathCubic.rightAlg (k := R) (H := H)
local notation "z" => RootSwapOrbitSum (R := R) (H := H)
local notation "psi" => WreathNormalFormMap (R := R) (H := H)

private theorem normalFormMem (abc : A × A × A) : psi abc ∈ D := by
  change psi abc ∈ (D : Set B)
  rw [← (ExactNormalFormKernel (R := R) (H := H)).2.1]
  exact ⟨abc, rfl⟩

private noncomputable def normalFormToD : (A × A × A) →ₗ[R] D :=
  LinearMap.codRestrict (Subalgebra.toSubmodule D) psi normalFormMem

private theorem normalFormToDBijective
    (hreg : ∀ r : R, (Fintype.card H : R) * r = 0 → r = 0) :
    Function.Bijective (normalFormToD (R := R) (H := H)) := by
  obtain ⟨_, hrange, hinj⟩ := ExactNormalFormKernel (R := R) (H := H)
  refine ⟨fun x y h => hinj.mpr hreg (congrArg Subtype.val h), fun d => ?_⟩
  have hd : (d : B) ∈ Set.range ⇑psi := hrange.symm ▸ d.property
  obtain ⟨x, hx⟩ := hd
  exact ⟨x, Subtype.ext hx⟩

private theorem normalFormRank
    (hbij : Function.Bijective (normalFormToD (R := R) (H := H))) :
    Module.Free R D ∧ Module.finrank R D = 3 * Fintype.card H := by
  let b := MonoidAlgebra.basis H R
  let bD := (b.prod (b.prod b)).map (LinearEquiv.ofBijective normalFormToD hbij)
  refine ⟨Module.Free.of_basis bD, ?_⟩
  rw [Module.finrank_eq_card_basis bD]
  simp only [Fintype.card_sum]
  rw [Nat.succ_mul, Nat.succ_mul, one_mul, add_assoc]

private theorem normalFormPowerExpression (β : A →+* D) (w : D)
    (hβ : ∀ a, (β a : B) = beta a) (hw : (w : B) = z) (abc : A × A × A) :
    normalFormToD abc = β abc.1 + w * β abc.2.1 + w^2 * β abc.2.2 := by
  apply Subtype.ext
  change psi abc = ((β abc.1 + w * β abc.2.1 + w^2 * β abc.2.2 : D) : B)
  rw [Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul,
    Subalgebra.coe_pow, hw, hβ, hβ, hβ]
  rfl

local notation "f" => (Polynomial.X ^ 3 - Polynomial.C (WreathCommutatorSum R H) * Polynomial.X)
local notation "I" => (TwoSidedIdeal.span ({f} : Set (Polynomial A)))
local notation "Q" => (RingCon.Quotient (TwoSidedIdeal.ringCon I))
local notation "mk" => (RingCon.mk' (TwoSidedIdeal.ringCon I))

theorem presentationBases
    (hcomm : ∀ a : A, Commute (beta a) z)
    (Ebar : Q →+* D)
    (hE : ∀ p : Polynomial A, (Ebar (mk p) : B) =
      Polynomial.eval₂RingHom' (AlgHom.toRingHom beta) z hcomm p)
    (hreg : ∀ r : R, (Fintype.card H : R) * r = 0 → r = 0) :
    let betaD : A →+* D := RingHom.comp Ebar (RingHom.comp mk Polynomial.C)
    let zD : D := Ebar (mk Polynomial.X)
    letI : Module A D := Module.compHom D betaD
    letI : Module Aᵐᵒᵖ D := Module.compHom D (RingHom.op betaD)
    (∃ leftBasis : Module.Basis (Fin 3) A D,
      ∃ rightBasis : Module.Basis (Fin 3) Aᵐᵒᵖ D,
        ∀ i : Fin 3, leftBasis i = zD ^ i.val ∧ rightBasis i = zD ^ i.val) ∧
    Module.Free R D ∧ Module.finrank R D = 3 * Fintype.card H := by
  let betaD : A →+* D := RingHom.comp Ebar (RingHom.comp mk Polynomial.C)
  let zD : D := Ebar (mk Polynomial.X)
  let _ : Module A D := Module.compHom D betaD
  let _ : Module Aᵐᵒᵖ D := Module.compHom D (RingHom.op betaD)
  have hβ (a : A) : (betaD a : B) = beta a :=
    (hE (Polynomial.C a)).trans (Polynomial.eval₂_C (a := a) (AlgHom.toRingHom beta) z)
  have hz : (zD : B) = z :=
    (hE Polynomial.X).trans (Polynomial.eval₂_X (AlgHom.toRingHom beta) z)
  have hc (a : A) : Commute (betaD a) zD := by
    apply Subtype.ext
    simpa only [Subalgebra.coe_mul, hβ, hz] using (hcomm a).eq
  have hbij := normalFormToDBijective (H := H) hreg
  have hpower : Function.Bijective (fun x : A × A × A =>
      betaD x.1 + zD * betaD x.2.1 + zD^2 * betaD x.2.2) := by
    convert hbij using 1
    exact funext (fun x => (normalFormPowerExpression betaD zD hβ hz x).symm)
  obtain ⟨left, hl⟩ := leftPowerBasis betaD zD hc hpower
  obtain ⟨right, hr⟩ := rightPowerBasis betaD zD hpower
  exact ⟨⟨left, right, fun i => ⟨hl i, hr i⟩⟩, normalFormRank hbij⟩

end Wreath
end PresentationBasisCheck

#print axioms PresentationBasisCheck.presentationBases
