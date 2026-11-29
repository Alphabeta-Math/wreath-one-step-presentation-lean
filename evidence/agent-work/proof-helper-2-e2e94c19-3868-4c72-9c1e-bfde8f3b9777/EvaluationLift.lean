import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import WreathPresentation.CentralPolynomialEvaluation
import WreathPresentation.ExactNormalFormKernel

namespace PresentationEvaluationLift
noncomputable section

open Polynomial

private theorem eval_mem_subalgebra {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R B] (D : Subalgebra R B) (beta : A →+* B) (z : B)
    (hcomm : ∀ a, Commute (beta a) z) (hbeta : ∀ a, beta a ∈ D) (hz : z ∈ D)
    (p : Polynomial A) : Polynomial.eval₂RingHom' beta z hcomm p ∈ D := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact D.add_mem hp hq
  | monomial n a =>
    change Polynomial.eval₂ beta z (Polynomial.monomial n a) ∈ D
    rw [Polynomial.eval₂_monomial]
    exact D.mul_mem (hbeta a) (D.pow_mem hz n)

private theorem lift_from_generator {R P B : Type*} [CommRing R] [Ring P] [Ring B]
    [Algebra R B] (D : Subalgebra R B) (E : P →+* B) (f : P)
    (hmem : ∀ p, E p ∈ D) (hf : E f = 0)
    (hsurj : ∀ b : D, ∃ p, E p = (b : B)) :
    let I : TwoSidedIdeal P := TwoSidedIdeal.span {f}
    ∃ Ebar : I.ringCon.Quotient →+* D,
      (∀ p, (Ebar (I.ringCon.mk' p) : B) = E p) ∧ Function.Surjective Ebar := by
  let I : TwoSidedIdeal P := TwoSidedIdeal.span {f}
  change ∃ Ebar : I.ringCon.Quotient →+* D,
    (∀ p, (Ebar (I.ringCon.mk' p) : B) = E p) ∧ Function.Surjective Ebar
  let ED : P →+* D := E.codRestrict D hmem
  have hEDf : ED f = 0 := Subtype.ext hf
  have hI : I ≤ TwoSidedIdeal.ker ED := by
    apply TwoSidedIdeal.span_le.mpr
    intro p hp
    rw [Set.mem_singleton_iff.mp hp]
    exact (TwoSidedIdeal.mem_ker ED).mpr hEDf
  have hlift : I.ringCon ≤ RingCon.ker ED := by
    intro p q hpq
    exact (TwoSidedIdeal.ker_ringCon ED).mp ((TwoSidedIdeal.ringCon_le_iff.mp hI) hpq)
  have hEDsurj : Function.Surjective ED := by
    intro b
    obtain ⟨p, hp⟩ := hsurj b
    exact ⟨p, Subtype.ext hp⟩
  refine ⟨I.ringCon.lift ED hlift, ?_, RingCon.lift_surjective_of_surjective hlift hEDsurj⟩
  intro p
  rw [RingCon.lift_mk', RingHom.codRestrict_apply]

private theorem eval_cubic_zero {A B : Type*} [Ring A] [Ring B]
    (E : Polynomial A →+* B) (omega : A) (w z : B)
    (hX : E X = z) (hC : E (C omega) = w) (hcubic : z ^ 3 = w * z) :
    E (X ^ 3 - C omega * X) = 0 := by
  rw [map_sub, map_pow, map_mul, hX, hC, hcubic, sub_self]

section Wreath

variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]
local notation "A" => MonoidAlgebra R H
local notation "B" => MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2)))
local notation "D" => WreathGeneratedAlgebra (R := R) (H := H)
local notation "beta" => WreathCubic.rightAlg (k := R) (H := H)
local notation "z" => RootSwapOrbitSum (R := R) (H := H)
local notation "omega" => WreathCommutatorSum R H
local notation "psi" => WreathNormalFormMap (R := R) (H := H)

private theorem eval_normal_form
    (E : Polynomial A →+* B) (hX : E X = z) (hC : ∀ a, E (C a) = beta a) (a b c : A) :
    E (C a + X * C b + X ^ 2 * C c) = psi (a, b, c) := by
  have hpsi : psi (a, b, c) = beta a + z * beta b + z ^ 2 * beta c := rfl
  rw [hpsi]
  simp only [map_add, map_mul, map_pow, hX, hC]

set_option maxHeartbeats 500000 in
theorem evaluationLift :
    let f : Polynomial A := X ^ 3 - C omega * X
    let I : TwoSidedIdeal (Polynomial A) := TwoSidedIdeal.span {f}
    ∃ hcomm : ∀ a : A, Commute (beta a) z,
      let E := Polynomial.eval₂RingHom' (AlgHom.toRingHom beta) z hcomm
      ∃ Ebar : I.ringCon.Quotient →+* D,
        (∀ p, (Ebar (I.ringCon.mk' p) : B) = E p) ∧ Function.Surjective Ebar := by
  intro f I
  obtain ⟨hcomm, hX, hC⟩ := (CentralPolynomialEvaluation (R := R) (H := H)).2.1
  refine ⟨hcomm, ?_⟩
  intro E
  have hD : D = Algebra.adjoin R (Set.range ⇑beta ∪ {z}) := rfl
  have hbeta (a : A) : beta a ∈ D := by
    rw [hD]
    exact Algebra.subset_adjoin (Set.mem_union_left _ ⟨a, rfl⟩)
  have hz : z ∈ D := by
    rw [hD]
    exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton z))
  have hmem (p : Polynomial A) : E p ∈ D :=
    eval_mem_subalgebra D (AlgHom.toRingHom beta) z hcomm hbeta hz p
  have hcubic : z ^ 3 = beta omega * z :=
    (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.1
  have hf : E f = 0 := eval_cubic_zero E omega (beta omega) z hX (hC omega) hcubic
  have hsurj (d : D) : ∃ p, E p = (d : B) := by
    have hrange := (ExactNormalFormKernel (R := R) (H := H)).2.1
    have hd : (d : B) ∈ Set.range ⇑psi := by
      rw [hrange]
      exact d.property
    obtain ⟨⟨a, b, c⟩, habc⟩ := hd
    exact ⟨C a + X * C b + X ^ 2 * C c, (eval_normal_form E hX hC a b c).trans habc⟩
  exact lift_from_generator D E f hmem hf hsurj

end Wreath

end
end PresentationEvaluationLift

#print axioms PresentationEvaluationLift.evaluationLift
