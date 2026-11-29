import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Basis.Basic
import WreathPresentation.WreathGeneratedAlgebra

namespace QuadraticAudit

open Polynomial

variable {R A : Type*} [CommRing R] [Nontrivial R] [Ring A] [Algebra R A]

private noncomputable def quadratic (R : Type*) [Ring R] : Polynomial R := X ^ 2 - 1

private theorem remainder_form (p : Polynomial R) :
    let r := p %ₘ quadratic R
    r = C (r.coeff 0) + C (r.coeff 1) * X := by
  let r := p %ₘ quadratic R
  change r = C (r.coeff 0) + C (r.coeff 1) * X
  have hm : (quadratic R).Monic := monic_X_pow_sub_one (by decide)
  have hd : (quadratic R).natDegree = 2 := by
    simpa only [quadratic, map_one] using
      (natDegree_X_pow_sub_C (R := R) (n := 2) (1 : R))
  have hne : quadratic R ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [hd, natDegree_one] at this
    contradiction
  have hr : r.natDegree < 2 := by
    simpa only [hd] using natDegree_modByMonic_lt p hm hne
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, mul_one] using r.as_sum_range_C_mul_X_pow' hr

omit [Nontrivial R] in
private theorem linear_eval (z : A) (a b : R) :
    aeval z (C a + C b * X) = a • (1 : A) + b • z := by
  simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.smul_def, mul_one]

omit [Nontrivial R] in
private theorem coefficients_zero (z : A) (b : Module.Basis (Fin 2) R A)
    (h0 : b 0 = 1) (h1 : b 1 = z) (a c : R)
    (h : a • (1 : A) + c • z = 0) : a = 0 ∧ c = 0 := by
  rw [← h0, ← h1] at h
  have hcoord (i : Fin 2) := congrArg (fun x => b.repr x i) h
  constructor
  · simpa using hcoord 0
  · simpa using hcoord 1

private theorem remainder_zero (z : A) (b : Module.Basis (Fin 2) R A)
    (h0 : b 0 = 1) (h1 : b 1 = z)
    (p : Polynomial R) (h : aeval z (p %ₘ quadratic R) = 0) :
    p %ₘ quadratic R = 0 := by
  have hr := remainder_form p
  dsimp only at hr
  rw [hr, linear_eval] at h
  obtain ⟨ha, hc⟩ := coefficients_zero z b h0 h1 _ _ h
  rw [hr, ha, hc]
  simp

omit [Nontrivial R] in
private theorem quadratic_eval (z : A) (hz : z ^ 2 = 1) :
    aeval z (quadratic R) = 0 := by
  simp [quadratic, hz]

private theorem aeval_zero_iff_dvd (z : A) (hz : z ^ 2 = 1)
    (b : Module.Basis (Fin 2) R A) (h0 : b 0 = 1) (h1 : b 1 = z)
    (p : Polynomial R) : aeval z p = 0 ↔ quadratic R ∣ p := by
  have hq : aeval z (quadratic R) = 0 := quadratic_eval z hz
  have he : aeval z (p %ₘ quadratic R) = aeval z p := by
    have h := congrArg (aeval z) (modByMonic_add_div p (quadratic R))
    simpa only [map_add, map_mul, hq, zero_mul, add_zero] using h
  constructor
  · intro hp
    refine ⟨p /ₘ quadratic R, ?_⟩
    have h := remainder_zero z b h0 h1 p (he.trans hp)
    simpa only [h, zero_add] using (modByMonic_add_div p (quadratic R)).symm
  · rintro ⟨u, rfl⟩
    simp [hq]

omit [Nontrivial R] in
private theorem aeval_surjective (z : A) (b : Module.Basis (Fin 2) R A)
    (h0 : b 0 = 1) (h1 : b 1 = z) :
    Function.Surjective (aeval z : Polynomial R →ₐ[R] A) := by
  intro y
  refine ⟨C (b.repr y 0) + C (b.repr y 1) * X, ?_⟩
  rw [linear_eval, ← h0, ← h1]
  simpa only [Fin.sum_univ_two] using b.sum_repr y

noncomputable def quotientEquiv (z : A) (hz : z ^ 2 = 1)
    (b : Module.Basis (Fin 2) R A) (h0 : b 0 = 1) (h1 : b 1 = z) :
    (Polynomial R ⧸ Ideal.span {((X : Polynomial R) ^ 2 - 1)}) ≃ₐ[R] A := by
  let I : Ideal (Polynomial R) := Ideal.span {quadratic R}
  change (Polynomial R ⧸ I) ≃ₐ[R] A
  have hk (p : Polynomial R) : aeval z p = 0 ↔ p ∈ I :=
    (aeval_zero_iff_dvd z hz b h0 h1 p).trans Ideal.mem_span_singleton.symm
  let f := Ideal.Quotient.liftₐ I (aeval z) (fun p hp => (hk p).2 hp)
  have hf (p : Polynomial R) : f (Ideal.Quotient.mk I p) = aeval z p := rfl
  refine AlgEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 ?_, ?_⟩
  · intro t ht
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hk p).1 (by rwa [hf] at ht))
  · intro y
    obtain ⟨p, hp⟩ := aeval_surjective z b h0 h1 y
    exact ⟨Ideal.Quotient.mk I p, (hf p).trans hp⟩

theorem quotientEquiv_X (z : A) (hz : z ^ 2 = 1)
    (b : Module.Basis (Fin 2) R A) (h0 : b 0 = 1) (h1 : b 1 = z) :
    quotientEquiv z hz b h0 h1
      (Ideal.Quotient.mk (Ideal.span {((X : Polynomial R) ^ 2 - 1)}) X) = z :=
  aeval_X z

section ProjectConnection

variable {H : Type*} [Group H] [Fintype H] [Subsingleton H]

local notation "D" => WreathGeneratedAlgebra (R := R) (H := H)
local notation "z" => RootSwapOrbitSum (R := R) (H := H)
local notation "s" => Multiplicative.ofAdd (1 : ZMod 2)

theorem rootSwap_eq :
    z = MonoidAlgebra.single (RegularWreathProduct.inl s) (1 : R) := by
  let : Unique H := ⟨⟨1⟩, fun h => Subsingleton.elim h 1⟩
  rw [RootSwapOrbitSum, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  apply RegularWreathProduct.ext
  · exact Subsingleton.elim _ _
  · rfl

noncomputable def swapInD : D :=
  ⟨z, Algebra.subset_adjoin (Or.inr (Set.mem_singleton z))⟩

theorem swapInD_sq : (swapInD (R := R) (H := H)) ^ 2 = 1 := by
  apply Subtype.ext
  change z ^ 2 = 1
  have hss : s * s = 1 := by decide
  rw [rootSwap_eq, pow_two, MonoidAlgebra.single_mul_single, ← map_mul, hss,
    map_one, mul_one, MonoidAlgebra.one_def]

theorem quotient_for_D (b : Module.Basis (Fin 2) R D)
    (h0 : (b 0).val = 1) (h1 : (b 1).val = z) :
    ∃ q : (Polynomial R ⧸ Ideal.span {((X : Polynomial R) ^ 2 - 1)}) ≃ₐ[R] D,
      (q (Ideal.Quotient.mk (Ideal.span {((X : Polynomial R) ^ 2 - 1)}) X)).val = z := by
  let zD : ↥D := swapInD (R := R) (H := H)
  have hzD : zD ^ 2 = 1 := swapInD_sq (R := R) (H := H)
  have hb0 : b 0 = 1 := Subtype.ext h0
  have hb1 : b 1 = zD := Subtype.ext h1
  let I : Ideal (Polynomial R) := Ideal.span {((X : Polynomial R) ^ 2 - 1)}
  let q : (Polynomial R ⧸ I) ≃ₐ[R] ↥D :=
    quotientEquiv (R := R) (A := ↥D) zD hzD b hb0 hb1
  have hq : q (Ideal.Quotient.mk I X) = zD :=
    quotientEquiv_X (R := R) (A := ↥D) zD hzD b hb0 hb1
  refine ⟨q, ?_⟩
  change (q (Ideal.Quotient.mk I X)).val = zD.val
  exact congrArg (fun d : ↥D => d.val) hq

end ProjectConnection

#print axioms quotient_for_D
#print axioms quotientEquiv_X
#print axioms quotientEquiv

end QuadraticAudit
