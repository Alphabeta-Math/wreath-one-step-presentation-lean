import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import WreathPresentation.CentralMonicDivision

open Polynomial

private noncomputable def triplePolynomial {A : Type*} [Ring A]
    (abc : A × A × A) : Polynomial A :=
  C abc.1 + X * C abc.2.1 + X ^ 2 * C abc.2.2

private theorem triplePolynomial_degree_lt {A : Type*} [Ring A]
    (abc : A × A × A) :
    (triplePolynomial abc).degree < (3 : WithBot ℕ) := by
  simpa only [triplePolynomial, X_mul_C, X_pow_mul_C, add_assoc, add_left_comm, add_comm]
    using (degree_quadratic_lt (a := abc.2.2) (b := abc.2.1) (c := abc.1))

private theorem triplePolynomial_injective {A : Type*} [Ring A] :
    Function.Injective (triplePolynomial (A := A)) := by
  intro abc xyz heq
  have h0 := congrArg (fun p : Polynomial A => p.coeff 0) heq
  have h1 := congrArg (fun p : Polynomial A => p.coeff 1) heq
  have h2 := congrArg (fun p : Polynomial A => p.coeff 2) heq
  exact Prod.ext
    (by simpa [triplePolynomial, X_mul_C, X_pow_mul_C, coeff_C_mul_X_pow, coeff_C_mul_X]
      using h0)
    (Prod.ext
      (by simpa [triplePolynomial, X_mul_C, X_pow_mul_C, coeff_C_mul_X_pow, coeff_C_mul_X]
        using h1)
      (by simpa [triplePolynomial, X_mul_C, X_pow_mul_C, coeff_C_mul_X_pow, coeff_C_mul_X]
        using h2))

private theorem eq_triplePolynomial {A : Type*} [Ring A] (r : Polynomial A)
    (hr : r.degree < (3 : WithBot ℕ)) :
    r = triplePolynomial (r.coeff 0, r.coeff 1, r.coeff 2) := by
  by_cases hz : r = 0
  · simp [hz, triplePolynomial]
  have hn : r.natDegree < 3 := (natDegree_lt_iff_degree_lt hz).mpr hr
  simpa [triplePolynomial, Finset.sum_range_succ, X_mul_C, X_pow_mul_C] using
    r.as_sum_range_C_mul_X_pow' hn

private theorem quotient_mk_eq_iff_sub_mem {A : Type*} [Ring A]
    (I : TwoSidedIdeal (Polynomial A)) (p r : Polynomial A) :
    I.ringCon.mk' p = I.ringCon.mk' r ↔ p - r ∈ I :=
  (I.ringCon.eq (a := p) (b := r)).trans (I.rel_iff p r)

private theorem quotient_unique_triples {A : Type*} [Ring A]
    (I : TwoSidedIdeal (Polynomial A))
    (hdiv : ∀ p : Polynomial A,
      ∃! r : Polynomial A, r.degree < (3 : WithBot ℕ) ∧ p - r ∈ I)
    (q : I.ringCon.Quotient) :
    ∃! abc : A × A × A, I.ringCon.mk' (triplePolynomial abc) = q := by
  obtain ⟨p, rfl⟩ := I.ringCon.mk'_surjective q
  obtain ⟨r, hr, huniq⟩ := hdiv p
  let abc := (r.coeff 0, r.coeff 1, r.coeff 2)
  have hrepr : r = triplePolynomial abc := eq_triplePolynomial r hr.1
  have heq : I.ringCon.mk' p = I.ringCon.mk' r :=
    (quotient_mk_eq_iff_sub_mem I p r).mpr hr.2
  refine ⟨abc, ?_, ?_⟩
  · change I.ringCon.mk' (triplePolynomial abc) = I.ringCon.mk' p
    rw [← hrepr]
    exact heq.symm
  · intro xyz hxyz
    apply triplePolynomial_injective
    rw [← hrepr]
    exact huniq (triplePolynomial xyz) ⟨triplePolynomial_degree_lt xyz,
      (quotient_mk_eq_iff_sub_mem I p (triplePolynomial xyz)).mp hxyz.symm⟩

theorem presentationQuotientUniqueTriples
    {R H : Type*} [CommRing R] [Nontrivial R]
    [Group H] [Fintype H] [Nontrivial H] :
    let A := MonoidAlgebra R H
    let P := Polynomial A
    let C : RingHom A P := Polynomial.C
    let T : P := Polynomial.X
    let f : P := T ^ 3 - C (WreathCommutatorSum R H) * T
    let I : TwoSidedIdeal P := TwoSidedIdeal.span (Set.singleton f)
    let Q := RingCon.Quotient (TwoSidedIdeal.ringCon I)
    let mk : RingHom P Q := RingCon.mk' (TwoSidedIdeal.ringCon I)
    ∀ q : Q, ∃! abc : A × A × A, mk (C abc.1 + T * C abc.2.1 + T ^ 2 * C abc.2.2) = q := by
  dsimp only
  exact quotient_unique_triples _ (CentralMonicDivision (R := R) (H := H)).2.2.2.2.2.2

#print axioms presentationQuotientUniqueTriples
