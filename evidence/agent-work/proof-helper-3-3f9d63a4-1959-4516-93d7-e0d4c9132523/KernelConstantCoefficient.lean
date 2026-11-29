import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Polynomial.Coeff

private theorem kernel_constant_coefficient {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (N : R) (c : A) :
    (((Polynomial.X : Polynomial A) ^ 2 - Polynomial.C (algebraMap R A N)) *
      Polynomial.C c).coeff 0 = -(N • c) := by
  rw [sub_mul, ← map_mul, Polynomial.coeff_sub, Algebra.smul_def,
    (Polynomial.commute_X_pow (Polynomial.C c) 2).eq, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_zero]
  simp

#print axioms kernel_constant_coefficient
