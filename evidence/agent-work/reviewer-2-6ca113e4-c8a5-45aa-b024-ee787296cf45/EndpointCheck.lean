import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs

noncomputable def WreathCommutatorSum :
    ∀ (R : Type*) (H : Type*) [CommRing R] [Nontrivial R] [Group H]
      [Fintype H] [Nontrivial H], MonoidAlgebra R H :=
  fun R H [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] =>
    Finset.sum (Finset.univ : Finset H) (fun u =>
      Finset.sum (Finset.univ : Finset H) (fun v =>
        MonoidAlgebra.single (v⁻¹ * u⁻¹ * v * u) (1 : R)))

#print axioms WreathCommutatorSum
