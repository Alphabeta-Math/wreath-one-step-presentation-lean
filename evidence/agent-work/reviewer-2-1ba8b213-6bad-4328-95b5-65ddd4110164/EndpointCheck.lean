import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Algebra.Ring.Subring.Basic

noncomputable def WreathCommutatorSum : ∀ (R : Type*) (H : Type*) [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H], MonoidAlgebra R H :=
  fun R H [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] => Finset.sum (Finset.univ : Finset H) (fun u => Finset.sum (Finset.univ : Finset H) (fun v => MonoidAlgebra.single (v⁻¹ * u⁻¹ * v * u) (1 : R)))

section
variable (CentralMonicDivision :
  ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
      [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
    let A := _root_.MonoidAlgebra R H
    let T : _root_.Polynomial A := _root_.Polynomial.X
    let f : _root_.Polynomial A := T ^ 3 - _root_.Polynomial.C (_root_.WreathCommutatorSum R H) * T
    let I : _root_.TwoSidedIdeal (_root_.Polynomial A) :=
      _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
    T ∈ _root_.Subring.center (_root_.Polynomial A) ∧
    _root_.Polynomial.Monic f ∧
    _root_.Polynomial.degree f = 3 ∧
    f ∈ _root_.Subring.center (_root_.Polynomial A) ∧
    (∀ p : _root_.Polynomial A,
      (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = q * f) ∧
      (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = f * q)) ∧
    (∀ p : _root_.Polynomial A, p ∈ I → p ≠ 0 → 3 ≤ _root_.Polynomial.degree p) ∧
    (∀ p : _root_.Polynomial A,
      ∃! r : _root_.Polynomial A, _root_.Polynomial.degree r < 3 ∧ p - r ∈ I))
#check CentralMonicDivision
end
