import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.NatCard

noncomputable def WreathConjugacyClassSum :
  ∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
    (ConjClasses H → MonoidAlgebra R H) × (H → ConjClasses H) × (H → Nat) :=
  fun {R H} _ _ _ _ _ => by
    classical
    exact
      (fun C => Finset.sum
        (Finset.filter (fun h : H => h ∈ ConjClasses.carrier C) Finset.univ)
        (fun h => MonoidAlgebra.single h (1 : R)),
       ConjClasses.mk,
       fun h => Nat.card ↥(Subgroup.centralizer (Set.singleton h)))

axiom InverseClassSumProduct :
  ∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
  let classData := WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  ∀ (h : H), h ≠ 1 →
    let C := classOf h
    let product := classSum C * classSum (classOf h⁻¹)
    let size : R := (Nat.card ↥(ConjClasses.carrier C) : R)
    product ∈ Subring.center (MonoidAlgebra R H) ∧
      product.coeff 1 = size ∧
      (∀ x y : H, classOf x = classOf y → product.coeff x = product.coeff y) ∧
      ∃ weights : {D : ConjClasses H // D ≠ classOf 1} →₀ R,
        product = size • MonoidAlgebra.single (1 : H) (1 : R) +
          Finsupp.linearCombination R
            (fun D : {D : ConjClasses H // D ≠ classOf 1} => classSum D.val) weights

#check InverseClassSumProduct
