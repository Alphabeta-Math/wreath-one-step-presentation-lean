import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.SetTheory.Cardinal.NatCard

noncomputable def checkedEndpoint :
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

#print axioms checkedEndpoint
