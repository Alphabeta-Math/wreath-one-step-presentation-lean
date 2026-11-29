import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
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

def CheckedEndpoint : Prop :=
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let N : R := (_root_.Fintype.card H : R)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  (∀ r : R, N * r = 0 → r = 0) →
    ∀ c : _root_.MonoidAlgebra R H,
      (∀ h : H, h ≠ 1 →
        (centralizerOrder h : R) • (classSum (classOf h⁻¹) * c) = 0) →
      c = 0

example {R H : Type*} [CommRing R] [Group H]
    (r : R) (a : MonoidAlgebra R H) :
    r • a = algebraMap R (MonoidAlgebra R H) r * a :=
  Algebra.smul_def r a

#check CheckedEndpoint
#print WreathConjugacyClassSum
