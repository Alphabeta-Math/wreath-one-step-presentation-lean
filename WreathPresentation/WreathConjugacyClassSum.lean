import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.SetTheory.Cardinal.NatCard

set_option maxHeartbeats 2000000

/-!
Ian Xiao, A one-step wreath algebra, §1, p. 2, before Lemma 1.
The three projections give the sum over the class carrier, the class of a
group element, and the cardinality of its singleton centralizer. Filtering
the finite universe includes each class member once. These are the class
sums and stabilizer orders used in the conjugation-fibre count and in
Alphabeta Math's Step 3 in sources/prior-art-and-kernel.md.

Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17, asserts a span by the right
branch and the swap orbit sum and a tensor decomposition of the endomorphism
algebra. At the C₂ level, with nonidentity element a and swap t, the square
of t + (a,a)t is 2(1 + (a,a)), outside the claimed span. The first-branch
centralizer over ℂ has six orbit sums, while the claimed tensor product
with the center of ℂ[C₂] has dimension twelve. The article uses the
generated-subalgebra definition from the same page. This definition of
class data uses only the group H and its group algebra.
-/

noncomputable def WreathConjugacyClassSum : (
∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
    (ConjClasses H → MonoidAlgebra R H) × (H → ConjClasses H) × (H → Nat)
) :=
(fun {R H} _ _ _ _ _ => by
    classical
    exact
      (fun C => Finset.sum
        (Finset.filter (fun h : H => h ∈ ConjClasses.carrier C) Finset.univ)
        (fun h => MonoidAlgebra.single h (1 : R)),
       ConjClasses.mk,
       fun h => Nat.card ↥(Subgroup.centralizer (Set.singleton h))))
