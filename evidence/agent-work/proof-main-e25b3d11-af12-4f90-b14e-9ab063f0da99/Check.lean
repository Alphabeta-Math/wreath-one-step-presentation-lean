import Mathlib.Algebra.MonoidAlgebra.Defs

set_option maxHeartbeats 2000000

/-
Xiao, §1, defines ω as the sum over all ordered pairs (u, v) in H.
Steps 1–2 of sources/prior-art-and-kernel.md use this same ordered word
v⁻¹ * u⁻¹ * v * u, with B its image under the right-branch embedding.
Here each pair contributes one basis element in R[H], including repeated
values of the word. Fintype H supplies both finite sums, and
MonoidAlgebra.single supplies the basis element with coefficient 1.

Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17, claims that the right-branch
group elements and the swap orbit sum span the generated algebra.
For H = C₂ = {1, a} over ℂ, z² = 2(1 + (a,a;0)) lies outside that span.
The same example gives a six-dimensional first-branch centralizer
and a twelve-dimensional proposed tensor product with Z(ℂ[C₂]).
The definition of ω uses only the ordered-pair sum in R[H].
-/

noncomputable def WreathCommutatorSum : (∀ (R : Type*) (H : Type*) [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H], MonoidAlgebra R H) :=
(fun R H [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] => Finset.sum (Finset.univ : Finset H) (fun u => Finset.sum (Finset.univ : Finset H) (fun v => MonoidAlgebra.single (v⁻¹ * u⁻¹ * v * u) (1 : R))))

#print axioms WreathCommutatorSum
