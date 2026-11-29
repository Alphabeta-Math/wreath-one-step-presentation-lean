import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct

set_option maxHeartbeats 2000000

/-
Ian Xiao, §2, p. 4, Corollary 5 and Im–Oğuz, arXiv:2106.07776v2, §§1–2:
the trivial starting group is represented by PUnit, and the cyclic group of
order two by Multiplicative (ZMod 2). Mathlib's IteratedWreathProduct reduces
definitionally to the base and successor types. Alphabeta Math's Step 4 in
sources/prior-art-and-kernel.md treats the trivial-group case separately.
Here that case determines A₀. The quadratic algebra presentation belongs
to the separate boundary endpoint.

Im–Oğuz §4.3, p. 17 claims that the right branch together with the swap orbit
sum spans D and that the endomorphism algebra decomposes as the center
tensored with D. At H = C₂ = {1,a}, the square of the orbit sum is
2(1 + (a,a)), outside the claimed span. The first-branch centralizer has
six orbit sums, all in the actual generated D, so the claimed tensor
product would have dimension twelve instead of six. The article uses
the generated subalgebra defined on that page. The tower definition uses
only the group recursion.
-/

noncomputable def BinaryWreathTower : (Nat → Type) :=
(IteratedWreathProduct (Multiplicative (ZMod 2)))
