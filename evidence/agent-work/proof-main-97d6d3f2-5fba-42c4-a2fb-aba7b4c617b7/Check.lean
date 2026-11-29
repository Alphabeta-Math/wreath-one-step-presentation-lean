import Mathlib.Algebra.MonoidAlgebra.Defs
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

/-
Ian Xiao, "A one-step wreath algebra: integral presentation and modular
kernel", §1, p. 1 defines z by its group-basis sum. Step 1 of the numbered
source notes identifies its labels via first-branch conjugation of the swap.
Here the reviewed coordinate equivalence supplies those labels directly.
Its injectivity ensures each label occurs once, since the first coordinate
is x. Fintype H supplies the finite index set and each coefficient is 1 in R.
The same sum applies to the trivial-group boundary.

Checked comparison: WreathCubic.T is definitionally equal to this sum
in the isolated native4.36 source slice, by rfl under the reviewed
hypotheses. The definition depends on BinaryWreathCoordinates.
The comparison source is Apache-2.0 at bfb1560237b2512129b132ba1d547ec4d5765da7.
https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/compat/native4.36/StandaloneWreathMixedHom.lean#L2240-L2242

Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17 claims that the right-branch
group and the swap orbit sum span D, and gives a tensor decomposition
of the induction endomorphism algebra. At H = C₂ = {1,a}, with swap t,
z = t + (a,a)t and z² = 2(1 + (a,a)) in the complex group algebra.
The support of z² includes the even element (a,a), outside that span.
First-branch conjugation has four singleton even orbits and two odd
orbits. The generated algebra contains all six orbit sums, using
the right-branch elements, z and z² and their right translates.
Thus the endomorphism algebra has dimension six and the displayed
tensor product would have dimension twelve. This definition uses the
orbit sum appearing in the actual generated-subalgebra question.
-/

noncomputable def RootSwapOrbitSum : (∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H],
  MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2)))) :=
(fun {R H} [CommRing R] [Nontrivial R] [Group H] [Fintype H] =>
  Finset.sum Finset.univ fun x : H =>
    MonoidAlgebra.single
      ((_root_.BinaryWreathCoordinates (H := H)).1 (x, x⁻¹, (1 : ZMod 2))) (1 : R))

#print axioms RootSwapOrbitSum

-- Isolated comparison with the exact pinned source definitions.
-- Apache-2.0, Alphabeta-Math/wreath-mixed-hom-lean at bfb1560237b2512129b132ba1d547ec4d5765da7
noncomputable section
namespace WreathCubic
abbrev C2 := Multiplicative (ZMod 2)
def z : C2 := Multiplicative.ofAdd 1
variable {H : Type*} [Group H]
variable {k : Type*} [CommSemiring k]
abbrev W (H : Type*) [Group H] := RegularWreathProduct H C2
def term (h : H) : W H := ⟨fun q => if q=1 then h else h⁻¹,z⟩
variable [Fintype H]
abbrev R := MonoidAlgebra k (W H)
def T : R (k:=k) (H:=H) := ∑ h : H, MonoidAlgebra.single (term h) 1
end WreathCubic

theorem rootSwapOrbitSum_eq_pinned_T {R H : Type*} [CommRing R] [Nontrivial R]
    [Group H] [Fintype H] :
    RootSwapOrbitSum (R := R) (H := H) = WreathCubic.T (k := R) (H := H) := rfl

#print axioms rootSwapOrbitSum_eq_pinned_T
