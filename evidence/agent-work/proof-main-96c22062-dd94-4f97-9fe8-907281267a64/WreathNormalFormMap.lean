import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Prod
import WreathPresentation.RootSwapOrbitSum

set_option maxHeartbeats 2000000

/-
Exact declaration slice from Alphabeta-Math/wreath-mixed-hom-lean,
revision bfb1560237b2512129b132ba1d547ec4d5765da7, Apache-2.0.
Original source WreathProofs.WreathCubicRelation.
https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/compat/native4.36/StandaloneWreathMixedHom.lean#L2183-L2222
The isolated slice provides the shared WreathCubic names under the
native4.36 pins alongside the project's compiled coordinate and orbit sum
definitions. The full export embeds its own MackeyDiagrams declarations,
which would overlap the project's pinned diagram library.
-/
noncomputable section
namespace WreathCubic
abbrev C2 := Multiplicative (ZMod 2)
variable {H : Type*} [Group H]
variable {k : Type*} [CommSemiring k]
abbrev W (H : Type*) [Group H] := RegularWreathProduct H C2
def right (h : H) : W H := ⟨fun q => if q=1 then 1 else h,1⟩
def rightHom : H →* W H where
  toFun := right
  map_one' := by ext q <;> simp [right]
  map_mul' a b := by
    ext q <;> simp [right,RegularWreathProduct.mul_left]
    split <;> simp_all

def rightAlg : MonoidAlgebra k H →ₐ[k] MonoidAlgebra k (W H) :=
  MonoidAlgebra.mapDomainAlgHom k k rightHom

@[simp] lemma rightAlg_single (h : H) (r : k) :
    rightAlg (MonoidAlgebra.single h r) = MonoidAlgebra.single (right h) r := by
  simp [rightAlg,MonoidAlgebra.mapDomainAlgHom,rightHom]

end WreathCubic
end

/-
Ian Xiao, A one-step wreath algebra: integral presentation and modular
kernel, §1, p. 2 defines Ψ using the right branch and the root-swap sum.
Step 1 of the numbered Alphabeta Math source notes identifies the orbit
sum. The compiled RootSwapOrbitSum already uses those distinct
coordinates. The two indices of the wreath product's base function are
the identity and swap positions. Evaluating rightAlg_single
in these coordinates gives the basis element at (1,h;0). Its coefficient
hypothesis is CommSemiring, supplied by CommRing R.

Steps 3 and 4 use the three normal-form terms over ℂ. The reviewed value
implements their defining sum over any coefficient ring in §1. Right
association of the product lets fst, then fst and snd on the tail, select
a, b and c. The algebra map gives an R-linear map, and left multiplication
by each fixed power is R-linear through the R-algebra structure. The
application to (a,b,c) is definitionally β(a) + z β(b) + z² β(c).
This construction precedes the coefficient and uniqueness theorems.
Step 3's complex cancellation of |H| - 1 would fail over F₂ with H = C₃,
even though |H| is regular there. The definition requires no scalar
cancellation and uses the hypotheses of the reviewed endpoint.

Im–Oğuz, arXiv:2106.07776v2, §4.3 p. 17 calls the right-branch group
and z a spanning set and asserts a tensor factorization with the
first-branch center. At H = C₂ = {1,a} over ℂ, z = t + (a,a)t gives
z² = 2(1 + (a,a)), whose (a,a) coefficient lies outside that span.
The four even singleton orbits and two odd orbits exhaust the
first-branch conjugation orbits, so the induction endomorphism algebra
has dimension six. The right-branch elements and the right translates
of z and z² give six independent vectors in the generated algebra,
so the asserted tensor product with the two-dimensional center has
dimension twelve. The map here implements Xiao's ambient group-algebra
definition for the subsequent study of the actual generator algebra.
-/

noncomputable def WreathNormalFormMap : (
∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
  (MonoidAlgebra R H × MonoidAlgebra R H × MonoidAlgebra R H) →ₗ[R]
    MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2)))
) :=
(fun {R H} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] =>
  let A := MonoidAlgebra R H
  let beta := AlgHom.toLinearMap (WreathCubic.rightAlg (k := R) (H := H))
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let tail := LinearMap.snd R A (A × A)
  let mulBeta := fun w => LinearMap.comp (LinearMap.mulLeft R w) beta
  LinearMap.comp beta (LinearMap.fst R A (A × A)) +
    LinearMap.comp (mulBeta z) (LinearMap.comp (LinearMap.fst R A A) tail) +
    LinearMap.comp (mulBeta (z ^ 2)) (LinearMap.comp (LinearMap.snd R A A) tail))
