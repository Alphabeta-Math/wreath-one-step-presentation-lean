import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import WreathPresentation.RootSwapOrbitSum

set_option maxHeartbeats 2000000

/-
Ian Xiao, "A one-step wreath algebra: integral presentation and modular
kernel", §1, p. 2 defines D_R(H). Step 1 of the numbered Alphabeta Math
proof identifies the swap orbit sum by first-branch conjugation.
The compiled RootSwapOrbitSum supplies that sum over the finite index H
with coefficient 1 in R. Step 4 uses the generated algebra as the image
of evaluation. Here the definition constructs that subalgebra directly.
The range and polynomial presentation belong to the later endpoints.
The construction works over the reviewed nonzero commutative ring and
includes the trivial group used in §2, p. 4.

The group map h ↦ (1,h;0) is multiplicative because its identity top
coordinate fixes both branch indices in the wreath product law. The
coordinatewise proof splits on q = 1. MonoidAlgebra.mapDomainAlgHom extends
this group map over R, and Algebra.adjoin forms the least R-subalgebra
containing its image and the singleton swap sum.

The inline rightHom and β agree by definitional equality with the pinned
rightHom and rightAlg in a checked native4.36 slice (Apache-2.0).
https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/compat/native4.36/StandaloneWreathMixedHom.lean#L2204-L2218
The compiled definition uses the reviewed inline map and RootSwapOrbitSum.

Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17 asserts that the right-branch
elements and swap orbit sum span D, and that the induction endomorphism
algebra is the tensor product of D with the center of the lower group
algebra. For H = C₂ = {1,a} over ℂ, the swap t gives z = t + (a,a)t and
z² = 2(1 + (a,a)). The even term (a,a) lies outside the asserted span.
First-branch conjugation has four singleton even orbits and two odd
orbits. The right-branch elements, z, z², and their right translates
generate all six orbit sums, so D and the endomorphism algebra each have
dimension six. Since the center of ℂ[C₂] has dimension two, the asserted
tensor product has dimension twelve. The definition follows the concrete
generated-subalgebra description on the same page.
-/

noncomputable def WreathGeneratedAlgebra : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R] [_root_.Group H] [_root_.Fintype H],
  _root_.Subalgebra R
    (_root_.MonoidAlgebra R (_root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))))
) :=
(
fun {R H} [_root_.CommRing R] [_root_.Nontrivial R] [_root_.Group H] [_root_.Fintype H] =>
  let right : H → _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2)) :=
    fun h => ⟨fun q => if q = 1 then 1 else h, 1⟩
  let rightHom : H →* _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2)) :=
    { toFun := right
      map_one' := by ext q <;> simp [right]
      map_mul' := by
        intro a b
        ext q <;> simp [right, _root_.RegularWreathProduct.mul_left]
        split <;> simp_all }
  let β := _root_.MonoidAlgebra.mapDomainAlgHom R R rightHom
  _root_.Algebra.adjoin R
    (_root_.Set.range (⇑β) ∪ {_root_.RootSwapOrbitSum (R := R) (H := H)})
)

#print axioms WreathGeneratedAlgebra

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
end WreathCubic
end

example {H : Type*} [Group H] (h : H) :
    WreathCubic.right h = (BinaryWreathCoordinates (H := H)).1 (1, h, (0 : ZMod 2)) :=
  rfl

example {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] :
    WreathGeneratedAlgebra (R := R) (H := H) =
      Algebra.adjoin R (Set.range (⇑(WreathCubic.rightAlg (k := R) (H := H))) ∪
        {RootSwapOrbitSum (R := R) (H := H)}) :=
  rfl

noncomputable example {R : Type*} [CommRing R] [Nontrivial R] :
    Subalgebra R (MonoidAlgebra R (RegularWreathProduct PUnit (Multiplicative (ZMod 2)))) :=
  WreathGeneratedAlgebra (R := R) (H := PUnit)
