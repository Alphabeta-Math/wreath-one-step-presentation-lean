import WreathPresentation.RootSwapOrbitSum

/- Alphabeta-Math, wreath-mixed-hom-lean, Apache-2.0.
Pinned source excerpt at bfb1560237b2512129b132ba1d547ec4d5765da7.
https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/compat/native4.36/StandaloneWreathMixedHom.lean#L3689-L3698
-/
noncomputable section
namespace WreathCubic
abbrev C2 := Multiplicative (ZMod 2)
def z : C2 := Multiplicative.ofAdd 1
lemma zz : z*z=1 := by decide
lemma zi : z⁻¹=z := by decide
lemma zn : z≠1 := by decide
lemma c2_cases (q : C2) : q=1 ∨ q=z := by
  have hv : (Multiplicative.toAdd q).val < 2 := (Multiplicative.toAdd q).val_lt
  have h : (Multiplicative.toAdd q).val=0 ∨ (Multiplicative.toAdd q).val=1 := by omega
  rcases h with h | h
  · left
    change Multiplicative.toAdd q = 0
    apply ZMod.val_injective 2
    simpa using h
  · right
    change Multiplicative.toAdd q = 1
    apply ZMod.val_injective 2
    simpa [ZMod.val_one_eq_one_mod] using h

variable {H : Type*} [Group H]
variable {k : Type*} [CommSemiring k]
abbrev W (H : Type*) [Group H] := RegularWreathProduct H C2
end WreathCubic

namespace WreathPartialOrbits
open WreathCubic
variable {H : Type*} [Group H]
def coord (a b : H) (e : C2) : W H := ⟨fun q => if q=1 then a else b,e⟩
end WreathPartialOrbits

namespace WreathConjugacy
open WreathCubic WreathPartialOrbits
variable {H : Type*} [Group H]
lemma even_odd (x y a b : H) :
    coord x y 1*coord a b z*(coord x y 1)⁻¹=coord (x*a*y⁻¹) (y*b*x⁻¹) z := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn,zi,zz]
  · simp [coord]
lemma odd_odd (x y a b : H) :
    coord x y z*coord a b z*(coord x y z)⁻¹=coord (x*b*y⁻¹) (y*a*x⁻¹) z := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn,zi,zz]
  · simp [coord,zz,zi]
end WreathConjugacy

theorem checkedSummandLabels {R H : Type*} [CommRing R] [Nontrivial R] [Group H]
    [Fintype H] : RootSwapOrbitSum (R := R) (H := H) =
      ∑ x : H, MonoidAlgebra.of R _ ((BinaryWreathCoordinates (H := H)).1 (x, x⁻¹, 1)) :=
  rfl

theorem checkedExternalConnection : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let basis := _root_.MonoidAlgebra.of R G
  let summand := fun x : H => basis (coord (x, x⁻¹, 1))
  let swap := coord (1, 1, 1)
  (∀ a b x : H,
    let even := coord (a, b, 0)
    basis even * summand x * basis even⁻¹ = summand (a * x * b⁻¹)) ∧
  (∀ x : H, basis swap * summand x * basis swap⁻¹ = summand x⁻¹)
) :=
by
  intro R H _ _ _ _ _
  let basis := MonoidAlgebra.of R (WreathCubic.W H)
  let coord := WreathPartialOrbits.coord (H := H)
  let z := WreathCubic.z
  constructor
  · intro a b x
    change basis (coord a b 1) * basis (coord x x⁻¹ z) * basis ((coord a b 1)⁻¹) =
      basis (coord (a * x * b⁻¹) ((a * x * b⁻¹)⁻¹) z)
    simpa only [map_mul, mul_inv_rev, inv_inv, mul_assoc] using
      congrArg basis (WreathConjugacy.even_odd a b x x⁻¹)
  · intro x
    change basis (coord 1 1 z) * basis (coord x x⁻¹ z) * basis ((coord 1 1 z)⁻¹) =
      basis (coord x⁻¹ (x⁻¹)⁻¹ z)
    simpa only [map_mul, one_mul, inv_one, mul_one, inv_inv] using
      congrArg basis (WreathConjugacy.odd_odd 1 1 x x⁻¹)

#print axioms checkedExternalConnection
#print axioms checkedSummandLabels
