import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.RingTheory.TwoSidedIdeal.Operations

universe u

noncomputable section

-- Exact right-branch declarations from the pinned mixed-Hom source.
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

-- Registered prerequisite translations, whose compiled objects are unavailable.
def BinaryWreathCoordinates : ({H : Type u} → [Group H] →
  { coords : (H × H × ZMod 2) ≃ RegularWreathProduct H (Multiplicative (ZMod 2)) //
    (∀ (p q a b : H) (δ : ZMod 2),
      coords (p, q, 0) * coords (a, b, δ) = coords (p * a, q * b, δ)) ∧
    (∀ (p q a b : H) (δ : ZMod 2),
      coords (p, q, 1) * coords (a, b, δ) = coords (p * b, q * a, 1 + δ)) }) :=
fun {H} [Group H] =>
  let swap : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have swap_ne_one : swap ≠ 1 := by decide
  have index_cases : ∀ k : Multiplicative (ZMod 2), k = 1 ∨ k = swap := by decide
  have swap_inv : swap⁻¹ = swap := by decide
  have swap_mul_swap : swap * swap = 1 := by decide
  let coords : (H × H × ZMod 2) ≃ RegularWreathProduct H (Multiplicative (ZMod 2)) :=
    { toFun := fun (p, q, e) => ⟨fun k => if k = 1 then p else q, Multiplicative.ofAdd e⟩
      invFun := fun g => (g.left 1, g.left swap, Multiplicative.toAdd g.right)
      left_inv := by
        rintro ⟨p, q, e⟩
        simp [swap_ne_one]
      right_inv := by
        intro g
        apply RegularWreathProduct.ext
        · funext k
          rcases index_cases k with rfl | rfl <;> simp [swap_ne_one]
        · rfl }
  ⟨coords,
    show
      (∀ (p q a b : H) (δ : ZMod 2),
        coords (p, q, 0) * coords (a, b, δ) = coords (p * a, q * b, δ)) ∧
      (∀ (p q a b : H) (δ : ZMod 2),
        coords (p, q, 1) * coords (a, b, δ) = coords (p * b, q * a, 1 + δ))
    from by
      constructor
      · intro p q a b δ
        apply RegularWreathProduct.ext
        · funext k
          change (if k = 1 then p else q) * (if 1⁻¹ * k = 1 then a else b) =
            (if k = 1 then p * a else q * b)
          by_cases h : k = 1 <;> simp [h]
        · exact congrArg Multiplicative.ofAdd (zero_add δ)
      · intro p q a b δ
        apply RegularWreathProduct.ext
        · funext k
          change (if k = 1 then p else q) * (if swap⁻¹ * k = 1 then a else b) =
            (if k = 1 then p * b else q * a)
          rcases index_cases k with rfl | rfl <;> simp [swap_inv, swap_mul_swap, swap_ne_one]
        · rfl⟩

def RootSwapOrbitSum : (∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H],
  MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2)))) :=
fun {R H} [CommRing R] [Nontrivial R] [Group H] [Fintype H] =>
  Finset.sum Finset.univ fun x : H =>
    MonoidAlgebra.single
      ((_root_.BinaryWreathCoordinates (H := H)).1 (x, x⁻¹, (1 : ZMod 2))) (1 : R)

def WreathCommutatorSum : (∀ (R : Type*) (H : Type*) [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H], MonoidAlgebra R H) :=
fun R H [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] => Finset.sum (Finset.univ : Finset H) (fun u => Finset.sum (Finset.univ : Finset H) (fun v => MonoidAlgebra.single (v⁻¹ * u⁻¹ * v * u) (1 : R)))

def CentralPolynomialEvaluation : Prop :=
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let beta : _root_.AlgHom R A B := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega := _root_.WreathCommutatorSum R H
  let T : _root_.Polynomial A := _root_.Polynomial.X
  let f : _root_.Polynomial A := T ^ 3 - _root_.Polynomial.C omega * T
  let I : _root_.TwoSidedIdeal (_root_.Polynomial A) :=
    _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  T ∈ _root_.Subring.center (_root_.Polynomial A) ∧
  (∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
    let E : _root_.RingHom (_root_.Polynomial A) B :=
      _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
    E T = z ∧ ∀ a : A, E (_root_.Polynomial.C a) = beta a) ∧
  _root_.Polynomial.Monic f ∧
  f ∈ _root_.Subring.center (_root_.Polynomial A) ∧
  (∀ p : _root_.Polynomial A,
    (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = q * f) ∧
    (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = f * q))

example {R H : Type*} [CommRing R] [Group H] (h : H) (r : R) :
    WreathCubic.rightAlg (MonoidAlgebra.single h r) =
      MonoidAlgebra.single ((BinaryWreathCoordinates (H := H)).1 (1, h, 0)) r := by
  rw [WreathCubic.rightAlg_single]
  rfl
