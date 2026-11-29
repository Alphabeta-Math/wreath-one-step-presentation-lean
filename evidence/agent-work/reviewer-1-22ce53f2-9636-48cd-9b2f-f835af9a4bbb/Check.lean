import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations

universe u
noncomputable section

namespace WreathCubic
abbrev C2 := Multiplicative (ZMod 2)
variable {H : Type*} [Group H]
variable {k : Type*} [CommSemiring k]
abbrev W (H : Type*) [Group H] := RegularWreathProduct H C2
def right (h : H) : W H := ⟨fun q => if q=1 then 1 else h,1⟩
def comm (u v : H) : H := u*v*u⁻¹*v⁻¹

def rightHom : H →* W H where
  toFun := right
  map_one' := by ext q <;> simp [right]
  map_mul' a b := by
    ext q <;> simp [right,RegularWreathProduct.mul_left]
    split <;> simp_all

def rightAlg : MonoidAlgebra k H →ₐ[k] MonoidAlgebra k (W H) :=
  MonoidAlgebra.mapDomainAlgHom k k rightHom

end WreathCubic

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

def WreathConjugacyClassSum : (∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
    (ConjClasses H → MonoidAlgebra R H) × (H → ConjClasses H) × (H → Nat)) :=
fun {R H} _ _ _ _ _ => by
    classical
    exact
      (fun C => Finset.sum
        (Finset.filter (fun h : H => h ∈ ConjClasses.carrier C) Finset.univ)
        (fun h => MonoidAlgebra.single h (1 : R)),
       ConjClasses.mk,
       fun h => Nat.card ↥(Subgroup.centralizer (Set.singleton h)))

def WreathGeneratedAlgebra : (∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R] [_root_.Group H] [_root_.Fintype H],
  _root_.Subalgebra R
    (_root_.MonoidAlgebra R (_root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))))) :=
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

def PresentationAndExactModularObstruction : Prop :=
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let beta : _root_.AlgHom R A B := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega : A := _root_.WreathCommutatorSum R H
  let D := _root_.WreathGeneratedAlgebra (R := R) (H := H)
  let N : R := (_root_.Fintype.card H : R)
  let regular := ∀ r : R, N * r = 0 → r = 0
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let P := _root_.Polynomial A
  let C : _root_.RingHom A P := _root_.Polynomial.C
  let T : P := _root_.Polynomial.X
  let f : P := T ^ 3 - C omega * T
  let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
  let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
  ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
    let E : _root_.RingHom P B :=
      _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
    ∃ Ebar : _root_.RingHom Q D,
      (∀ p : P, (Ebar (mk p) : B) = E p) ∧
      _root_.Function.Surjective Ebar ∧
      (∀ q : Q, ∃! abc : A × A × A,
        mk (C abc.1 + T * C abc.2.1 + T ^ 2 * C abc.2.2) = q) ∧
      (∀ q : Q, q ∈ _root_.TwoSidedIdeal.ker Ebar ↔
        ∃ c : A, q = mk ((T ^ 2 - C (_root_.Algebra.algebraMap R A N)) * C c) ∧
          ∀ h : H, h ≠ 1 →
            (classData.2.2 h : R) • (classData.1 (classData.2.1 h⁻¹) * c) = 0) ∧
      ((∃ e : _root_.RingEquiv Q D, _root_.RingEquiv.toRingHom e = Ebar) ↔ regular) ∧
      (_root_.TwoSidedIdeal.ker E = I ↔ regular) ∧
      (regular →
        let betaD : _root_.RingHom A D :=
          _root_.RingHom.comp Ebar (_root_.RingHom.comp mk C)
        let zD : D := Ebar (mk T)
        letI : _root_.Module A D := _root_.Module.compHom D betaD
        letI : _root_.Module (_root_.MulOpposite A) D :=
          _root_.Module.compHom D (_root_.RingHom.op betaD)
        (∃ leftBasis : _root_.Module.Basis (_root_.Fin 3) A D,
          ∃ rightBasis : _root_.Module.Basis (_root_.Fin 3) (_root_.MulOpposite A) D,
            ∀ i : _root_.Fin 3,
              leftBasis i = zD ^ i.val ∧ rightBasis i = zD ^ i.val) ∧
        _root_.Module.Free R D ∧ _root_.Module.finrank R D = 3 * _root_.Fintype.card H)

example {A S : Type*} [Ring A] [Ring S] (betaD : A →+* S) :
    (letI : Module A S := Module.compHom S betaD
     ∀ (a : A) (d : S), a • d = betaD a * d) ∧
    (letI : Module (MulOpposite A) S := Module.compHom S (RingHom.op betaD)
     ∀ (a : A) (d : S), MulOpposite.op a • d = d * betaD a) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

example {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] :
    WreathGeneratedAlgebra (R := R) (H := H) =
      Algebra.adjoin R
        (Set.range (WreathCubic.rightAlg (k := R) (H := H)) ∪
          {RootSwapOrbitSum (R := R) (H := H)}) :=
  rfl
