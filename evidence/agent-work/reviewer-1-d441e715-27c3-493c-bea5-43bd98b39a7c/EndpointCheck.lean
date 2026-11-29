import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable def BinaryWreathCoordinates : ({H : Type u} → [Group H] →
  { coords : (H × H × ZMod 2) ≃ RegularWreathProduct H (Multiplicative (ZMod 2)) //
    (∀ (p q a b : H) (δ : ZMod 2),
      coords (p, q, 0) * coords (a, b, δ) = coords (p * a, q * b, δ)) ∧
    (∀ (p q a b : H) (δ : ZMod 2),
      coords (p, q, 1) * coords (a, b, δ) = coords (p * b, q * a, 1 + δ)) }) :=
(fun {H} [Group H] =>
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
        · rfl⟩)

noncomputable def RootSwapOrbitSum : (∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H],
  MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2)))) :=
(fun {R H} [CommRing R] [Nontrivial R] [Group H] [Fintype H] =>
  Finset.sum Finset.univ fun x : H =>
    MonoidAlgebra.single
      ((_root_.BinaryWreathCoordinates (H := H)).1 (x, x⁻¹, (1 : ZMod 2))) (1 : R))

noncomputable def WreathGeneratedAlgebra : (∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R] [_root_.Group H] [_root_.Fintype H],
  _root_.Subalgebra R
    (_root_.MonoidAlgebra R (_root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))))) :=
(fun {R H} [_root_.CommRing R] [_root_.Nontrivial R] [_root_.Group H] [_root_.Fintype H] =>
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
    (_root_.Set.range (⇑β) ∪ {_root_.RootSwapOrbitSum (R := R) (H := H)}))

noncomputable def BinaryWreathTower : (Nat → Type) :=
(IteratedWreathProduct (Multiplicative (ZMod 2)))

def EndpointType : Prop :=
(∀ {R : Type*} [_root_.CommRing R] [_root_.Nontrivial R],
  (∀ {H : Type*} [_root_.Group H] [_root_.Fintype H] [_root_.Subsingleton H],
    let s := _root_.Multiplicative.ofAdd (1 : _root_.ZMod 2)
    let z := _root_.RootSwapOrbitSum (R := R) (H := H)
    let D := _root_.WreathGeneratedAlgebra (R := R) (H := H)
    let I := _root_.Ideal.span
      {((_root_.Polynomial.X : _root_.Polynomial R) ^ 2 - 1)}
    z = _root_.MonoidAlgebra.single (_root_.RegularWreathProduct.inl s) (1 : R) ∧
    D = ⊤ ∧
    (∃ (e : ↥D ≃ₐ[R] _root_.MonoidAlgebra R (_root_.Multiplicative (_root_.ZMod 2)))
        (q : (_root_.Polynomial R ⧸ I) ≃ₐ[R] ↥D),
      (∀ d : ↥D, e d = _root_.MonoidAlgebra.mapDomainAlgHom R R
        _root_.RegularWreathProduct.rightHom d.val) ∧
      (q (_root_.Ideal.Quotient.mk I _root_.Polynomial.X)).val = z) ∧
    (∃ b : _root_.Module.Basis (_root_.Fin 2) R ↥D, (b 0).val = 1 ∧ (b 1).val = z)) ∧
  (letI : _root_.Group (_root_.BinaryWreathTower 0) :=
      _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct
        (_root_.Multiplicative (_root_.ZMod 2)) 0));
    letI : _root_.Fintype (_root_.BinaryWreathTower 0) :=
      _root_.inferInstanceAs (_root_.Fintype _root_.PUnit);
    _root_.Module.finrank R
      ↥(_root_.WreathGeneratedAlgebra (R := R) (H := _root_.BinaryWreathTower 0)) = 2))

#check EndpointType
