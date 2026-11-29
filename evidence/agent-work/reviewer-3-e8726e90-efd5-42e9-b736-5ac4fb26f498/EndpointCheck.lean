import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct

universe u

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

noncomputable def BinaryWreathTower : (Nat → Type) :=
(IteratedWreathProduct (Multiplicative (ZMod 2)))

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

noncomputable def FreeRootSwapOrbit : Prop :=
(∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let left := fun h : H => coord (h, 1, 0)
  let right := fun h : H => coord (1, h, 0)
  let swap := coord (1, 1, 1)
  let orbitMap := fun h : H => left h * swap * (left h)⁻¹
  let orbit := @_root_.Finset.image H G (_root_.Classical.decEq G)
    orbitMap _root_.Finset.univ
  (∀ h : H, orbitMap h = coord (h, h⁻¹, 1)) ∧
  (∀ h : H, orbitMap h = swap ↔ h = 1) ∧
  _root_.Finset.sum orbit (fun g => _root_.MonoidAlgebra.single g (1 : R)) =
    _root_.RootSwapOrbitSum (R := R) (H := H) ∧
  (∀ h k : H, _root_.Commute (left h) (right k))) ∧
(∀ n : _root_.Nat, 1 ≤ n →
  let H := _root_.BinaryWreathTower n
  let C₂ := _root_.Multiplicative (_root_.ZMod 2)
  letI : _root_.Group H := _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Finite H := _root_.inferInstanceAs (_root_.Finite (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Fintype H := _root_.Fintype.ofFinite H
  let G := _root_.RegularWreathProduct H C₂
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let left := fun h : H => coord (h, 1, 0)
  let right := fun h : H => coord (1, h, 0)
  let swap := coord (1, 1, 1)
  let towerGenerators : (m : _root_.Nat) → _root_.Set (_root_.BinaryWreathTower m) :=
    _root_.Nat.rec (motive := fun m => _root_.Set (_root_.BinaryWreathTower m))
      ∅ (fun m old =>
        letI : _root_.Group (_root_.BinaryWreathTower m) :=
          _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ m))
        let coords := (_root_.BinaryWreathCoordinates (H := _root_.BinaryWreathTower m)).1
        _root_.Set.image (fun h => coords (h, 1, 0)) old ∪ {coords (1, 1, 1)})
  let orbit := @_root_.Finset.image H G (_root_.Classical.decEq G)
    (fun h => left h * swap * (left h)⁻¹) _root_.Finset.univ
  let sourceSum := _root_.Finset.sum orbit (fun g => _root_.MonoidAlgebra.single g (1 : _root_.Complex))
  _root_.Finite H ∧ _root_.Nontrivial H ∧
  sourceSum = _root_.RootSwapOrbitSum (R := _root_.Complex) (H := H) ∧
  _root_.Algebra.adjoin _root_.Complex
    (_root_.Set.image (fun h => _root_.MonoidAlgebra.single (right h) (1 : _root_.Complex))
      (towerGenerators n) ∪ {sourceSum}) =
    _root_.WreathGeneratedAlgebra (R := _root_.Complex) (H := H))

#print axioms FreeRootSwapOrbit
