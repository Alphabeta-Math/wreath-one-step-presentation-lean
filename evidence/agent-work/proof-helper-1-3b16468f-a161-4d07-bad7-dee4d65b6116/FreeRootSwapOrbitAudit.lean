import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.BinaryWreathTower
import Mathlib.Basic.Complex.Basic

noncomputable section

namespace FreeRootSwapOrbitAudit

private abbrev W (H : Type*) [Group H] :=
  RegularWreathProduct H (Multiplicative (ZMod 2))

variable {H : Type*} [Group H]

private abbrev coord := (BinaryWreathCoordinates (H := H)).1
private abbrev left (h : H) : W H := coord (h, 1, 0)
private abbrev right (h : H) : W H := coord (1, h, 0)
private abbrev swap : W H := coord (1, 1, 1)

private theorem even_mul (p q a b : H) (e : ZMod 2) :
    coord (p, q, 0) * coord (a, b, e) = coord (p * a, q * b, e) :=
  (BinaryWreathCoordinates (H := H)).2.1 p q a b e

private theorem odd_mul (p q a b : H) (e : ZMod 2) :
    coord (p, q, 1) * coord (a, b, e) = coord (p * b, q * a, 1 + e) :=
  (BinaryWreathCoordinates (H := H)).2.2 p q a b e

private theorem coord_one : coord ((1 : H), 1, 0) = (1 : W H) := by
  let c : W H := coord ((1 : H), 1, 0)
  have hc : c * c = c := by
    simpa only [one_mul] using (even_mul (1 : H) 1 1 1 0)
  exact mul_left_cancel (hc.trans (mul_one c).symm)

private theorem left_inv (h : H) : (left h)⁻¹ = left (h⁻¹) := by
  symm
  apply eq_inv_of_mul_eq_one_right
  change coord (h, 1, 0) * coord (h⁻¹, 1, 0) = 1
  simpa only [mul_inv_cancel, one_mul, coord_one] using (even_mul h 1 h⁻¹ 1 0)

private abbrev orbitMap (h : H) : W H := left h * swap * (left h)⁻¹

private theorem conjugateSwap_eq (h : H) : orbitMap h = coord (h, h⁻¹, 1) := by
  change coord (h, 1, 0) * coord (1, 1, 1) * (left h)⁻¹ = coord (h, h⁻¹, 1)
  rw [left_inv, even_mul, mul_one, one_mul]
  change coord (h, 1, 1) * coord (h⁻¹, 1, 0) = coord (h, h⁻¹, 1)
  rw [odd_mul, mul_one, one_mul, add_zero]

private theorem orbitMap_injective : Function.Injective (orbitMap (H := H)) := by
  intro h k eq
  rw [conjugateSwap_eq, conjugateSwap_eq] at eq
  exact congrArg Prod.fst ((coord (H := H)).injective eq)

private theorem conjugateSwap_stabilizer (h : H) : orbitMap h = swap ↔ h = 1 := by
  have hOne : orbitMap (1 : H) = swap := by
    simpa only [inv_one] using conjugateSwap_eq (1 : H)
  rw [← hOne]
  exact orbitMap_injective.eq_iff

private theorem first_second_commute (h k : H) : Commute (left h) (right k) := by
  change coord (h, 1, 0) * coord (1, k, 0) =
    coord (1, k, 0) * coord (h, 1, 0)
  simp only [even_mul, mul_one, one_mul]

private theorem orbit_sum {R : Type*} [CommRing R] [Nontrivial R] [Fintype H] :
    Finset.sum (@Finset.image H (W H) (Classical.decEq (W H)) orbitMap Finset.univ)
        (fun g => MonoidAlgebra.single g (1 : R)) =
      RootSwapOrbitSum (R := R) (H := H) := by
  classical
  rw [Finset.sum_image orbitMap_injective.injOn]
  unfold RootSwapOrbitSum
  simp only [conjugateSwap_eq]

theorem endpointFirst : (∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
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
  (∀ h k : H, _root_.Commute (left h) (right k))) := by
  intro R H _ _ _ _ _
  exact ⟨conjugateSwap_eq, conjugateSwap_stabilizer, orbit_sum, first_second_commute⟩

#print axioms endpointFirst

theorem endpointTowerSum : (∀ n : _root_.Nat, 1 ≤ n →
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
  sourceSum = _root_.RootSwapOrbitSum (R := _root_.Complex) (H := H)) := by
  intro n _
  exact @orbit_sum (IteratedWreathProduct (Multiplicative (ZMod 2)) n)
    inferInstance Complex inferInstance inferInstance (Fintype.ofFinite _)

#print axioms endpointTowerSum

end FreeRootSwapOrbitAudit
