import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.SetTheory.Cardinal.NatCard

universe u

-- Exact relevant declaration bodies from the pinned mixed-Hom export.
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

noncomputable def WreathCommutatorSum : (∀ (R : Type*) (H : Type*) [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H], MonoidAlgebra R H) :=
(fun R H [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] => Finset.sum (Finset.univ : Finset H) (fun u => Finset.sum (Finset.univ : Finset H) (fun v => MonoidAlgebra.single (v⁻¹ * u⁻¹ * v * u) (1 : R))))

noncomputable def WreathNormalFormMap : (∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
  (MonoidAlgebra R H × MonoidAlgebra R H × MonoidAlgebra R H) →ₗ[R]
    MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2)))) :=
(fun {R H} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] =>
  let A := MonoidAlgebra R H
  let beta := AlgHom.toLinearMap (WreathCubic.rightAlg (k := R) (H := H))
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let tail := LinearMap.snd R A (A × A)
  let mulBeta := fun w => LinearMap.comp (LinearMap.mulLeft R w) beta
  LinearMap.comp beta (LinearMap.fst R A (A × A)) +
    LinearMap.comp (mulBeta z) (LinearMap.comp (LinearMap.fst R A A) tail) +
    LinearMap.comp (mulBeta (z ^ 2)) (LinearMap.comp (LinearMap.snd R A A) tail))

noncomputable def WreathConjugacyClassSum : (∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
    (ConjClasses H → MonoidAlgebra R H) × (H → ConjClasses H) × (H → Nat)) :=
(fun {R H} _ _ _ _ _ => by
    classical
    exact
      (fun C => Finset.sum
        (Finset.filter (fun h : H => h ∈ ConjClasses.carrier C) Finset.univ)
        (fun h => MonoidAlgebra.single h (1 : R)),
       ConjClasses.mk,
       fun h => Nat.card ↥(Subgroup.centralizer (Set.singleton h))))

noncomputable def CentralityCubicRelationAndCoefficients : Prop :=
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  letI : _root_.DecidableEq H := _root_.Classical.decEq H
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let beta := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega := _root_.WreathCommutatorSum R H
  let psi := _root_.WreathNormalFormMap (R := R) (H := H)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  z ∈ _root_.Subring.center B ∧
  omega ∈ _root_.Subring.center A ∧
  z ^ 3 = beta omega * z ∧
  (∀ (a b c : A) (p q : H),
    _root_.MonoidAlgebra.coeff (psi (a, b, c)) (coord (p, q, 0)) =
      (if p = 1 then _root_.MonoidAlgebra.coeff a q else 0) +
        _root_.Finset.sum _root_.Finset.univ (fun x : H =>
          _root_.MonoidAlgebra.coeff c (x⁻¹ * p * x * q)) ∧
    _root_.MonoidAlgebra.coeff (psi (a, b, c)) (coord (p, q, 1)) =
      _root_.MonoidAlgebra.coeff b (q * p)) ∧
  (∀ (c : A) (p : H),
    let slice :=
      (_root_.Finset.sum _root_.Finset.univ (fun x : H =>
        _root_.MonoidAlgebra.single (x⁻¹ * p⁻¹ * x) (1 : R))) * c
    slice = ((centralizerOrder p : R) • classSum (classOf p⁻¹)) * c ∧
    ∀ q : H,
      _root_.MonoidAlgebra.coeff (z ^ 2 * beta c) (coord (p, q, 0)) =
        _root_.MonoidAlgebra.coeff slice q)


-- Only definitional connections used to read the endpoint.
example {R H : Type*} [CommRing R] [Nontrivial R] [Group H]
    [Fintype H] [Nontrivial H] (a b c : MonoidAlgebra R H) :
    WreathNormalFormMap (a,b,c) =
      WreathCubic.rightAlg a + RootSwapOrbitSum * WreathCubic.rightAlg b +
        RootSwapOrbitSum ^ 2 * WreathCubic.rightAlg c := rfl

example {H : Type*} [Group H] (h : H) :
    WreathCubic.right h = (BinaryWreathCoordinates (H := H)).1 (1,h,0) := rfl

example {R H : Type*} [CommRing R] [Nontrivial R] [Group H]
    [Fintype H] [Nontrivial H] (h : H) :
    (WreathConjugacyClassSum (R := R) (H := H)).2.2 h =
      Nat.card ↥(Subgroup.centralizer (Set.singleton h)) := rfl

#check CentralityCubicRelationAndCoefficients
