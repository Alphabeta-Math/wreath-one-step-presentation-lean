import Mathlib.Basic.Complex.Basic
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.BinaryWreathTower
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

-- The tower is definitionally the Mathlib iteration. Reuse its instances
-- directly across that alias to avoid malformed auxiliary instance declarations
-- from wrapping inferInstanceAs over dependent local lets in Lean 4.36.0-rc2.
set_option backward.inferInstanceAs.wrap false

namespace FreeRootSwapOrbitProof

local notation "Parity" => Multiplicative (ZMod 2)
local notation "W" => fun H : Type _ => RegularWreathProduct H Parity

variable {H : Type*} [Group H]

private noncomputable abbrev coord (H : Type*) [Group H] :=
  (BinaryWreathCoordinates (H := H)).1

private theorem even_mul (p q a b : H) (e : ZMod 2) :
    coord H (p, q, 0) * coord H (a, b, e) = coord H (p * a, q * b, e) :=
  (BinaryWreathCoordinates (H := H)).2.1 p q a b e
private theorem coord_one : coord H (1, 1, 0) = 1 := by
  apply RegularWreathProduct.ext
  · funext q
    change (if q = 1 then (1 : H) else 1) = 1
    split <;> rfl
  · rfl
private noncomputable def secondBranch : H →* W H where
  toFun h := coord H (1, h, 0)
  map_one' := coord_one
  map_mul' h k := by
    change coord H (1, h * k, 0) = coord H (1, h, 0) * coord H (1, k, 0)
    rw [even_mul, one_mul]

private noncomputable def inlineRightHom : H →* W H :=
  let right : H → W H := fun h => ⟨fun q => if q = 1 then 1 else h, 1⟩
  { toFun := right
    map_one' := by ext q <;> simp [right]
    map_mul' := by
      intro a b
      ext q <;> simp [right, RegularWreathProduct.mul_left]
      split <;> simp_all }

private theorem secondBranch_eq_inlineRightHom :
    secondBranch (H := H) = inlineRightHom (H := H) := rfl

private theorem generated_eq (R : Type*) [CommRing R] [Nontrivial R] [Fintype H] :
    WreathGeneratedAlgebra (R := R) (H := H) =
      Algebra.adjoin R
        (Set.range (MonoidAlgebra.mapDomainAlgHom R R (secondBranch (H := H))) ∪
          {RootSwapOrbitSum (R := R) (H := H)}) := rfl

example [Fintype H] : Finite H := inferInstance

private theorem adjoin_eq (R : Type*) [CommRing R] [Nontrivial R] [Fintype H]
    (S : Set H) (hS : Subgroup.closure S = ⊤) :
    Algebra.adjoin R
        ((fun h => MonoidAlgebra.single (secondBranch h) (1 : R)) '' S ∪
          {RootSwapOrbitSum (R := R) (H := H)}) =
      WreathGeneratedAlgebra (R := R) (H := H) := by
  let β := MonoidAlgebra.mapDomainAlgHom R R (secondBranch (H := H))
  let f := (MonoidAlgebra.of R (W H)).comp secondBranch
  let z := RootSwapOrbitSum (R := R) (H := H)
  let D := Algebra.adjoin R (f '' S ∪ {z})
  have hβ (h : H) : β (MonoidAlgebra.of R H h) = f h := by
    simp [β, f, MonoidAlgebra.of]
  have hclosure : Submonoid.closure S = ⊤ := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, hS]
    rfl
  have hf (h : H) : f h ∈ D := by
    have hle : Submonoid.closure S ≤ D.toSubmonoid.comap f := by
      apply Submonoid.closure_le.mpr
      intro x hx
      exact Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
    exact hle (hclosure.symm ▸ Submonoid.mem_top h)
  change D = Algebra.adjoin R (Set.range β ∪ {z})
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ (⟨h, _, rfl⟩ | hz)
    · exact Algebra.subset_adjoin (Or.inl ⟨MonoidAlgebra.of R H h, hβ h⟩)
    · exact Algebra.subset_adjoin (Or.inr hz)
  · apply Algebra.adjoin_le
    rintro _ (⟨a, rfl⟩ | hz)
    · induction a using MonoidAlgebra.induction_on with
      | of h => exact hβ h ▸ hf h
      | add a b ha hb =>
        rw [map_add]
        exact D.add_mem ha hb
      | smul r a ha =>
        rw [map_smul]
        exact D.smul_mem ha r
    · exact Algebra.subset_adjoin (Or.inr hz)

private theorem tower_adjoin_connection (n : Nat) :
    let H := BinaryWreathTower n
    letI : Group H := inferInstanceAs (Group (IteratedWreathProduct Parity n))
    letI : Finite H := inferInstanceAs (Finite (IteratedWreathProduct Parity n))
    letI : Fintype H := Fintype.ofFinite H
    ∀ (S : Set H), Subgroup.closure S = ⊤ →
      Algebra.adjoin Complex
        ((fun h => MonoidAlgebra.single ((BinaryWreathCoordinates (H := H)).1 (1, h, 0))
          (1 : Complex)) '' S ∪ {RootSwapOrbitSum (R := Complex) (H := H)}) =
        WreathGeneratedAlgebra (R := Complex) (H := H) := by
  intro H S hS
  let _ : Group H := inferInstanceAs (Group (IteratedWreathProduct Parity n))
  let _ : Finite H := inferInstanceAs (Finite (IteratedWreathProduct Parity n))
  let _ : Fintype H := Fintype.ofFinite H
  exact adjoin_eq Complex S hS

#print axioms secondBranch_eq_inlineRightHom
#print axioms generated_eq
#print axioms adjoin_eq
#print axioms tower_adjoin_connection
end FreeRootSwapOrbitProof
