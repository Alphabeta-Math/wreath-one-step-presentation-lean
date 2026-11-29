import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.WreathNormalFormMap

namespace ExactNormalFormKernelConnection

variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H]

local notation "A" => MonoidAlgebra R H
local notation "B" => MonoidAlgebra R (WreathCubic.W H)
local notation "β" => WreathCubic.rightAlg (k := R) (H := H)
local notation "z" => RootSwapOrbitSum (R := R) (H := H)
local notation "D" => WreathGeneratedAlgebra (R := R) (H := H)

theorem generated_eq :
    D = Algebra.adjoin R (Set.range (⇑β) ∪ ({z} : Set B)) := rfl

variable [Nontrivial H]

local notation "ψ" => WreathNormalFormMap (R := R) (H := H)

theorem psi_apply (a b c : A) :
    ψ (a, b, c) = β a + z * β b + z ^ 2 * β c := rfl

theorem beta_in_range (a : A) : β a ∈ (ψ).range := by
  refine ⟨(a, 0, 0), ?_⟩
  rw [psi_apply]
  simp

theorem swap_in_range : z ∈ (ψ).range := by
  refine ⟨(0, 1, 0), ?_⟩
  rw [psi_apply]
  simp

noncomputable def rangeAlgebra
    (mulClosed : ∀ {x y : B}, x ∈ (ψ).range → y ∈ (ψ).range → x * y ∈ (ψ).range) :
    Subalgebra R B where
  carrier := (ψ).range
  zero_mem' := (ψ).range.zero_mem
  add_mem' := (ψ).range.add_mem
  mul_mem' := mulClosed
  one_mem' := by
    change (1 : B) ∈ (ψ).range
    simpa only [map_one] using beta_in_range (1 : A)
  algebraMap_mem' r := by
    change algebraMap R B r ∈ (ψ).range
    simpa only [AlgHom.commutes] using beta_in_range (algebraMap R A r)

theorem generated_le_range
    (mulClosed : ∀ {x y : B}, x ∈ (ψ).range → y ∈ (ψ).range → x * y ∈ (ψ).range) :
    D ≤ rangeAlgebra mulClosed := by
  rw [generated_eq]
  apply Algebra.adjoin_le
  rintro x (⟨a, rfl⟩ | hx)
  · exact beta_in_range a
  · rcases Set.mem_singleton_iff.mp hx with rfl
    exact swap_in_range

theorem range_subset_generated : Set.range (⇑ψ) ⊆ (D : Set B) := by
  have beta_mem (a : A) : β a ∈ D := by
    rw [generated_eq]
    exact Algebra.subset_adjoin (Set.mem_union_left _ ⟨a, rfl⟩)
  have z_mem : z ∈ D := by
    rw [generated_eq]
    exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton z))
  rintro x ⟨⟨a, b, c⟩, rfl⟩
  rw [psi_apply]
  exact (D).add_mem ((D).add_mem (beta_mem a) ((D).mul_mem z_mem (beta_mem b)))
    ((D).mul_mem ((D).pow_mem z_mem 2) (beta_mem c))

theorem range_eq
    (mulClosed : ∀ {x y : B}, x ∈ (ψ).range → y ∈ (ψ).range → x * y ∈ (ψ).range) :
    Set.range (⇑ψ) = (D : Set B) :=
  Set.Subset.antisymm range_subset_generated (generated_le_range mulClosed)

#print axioms ExactNormalFormKernelConnection.generated_eq
#print axioms ExactNormalFormKernelConnection.range_eq

end ExactNormalFormKernelConnection
