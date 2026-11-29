import Mathlib.Algebra.Module.Submodule.Ker
import WreathPresentation.ClassSumAnnihilators
import WreathPresentation.ScalarTorsionKernelWitness

section

variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

local notation "A" => MonoidAlgebra R H
local notation "N" => (Fintype.card H : R)
local notation "ψ" => WreathNormalFormMap (R := R) (H := H)
local notation "classData" => WreathConjugacyClassSum (R := R) (H := H)

theorem checkedNormalFormRegularity
    (kernel_eq : ∀ a b c : A, ψ (a, b, c) = 0 ↔
      b = 0 ∧ a = -(N • c) ∧
        (∀ h : H, h ≠ 1 →
          (classData.2.2 h : R) • (classData.1 (classData.2.1 h⁻¹) * c) = 0)) :
    Function.Injective (⇑ψ) ↔ ∀ r : R, N * r = 0 → r = 0 := by
  constructor
  · intro hinj r hr
    by_contra hn
    obtain ⟨hne, hker⟩ := ScalarTorsionKernelWitness (R := R) (H := H) r hn hr
    exact hne (hinj ((LinearMap.mem_ker.mp hker).trans (LinearMap.map_zero ψ).symm))
  · intro hreg
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a, b, c⟩ h
    obtain ⟨hb, ha, hc⟩ := (kernel_eq a b c).mp h
    have hc₀ := ClassSumAnnihilators (R := R) (H := H) hreg c hc
    simp [ha, hb, hc₀]

end

#print axioms checkedNormalFormRegularity
