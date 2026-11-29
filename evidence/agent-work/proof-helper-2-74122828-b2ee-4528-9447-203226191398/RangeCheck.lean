import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WreathPresentation.CentralityCubicRelationAndCoefficients
import WreathPresentation.WreathGeneratedAlgebra

namespace ExactNormalFormRangeCheck

variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

local notation "A" => MonoidAlgebra R H
local notation "β" => WreathCubic.rightAlg (k := R) (H := H)
local notation "z" => RootSwapOrbitSum (R := R) (H := H)
local notation "ω" => WreathCommutatorSum R H
local notation "ψ" => WreathNormalFormMap (R := R) (H := H)
local notation "B" => MonoidAlgebra R (WreathCubic.W H)
local notation "D" => WreathGeneratedAlgebra (R := R) (H := H)

private theorem normal_apply (a b c : A) :
    ψ (a, b, c) = β a + z * β b + z ^ 2 * β c := rfl

private theorem right_branch (a b c t : A) :
    ψ (a, b, c) * β t = ψ (a * t, b * t, c * t) := by
  simp only [normal_apply, add_mul, map_mul, mul_assoc]

private theorem right_swap (a b c : A) :
    ψ (a, b, c) * z = ψ (0, a + ω * c, b) := by
  obtain ⟨hz, _, hcubic, _⟩ := CentralityCubicRelationAndCoefficients (R := R) (H := H)
  have hcomm (x : B) : x * z = z * x := Subring.mem_center_iff.mp hz x
  have hthird : (z ^ 2 * β c) * z = z * (β ω * β c) := by
    calc
      (z ^ 2 * β c) * z = (z ^ 2 * z) * β c := by
        rw [mul_assoc, hcomm (β c), ← mul_assoc]
      _ = z ^ 3 * β c := by rw [pow_succ z 2]
      _ = z * (β ω * β c) := by
        rw [hcubic, hcomm (β ω), mul_assoc]
  have hsecond : (z * β b) * z = z ^ 2 * β b := by
    rw [mul_assoc, hcomm (β b), ← mul_assoc, ← pow_two]
  rw [normal_apply, normal_apply, add_mul, add_mul, hthird, hsecond,
    hcomm (β a), map_zero, zero_add, map_add, map_mul, mul_add]
  exact add_right_comm _ _ _

private theorem range_add {x y : B} (hx : x ∈ Set.range ⇑ψ) (hy : y ∈ Set.range ⇑ψ) :
    x + y ∈ Set.range ⇑ψ := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u + v, map_add ψ u v⟩

private theorem range_right_branch {x : B} (hx : x ∈ Set.range ⇑ψ) (t : A) :
    x * β t ∈ Set.range ⇑ψ := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := hx
  exact ⟨(a * t, b * t, c * t), (right_branch a b c t).symm⟩

private theorem range_right_swap {x : B} (hx : x ∈ Set.range ⇑ψ) :
    x * z ∈ Set.range ⇑ψ := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := hx
  exact ⟨(0, a + ω * c, b), (right_swap a b c).symm⟩

private theorem range_mul {x y : B} (hx : x ∈ Set.range ⇑ψ) (hy : y ∈ Set.range ⇑ψ) :
    x * y ∈ Set.range ⇑ψ := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := hy
  have h₀ := range_right_branch hx a
  have hz := range_right_swap hx
  have h₁ : x * (z * β b) ∈ Set.range ⇑ψ := by
    rw [← mul_assoc]
    exact range_right_branch hz b
  have h₂ : x * (z ^ 2 * β c) ∈ Set.range ⇑ψ := by
    rw [pow_two, ← mul_assoc, ← mul_assoc]
    exact range_right_branch (range_right_swap hz) c
  rw [normal_apply, mul_add, mul_add]
  exact range_add (range_add h₀ h₁) h₂

omit [Nontrivial H] in
private theorem generated_eq_adjoin :
    D = Algebra.adjoin R (Set.range ⇑β ∪ {z}) := rfl

private theorem normal_range_eq :
    Set.range ⇑ψ = (D : Set B) := by
  have hbeta (t : A) : β t ∈ Set.range ⇑ψ := by
    refine ⟨(t, 0, 0), ?_⟩
    simp only [normal_apply, map_zero, mul_zero, add_zero]
  have hz : z ∈ Set.range ⇑ψ := by
    refine ⟨(0, 1, 0), ?_⟩
    simp only [normal_apply, map_zero, map_one, mul_one, mul_zero, zero_add, add_zero]
  let S : Subalgebra R B :=
    { carrier := Set.range ⇑ψ
      add_mem' := range_add
      mul_mem' := range_mul
      algebraMap_mem' := fun r => by
        rw [← AlgHom.commutes β r]
        exact hbeta (algebraMap R A r) }
  rw [generated_eq_adjoin]
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a, b, c⟩, rfl⟩
    have hb (t : A) : β t ∈ Algebra.adjoin R (Set.range ⇑β ∪ {z}) :=
      Algebra.subset_adjoin (Or.inl ⟨t, rfl⟩)
    have hswap : z ∈ Algebra.adjoin R (Set.range ⇑β ∪ {z}) :=
      Algebra.subset_adjoin (Or.inr rfl)
    rw [normal_apply]
    exact add_mem (add_mem (hb a) (mul_mem hswap (hb b)))
      (mul_mem (pow_mem hswap 2) (hb c))
  · change Algebra.adjoin R (Set.range ⇑β ∪ {z}) ≤ S
    apply Algebra.adjoin_le
    rintro _ (⟨t, rfl⟩ | h)
    · exact hbeta t
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact hz

#print axioms normal_range_eq

end ExactNormalFormRangeCheck
