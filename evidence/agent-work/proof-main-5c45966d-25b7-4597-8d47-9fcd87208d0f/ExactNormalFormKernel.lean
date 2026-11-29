import WreathPresentation.CentralityCubicRelationAndCoefficients
import WreathPresentation.ClassSumAnnihilators
import WreathPresentation.ScalarTorsionKernelWitness
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.WreathConjugacyClassSum
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

/-
Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel,
Theorem 3 (thm:kernel), pinned at a8b0f80b5ff6f2b396350995639dec4b47042dcb.
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.tex#L94-L109

Alphabeta Math, sources/prior-art-and-kernel.md, Steps 1–2 give the
centrality, cubic, and square-slice inputs through
CentralityCubicRelationAndCoefficients. Step 3 gives the coefficient
separation. The arbitrary-ring proof also reads the even identity slice
and checks the converse at every coordinate of BinaryWreathCoordinates.
For injectivity, Step 3's cancellation of N−1 applies over ℂ. For H = C₃
over F₂, N = 1 and N−1 = 0 in the scalar ring. ClassSumAnnihilators uses
divisors of N under the stated regularity hypothesis. ScalarTorsionKernelWitness
provides the converse via the nonzero kernel element (0, 0, r • J).
Step 4 motivates reduction by the cubic. For range closure, successive
right multiplications implement this reduction and preserve the order of
the group-algebra coefficient factors.
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L15-L34

Im–Oğuz arXiv:2106.07776v2, §4.3, PDF p. 17, gives a spanning claim using
the second-branch group and z, and a tensor-product description of the
endomorphism algebra. At H = C₂ = {1,a}, the composite z² = 2(1 + (a,a))
has a nonzero coefficient outside that span. The generated algebra has
dimension 6 and is the whole first-branch centralizer, with four singleton
even orbits and two odd orbits. The claimed tensor product with Z(ℂ[C₂])
has dimension 12. The range proof uses D defined by its generators and
derives the requisite closure from the checked cubic.
https://arxiv.org/pdf/2106.07776v2#page=17
-/

open scoped BigOperators

namespace ExactNormalFormKernelAux

variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

local notation "A" => MonoidAlgebra R H
local notation "psi" => WreathNormalFormMap (R := R) (H := H)
private noncomputable abbrev wreathCoord {H : Type*} [Group H] :
    (H × H × ZMod 2) ≃ RegularWreathProduct H (Multiplicative (ZMod 2)) :=
  (BinaryWreathCoordinates (H := H)).1

local notation "coord" => wreathCoord (H := H)
local notation "cd" => WreathConjugacyClassSum (R := R) (H := H)
local notation "N" => (Fintype.card H : R)
local notation "beta" => WreathCubic.rightAlg (k := R) (H := H)
local notation "z" => RootSwapOrbitSum (R := R) (H := H)
local notation "ω" => WreathCommutatorSum R H
local notation "B" => MonoidAlgebra R (WreathCubic.W H)
local notation "D" => WreathGeneratedAlgebra (R := R) (H := H)

private theorem parityCases : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide

private theorem normalFormApply (a b c : A) :
    psi (a, b, c) = beta a + z * beta b + z ^ 2 * beta c := rfl

private theorem evenAtOne (a b c : A) (q : H) :
    (psi (a, b, c)).coeff (coord (1, q, 0)) = a.coeff q + (N • c).coeff q := by
  classical
  have h := (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.2.1
  simpa only [eq_self, ite_true, mul_one, inv_mul_cancel, one_mul, Finset.sum_const,
    Finset.card_univ, MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul, smul_eq_mul]
    using (h a b c 1 q).1

private theorem evenAway (a b c : A) (p q : H) (hp : p ≠ 1) :
    (psi (a, b, c)).coeff (coord (p, q, 0)) =
      ((cd.2.2 p : R) • (cd.1 (cd.2.1 p⁻¹) * c)).coeff q := by
  classical
  obtain ⟨hcoeff, hslice⟩ :=
    (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.2
  have hsame : (psi (a, b, c)).coeff (coord (p, q, 0)) =
      (psi (0, 0, c)).coeff (coord (p, q, 0)) := by
    rw [(hcoeff a b c p q).1, (hcoeff 0 0 c p q).1]
    simp only [ite_eq_right hp]
  obtain ⟨hsliceEq, hsliceCoeff⟩ := hslice c p
  rw [hsame]
  rw [normalFormApply, map_zero, zero_add, mul_zero, zero_add,
    hsliceCoeff q, hsliceEq, smul_mul_assoc]

private theorem kernelOfCoefficients (a b c : A) :
    psi (a, b, c) = 0 ↔
      b = 0 ∧ a = -(N • c) ∧
        ∀ h : H, h ≠ 1 → (cd.2.2 h : R) • (cd.1 (cd.2.1 h⁻¹) * c) = 0 := by
  classical
  have hcoeff := (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.2.1
  constructor
  · intro hzero
    refine ⟨?_, ?_, ?_⟩
    · apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro q
      simpa only [hzero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_one]
        using (hcoeff a b c 1 q).2.symm
    · apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro q
      have h := evenAtOne a b c q
      rw [hzero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
      rw [MonoidAlgebra.coeff_neg, Finsupp.neg_apply]
      exact eq_neg_of_add_eq_zero_left h.symm
    · intro p hp
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro q
      simpa only [hzero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        using (evenAway a b c p q hp).symm
  · rintro ⟨hb, ha, hann⟩
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    obtain ⟨⟨p, q, parity⟩, rfl⟩ := (coord).surjective g
    rcases parityCases parity with rfl | rfl
    · by_cases hp : p = 1
      · subst p
        rw [evenAtOne a b c q, ha, MonoidAlgebra.coeff_neg, Finsupp.neg_apply,
          neg_add_cancel, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · rw [evenAway a b c p q hp, hann p hp]
        simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · rw [(hcoeff a b c p q).2, hb]
      simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]


private theorem right_branch (a b c t : A) :
    psi (a, b, c) * beta t = psi (a * t, b * t, c * t) := by
  simp only [normalFormApply, add_mul, map_mul, mul_assoc]

private theorem right_swap (a b c : A) :
    psi (a, b, c) * z = psi (0, a + ω * c, b) := by
  obtain ⟨hz, _, hcubic, _⟩ := CentralityCubicRelationAndCoefficients (R := R) (H := H)
  have hcomm (x : B) : x * z = z * x := Subring.mem_center_iff.mp hz x
  have hthird : (z ^ 2 * beta c) * z = z * (beta ω * beta c) := by
    calc
      (z ^ 2 * beta c) * z = (z ^ 2 * z) * beta c := by
        rw [mul_assoc, hcomm (beta c), ← mul_assoc]
      _ = z ^ 3 * beta c := by rw [pow_succ z 2]
      _ = z * (beta ω * beta c) := by
        rw [hcubic, hcomm (beta ω), mul_assoc]
  have hsecond : (z * beta b) * z = z ^ 2 * beta b := by
    rw [mul_assoc, hcomm (beta b), ← mul_assoc, ← pow_two]
  rw [normalFormApply, normalFormApply, add_mul, add_mul, hthird, hsecond,
    hcomm (beta a), map_zero, zero_add, map_add, map_mul, mul_add]
  exact add_right_comm _ _ _

private theorem range_right_branch {x : B} (hx : x ∈ Set.range ⇑psi) (t : A) :
    x * beta t ∈ Set.range ⇑psi := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := hx
  exact ⟨(a * t, b * t, c * t), (right_branch a b c t).symm⟩

private theorem range_right_swap {x : B} (hx : x ∈ Set.range ⇑psi) :
    x * z ∈ Set.range ⇑psi := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := hx
  exact ⟨(0, a + ω * c, b), (right_swap a b c).symm⟩

private theorem range_mul {x y : B} (hx : x ∈ Set.range ⇑psi) (hy : y ∈ Set.range ⇑psi) :
    x * y ∈ Set.range ⇑psi := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := hy
  have h₀ := range_right_branch hx a
  have hz := range_right_swap hx
  have h₁ : x * (z * beta b) ∈ Set.range ⇑psi := by
    rw [← mul_assoc]
    exact range_right_branch hz b
  have h₂ : x * (z ^ 2 * beta c) ∈ Set.range ⇑psi := by
    rw [pow_two, ← mul_assoc, ← mul_assoc]
    exact range_right_branch (range_right_swap hz) c
  rw [normalFormApply, mul_add, mul_add]
  exact (LinearMap.range psi).add_mem ((LinearMap.range psi).add_mem h₀ h₁) h₂

-- The two branch maps have the same coordinate function and proof-irrelevant
-- law fields. The checked connection is definitional equality.
omit [Nontrivial H] in
private theorem generated_eq_adjoin :
    D = Algebra.adjoin R (Set.range ⇑beta ∪ {z}) := rfl

private theorem normal_range_eq :
    Set.range ⇑psi = (D : Set B) := by
  have hbeta (t : A) : beta t ∈ Set.range ⇑psi := by
    refine ⟨(t, 0, 0), ?_⟩
    simp only [normalFormApply, map_zero, mul_zero, add_zero]
  have hz : z ∈ Set.range ⇑psi := by
    refine ⟨(0, 1, 0), ?_⟩
    simp only [normalFormApply, map_zero, map_one, mul_one, mul_zero, zero_add, add_zero]
  let S : Subalgebra R B :=
    { carrier := Set.range ⇑psi
      add_mem' := (LinearMap.range psi).add_mem
      mul_mem' := range_mul
      algebraMap_mem' := fun r => by
        rw [← AlgHom.commutes beta r]
        exact hbeta (algebraMap R A r) }
  rw [generated_eq_adjoin]
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a, b, c⟩, rfl⟩
    have hb (t : A) : beta t ∈ Algebra.adjoin R (Set.range ⇑beta ∪ {z}) :=
      Algebra.subset_adjoin (Or.inl ⟨t, rfl⟩)
    have hswap : z ∈ Algebra.adjoin R (Set.range ⇑beta ∪ {z}) :=
      Algebra.subset_adjoin (Or.inr rfl)
    rw [normalFormApply]
    exact add_mem (add_mem (hb a) (mul_mem hswap (hb b)))
      (mul_mem (pow_mem hswap 2) (hb c))
  · change Algebra.adjoin R (Set.range ⇑beta ∪ {z}) ≤ S
    apply Algebra.adjoin_le
    rintro _ (⟨t, rfl⟩ | h)
    · exact hbeta t
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact hz

private theorem injective_iff :
    Function.Injective (⇑psi) ↔ ∀ r : R, N * r = 0 → r = 0 := by
  constructor
  · intro hinj r hr
    by_contra hn
    obtain ⟨hne, hker⟩ := ScalarTorsionKernelWitness (R := R) (H := H) r hn hr
    exact hne (hinj ((LinearMap.mem_ker.mp hker).trans (LinearMap.map_zero psi).symm))
  · intro hreg
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a, b, c⟩ h
    obtain ⟨hb, ha, hc⟩ := (kernelOfCoefficients a b c).mp h
    have hc₀ := ClassSumAnnihilators (R := R) (H := H) hreg c hc
    simp [ha, hb, hc₀]

end ExactNormalFormKernelAux

theorem ExactNormalFormKernel : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let B := _root_.MonoidAlgebra R
    (_root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2)))
  let N : R := (_root_.Fintype.card H : R)
  let psi := _root_.WreathNormalFormMap (R := R) (H := H)
  let D := _root_.WreathGeneratedAlgebra (R := R) (H := H)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  (∀ a b c : A, psi (a, b, c) = 0 ↔
    b = 0 ∧ a = -(N • c) ∧
      (∀ h : H, h ≠ 1 →
        (centralizerOrder h : R) • (classSum (classOf h⁻¹) * c) = 0)) ∧
  _root_.Set.range (⇑psi) = (D : _root_.Set B) ∧
  (_root_.Function.Injective (⇑psi) ↔ ∀ r : R, N * r = 0 → r = 0)
) :=
(by
  intro R H _ _ _ _ _
  dsimp only
  exact ⟨ExactNormalFormKernelAux.kernelOfCoefficients,
    ExactNormalFormKernelAux.normal_range_eq, ExactNormalFormKernelAux.injective_iff⟩)

#print axioms ExactNormalFormKernel
