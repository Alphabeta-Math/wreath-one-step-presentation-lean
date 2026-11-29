import WreathPresentation.CentralityCubicRelationAndCoefficients
import WreathPresentation.ClassSumAnnihilators
import WreathPresentation.ScalarTorsionKernelWitness
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.WreathConjugacyClassSum
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

/-
Xiao, "A one-step wreath algebra: integral presentation and modular kernel",
§1, p. 3, Theorem 3. The numbered Alphabeta Math proof in
sources/prior-art-and-kernel.md, Steps 1–2, supplies the central swap sum
and cubic reduction through CentralityCubicRelationAndCoefficients.
For Step 3, keep the odd coefficient and the separate even slices. In
particular the identity slice gives a = -N • c. The complex argument's
cancellation of N - 1 can fail even when N is regular, as with H = C₃ over
F₂. For injectivity use ClassSumAnnihilators, whose divisibilities use N
and whose class choice uses nontriviality of H. ScalarTorsionKernelWitness
gives the converse for a nonzero scalar r killed by N.

For Step 4, two right-multiplication closures, by β(a) and by z, suffice.
The second uses z³ = β(ω)z, and applying it twice handles z². Coefficient
products stay in their original order. The inline branch in the reviewed
generated algebra unfolds to the shared β, so the identification is by
reflexivity. This proves the range directly for the generated subalgebra.

Im–Oğuz, arXiv:2106.07776v2, §4.3, PDF p. 17, calls the right-branch group
and z a spanning set and asserts the tensor factorization with the
first-branch center. For H = C₂ = {1,a} over ℂ, the swap t gives
z = t + (a,a)t and z² = 2(1 + (a,a)), which has a coefficient outside that
span. The four even singleton orbits and two odd orbits for first-branch
conjugation give a six-dimensional endomorphism algebra. The translates of
1, z and z² by 1 and the right-branch a give six independent vectors in D,
so tensoring D with the two-dimensional center would give dimension
twelve. The range proof uses Xiao's actual generated-subalgebra definition.
-/

namespace ExactNormalFormKernelAux

variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

local notation "A" => MonoidAlgebra R H
local notation "G" => RegularWreathProduct H (Multiplicative (ZMod 2))
local notation "B" => MonoidAlgebra R G
local notation "N" => (Fintype.card H : R)
local notation "ψ" => WreathNormalFormMap (R := R) (H := H)
local notation "β" => WreathCubic.rightAlg (k := R) (H := H)
local notation "z" => RootSwapOrbitSum (R := R) (H := H)
local notation "ω" => WreathCommutatorSum R H
local notation "D" => WreathGeneratedAlgebra (R := R) (H := H)
local notation "coord" => Subtype.val (BinaryWreathCoordinates (H := H))
local notation "classData" => WreathConjugacyClassSum (R := R) (H := H)

private theorem normal_apply (a b c : A) :
    ψ (a, b, c) = β a + z * β b + z ^ 2 * β c := rfl

private theorem odd_coeff (a b c : A) (p q : H) :
    (ψ (a, b, c)).coeff (coord (p, q, 1)) = b.coeff (q * p) :=
  ((CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.2.1 a b c p q).2

private theorem even_identity_coeff (a b c : A) (q : H) :
    (ψ (a, b, c)).coeff (coord (1, q, 0)) = (a + N • c).coeff q := by
  rw [((CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.2.1
    a b c 1 q).1]
  simp [MonoidAlgebra.coeff_add, Finsupp.add_apply, nsmul_eq_mul, smul_eq_mul]

private theorem even_nonidentity_coeff (a b c : A) (p q : H) (hp : p ≠ 1) :
    (ψ (a, b, c)).coeff (coord (p, q, 0)) =
      ((classData.2.2 p : R) • (classData.1 (classData.2.1 p⁻¹) * c)).coeff q := by
  have h := (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.2
  have he := (h.1 a b c p q).1
  have he₀ := (h.1 0 0 c p q).1
  simp only [ite_eq_right hp, zero_add] at he he₀
  have hs : ψ (0, 0, c) = z ^ 2 * β c := by simp [normal_apply]
  rw [he, ← he₀, hs, (h.2 c p).2 q, (h.2 c p).1, smul_mul_assoc]

private theorem kernel_eq (a b c : A) :
    ψ (a, b, c) = 0 ↔ b = 0 ∧ a = -(N • c) ∧
      ∀ h : H, h ≠ 1 → (classData.2.2 h : R) • (classData.1 (classData.2.1 h⁻¹) * c) = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro q
      simpa only [h, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_one] using
        (odd_coeff a b c 1 q).symm
    · apply eq_neg_of_add_eq_zero_left
      apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro q
      simpa only [h, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
        (even_identity_coeff a b c q).symm
    · intro p hp
      apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro q
      simpa only [h, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
        (even_nonidentity_coeff a b c p q hp).symm
  · rintro ⟨hb, ha, hc⟩
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    obtain ⟨⟨p, q, e⟩, rfl⟩ := (BinaryWreathCoordinates (H := H)).1.surjective g
    have parity_cases : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
    rcases parity_cases e with rfl | rfl
    · by_cases hp : p = 1
      · subst p
        rw [even_identity_coeff a b c q, ha, neg_add_cancel]
        rfl
      · rw [even_nonidentity_coeff a b c p q hp, hc p hp]
        rfl
    · rw [odd_coeff a b c p q, hb]
      rfl

private theorem range_mul_beta {x : B} (hx : x ∈ LinearMap.range ψ) (d : A) :
    x * β d ∈ LinearMap.range ψ := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := hx
  refine ⟨(a * d, b * d, c * d), ?_⟩
  simp only [normal_apply, map_mul, add_mul, mul_assoc]

private theorem range_mul_z {x : B} (hx : x ∈ LinearMap.range ψ) :
    x * z ∈ LinearMap.range ψ := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := hx
  have h := CentralityCubicRelationAndCoefficients (R := R) (H := H)
  have commute : ∀ x : B, x * z = z * x := Subring.mem_center_iff.mp h.1
  have cubic : z ^ 2 * z = z * β ω := by
    rw [← pow_succ, h.2.2.1, commute (β ω)]
  have shift (w d : B) : (w * d) * z = (w * z) * d := by
    rw [mul_assoc, commute d, ← mul_assoc]
  refine ⟨(0, a + ω * c, b), ?_⟩
  simp only [normal_apply, map_zero, zero_add, map_add, map_mul, mul_add, add_mul,
    shift, cubic, ← mul_assoc, ← pow_two, commute (β a)]
  exact add_right_comm (z * β a) (z * β ω * β c) (z ^ 2 * β b)

private theorem range_mul {x y : B} (hx : x ∈ LinearMap.range ψ)
    (hy : y ∈ LinearMap.range ψ) : x * y ∈ LinearMap.range ψ := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := hy
  have hz := range_mul_z hx
  have hz₂ := range_mul_z hz
  rw [normal_apply, mul_add, mul_add, ← mul_assoc x z, ← mul_assoc x (z ^ 2),
    pow_two, ← mul_assoc x z]
  exact (LinearMap.range ψ).add_mem
    ((LinearMap.range ψ).add_mem (range_mul_beta hx a) (range_mul_beta hz b))
    (range_mul_beta hz₂ c)

private theorem range_eq : Set.range (⇑ψ) = (D : Set B) := by
  have hD : D = Algebra.adjoin R (Set.range (⇑β) ∪ {z}) := rfl
  have beta_mem (a : A) : β a ∈ D := by
    rw [hD]
    exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
  have z_mem : z ∈ D := by
    rw [hD]
    exact Algebra.subset_adjoin (Or.inr rfl)
  let S : Subalgebra R B :=
    { carrier := LinearMap.range ψ
      add_mem' := (LinearMap.range ψ).add_mem
      mul_mem' := range_mul
      algebraMap_mem' := fun r => ⟨(algebraMap R A r, 0, 0), by
        rw [normal_apply, map_zero, mul_zero, mul_zero, add_zero, add_zero, AlgHom.commutes]⟩ }
  change (S : Set B) = (D : Set B)
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ LinearMap.range ψ at hx
    obtain ⟨⟨a, b, c⟩, rfl⟩ := hx
    rw [normal_apply]
    exact Subalgebra.add_mem D
      (Subalgebra.add_mem D (beta_mem a) (Subalgebra.mul_mem D z_mem (beta_mem b)))
      (Subalgebra.mul_mem D (Subalgebra.pow_mem D z_mem 2) (beta_mem c))
  · change D ≤ S
    rw [hD]
    apply Algebra.adjoin_le
    rintro _ (⟨a, rfl⟩ | hz)
    · exact ⟨(a, 0, 0), by simp [normal_apply]⟩
    · rcases Set.mem_singleton_iff.mp hz with rfl
      exact ⟨(0, 1, 0), by simp [normal_apply]⟩

private theorem injective_iff : Function.Injective (⇑ψ) ↔
    ∀ r : R, N * r = 0 → r = 0 := by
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
  exact ⟨ExactNormalFormKernelAux.kernel_eq, ExactNormalFormKernelAux.range_eq,
    ExactNormalFormKernelAux.injective_iff⟩)

#print axioms ExactNormalFormKernel
