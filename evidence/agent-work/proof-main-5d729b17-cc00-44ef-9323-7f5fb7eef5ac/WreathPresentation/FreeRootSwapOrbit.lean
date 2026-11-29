import Mathlib.Basic.Complex.Basic
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.BinaryWreathTower
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

-- The tower is definitionally the Mathlib iteration. Reuse its instances
-- directly across that alias to avoid malformed auxiliary instance declarations
-- from wrapping inferInstanceAs over dependent local lets in Lean 4.36.0-rc2.
-- With wrapping enabled, the generated tower One instance is typed over
-- the unfolded iteration where the kernel expects an instance over local H.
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

private theorem odd_mul (p q a b : H) (e : ZMod 2) :
    coord H (p, q, 1) * coord H (a, b, e) = coord H (p * b, q * a, 1 + e) :=
  (BinaryWreathCoordinates (H := H)).2.2 p q a b e

private theorem coord_one : coord H (1, 1, 0) = 1 := by
  apply RegularWreathProduct.ext
  · funext q
    change (if q = 1 then (1 : H) else 1) = 1
    split <;> rfl
  · rfl

private noncomputable def firstBranch : H →* W H where
  toFun h := coord H (h, 1, 0)
  map_one' := coord_one
  map_mul' h k := by
    change coord H (h * k, 1, 0) = coord H (h, 1, 0) * coord H (k, 1, 0)
    rw [even_mul, mul_one]

private noncomputable def secondBranch : H →* W H where
  toFun h := coord H (1, h, 0)
  map_one' := coord_one
  map_mul' h k := by
    change coord H (1, h * k, 0) = coord H (1, h, 0) * coord H (1, k, 0)
    rw [even_mul, one_mul]

private noncomputable abbrev swap (H : Type*) [Group H] : W H :=
  coord H (1, 1, 1)

private noncomputable abbrev conjugateSwap (h : H) : W H :=
  firstBranch h * swap H * (firstBranch h)⁻¹

/-
Alphabeta Math, Step 1: first-branch conjugation sends the swap to
(h,h⁻¹;1). The two multiplication laws and the equivalence from
BinaryWreathCoordinates give the formula and recover h from the first
coordinate. Injectivity holds at the group level, so Finset.sum_image
counts each basis label once over every allowed R. RootSwapOrbitSum
is then the resulting sum over H by definition. The mixed-Hom conj_odd
formula has the same specialization at a = b = 1. The compiled coordinate
laws supply the calculation directly in this module.
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L15
-/
private theorem conjugateSwap_eq (h : H) :
    conjugateSwap h = coord H (h, h⁻¹, 1) := by
  change firstBranch h * swap H * (firstBranch h)⁻¹ = _
  rw [← map_inv (firstBranch (H := H))]
  change coord H (h, 1, 0) * coord H (1, 1, 1) * coord H (h⁻¹, 1, 0) = _
  rw [even_mul, mul_one, mul_one, odd_mul]
  simp

private theorem conjugateSwap_stabilizer (h : H) :
    conjugateSwap h = swap H ↔ h = 1 := by
  rw [conjugateSwap_eq]
  constructor
  · intro e
    exact congrArg Prod.fst ((coord H).injective e)
  · rintro rfl
    simp

private theorem first_second_commute (h k : H) :
    Commute (firstBranch h) (secondBranch k) := by
  change coord H (h, 1, 0) * coord H (1, k, 0) =
    coord H (1, k, 0) * coord H (h, 1, 0)
  simp only [even_mul, mul_one, one_mul]

private noncomputable abbrev distinctOrbitSum (R : Type*) [CommRing R] [Fintype H] :
    MonoidAlgebra R (W H) :=
  (@Finset.image H (W H) (Classical.decEq _) conjugateSwap Finset.univ).sum
    (fun g => MonoidAlgebra.single g (1 : R))

private theorem distinctOrbitSum_eq (R : Type*) [CommRing R] [Nontrivial R] [Fintype H] :
    distinctOrbitSum (H := H) R = RootSwapOrbitSum (R := R) (H := H) := by
  have hinj : Function.Injective (conjugateSwap (H := H)) := by
    intro a b e
    rw [conjugateSwap_eq, conjugateSwap_eq] at e
    exact congrArg Prod.fst ((coord H).injective e)
  unfold distinctOrbitSum RootSwapOrbitSum
  classical
  rw [Finset.sum_image hinj.injOn]
  simp only [conjugateSwap_eq]

private theorem wreath_closure_top (S : Set H) (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure (firstBranch '' S ∪ {swap H}) = ⊤ := by
  let K : Subgroup (W H) := Subgroup.closure (firstBranch '' S ∪ {swap H})
  have first_mem (h : H) : firstBranch h ∈ K := by
    have hle : Subgroup.closure S ≤ K.comap firstBranch := by
      rw [Subgroup.closure_le]
      intro x hx
      exact Subgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)
    exact hle (hS.symm ▸ Subgroup.mem_top h)
  have swap_mem : swap H ∈ K := Subgroup.subset_closure (Or.inr rfl)
  have second_mem (h : H) : secondBranch h ∈ K := by
    have hmul : swap H * firstBranch h * swap H = secondBranch h := by
      change coord H (1, 1, 1) * coord H (h, 1, 0) * coord H (1, 1, 1) =
        coord H (1, h, 0)
      have hpar : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [odd_mul, add_zero, one_mul, mul_one, hpar]
    exact hmul ▸ K.mul_mem (K.mul_mem swap_mem (first_mem h)) swap_mem
  apply top_unique
  intro g _
  obtain ⟨⟨p, q, e⟩, rfl⟩ := (coord H).surjective g
  have he : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hbase : firstBranch p * secondBranch q = coord H (p, q, 0) := by
    change coord H (p, 1, 0) * coord H (1, q, 0) = _
    simp only [even_mul, mul_one, one_mul]
  rcases he e with rfl | rfl
  · rw [← hbase]
    exact K.mul_mem (first_mem p) (second_mem q)
  · have hodd : (firstBranch p * secondBranch q) * swap H = coord H (p, q, 1) := by
      rw [hbase]
      change coord H (p, q, 0) * coord H (1, 1, 1) = _
      simp only [even_mul, mul_one]
    rw [← hodd]
    exact K.mul_mem (K.mul_mem (first_mem p) (second_mem q)) swap_mem

private noncomputable abbrev generators (n : Nat) : Set (BinaryWreathTower n) :=
  Nat.rec (motive := fun m => Set (BinaryWreathTower m))
    ∅ (fun m old =>
      letI : Group (BinaryWreathTower m) :=
        inferInstanceAs (Group (IteratedWreathProduct Parity m))
      let coords := (BinaryWreathCoordinates (H := BinaryWreathTower m)).1
      Set.image (fun h => coords (h, 1, 0)) old ∪ {coords (1, 1, 1)}) n

/-
Im–Oğuz v2, §2, p. 6 uses recursively embedded first-branch generators and
the new swap. Induction shows they generate the tower as a group: conjugation
by the swap recovers the second branch, and the two branches and the swap
give both parities. This group-generation check is needed to identify the
concrete adjoin in the endpoint with the full coefficient algebra.
BinaryWreathTower reduces to Mathlib's iteration, giving PUnit at height
zero and inheriting finiteness from the order-two top group. At every
successor the two parities give distinct witnesses, including height one.
-/
private theorem generators_closure_top (n : Nat) :
    letI : Group (BinaryWreathTower n) :=
      inferInstanceAs (Group (IteratedWreathProduct Parity n))
    Subgroup.closure (generators n) = ⊤ := by
  induction n with
  | zero =>
    change Subgroup.closure (∅ : Set PUnit) = ⊤
    apply top_unique
    intro g _
    have hg : g = 1 := Subsingleton.elim _ _
    rw [hg]
    exact Subgroup.one_mem _
  | succ m ih =>
    let _ : Group (BinaryWreathTower m) :=
      inferInstanceAs (Group (IteratedWreathProduct Parity m))
    exact wreath_closure_top (generators m) ih

private theorem tower_nontrivial (n : Nat) (hn : 1 ≤ n) :
    Nontrivial (BinaryWreathTower n) := by
  cases n with
  | zero => omega
  | succ m =>
    let _ : Group (BinaryWreathTower m) :=
      inferInstanceAs (Group (IteratedWreathProduct Parity m))
    refine ⟨⟨coord (BinaryWreathTower m) (1, 1, 0), swap (BinaryWreathTower m), ?_⟩⟩
    intro e
    have h := congrArg (fun x => x.2.2) ((coord (BinaryWreathTower m)).injective e)
    exact (by decide : (0 : ZMod 2) ≠ 1) h

/-
Alphabeta Math, Step 4 treats D as the generated subalgebra. The
endpoint compares its two explicit generator sets. The right-branch map
secondBranch reduces to the inline homomorphism in WreathGeneratedAlgebra
because the coordinate at parity zero has function q ↦ if q = 1 then 1
else h. Finite.of_fintype supplies the hypothesis for converting subgroup
closure to submonoid closure. MonoidAlgebra.induction_on then extends
membership from basis elements to the whole right-branch image using
addition and R-scalar multiplication. In the reverse direction each basis
generator and z belong to the subalgebra by the adjoin inclusion.
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L18

Im–Oğuz, arXiv:2106.07776v2, Proposition 3.11 (p. 11), writes every
conjugator as h βₙ₊₁ k with h and k in the two branches. This expression
has odd parity, while the identity has even parity. Step 1 and the
coordinate computation above prove freeness on the first branch,
which is the action defining the distinct-orbit sum here. The full
conjugacy-class equality in Proposition 3.11 is a separate claim from
the reviewed article clause proved here.

For the span and tensor-product claims in §4.3 (p. 17), take H = C₂ =
{1,a} over ℂ. Write t for the swap. Then z = [t] + [(a,a;1)] and
z² = 2([1] + [(a,a;0)]). The basis vector [(a,a;0)] is outside the
claimed span of the right branch and z. The four singleton even orbits
and two odd orbits give centralizer dimension six. The right basis labels,
z, z² and their right translates generate all six orbit sums. Thus the
tensor product with the two-dimensional center of ℂ[C₂] would have
dimension twelve. The proof uses the generated-subalgebra definition
in the same section.
-/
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

end FreeRootSwapOrbitProof

theorem FreeRootSwapOrbit : (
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
) :=
(by
  constructor
  · intro R H _ _ _ _ _
    exact ⟨FreeRootSwapOrbitProof.conjugateSwap_eq,
      FreeRootSwapOrbitProof.conjugateSwap_stabilizer,
      FreeRootSwapOrbitProof.distinctOrbitSum_eq R,
      FreeRootSwapOrbitProof.first_second_commute⟩
  · intro n hn
    let H := BinaryWreathTower n
    let _ : Group H := inferInstanceAs (Group (IteratedWreathProduct
      (Multiplicative (ZMod 2)) n))
    let _ : Finite H := inferInstanceAs (Finite (IteratedWreathProduct
      (Multiplicative (ZMod 2)) n))
    let _ : Fintype H := Fintype.ofFinite H
    refine ⟨inferInstance, FreeRootSwapOrbitProof.tower_nontrivial n hn,
      FreeRootSwapOrbitProof.distinctOrbitSum_eq (H := H) Complex, ?_⟩
    change Algebra.adjoin Complex
      ((fun h : H => MonoidAlgebra.single (FreeRootSwapOrbitProof.secondBranch h) (1 : Complex)) ''
        FreeRootSwapOrbitProof.generators n ∪
        {FreeRootSwapOrbitProof.distinctOrbitSum (H := H) Complex}) = _
    rw [FreeRootSwapOrbitProof.distinctOrbitSum_eq]
    exact FreeRootSwapOrbitProof.adjoin_eq Complex _
      (FreeRootSwapOrbitProof.generators_closure_top n))

#print axioms FreeRootSwapOrbit
