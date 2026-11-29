import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.WreathConjugacyClassSum
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

/-
Ian Xiao, “A one-step wreath algebra: integral presentation and modular
kernel”, §1, Lemma 1, second proof paragraph. Alphabeta Math's numbered
notes (sources/prior-art-and-kernel.md, pinned article revision
a8b0f80b5ff6f2b396350995639dec4b47042dcb) give the orbit labels in Step 1,
the coordinate multiplication and reindexing in Step 2, and the even and
odd coefficient extractions in Step 3. For the square we retain the first
swap index x and set y = h⁻¹*x, as in the article. The notes retain the
second swap index instead. The class-sum identity uses a bijection with
the singleton centralizer and casts the resulting natural fibre count
into R. Step 3's subsequent complex cancellation of |H|−1 cannot be used
over the reviewed ring: for H = C₃ over 𝔽₂ it vanishes even though |H| is
regular. The finite-count identities hold before any scalar cancellation.

Im–Oğuz, arXiv:2106.07776v2, §4.3, original p. 17, calls the second
branch and the swap sum a spanning set for D and asserts a tensor
decomposition of the induction endomorphism algebra. At H = C₂ = {1,a}
over ℂ, z = t + (a,a)t has z² = 2(1 + (a,a)), with (a,a) outside the
claimed span. The first-branch conjugation orbits are four even
singletons and two odd pairs, so the centralizer has dimension six.
Its four even basis elements come from the right branch, z²/2 − 1 and
its right translate, and its two odd orbit sums are z and z β([a]).
Tensoring this six-dimensional generated algebra with the two-dimensional
branch center would give dimension twelve. The coefficient argument uses
the actual wreath group and branch embedding.

The compiled BinaryWreathCoordinates supplies both multiplication laws
and injectivity. RootSwapOrbitSum supplies the finite basis expansion.
WreathConjugacyClassSum supplies the filtered class sum, class map and
singleton centralizer order. WreathNormalFormMap exports the checked
native4.36 WreathCubic.rightAlg_single from Alphabeta Math's mixed-Hom
repository (bfb1560237b2512129b132ba1d547ec4d5765da7, Apache-2.0).
We identify its labels by definitional equality. We extend the
singleton coefficient rule to the whole right branch by linearity
once, then use left translations of the coefficient argument for both
parities. The common right-branch formula implements the coordinator's linearity
step for both parities. In the odd slice, multiplying the target by the
inverse swap label gives the unique contributing index x = q⁻¹. For the
conjugation fibres, fixing x₀ with x₀⁻¹*p⁻¹*x₀ = q lets us translate
a centralizer element s to s*x₀ and a fibre element x to x*x₀⁻¹.
Commutation with p is equivalent to commutation with p⁻¹, so this gives
the centralizer order of p. Inverting the witness for IsConj matches
the convention for x in the article. The class carrier and this explicit
equivalence provide the image and fibre count directly.
-/
namespace SquareExpansionAndConjugationFibresAux

open scoped BigOperators
open MonoidAlgebra

variable {H R : Type*} [Group H] [CommRing R]

private noncomputable abbrev coord : (H × H × ZMod 2) ≃ WreathCubic.W H :=
  (BinaryWreathCoordinates (H := H)).1
local notation "β" => (WreathCubic.rightAlg (k := R) (H := H))
local notation "conj" => (fun p x : H => x⁻¹ * p⁻¹ * x)

private theorem even_mul (p q a b : H) (e : ZMod 2) :
    coord (p, q, 0) * coord (a, b, e) = coord (p * a, q * b, e) :=
  (BinaryWreathCoordinates (H := H)).2.1 p q a b e

private theorem odd_mul (p q a b : H) (e : ZMod 2) :
    coord (p, q, 1) * coord (a, b, e) = coord (p * b, q * a, 1 + e) :=
  (BinaryWreathCoordinates (H := H)).2.2 p q a b e

private theorem odd_add_odd : (1 : ZMod 2) + 1 = 0 := by decide

private theorem right_single (r : H) (t : R) :
    β (single r t) = single (coord (1, r, 0)) t :=
  WreathCubic.rightAlg_single r t

private theorem right_coeff (c : MonoidAlgebra R H) (p q : H) [Decidable (p = 1)] :
    (β c).coeff (coord (p, q, 0)) = if p = 1 then c.coeff q else 0 := by
  classical
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add, coeff_add, Finsupp.add_apply, ha, hb]
      split <;> simp
  | single r t =>
      rw [right_single]
      have injective := (coord (H := H)).injective
      by_cases hp : p = 1
      · subst p
        simp [coeff_single, Finsupp.single_apply, injective.eq_iff]
      · simp [coeff_single, injective.eq_iff, hp]

private def squareReindex : (H × H) ≃ (H × H) where
  toFun u := (u.2, u.1⁻¹ * u.2)
  invFun v := (v.1 * v.2⁻¹, v.1)
  left_inv := by
    rintro ⟨h, x⟩
    simp
  right_inv := by
    rintro ⟨x, y⟩
    simp

private theorem swapProductLabel (h x : H) :
    let coord := (BinaryWreathCoordinates (H := H)).1
    coord (x, x⁻¹, (1 : ZMod 2)) *
      coord (h⁻¹ * x, (h⁻¹ * x)⁻¹, (1 : ZMod 2)) =
      coord (h, x⁻¹ * h⁻¹ * x, (0 : ZMod 2)) := by
  dsimp only
  rw [odd_mul]
  simp [odd_add_odd, mul_assoc]

private theorem square {R : Type*} [CommRing R] [Nontrivial R] [Fintype H] :
    let coord := (BinaryWreathCoordinates (H := H)).1
    RootSwapOrbitSum (R := R) (H := H) ^ 2 =
      ∑ h : H, ∑ x : H, MonoidAlgebra.single (coord (h, x⁻¹ * h⁻¹ * x, 0)) (1 : R) := by
  let coord := (BinaryWreathCoordinates (H := H)).1
  let s := fun x : H => MonoidAlgebra.single (coord (x, x⁻¹, (1 : ZMod 2))) (1 : R)
  change (∑ x : H, s x) ^ 2 =
    ∑ h : H, ∑ x : H, MonoidAlgebra.single (coord (h, x⁻¹ * h⁻¹ * x, 0)) (1 : R)
  rw [pow_two, Finset.sum_mul_sum]
  calc
    (∑ x : H, ∑ y : H, s x * s y) =
        ∑ v : H × H, s v.1 * s v.2 :=
      (Fintype.sum_prod_type' fun x y => s x * s y).symm
    _ = ∑ u : H × H, s (squareReindex u).1 * s (squareReindex u).2 :=
      (Equiv.sum_comp squareReindex (fun v : H × H => s v.1 * s v.2)).symm
    _ = ∑ h : H, ∑ x : H, MonoidAlgebra.single (coord (h, x⁻¹ * h⁻¹ * x, 0)) (1 : R) := by
      rw [Fintype.sum_prod_type (fun u : H × H => s (squareReindex u).1 * s (squareReindex u).2)]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => ?_
      change MonoidAlgebra.single (coord (x, x⁻¹, 1)) (1 : R) *
        MonoidAlgebra.single (coord (h⁻¹ * x, (h⁻¹ * x)⁻¹, 1)) (1 : R) = _
      rw [MonoidAlgebra.single_mul_single, one_mul, swapProductLabel]

private theorem mem_inverse_class_iff (p q : H) :
    q ∈ (ConjClasses.mk p⁻¹).carrier ↔ ∃ x : H, x⁻¹ * p⁻¹ * x = q := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a⁻¹, by simpa only [inv_inv] using ha⟩
  · rintro ⟨x, hx⟩
    exact ⟨x⁻¹, by simpa only [inv_inv] using hx⟩

private theorem fibre_translate_iff {p q x₀ : H}
    (hx₀ : x₀⁻¹ * p⁻¹ * x₀ = q) (s : H) :
    (s * x₀)⁻¹ * p⁻¹ * (s * x₀) = q ↔
      s ∈ Subgroup.centralizer ({p} : Set H) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  change _ ↔ Commute s p
  rw [← Commute.inv_right_iff (a := s) (b := p)]
  change _ ↔ s * p⁻¹ = p⁻¹ * s
  rw [← hx₀, mul_inv_rev]
  rw [show x₀⁻¹ * s⁻¹ * p⁻¹ * (s * x₀) =
    x₀⁻¹ * (s⁻¹ * (p⁻¹ * s)) * x₀ by simp only [mul_assoc]]
  rw [mul_left_inj x₀, mul_right_inj x₀⁻¹, inv_mul_eq_iff_eq_mul, eq_comm]

private def fibre_equiv_centralizer {p q x₀ : H} (hx₀ : x₀⁻¹ * p⁻¹ * x₀ = q) :
    {x : H // x⁻¹ * p⁻¹ * x = q} ≃ ↥(Subgroup.centralizer ({p} : Set H)) where
  toFun x := ⟨(x : H) * x₀⁻¹, (fibre_translate_iff hx₀ _).mp (by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using x.property)⟩
  invFun s := ⟨(s : H) * x₀, (fibre_translate_iff hx₀ _).mpr s.property⟩
  left_inv x := Subtype.ext (by simp [mul_assoc])
  right_inv s := Subtype.ext (by simp [mul_assoc])

private theorem range_conj (p : H) :
    Set.range (conj p) = (ConjClasses.mk p⁻¹).carrier := by
  ext q
  exact (mem_inverse_class_iff p q).symm

private theorem fibre_card (p q : H) (hq : q ∈ (ConjClasses.mk p⁻¹).carrier) :
    Nat.card {x : H // conj p x = q} = Nat.card ↥(Subgroup.centralizer {p}) := by
  obtain ⟨x₀, hx₀⟩ := (mem_inverse_class_iff p q).mp hq
  exact Nat.card_congr (fibre_equiv_centralizer hx₀)

local notation "classData" => (WreathConjugacyClassSum (R := R) (H := H))
local notation "orbitSum" => (fun p : H => ∑ x : H, single (conj p x) (1 : R))
local notation "z" => (RootSwapOrbitSum (R := R) (H := H))

private theorem class_coeff [Nontrivial R] [Fintype H] [Nontrivial H]
    (C : ConjClasses H) (q : H) [Decidable (q ∈ C.carrier)] :
    (classData.1 C).coeff q = if q ∈ C.carrier then (1 : R) else 0 := by
  classical
  change ((∑ h ∈ Finset.univ.filter (· ∈ C.carrier), single h (1 : R))).coeff q = _
  simp only [coeff_sum, Finset.sum_apply', coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

private theorem class_sum [Nontrivial R] [Fintype H] [Nontrivial H]
    (p : H) :
    orbitSum p = (classData.2.2 p : R) • classData.1 (classData.2.1 p⁻¹) := by
  classical
  apply coeff_injective
  ext q
  simp only [coeff_sum, Finset.sum_apply', coeff_single, Finsupp.single_apply,
    Finset.sum_boole, coeff_smul_apply]
  change ((Finset.univ.filter (fun x : H => conj p x = q)).card : R) =
    (Nat.card ↥(Subgroup.centralizer {p}) : R) • (classData.1 (ConjClasses.mk p⁻¹)).coeff q
  rw [class_coeff]
  by_cases hq : q ∈ (ConjClasses.mk p⁻¹).carrier
  · have count : (Finset.univ.filter (fun x : H => conj p x = q)).card =
        Nat.card {x : H // conj p x = q} := by
      exact (Nat.subtype_card _ (fun x => by simp)).symm
    rw [ite_eq_left hq, smul_eq_mul, mul_one, count, fibre_card p q hq]
  · have empty : Finset.univ.filter (fun x : H => conj p x = q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hq (range_conj p ▸ ⟨x, (Finset.mem_filter.mp hx).2⟩)
    rw [ite_eq_right hq, smul_zero, empty, Finset.card_empty, Nat.cast_zero]

private theorem even_translate (a b p q : H) :
    (coord (a, b, 0))⁻¹ * coord (p, q, 0) = coord (a⁻¹ * p, b⁻¹ * q, 0) := by
  apply inv_mul_eq_iff_eq_mul.mpr
  rw [even_mul]
  simp

private theorem odd_translate (x p q : H) :
    (coord (x, x⁻¹, 1))⁻¹ * coord (p, q, 1) = coord (x * q, x⁻¹ * p, 0) := by
  apply inv_mul_eq_iff_eq_mul.mpr
  rw [odd_mul, add_zero]
  simp

private theorem even_term (c : MonoidAlgebra R H) (h x p q : H) [Decidable (h = p)] :
    (single (coord (h, conj h x, 0)) (1 : R) * β c).coeff (coord (p, q, 0)) =
      if h = p then c.coeff (x⁻¹ * p * x * q) else 0 := by
  classical
  rw [coeff_single_mul_apply, one_mul, even_translate, right_coeff]
  have first : h⁻¹ * p = 1 ↔ h = p := by
    rw [inv_mul_eq_iff_eq_mul, mul_one, eq_comm]
  by_cases hp : h = p
  · subst h
    simp [mul_inv_rev, mul_assoc]
  · simp [first, hp]

private theorem even_coeff [Nontrivial R] [Fintype H]
    (c : MonoidAlgebra R H) (p q : H) :
    (z ^ 2 * β c).coeff (coord (p, q, 0)) = ∑ x : H, c.coeff (x⁻¹ * p * x * q) := by
  classical
  simp only [square, Finset.sum_mul, coeff_sum, Finset.sum_apply', even_term]
  rw [Finset.sum_comm]
  simp

private theorem slice_coeff [Fintype H]
    (c : MonoidAlgebra R H) (p q : H) :
    (orbitSum p * c).coeff q = ∑ x : H, c.coeff (x⁻¹ * p * x * q) := by
  simp only [Finset.sum_mul, coeff_sum, Finset.sum_apply', coeff_single_mul_apply,
    one_mul, mul_inv_rev, inv_inv, mul_assoc]

-- Translating the odd target by the inverse swap summand gives an even
-- target. Its first coordinate is 1 precisely at x = q⁻¹.
private theorem odd_coeff [Nontrivial R] [Fintype H]
    (b : MonoidAlgebra R H) (p q : H) :
    (z * β b).coeff (coord (p, q, 1)) = b.coeff (q * p) := by
  classical
  simp only [RootSwapOrbitSum, Finset.sum_mul, coeff_sum, Finset.sum_apply',
    coeff_single_mul_apply, one_mul, odd_translate, right_coeff]
  rw [Finset.sum_eq_single_of_mem q⁻¹ (Finset.mem_univ _)]
  · simp
  · intro x _ hx
    exact ite_eq_right (fun h => hx (eq_inv_of_mul_eq_one_left h))

end SquareExpansionAndConjugationFibresAux

theorem SquareExpansionAndConjugationFibres : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let beta := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  let conjugate := fun p x : H => x⁻¹ * p⁻¹ * x
  let conjugationSum := fun p : H =>
    _root_.Finset.sum _root_.Finset.univ (fun x : H =>
      _root_.MonoidAlgebra.single (conjugate p x) (1 : R))
  z ^ 2 = _root_.Finset.sum _root_.Finset.univ (fun h : H =>
    _root_.Finset.sum _root_.Finset.univ (fun x : H =>
      _root_.MonoidAlgebra.single (coord (h, conjugate h x, 0)) (1 : R))) ∧
  (∀ p : H,
    let inverseClass := _root_.ConjClasses.carrier (classOf p⁻¹)
    _root_.Set.range (conjugate p) = inverseClass ∧
      ∀ q : H, q ∈ inverseClass →
        _root_.Nat.card {x : H // conjugate p x = q} = centralizerOrder p) ∧
  (∀ (c : A) (p : H),
    let slice := conjugationSum p * c
    slice = ((centralizerOrder p : R) • classSum (classOf p⁻¹)) * c ∧
      ∀ q : H,
        _root_.MonoidAlgebra.coeff (z ^ 2 * beta c) (coord (p, q, 0)) =
          _root_.MonoidAlgebra.coeff slice q ∧
        _root_.MonoidAlgebra.coeff slice q =
          _root_.Finset.sum _root_.Finset.univ (fun x : H =>
            _root_.MonoidAlgebra.coeff c (x⁻¹ * p * x * q))) ∧
  (∀ (b : A) (p q : H),
    _root_.MonoidAlgebra.coeff (z * beta b) (coord (p, q, 1)) =
      _root_.MonoidAlgebra.coeff b (q * p))
) :=
(by
  intro R H _ _ _ _ _
  dsimp only
  exact ⟨SquareExpansionAndConjugationFibresAux.square,
    fun p => ⟨SquareExpansionAndConjugationFibresAux.range_conj p,
      SquareExpansionAndConjugationFibresAux.fibre_card p⟩,
    fun c p => ⟨congrArg (· * c) (SquareExpansionAndConjugationFibresAux.class_sum p),
      fun q => ⟨(SquareExpansionAndConjugationFibresAux.even_coeff c p q).trans
        (SquareExpansionAndConjugationFibresAux.slice_coeff c p q).symm,
        SquareExpansionAndConjugationFibresAux.slice_coeff c p q⟩⟩,
    SquareExpansionAndConjugationFibresAux.odd_coeff⟩)

#print axioms SquareExpansionAndConjugationFibres
