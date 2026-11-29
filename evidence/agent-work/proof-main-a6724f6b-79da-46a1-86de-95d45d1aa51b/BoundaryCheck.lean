import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.BinaryWreathTower

set_option maxHeartbeats 2000000

noncomputable section

/-
Ian Xiao, "A one-step wreath algebra: integral presentation and modular
kernel", §2, p. 4, trivial-group paragraph after Corollary 5. The proof
uses Alphabeta Math's Steps 1 and 4 at the pinned source revision.
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L15-L18

Im–Oğuz, arXiv:2106.07776v2, §4.3, original p. 17 claims both that the
right branch and swap sum span D and that the induction endomorphism
algebra is the tensor product of D with the lower group algebra's center.
For H = C₂ = {1,a} over ℂ, z = t + (a,a)t and z² = 2(1 + (a,a)).
The term (a,a) is outside the asserted span. The first-branch conjugation
orbits consist of four even singletons and two odd pairs. Right-branch
elements, z, z² and their right translates give all six orbit sums, so
both the endomorphism algebra and the generated D have dimension six.
The proposed tensor product has dimension twelve, since the center of
ℂ[C₂] has dimension two. We follow the generated-subalgebra definition
on the same page and use it here at the distinct H = 1 boundary.
https://arxiv.org/pdf/2106.07776v2#page=17
-/

namespace TrivialBoundaryProof

open Polynomial

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev G (H : Type*) := RegularWreathProduct H C₂
private def swap : C₂ := Multiplicative.ofAdd (1 : ZMod 2)

private lemma swap_cases (a : C₂) : a = 1 ∨ a = swap := by decide +revert

private lemma swap_sq : swap ^ 2 = 1 := by decide

private def projection {H : Type*} [Group H] [Subsingleton H] : G H ≃* C₂ where
  toFun := RegularWreathProduct.rightHom
  invFun := RegularWreathProduct.inl
  left_inv a := by
    apply RegularWreathProduct.ext
    · exact Subsingleton.elim _ _
    · rfl
  right_inv q :=
    DFunLike.congr_fun
      (RegularWreathProduct.rightHom_comp_inl_eq_id (D := H) (Q := C₂)) q
  map_mul' := RegularWreathProduct.rightHom.map_mul

-- Step 1 identifies the labels of the swap orbit. With Subsingleton H,
-- the compiled coordinate sum has just the term at 1. Its base function
-- is the identity by subsingleton extensionality and its parity is 1.
private lemma orbit_eq {R H : Type*} [CommRing R] [Nontrivial R]
    [Group H] [Fintype H] [Subsingleton H] :
    RootSwapOrbitSum (R := R) (H := H) =
      MonoidAlgebra.single (RegularWreathProduct.inl swap : G H) 1 := by
  classical
  have hu : (Finset.univ : Finset H) = {1} := by
    ext h
    simp [Subsingleton.elim h 1]
  unfold RootSwapOrbitSum
  rw [hu, Finset.sum_singleton]
  congr 1
  apply RegularWreathProduct.ext
  · exact Subsingleton.elim _ _
  · rfl

private lemma orbit_mem {R H : Type*} [CommRing R] [Nontrivial R]
    [Group H] [Fintype H] :
    RootSwapOrbitSum (R := R) (H := H) ∈ WreathGeneratedAlgebra (R := R) (H := H) :=
  Algebra.subset_adjoin (Or.inr rfl)

-- Step 4 at the trivial base: the split projection is an equivalence
-- because the base function is unique. The identity and swap singletons
-- exhaust the ambient group basis, and both belong to the actual D.
private lemma generated_eq_top {R H : Type*} [CommRing R] [Nontrivial R]
    [Group H] [Fintype H] [Subsingleton H] :
    WreathGeneratedAlgebra (R := R) (H := H) = ⊤ := by
  apply Algebra.eq_top_iff.mpr
  intro x
  refine MonoidAlgebra.induction_on x ?_ (fun _ _ => Subalgebra.add_mem _)
    (fun r _ hx => Subalgebra.smul_mem _ hx r)
  intro g
  obtain ⟨a, rfl⟩ := (projection (H := H)).symm.surjective g
  rcases swap_cases a with rfl | rfl
  · exact Subalgebra.one_mem _
  · change MonoidAlgebra.single (RegularWreathProduct.inl swap : G H) 1 ∈ _
    rw [← orbit_eq]
    exact orbit_mem

private def ambientEquivTop {R M : Type*} [CommRing R] [Ring M] [Algebra R M]
    (D : Subalgebra R M) (hD : D = ⊤) : D ≃ₐ[R] M :=
  (D.equivOfEq ⊤ hD).trans Subalgebra.topEquiv

private def finEquiv : C₂ ≃ Fin 2 := Equiv.refl (Fin 2)

private theorem orderedBasis {R H : Type*} [CommRing R] [Nontrivial R]
    [Group H] [Fintype H] [Subsingleton H]
    (D : Subalgebra R (MonoidAlgebra R (G H))) (hD : D = ⊤) :
    ∃ b : Module.Basis (Fin 2) R D,
      (b 0).val = 1 ∧
      (b 1).val = MonoidAlgebra.single (RegularWreathProduct.inl swap : G H) 1 := by
  let idx := (projection (H := H)).toEquiv.trans finEquiv
  let b := ((MonoidAlgebra.basis (G H) R).reindex idx).map
    (ambientEquivTop D hD).symm.toLinearEquiv
  refine ⟨b, ?_, ?_⟩
  · simp only [b, Module.Basis.map_apply, Module.Basis.reindex_apply, MonoidAlgebra.basis_apply]
    change MonoidAlgebra.single (idx.symm 0) (1 : R) = 1
    rfl
  · simp only [b, Module.Basis.map_apply, Module.Basis.reindex_apply, MonoidAlgebra.basis_apply]
    change MonoidAlgebra.single (idx.symm 1) (1 : R) = _
    rfl

private lemma lowDegree {R : Type*} [CommRing R] (p : Polynomial R)
    (hp : p.degree < (2 : WithBot ℕ)) :
    p = C (p.coeff 0) + C (p.coeff 1) * X := by
  by_cases hz : p = 0
  · simp [hz]
  have hn : p.natDegree < 2 :=
    (natDegree_lt_iff_degree_lt hz).mpr hp
  simpa [Finset.sum_range_succ] using p.as_sum_range_C_mul_X_pow' hn

private lemma rankTwo {R A : Type*} [CommRing R] [Nontrivial R] [Ring A] [Algebra R A]
    (b : Module.Basis (Fin 2) R A) : Module.finrank R A = 2 := by
  simpa using Module.finrank_eq_card_basis b

-- Step 4 uses the quadratic at this boundary. Over the reviewed
-- commutative coefficient ring, aeval descends through the principal ideal
-- once w² = 1. The monic remainder has two coefficients, read directly
-- from the two basis coordinates. This works in characteristic two and
-- over rings with zero divisors because the divisor is monic and the
-- coordinate calculations require no scalar cancellation.
private theorem quadraticQuotient {R A : Type*} [CommRing R] [Nontrivial R]
    [Ring A] [Algebra R A] (w : A) (hw : w ^ 2 = 1)
    (b : Module.Basis (Fin 2) R A) (hb₀ : b 0 = 1) (hb₁ : b 1 = w) :
    let I := Ideal.span {((X : Polynomial R) ^ 2 - 1)}
    ∃ q : (Polynomial R ⧸ I) ≃ₐ[R] A, q (Ideal.Quotient.mk I X) = w := by
  let f : Polynomial R := X ^ 2 - 1
  let I : Ideal (Polynomial R) := Ideal.span {f}
  change ∃ q : (Polynomial R ⧸ I) ≃ₐ[R] A, q (Ideal.Quotient.mk I X) = w
  let E : Polynomial R →ₐ[R] A := aeval w
  have hf : E f = 0 := by simp [E, f, hw]
  have hI : ∀ p : Polynomial R, p ∈ I → E p = 0 := by
    intro p hp
    rcases Ideal.mem_span_singleton.mp hp with ⟨k, rfl⟩
    rw [map_mul, hf, zero_mul]
  let Q := Ideal.Quotient.liftₐ I E hI
  have Q_mk (p : Polynomial R) : Q (Ideal.Quotient.mk I p) = E p := rfl
  have evalLinear (a c : R) : E (C a + C c * X) = a • b 0 + c • b 1 := by
    simp [E, hb₀, hb₁, Algebra.smul_def]
  have hi : Function.Injective Q := by
    apply (injective_iff_map_eq_zero Q).2
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Q_mk] at hx
    have hmonic : f.Monic := monic_X_pow_sub_one (by decide : (2 : ℕ) ≠ 0)
    have hdegree : f.degree = (2 : WithBot ℕ) := by
      simpa [f] using (degree_X_pow_sub_C (R := R) (n := 2) (by decide) (1 : R))
    let r := p %ₘ f
    have hr : r.degree < (2 : WithBot ℕ) := by
      rw [← hdegree]
      exact degree_modByMonic_lt p hmonic
    have hp : r + f * (p /ₘ f) = p := modByMonic_add_div p f
    have hz : E r = 0 := by
      simpa [map_add, map_mul, hf] using (congrArg E hp).trans hx
    rw [lowDegree r hr, evalLinear] at hz
    have ha : r.coeff 0 = 0 := by
      simpa [Module.Basis.repr_self] using
        congrArg (fun y : A => b.repr y 0) hz
    have hc : r.coeff 1 = 0 := by
      simpa [Module.Basis.repr_self] using
        congrArg (fun y : A => b.repr y 1) hz
    have hr0 : r = 0 := by
      rw [lowDegree r hr, ha, hc]
      simp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr ((modByMonic_eq_zero_iff_dvd hmonic).mp hr0)
  have hs : Function.Surjective Q := by
    intro y
    refine ⟨Ideal.Quotient.mk I (C (b.repr y 0) + C (b.repr y 1) * X), ?_⟩
    rw [Q_mk, evalLinear]
    simpa only [Fin.sum_univ_two] using b.sum_repr y
  refine ⟨AlgEquiv.ofBijective Q ⟨hi, hs⟩, ?_⟩
  change E X = w
  exact aeval_X w

private theorem boundary {R H : Type*} [CommRing R] [Nontrivial R]
    [Group H] [Fintype H] [Subsingleton H] :
    let s := Multiplicative.ofAdd (1 : ZMod 2)
    let z := RootSwapOrbitSum (R := R) (H := H)
    let D := WreathGeneratedAlgebra (R := R) (H := H)
    let I := Ideal.span {((Polynomial.X : Polynomial R) ^ 2 - 1)}
    z = MonoidAlgebra.single (RegularWreathProduct.inl s) (1 : R) ∧
    D = ⊤ ∧
    (∃ (e : D ≃ₐ[R] MonoidAlgebra R (Multiplicative (ZMod 2)))
      (q : (Polynomial R ⧸ I) ≃ₐ[R] D),
      (∀ d : D, e d = MonoidAlgebra.mapDomainAlgHom R R RegularWreathProduct.rightHom d.val) ∧
      (q (Ideal.Quotient.mk I Polynomial.X)).val = z) ∧
    (∃ b : Module.Basis (Fin 2) R D, (b 0).val = 1 ∧ (b 1).val = z) := by
  dsimp only
  let D := WreathGeneratedAlgebra (R := R) (H := H)
  let z := RootSwapOrbitSum (R := R) (H := H)
  have hz : z = MonoidAlgebra.single (RegularWreathProduct.inl swap : G H) 1 := orbit_eq
  have hD : D = ⊤ := generated_eq_top
  let d : D := ⟨z, orbit_mem⟩
  have hd : d ^ 2 = 1 := by
    apply Subtype.ext
    change z ^ 2 = 1
    rw [hz, MonoidAlgebra.single_pow, ← map_pow, swap_sq, map_one, one_pow,
      MonoidAlgebra.one_def]
  obtain ⟨b, hb₀, hb₁⟩ := orderedBasis D hD
  rw [← hz] at hb₁
  obtain ⟨q, hq⟩ := quadraticQuotient d hd b (Subtype.ext hb₀) (Subtype.ext hb₁)
  let e := (ambientEquivTop D hD).trans (MonoidAlgebra.domCongr R R (projection (H := H)))
  exact ⟨hz, hD, ⟨e, q, fun _ => rfl, congrArg Subtype.val hq⟩, ⟨b, hb₀, hb₁⟩⟩

end TrivialBoundaryProof

theorem TrivialGroupBoundary : (∀ {R : Type*} [_root_.CommRing R] [_root_.Nontrivial R],
  (∀ {H : Type*} [_root_.Group H] [_root_.Fintype H] [_root_.Subsingleton H],
    let s := _root_.Multiplicative.ofAdd (1 : _root_.ZMod 2)
    let z := _root_.RootSwapOrbitSum (R := R) (H := H)
    let D := _root_.WreathGeneratedAlgebra (R := R) (H := H)
    let I := _root_.Ideal.span
      {((_root_.Polynomial.X : _root_.Polynomial R) ^ 2 - 1)}
    z = _root_.MonoidAlgebra.single (_root_.RegularWreathProduct.inl s) (1 : R) ∧
    D = ⊤ ∧
    (∃ (e : ↥D ≃ₐ[R] _root_.MonoidAlgebra R (_root_.Multiplicative (_root_.ZMod 2)))
        (q : (_root_.Polynomial R ⧸ I) ≃ₐ[R] ↥D),
      (∀ d : ↥D, e d = _root_.MonoidAlgebra.mapDomainAlgHom R R
        _root_.RegularWreathProduct.rightHom d.val) ∧
      (q (_root_.Ideal.Quotient.mk I _root_.Polynomial.X)).val = z) ∧
    (∃ b : _root_.Module.Basis (_root_.Fin 2) R ↥D, (b 0).val = 1 ∧ (b 1).val = z)) ∧
  (letI : _root_.Group (_root_.BinaryWreathTower 0) :=
      _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct
        (_root_.Multiplicative (_root_.ZMod 2)) 0));
    letI : _root_.Fintype (_root_.BinaryWreathTower 0) :=
      _root_.inferInstanceAs (_root_.Fintype _root_.PUnit);
    _root_.Module.finrank R
      ↥(_root_.WreathGeneratedAlgebra (R := R) (H := _root_.BinaryWreathTower 0)) = 2)) :=
(by
  intro R _ _
  constructor
  · intro H _ _ _
    exact TrivialBoundaryProof.boundary (R := R) (H := H)
  -- At tower level zero the compiled group is definitionally PUnit.
  -- Reuse the ordered basis with the reviewed Group and Fintype instances.
  let : Group (BinaryWreathTower 0) :=
    inferInstanceAs (Group (IteratedWreathProduct (Multiplicative (ZMod 2)) 0))
  let : Fintype (BinaryWreathTower 0) := inferInstanceAs (Fintype PUnit)
  let : Subsingleton (BinaryWreathTower 0) := inferInstanceAs (Subsingleton PUnit)
  obtain ⟨b, _, _⟩ := (TrivialBoundaryProof.boundary (R := R) (H := BinaryWreathTower 0)).2.2.2
  exact TrivialBoundaryProof.rankTwo (R := R)
    (A := ↥(WreathGeneratedAlgebra (R := R) (H := BinaryWreathTower 0))) b)

#print axioms TrivialGroupBoundary
#print axioms RootSwapOrbitSum
#print axioms WreathGeneratedAlgebra
#print axioms BinaryWreathTower
