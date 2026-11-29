import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.BinaryWreathTower

set_option maxHeartbeats 2000000

/-
Ian Xiao, §2, p. 4 (paragraph after Corollary 5). Step 1 of Alphabeta
Math's numbered proof in sources/prior-art-and-kernel.md identifies the orbit
labels. Here H is subsingleton, so the reviewed RootSwapOrbitSum reduces to
the one label at x = 1. The split wreath projection then identifies every
group element with either the identity or the swap.

Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17 claims that the right-branch
elements and swap orbit sum span D and that the induction endomorphism
algebra decomposes as the center tensored with D. At H = C₂ = {1,a}
over ℂ, z = t + (a,a)t has square 2(1 + (a,a)), with (a,a) outside
the claimed span. The first-branch conjugation action has four singleton
even orbits and two odd orbits. Their sums lie in the generated algebra:
the right-branch elements, z, z² and their right translates span all six.
Thus the endomorphism algebra has dimension six, whereas tensoring D with
the two-dimensional center gives dimension twelve. Here D is the actual
generated subalgebra defined later on that page.
https://arxiv.org/pdf/2106.07776v2#page=17
-/
private theorem trivialBoundary_swap
    {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Subsingleton H] :
    RootSwapOrbitSum (R := R) (H := H) =
      MonoidAlgebra.single (RegularWreathProduct.inl (Multiplicative.ofAdd (1 : ZMod 2))) (1 : R) := by
  let : Unique H := uniqueOfSubsingleton 1
  unfold RootSwapOrbitSum
  rw [Finset.univ_unique, Finset.sum_singleton]
  congr 1
  exact RegularWreathProduct.ext (Subsingleton.elim _ _) rfl

private def trivialBoundary_projection
    (H : Type*) [Group H] [Subsingleton H] :
    RegularWreathProduct H (Multiplicative (ZMod 2)) ≃* Multiplicative (ZMod 2) :=
  { (RegularWreathProduct.rightHom :
      RegularWreathProduct H (Multiplicative (ZMod 2)) →* Multiplicative (ZMod 2)) with
    invFun := RegularWreathProduct.inl
    left_inv := fun _ => RegularWreathProduct.ext (Subsingleton.elim _ _) rfl
    right_inv := fun q =>
      DFunLike.congr_fun (RegularWreathProduct.rightHom_comp_inl_eq_id
        (D := H) (Q := Multiplicative (ZMod 2))) q }

-- Reindex the ambient group basis by the split projection onto the two
-- elements of C₂. Since both basis vectors lie in the reviewed generated
-- subalgebra, it is top and the ordered basis restricts to it.
private theorem trivialBoundary_top_basis
    {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Subsingleton H] :
    let D := WreathGeneratedAlgebra (R := R) (H := H)
    D = ⊤ ∧ ∃ b : Module.Basis (Fin 2) R ↥D,
      (b 0).val = 1 ∧ (b 1).val = RootSwapOrbitSum (R := R) (H := H) := by
  let D := WreathGeneratedAlgebra (R := R) (H := H)
  let z := RootSwapOrbitSum (R := R) (H := H)
  let G := RegularWreathProduct H (Multiplicative (ZMod 2))
  change D = ⊤ ∧ ∃ b : Module.Basis (Fin 2) R ↥D, (b 0).val = 1 ∧ (b 1).val = z
  have hz : z ∈ D := Algebra.subset_adjoin (Or.inr (Set.mem_singleton z))
  let index : Multiplicative (ZMod 2) ≃ Fin 2 := Equiv.refl (Fin 2)
  let w := (trivialBoundary_projection H).toEquiv.trans index
  let B : Module.Basis (Fin 2) R (MonoidAlgebra R G) :=
    (MonoidAlgebra.basis G R).reindex w
  have hB0 : B 0 = 1 := by
    rw [Module.Basis.reindex_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.one_def]
    rfl
  have hB1 : B 1 = z := by
    have hs : z = _ := trivialBoundary_swap (R := R) (H := H)
    rw [hs, Module.Basis.reindex_apply, MonoidAlgebra.basis_apply]
    rfl
  have htop : D = ⊤ := by
    apply top_unique
    intro x _
    have hx := B.sum_repr x
    rw [Fin.sum_univ_two, hB0, hB1] at hx
    rw [← hx]
    exact D.add_mem (D.smul_mem (D.one_mem) _) (D.smul_mem hz _)
  let e : ↥D ≃ₐ[R] MonoidAlgebra R G :=
    (Subalgebra.equivOfEq D ⊤ htop).trans Subalgebra.topEquiv
  let b := B.map e.symm.toLinearEquiv
  have hval (i : Fin 2) : (b i).val = B i := by
    rw [Module.Basis.map_apply]
    exact e.apply_symm_apply (B i)
  exact ⟨htop, b, (hval 0).trans hB0, (hval 1).trans hB1⟩

/-
Step 4 of the numbered proof calls for the quadratic monic reduction at
H = 1. Step 3 uses nonidentity base elements, which are absent here.
The two singleton basis vectors give the independent coefficients over
any nonzero commutative R, including in characteristic two. This uses the ordinary commutative principal ideal of R[X].
-/
private theorem trivialBoundary_quadratic
    {R A : Type*} [CommRing R] [Nontrivial R] [Ring A] [Algebra R A]
    (t : A) (ht : t ^ 2 = 1) (b : Module.Basis (Fin 2) R A)
    (h0 : b 0 = 1) (h1 : b 1 = t) :
    let I := Ideal.span {((Polynomial.X : Polynomial R) ^ 2 - 1)}
    ∃ q : (Polynomial R ⧸ I) ≃ₐ[R] A,
      q (Ideal.Quotient.mk I Polynomial.X) = t := by
  let f : Polynomial R := Polynomial.X ^ 2 - 1
  let I := Ideal.span {f}
  change ∃ q : (Polynomial R ⧸ I) ≃ₐ[R] A, q (Ideal.Quotient.mk I Polynomial.X) = t
  let E : Polynomial R →ₐ[R] A := Polynomial.aeval t
  have hf : E f = 0 := by
    simp [E, f, ht]
  have hI : ∀ p ∈ I, E p = 0 := by
    intro p hp
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, hf, zero_mul]
  let L := Ideal.Quotient.liftₐ I E hI
  have hL (p : Polynomial R) : L (Ideal.Quotient.mk I p) = E p :=
    Ideal.Quotient.lift_mk I E.toRingHom hI
  have evalLinear (a c : R) :
      E (Polynomial.C a + Polynomial.C c * Polynomial.X) = a • b 0 + c • b 1 := by
    simp only [E, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      h0, h1, Algebra.smul_def, mul_one]
  have surj : Function.Surjective L := by
    intro x
    refine ⟨Ideal.Quotient.mk I
      (Polynomial.C (b.repr x 0) + Polynomial.C (b.repr x 1) * Polynomial.X), ?_⟩
    rw [hL, evalLinear]
    simpa only [Fin.sum_univ_two] using b.sum_repr x
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro y hy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hL] at hy
    let r := p %ₘ f
    have hdiv : r + f * (p /ₘ f) = p := Polynomial.modByMonic_add_div p f
    have hrEval : E r = 0 := by
      simpa only [map_add, map_mul, hf, zero_mul, add_zero, hy] using congrArg E hdiv
    have hr : r = 0 := by
      by_contra hn
      have hfMonic : f.Monic := Polynomial.monic_X_pow_sub_one (by decide : 2 ≠ 0)
      have hfDeg : f.degree = 2 := by
        simpa only [Polynomial.C_1, Nat.cast_ofNat] using
          (Polynomial.degree_X_pow_sub_C (R := R) (n := 2) (by decide) 1)
      have hd := Polynomial.degree_modByMonic_lt p hfMonic
      rw [hfDeg] at hd
      have hrDeg : r.natDegree < 2 := (Polynomial.natDegree_lt_iff_degree_lt hn).2 hd
      have hexp : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
        simpa [Finset.sum_range_succ] using Polynomial.as_sum_range_C_mul_X_pow' r hrDeg
      have hcoeff : r.coeff 0 • b 0 + r.coeff 1 • b 1 = 0 := by
        rwa [hexp, evalLinear] at hrEval
      have ha := congrArg (fun x : A => b.repr x 0) hcoeff
      have hc := congrArg (fun x : A => b.repr x 1) hcoeff
      simp [Module.Basis.repr_self] at ha hc
      exact hn (by rw [hexp, ha, hc]; simp)
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨p /ₘ f, by simpa [hr] using hdiv.symm⟩
  exact ⟨AlgEquiv.ofBijective L ⟨inj, surj⟩, (hL Polynomial.X).trans (Polynomial.aeval_X t)⟩

theorem TrivialGroupBoundary : (
∀ {R : Type*} [_root_.CommRing R] [_root_.Nontrivial R],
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
      ↥(_root_.WreathGeneratedAlgebra (R := R) (H := _root_.BinaryWreathTower 0)) = 2)
) :=
(by
  intro R _ _
  constructor
  · intro H _ _ _
    dsimp only
    let C := Multiplicative (ZMod 2)
    let s : C := Multiplicative.ofAdd (1 : ZMod 2)
    let z := RootSwapOrbitSum (R := R) (H := H)
    let D := WreathGeneratedAlgebra (R := R) (H := H)
    have hz : z = MonoidAlgebra.single (RegularWreathProduct.inl s) (1 : R) :=
      trivialBoundary_swap
    obtain ⟨hD, b, hb0, hb1⟩ := trivialBoundary_top_basis (R := R) (H := H)
    change D = ⊤ at hD
    change (b 1).val = z at hb1
    let d : ↥D ≃ₐ[R] MonoidAlgebra R (RegularWreathProduct H C) :=
      (Subalgebra.equivOfEq D ⊤ hD).trans Subalgebra.topEquiv
    let e := d.trans (MonoidAlgebra.domCongr R R (trivialBoundary_projection H))
    have he (x : ↥D) : e x = MonoidAlgebra.mapDomainAlgHom R R
        RegularWreathProduct.rightHom x.val := rfl
    have ht : (b 1) ^ 2 = 1 := by
      apply Subtype.ext
      have hs : s ^ 2 = 1 := by decide
      change (b 1).val ^ 2 = 1
      rw [hb1, hz, pow_two, MonoidAlgebra.single_mul_single, mul_one,
        ← map_mul, ← pow_two, hs, map_one, MonoidAlgebra.one_def]
    obtain ⟨q, hq⟩ := trivialBoundary_quadratic (b 1) ht b
      (Subtype.ext hb0) rfl
    exact ⟨hz, hD, ⟨e, q, he, (congrArg Subtype.val hq).trans hb1⟩, b, hb0, hb1⟩
  · change Module.finrank R ↥(WreathGeneratedAlgebra (R := R) (H := PUnit)) = 2
    obtain ⟨_, b, _, _⟩ := trivialBoundary_top_basis (R := R) (H := PUnit)
    simpa using Module.finrank_eq_card_basis b)

#print axioms TrivialGroupBoundary
