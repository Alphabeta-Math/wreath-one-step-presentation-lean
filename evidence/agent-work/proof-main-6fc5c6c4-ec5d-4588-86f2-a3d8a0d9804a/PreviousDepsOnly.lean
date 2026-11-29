import WreathPresentation.SwapSummandConjugation
import WreathPresentation.SquareExpansionAndConjugationFibres
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.WreathCommutatorSum
import WreathPresentation.WreathConjugacyClassSum
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

/- SOURCE WreathProofs.WreathCubicRelation; origin=root; SHA256 b26c99340a1b1c8d6183c5b82446ac0c3e66b408d2586f810431bba1ba390d52
   Original source: WreathProofs/WreathCubicRelation.lean, Alphabeta Math,
   Apache-2.0, revision bfb1560237b2512129b132ba1d547ec4d5765da7.
   https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/compat/native4.36/StandaloneWreathMixedHom.lean#L2172-L2285
   The declaration bodies below are from the native4.36 compatibility
   export. WreathNormalFormMap already supplies the six shared branch
   declarations: C2, W, right, rightHom, rightAlg and rightAlg_single. -/

/- English: For every finite group H, over any commutative semiring k in k[H wreath C2], let
 t = sum_h (h,h^-1;swap), and let kappa be the sum over ordered pairs
 (u,v) of (1,u*v*u^-1*v^-1;identity). Then t^3 = kappa*t.
 The proof reindexes the triple expansion by the explicit group-word bijection
 (a,b,c) -> (h=a*b^-1*c,u=a^-1*b,v=h^-1*a).
-/
noncomputable section
namespace WreathCubic
def z : C2 := Multiplicative.ofAdd 1
lemma zz : z*z=1 := by decide
lemma zi : z⁻¹=z := by decide
lemma zn : z≠1 := by decide
lemma c2_cases (q : C2) : q=1 ∨ q=z := by
  have hv : (Multiplicative.toAdd q).val < 2 := (Multiplicative.toAdd q).val_lt
  have h : (Multiplicative.toAdd q).val=0 ∨ (Multiplicative.toAdd q).val=1 := by omega
  rcases h with h | h
  · left
    change Multiplicative.toAdd q = 0
    apply ZMod.val_injective 2
    simpa using h
  · right
    change Multiplicative.toAdd q = 1
    apply ZMod.val_injective 2
    simpa [ZMod.val_one_eq_one_mod] using h

variable {H : Type*} [Group H]
variable {k : Type*} [CommSemiring k]
def term (h : H) : W H := ⟨fun q => if q=1 then h else h⁻¹,z⟩
def comm (u v : H) : H := u*v*u⁻¹*v⁻¹

lemma triple_word (h u v : H) :
    term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹) =
      right (comm u v) * term h := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [term,right,comm,RegularWreathProduct.mul_left,zz,zi,zn] <;> group
  · simp [term,right,RegularWreathProduct.mul_right,zz]

def indexEquiv : (H × H × H) ≃ (H × H × H) where
  toFun x := (x.1*x.2.2,x.1*x.2.2*x.2.1,x.1*x.2.2*x.2.1*x.2.2⁻¹)
  invFun x :=
    let h := x.1*x.2.1⁻¹*x.2.2
    (h,x.1⁻¹*x.2.1,h⁻¹*x.1)
  left_inv x := by rcases x with ⟨h,u,v⟩; dsimp; ext <;> group
  right_inv x := by rcases x with ⟨a,b,c⟩; dsimp; ext <;> group

variable [Fintype H]
abbrev R := MonoidAlgebra k (W H)
def T : R (k:=k) (H:=H) := ∑ h : H, MonoidAlgebra.single (term h) 1
def K : R (k:=k) (H:=H) := ∑ u : H, ∑ v : H, MonoidAlgebra.single (right (comm u v)) 1
def kappa : MonoidAlgebra k H := ∑ u : H, ∑ v : H, MonoidAlgebra.single (comm u v) 1

lemma K_eq_rightAlg : K (k:=k) (H:=H) = rightAlg (kappa (k:=k) (H:=H)) := by
  simp [K,kappa,map_sum]

theorem cubic : T (k:=k) (H:=H)^3 = K (k:=k) (H:=H) * T (k:=k) (H:=H) := by
  classical
  have reindex :
      (∑ a : H, ∑ b : H, ∑ c : H,
        (MonoidAlgebra.single (term a * term b * term c) 1 : R (k:=k) (H:=H))) =
      (∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹)) 1 : R (k:=k) (H:=H))) := by
    have h := Equiv.sum_comp (indexEquiv (H:=H))
      (fun x : H × H × H => (MonoidAlgebra.single (term x.1 * term x.2.1 * term x.2.2) 1 : R (k:=k) (H:=H)))
    simpa [Fintype.sum_prod_type,indexEquiv] using h.symm
  calc
    T^3 = ∑ a : H, ∑ b : H, ∑ c : H,
        (MonoidAlgebra.single (term a * term b * term c) 1 : R (k:=k) (H:=H)) := by
      simp [T,pow_succ,Finset.sum_mul,Finset.mul_sum,MonoidAlgebra.single_mul_single]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹)) 1 : R (k:=k) (H:=H)) := reindex
    _ = ∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (right (comm u v) * term h) 1 : R (k:=k) (H:=H)) := by
      simp only [triple_word]
    _ = K*T := by
      simp only [K,T,Finset.sum_mul,Finset.mul_sum,MonoidAlgebra.single_mul_single,one_mul]

end WreathCubic

theorem WreathCubicRelation {k H : Type*} [CommSemiring k] [Group H] [Fintype H] :
    (WreathCubic.T (k:=k) (H:=H)) ^ 3 =
      WreathCubic.rightAlg (WreathCubic.kappa (k:=k) (H:=H)) * WreathCubic.T := by
  rw [← WreathCubic.K_eq_rightAlg]
  exact WreathCubic.cubic

end

/-
Ian Xiao, A one-step wreath algebra: integral presentation and modular
kernel, §1, p. 2, Lemma 1. Steps 1–3 in Alphabeta Math's
sources/prior-art-and-kernel.md (article revision
a8b0f80b5ff6f2b396350995639dec4b47042dcb) describe centrality, the cubic,
and the coefficient slices. Step 1 uses the two conjugations proved by
SwapSummandConjugation. For the cubic in Step 2 we use the checked
native4.36 triple-sum reindexing above. It gives the branch factor on the
left. The pair equivalence (u,v) ↦ (v⁻¹,u⁻¹) reconciles the commutator
words and the swap labels agree definitionally. Step 3 uses the compiled
SquareExpansionAndConjugationFibres for the nonzero-parity contributions
and the class-sum scalar identity. The local parity checks supply the
missing zero terms of the normal-form map over the reviewed ring.
The coefficient identities and the fibre count require no cancellation.
Step 3's later cancellation of |H|−1 over ℂ does not extend to every
reviewed ring: |H|−1 vanishes for H = C₃ over 𝔽₂ although |H| is regular.

The historical source Im–Oğuz, arXiv:2106.07776v2, §4.3, original p. 17,
claims that the right branch and the swap orbit sum span the algebra,
and asserts a tensor product description of the induction endomorphisms.
For H = C₂ = {1,a} over ℂ, z² = 2(1 + (a,a;0)), with (a,a;0) outside
that span. The endomorphism space has six first-branch orbit sums (four
even singletons and two odd pairs). The generated algebra attains all
six using the right translates of 1, z and z², so tensoring it with the
two-dimensional branch center would give dimension twelve. The
calculations below take place in the ambient group algebra for the
actual generators of Xiao's Lemma 1.
-/

namespace WreathCentralityCoefficientsAux

open scoped BigOperators
open MonoidAlgebra

private theorem center_of_basis {R M : Type*} [CommRing R] [Monoid M]
    (a : MonoidAlgebra R M) (h : ∀ g, Commute (of R M g) a) :
    a ∈ Subring.center (MonoidAlgebra R M) := by
  rw [Subring.mem_center_iff]
  intro b
  induction b using MonoidAlgebra.induction_on with
  | of g => exact h g
  | add x y hx hy => simp only [add_mul, mul_add, hx, hy]
  | smul r x hx => simp only [smul_mul_assoc, mul_smul_comm, hx]

-- Conjugation invariance of the sum follows from a permutation of its indices.
private theorem commute_sum {R M I : Type*} [CommSemiring R] [Group M] [Fintype I]
    (g : M) (f : I → MonoidAlgebra R M) (e : I ≃ I)
    (h : ∀ i, of R M g * f i * of R M g⁻¹ = f (e i)) :
    Commute (of R M g) (∑ i, f i) := by
  have hsum : of R M g * (∑ i, f i) * of R M g⁻¹ = ∑ i, f i := by
    simp only [Finset.mul_sum, Finset.sum_mul, h]
    exact e.sum_comp f
  have hinv : of R M g⁻¹ * of R M g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  exact (show of R M g * (∑ i, f i) = (∑ i, f i) * of R M g from
    calc
      _ = (of R M g * (∑ i, f i) * of R M g⁻¹) * of R M g := by
        rw [mul_assoc _ (of R M g⁻¹), hinv, mul_one]
      _ = _ := by rw [hsum])

variable {R H : Type*} [CommRing R] [Group H]

private noncomputable abbrev coord : (H × H × ZMod 2) ≃ WreathCubic.W H :=
  (BinaryWreathCoordinates (H := H)).1

local notation "β" => (WreathCubic.rightAlg (k := R) (H := H))
local notation "Z" => (RootSwapOrbitSum (R := R) (H := H))
local notation "Ω" => (WreathCommutatorSum R H)

private theorem even_mul (a b x y : H) (e : ZMod 2) :
    coord (a, b, 0) * coord (x, y, e) = coord (a * x, b * y, e) :=
  (BinaryWreathCoordinates (H := H)).2.1 a b x y e

private theorem odd_mul (a b x y : H) (e : ZMod 2) :
    coord (a, b, 1) * coord (x, y, e) = coord (a * y, b * x, 1 + e) :=
  (BinaryWreathCoordinates (H := H)).2.2 a b x y e

private theorem odd_add_odd : (1 : ZMod 2) + 1 = 0 := by decide

private theorem swapSum_center [Fintype H] [Nontrivial R] [Nontrivial H] :
    Z ∈ Subring.center (MonoidAlgebra R (WreathCubic.W H)) := by
  apply center_of_basis
  intro g
  let basis := of R (WreathCubic.W H)
  let summand := fun x : H => basis (coord (x, x⁻¹, 1))
  let swap := coord ((1 : H), 1, 1)
  have hConj := SwapSummandConjugation (R := R) (H := H)
  have hEven (a b : H) : Commute (basis (coord (a, b, 0))) Z :=
    commute_sum (coord (a, b, 0)) summand
      ((Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)) (hConj.1 a b)
  have hSwap : Commute (basis swap) Z :=
    commute_sum swap summand (Equiv.inv H) hConj.2
  obtain ⟨⟨a, b, e⟩, rfl⟩ := (coord (H := H)).surjective g
  have he : e = 0 ∨ e = 1 := WreathCubic.c2_cases (Multiplicative.ofAdd e)
  rcases he with rfl | rfl
  · exact hEven a b
  · have hFactor : coord (a, b, 0) * swap = coord (a, b, 1) := by
      simp [swap, even_mul]
    rw [← hFactor, map_mul]
    exact (hEven a b).mul_left hSwap

private theorem commutatorSum_center [Fintype H] [Nontrivial R] [Nontrivial H] :
    Ω ∈ Subring.center (MonoidAlgebra R H) := by
  apply center_of_basis
  intro g
  let f := fun uv : H × H => of R H (uv.2⁻¹ * uv.1⁻¹ * uv.2 * uv.1)
  have hsum : Ω = ∑ uv, f uv := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hsum]
  let conjugate := MulAut.conj g
  apply commute_sum g f (conjugate.toEquiv.prodCongr conjugate.toEquiv)
  intro uv
  change of R H g * of R H (uv.2⁻¹ * uv.1⁻¹ * uv.2 * uv.1) * of R H g⁻¹ =
    of R H ((conjugate uv.2)⁻¹ * (conjugate uv.1)⁻¹ * conjugate uv.2 * conjugate uv.1)
  rw [← map_mul, ← map_mul, ← map_inv, ← map_inv]
  rw [← map_mul conjugate, ← map_mul conjugate, ← map_mul conjugate]
  rfl

private theorem kappa_eq_commutatorSum [Fintype H] [Nontrivial R] [Nontrivial H] :
    WreathCubic.kappa (k := R) (H := H) = Ω := by
  let e : H × H ≃ H × H := (Equiv.prodComm H H).trans
    ((Equiv.inv H).prodCongr (Equiv.inv H))
  let f := fun uv : H × H => single (WreathCubic.comm uv.1 uv.2) (1 : R)
  have h := e.sum_comp f
  simp only [Fintype.sum_prod_type] at h
  simpa [e, f, WreathCubic.comm, WreathCubic.kappa, WreathCommutatorSum] using h.symm

private theorem swapSum_cubic [Fintype H] [Nontrivial R] [Nontrivial H] :
    Z ^ 3 = β Ω * Z := by
  have h := WreathCubicRelation (k := R) (H := H)
  rw [kappa_eq_commutatorSum] at h
  exact h

-- This uniform right-branch coefficient check also detects odd support.
private theorem beta_coeff (c : MonoidAlgebra R H) (p q : H) (e : ZMod 2)
    [Decidable (p = 1 ∧ e = 0)] :
    (β c).coeff (coord (p, q, e)) = if p = 1 ∧ e = 0 then c.coeff q else 0 := by
  classical
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add, coeff_add, Finsupp.add_apply, ha, hb]
      split <;> simp
  | single r t =>
      have hsingle : β (single r t) = single (coord (1, r, 0)) t :=
        WreathCubic.rightAlg_single r t
      rw [hsingle]
      have hcoord : coord (1, r, 0) = coord (p, q, e) ↔ p = 1 ∧ e = 0 ∧ r = q := by
        rw [(coord (H := H)).injective.eq_iff]
        simp only [Prod.mk.injEq]
        tauto
      simp only [coeff_single, Finsupp.single_apply, hcoord]
      by_cases hp : p = 1 <;> by_cases he : e = 0 <;> simp [hp, he]

private theorem left_even_coeff_odd (c : MonoidAlgebra R H) (a b p q : H) :
    (single (coord (a, b, 0)) (1 : R) * β c).coeff (coord (p, q, 1)) = 0 := by
  classical
  have ht : (coord (a, b, 0))⁻¹ * coord (p, q, 1) = coord (a⁻¹ * p, b⁻¹ * q, 1) := by
    apply inv_mul_eq_iff_eq_mul.mpr
    rw [even_mul]
    simp
  rw [coeff_single_mul_apply, ht, beta_coeff]
  simp

private theorem left_odd_coeff_even (c : MonoidAlgebra R H) (a b p q : H) :
    (single (coord (a, b, 1)) (1 : R) * β c).coeff (coord (p, q, 0)) = 0 := by
  classical
  have ht : (coord (a, b, 1))⁻¹ * coord (p, q, 0) = coord (b⁻¹ * q, a⁻¹ * p, 1) := by
    apply inv_mul_eq_iff_eq_mul.mpr
    rw [odd_mul, odd_add_odd]
    simp
  rw [coeff_single_mul_apply, ht, beta_coeff]
  simp

private theorem normalForm_coeff [Fintype H] [Nontrivial R] [Nontrivial H]
    (a b c : MonoidAlgebra R H) (p q : H) [dec : Decidable (p = 1)] :
    (WreathNormalFormMap (R := R) (H := H) (a, b, c)).coeff (coord (p, q, 0)) =
      (if p = 1 then a.coeff q else 0) + ∑ x : H, c.coeff (x⁻¹ * p * x * q) ∧
    (WreathNormalFormMap (R := R) (H := H) (a, b, c)).coeff (coord (p, q, 1)) =
      b.coeff (q * p) := by
  classical
  have hexpand := SquareExpansionAndConjugationFibres (R := R) (H := H)
  have hEven := (hexpand.2.2.1 c p).2 q
  have hZeroOdd : (Z * β b).coeff (coord (p, q, 0)) = 0 := by
    simp only [RootSwapOrbitSum, Finset.sum_mul, coeff_sum, Finset.sum_apply',
      left_odd_coeff_even, Finset.sum_const_zero]
  have hZeroEven : (Z ^ 2 * β c).coeff (coord (p, q, 1)) = 0 := by
    simp only [hexpand.1, Finset.sum_mul, coeff_sum, Finset.sum_apply',
      left_even_coeff_odd, Finset.sum_const_zero]
  change (β a + Z * β b + Z ^ 2 * β c).coeff (coord (p, q, 0)) = _ ∧
    (β a + Z * β b + Z ^ 2 * β c).coeff (coord (p, q, 1)) = _
  constructor
  · simp only [coeff_add, Finsupp.add_apply, hZeroOdd, add_zero, hEven.1, hEven.2]
    rw [beta_coeff]
    simp
  · simp only [coeff_add, Finsupp.add_apply, hZeroEven, add_zero, hexpand.2.2.2]
    rw [beta_coeff]
    simp

end WreathCentralityCoefficientsAux

theorem CentralityCubicRelationAndCoefficients : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  letI : _root_.DecidableEq H := _root_.Classical.decEq H
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let beta := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega := _root_.WreathCommutatorSum R H
  let psi := _root_.WreathNormalFormMap (R := R) (H := H)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  z ∈ _root_.Subring.center B ∧
  omega ∈ _root_.Subring.center A ∧
  z ^ 3 = beta omega * z ∧
  (∀ (a b c : A) (p q : H),
    _root_.MonoidAlgebra.coeff (psi (a, b, c)) (coord (p, q, 0)) =
      (if p = 1 then _root_.MonoidAlgebra.coeff a q else 0) +
        _root_.Finset.sum _root_.Finset.univ (fun x : H =>
          _root_.MonoidAlgebra.coeff c (x⁻¹ * p * x * q)) ∧
    _root_.MonoidAlgebra.coeff (psi (a, b, c)) (coord (p, q, 1)) =
      _root_.MonoidAlgebra.coeff b (q * p)) ∧
  (∀ (c : A) (p : H),
    let slice :=
      (_root_.Finset.sum _root_.Finset.univ (fun x : H =>
        _root_.MonoidAlgebra.single (x⁻¹ * p⁻¹ * x) (1 : R))) * c
    slice = ((centralizerOrder p : R) • classSum (classOf p⁻¹)) * c ∧
    ∀ q : H,
      _root_.MonoidAlgebra.coeff (z ^ 2 * beta c) (coord (p, q, 0)) =
        _root_.MonoidAlgebra.coeff slice q)
) :=
(by
  intro R H _ _ _ _ _
  dsimp only
  refine ⟨WreathCentralityCoefficientsAux.swapSum_center,
    WreathCentralityCoefficientsAux.commutatorSum_center,
    WreathCentralityCoefficientsAux.swapSum_cubic, ?_, ?_⟩
  · intro a b c p q
    exact WreathCentralityCoefficientsAux.normalForm_coeff a b c p q
      (dec := Classical.decEq H p 1)
  · intro c p
    obtain ⟨hslice, hcoeff⟩ := (SquareExpansionAndConjugationFibres (R := R) (H := H)).2.2.1 c p
    exact ⟨hslice, fun q => (hcoeff q).1⟩)

#print axioms CentralityCubicRelationAndCoefficients
