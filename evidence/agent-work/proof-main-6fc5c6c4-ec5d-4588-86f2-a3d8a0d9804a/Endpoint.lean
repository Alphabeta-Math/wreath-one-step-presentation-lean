import WreathPresentation.SwapSummandConjugation
import WreathPresentation.SquareExpansionAndConjugationFibres
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.WreathCommutatorSum
import WreathPresentation.WreathConjugacyClassSum
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

open scoped BigOperators

/-
Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel,
§1, Lemma 1. Alphabeta Math's numbered notes, Steps 1–3, supply the orbit,
square and parity calculations.
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L15-L17

Step 1. SwapSummandConjugation gives two permutations of the swap labels.
BinaryWreathCoordinates factors any odd element as an even element times
the root swap. This covers conjugation by every group element, and induction
on the group algebra extends the resulting commutation by R-linearity.

The generator algebra in Xiao's §1 uses the actual generators of Im–Oğuz,
arXiv:2106.07776v2, §4.3, p. 17. The spanning and tensor-product claims
there fail already for H = C₂ = {1,a} over ℂ. The nonzero coefficient at
(a,a;0) in z² = 2([(1,1;0)] + [(a,a;0)]) places z² outside the listed span.
The four even singleton orbits and two odd orbits give dimension six for
the induction endomorphism algebra. The right translates of 1, z, and z²
are independent by their coefficients and give dimension six for the
generator algebra. Tensoring with the two-dimensional first-branch center
would give dimension twelve. The proof uses the ambient group algebra
and its coefficients throughout.
https://arxiv.org/pdf/2106.07776v2#page=17
-/
section OrbitSum

variable {R G ι : Type*} [CommRing R] [Group G] [Fintype ι]

private theorem orbitSum_commutes
    (g : G) (summand : ι → MonoidAlgebra R G) (e : ι ≃ ι)
    (he : ∀ x, MonoidAlgebra.of R G g * summand x * MonoidAlgebra.of R G g⁻¹ =
      summand (e x)) :
    MonoidAlgebra.of R G g * (∑ x, summand x) =
      (∑ x, summand x) * MonoidAlgebra.of R G g := by
  let basis := MonoidAlgebra.of R G
  have invariant : basis g * (∑ x, summand x) * basis g⁻¹ = ∑ x, summand x := calc
    _ = ∑ x, basis g * summand x * basis g⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ x, summand (e x) := Finset.sum_congr rfl (fun x _ => he x)
    _ = _ := e.sum_comp summand
  calc
    basis g * (∑ x, summand x) =
        (basis g * (∑ x, summand x) * basis g⁻¹) * basis g := by
      rw [mul_assoc (basis g * _), ← map_mul, inv_mul_cancel, map_one, mul_one]
    _ = _ := by rw [invariant]

end OrbitSum

private theorem rootSwapOrbitSum_mem_center
    {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] :
    RootSwapOrbitSum (R := R) (H := H) ∈ Subring.center
      (MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2)))) := by
  let G := RegularWreathProduct H (Multiplicative (ZMod 2))
  let coordinates := BinaryWreathCoordinates (H := H)
  let coord := coordinates.1
  let basis := MonoidAlgebra.of R G
  let summand := fun x : H => basis (coord (x, x⁻¹, 1))
  let z := RootSwapOrbitSum (R := R) (H := H)
  let swap := coord (1, 1, 1)
  have hz : z = ∑ x, summand x := rfl
  have conj := SwapSummandConjugation (R := R) (H := H)
  have even_commutes (a b : H) : basis (coord (a, b, 0)) * z =
      z * basis (coord (a, b, 0)) := by
    rw [hz]
    exact orbitSum_commutes (coord (a, b, 0)) summand
      ((Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)) (conj.1 a b)
  have swap_commutes : basis swap * z = z * basis swap := by
    rw [hz]
    exact orbitSum_commutes swap summand (Equiv.inv H) conj.2
  have odd_factor (a b : H) :
      coord (a, b, 0) * swap = coord (a, b, 1) := by
    simpa only [swap, mul_one] using coordinates.2.1 a b 1 1 1
  have basis_commutes (g : G) : basis g * z = z * basis g := by
    obtain ⟨⟨a, b, parity⟩, rfl⟩ := coord.surjective g
    have parity_cases : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
    rcases parity_cases parity with rfl | rfl
    · exact even_commutes a b
    · rw [← odd_factor a b, map_mul, mul_assoc, swap_commutes,
        ← mul_assoc, even_commutes a b, mul_assoc]
  apply Subring.mem_center_iff.mpr
  intro x
  change x * z = z * x
  induction x using MonoidAlgebra.induction_on with
  | of g => exact basis_commutes g
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

/-
Alphabeta Math, sources/prior-art-and-kernel.md, Step 1
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L15
Simultaneous conjugation permutes the ordered pairs. The basis calculation
uses singleton products with coefficient 1, and extends by R-linearity.
-/
private lemma wreathCommWordTransport {H : Type*} [Group H] (h u v : H) :
    h * (v⁻¹ * u⁻¹ * v * u) =
      ((MulAut.conj h v)⁻¹ * (MulAut.conj h u)⁻¹ *
        MulAut.conj h v * MulAut.conj h u) * h := by
  have hword :
      MulAut.conj h (v⁻¹ * u⁻¹ * v * u) =
        (MulAut.conj h v)⁻¹ * (MulAut.conj h u)⁻¹ *
          MulAut.conj h v * MulAut.conj h u := by
    simp only [map_mul, map_inv]
  rw [← hword, MulAut.conj_apply]
  simp [mul_assoc]

private lemma wreathCommSumBasis {R H : Type*}
    [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] (h : H) :
    MonoidAlgebra.of R H h * WreathCommutatorSum R H =
      WreathCommutatorSum R H * MonoidAlgebra.of R H h := by
  let e := (MulAut.conj h).toEquiv
  let f (u v : H) : MonoidAlgebra R H :=
    MonoidAlgebra.single ((v⁻¹ * u⁻¹ * v * u) * h) 1
  calc
    _ = ∑ u : H, ∑ v : H, f (e u) (e v) := by
      simp only [WreathCommutatorSum, MonoidAlgebra.of_apply, Finset.mul_sum,
        MonoidAlgebra.single_mul_single, one_mul]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact congrArg (fun g => MonoidAlgebra.single g (1 : R))
        (wreathCommWordTransport h u v)
    _ = ∑ u : H, ∑ v : H, f u v := by
      calc
        _ = ∑ u : H, ∑ v : H, f (e u) v := by
          apply Finset.sum_congr rfl
          intro u _
          exact e.sum_comp (f (e u))
        _ = _ := e.sum_comp (fun u => ∑ v : H, f u v)
    _ = _ := by
      simp only [f, WreathCommutatorSum, MonoidAlgebra.of_apply, Finset.sum_mul,
        MonoidAlgebra.single_mul_single, mul_one]

private theorem wreathCommSum_mem_center {R H : Type*}
    [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] :
    WreathCommutatorSum R H ∈ Subring.center (MonoidAlgebra R H) := by
  rw [Subring.mem_center_iff]
  intro a
  induction a using MonoidAlgebra.induction_on with
  | of h => exact wreathCommSumBasis h
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a ha => rw [smul_mul_assoc, mul_smul_comm, ha]

/-
Step 2. The numbered notes and Xiao's Lemma 1 count terms at each odd
coordinate. The checked cubic supplier reindexes the full triple sum by its explicit
bijection. Its hypotheses are CommSemiring k, Group H,
and Fintype H, supplied here by CommRing R and finite H. The identities
below compare the swap labels directly and match the commutator words by
the bijection (u,v) ↦ (v⁻¹,u⁻¹). The supplier puts beta omega on the left,
as in the reviewed statement.

Exact Lean declaration slice from Alphabeta-Math/wreath-mixed-hom-lean,
revision bfb1560237b2512129b132ba1d547ec4d5765da7, Apache-2.0.
Original source WreathProofs.WreathCubicRelation. The native4.36 export
uses the same Lean and Mathlib pins. The compiled WreathNormalFormMap
supplies the identical C2, W, right, rightHom, rightAlg, and rightAlg_single.
https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/compat/native4.36/StandaloneWreathMixedHom.lean#L2172-L2286
Source attribution and Apache-2.0 notice
https://github.com/Alphabeta-Math/wreath-mixed-hom-lean/blob/bfb1560237b2512129b132ba1d547ec4d5765da7/NOTICE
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


section
variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

omit [Nontrivial H] in
private theorem cubic_swap_sum :
    WreathCubic.T (k := R) (H := H) = RootSwapOrbitSum (R := R) (H := H) := rfl

private def invertSwapPair (H : Type*) [Group H] : H × H ≃ H × H where
  toFun x := (x.2⁻¹, x.1⁻¹)
  invFun x := (x.2⁻¹, x.1⁻¹)
  left_inv := by rintro ⟨u, v⟩; simp
  right_inv := by rintro ⟨u, v⟩; simp

private theorem cubic_commutator_sum :
    WreathCubic.kappa (k := R) (H := H) = WreathCommutatorSum R H := by
  let f : H × H → MonoidAlgebra R H :=
    fun x => MonoidAlgebra.single (WreathCubic.comm x.1 x.2) (1 : R)
  simpa [f, invertSwapPair, Fintype.sum_prod_type,
    WreathCubic.kappa, WreathCubic.comm, WreathCommutatorSum] using
    (Equiv.sum_comp (invertSwapPair H) f).symm

private theorem rootSwapOrbitSum_cubic :
    letI : DecidableEq H := Classical.decEq H
    let beta := WreathCubic.rightAlg (k := R) (H := H)
    let z := RootSwapOrbitSum (R := R) (H := H)
    let omega := WreathCommutatorSum R H
    z ^ 3 = beta omega * z := by
  dsimp only
  simpa only [cubic_swap_sum, cubic_commutator_sum] using
    (WreathCubicRelation (k := R) (H := H))

end
end

/-
Steps 2–3. SquareExpansionAndConjugationFibres gives the square expansion,
the even slice with its centralizer multiple, and the odd coefficient of
z * beta b. Its hypotheses agree with Lemma 1. To extract the other
coefficients, rightAlg_single gives the branch coefficient on each
basis element, and additive induction extends it to arbitrary input.
The inverse left translations in the two parity-mismatched products
send the target to an odd coordinate, where that branch coefficient is
zero. WreathNormalFormMap then unfolds to the defining sum of three terms.

Step 3 uses cancellation by |H| − 1 in its complex independence argument.
For R = F₂ and H = C₃, |H| acts as 1 and |H| − 1 acts as 0. The
coefficient proof uses finite sums and works in the stated commutative ring.
-/
namespace CentralityCoefficientsAux

open scoped BigOperators
open MonoidAlgebra

variable {H R : Type*} [Group H] [CommRing R]

private noncomputable abbrev coord : (H × H × ZMod 2) ≃ WreathCubic.W H :=
  (BinaryWreathCoordinates (H := H)).1

local notation "β" => (WreathCubic.rightAlg (H := H) (k := R))
local notation "z" => (RootSwapOrbitSum (H := H) (R := R))

private theorem rightBranchCoeff (c : MonoidAlgebra R H) (p q : H) (e : ZMod 2)
    [Decidable (p = 1 ∧ e = 0)] :
    (β c).coeff (coord (p, q, e)) = if p = 1 ∧ e = 0 then c.coeff q else 0 := by
  classical
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add, coeff_add, Finsupp.add_apply, ha, hb]
      split <;> simp
  | single r t =>
      have hr : β (single r t) = single (coord (1, r, 0)) t :=
        WreathCubic.rightAlg_single r t
      rw [hr]
      have hinj := (coord (H := H)).injective
      by_cases hs : p = 1 ∧ e = 0
      · obtain ⟨rfl, rfl⟩ := hs
        simp [coeff_single, Finsupp.single_apply, hinj.eq_iff]
      · have hn : coord (1, r, 0) ≠ coord (p, q, e) := by
          intro h
          have heq := hinj h
          exact hs ⟨(congrArg Prod.fst heq).symm, (congrArg (fun v => v.2.2) heq).symm⟩
        simp [hn, hs]

private theorem rightBranchOdd (c : MonoidAlgebra R H) (p q : H) :
    (β c).coeff (coord (p, q, 1)) = 0 := by
  classical
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simpa [h] using rightBranchCoeff c p q (1 : ZMod 2)

private theorem evenTranslateOdd (a b p q : H) :
    (coord (a, b, 0))⁻¹ * coord (p, q, 1) = coord (a⁻¹ * p, b⁻¹ * q, 1) := by
  apply inv_mul_eq_iff_eq_mul.mpr
  rw [(BinaryWreathCoordinates (H := H)).2.1]
  simp

private theorem oddTranslateEven (x p q : H) :
    (coord (x, x⁻¹, 1))⁻¹ * coord (p, q, 0) = coord (x * q, x⁻¹ * p, 1) := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  apply inv_mul_eq_iff_eq_mul.mpr
  rw [(BinaryWreathCoordinates (H := H)).2.2, h]
  simp

variable [Nontrivial R] [Fintype H]

private theorem swapEven (b : MonoidAlgebra R H) (p q : H) :
    (z * β b).coeff (coord (p, q, 0)) = 0 := by
  classical
  simp only [RootSwapOrbitSum, Finset.sum_mul, coeff_sum, Finset.sum_apply',
    coeff_single_mul_apply, one_mul, oddTranslateEven, rightBranchOdd, Finset.sum_const_zero]

variable [Nontrivial H]

private theorem squareOdd (c : MonoidAlgebra R H) (p q : H) :
    (z ^ 2 * β c).coeff (coord (p, q, 1)) = 0 := by
  classical
  rw [(SquareExpansionAndConjugationFibres (R := R) (H := H)).1]
  simp only [Finset.sum_mul, coeff_sum, Finset.sum_apply', coeff_single_mul_apply,
    one_mul, evenTranslateOdd, rightBranchOdd, Finset.sum_const_zero]

private theorem normalCoeffs (a b c : MonoidAlgebra R H) (p q : H) [Decidable (p = 1)] :
    (WreathNormalFormMap (a, b, c)).coeff (coord (p, q, 0)) =
      (if p = 1 then a.coeff q else 0) + ∑ x : H, c.coeff (x⁻¹ * p * x * q) ∧
    (WreathNormalFormMap (a, b, c)).coeff (coord (p, q, 1)) = b.coeff (q * p) := by
  classical
  rcases (SquareExpansionAndConjugationFibres (R := R) (H := H)).2.2 with ⟨slices, odd⟩
  have hSlice := (slices c p).2 q
  have hSquare := hSlice.1.trans hSlice.2
  have hBranch :
      (β a).coeff (coord (p, q, 0)) = if p = 1 then a.coeff q else 0 := by
    simpa only [and_true, eq_self] using rightBranchCoeff a p q (0 : ZMod 2)
  change
    (β a + z * β b + z ^ 2 * β c).coeff (coord (p, q, 0)) = _ ∧
    (β a + z * β b + z ^ 2 * β c).coeff (coord (p, q, 1)) = _
  exact ⟨by simp only [coeff_add, Finsupp.add_apply, hBranch, swapEven, add_zero, hSquare],
    by simp only [coeff_add, Finsupp.add_apply, rightBranchOdd, odd, squareOdd, zero_add, add_zero]⟩

end CentralityCoefficientsAux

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
  classical
  dsimp only
  refine ⟨rootSwapOrbitSum_mem_center, wreathCommSum_mem_center,
    rootSwapOrbitSum_cubic, ?_, ?_⟩
  · intro a b c p q
    exact CentralityCoefficientsAux.normalCoeffs a b c p q
  · intro c p
    have h := (SquareExpansionAndConjugationFibres (R := R) (H := H)).2.2.1 c p
    exact ⟨h.1, fun q => (h.2 q).1⟩)

#print axioms CentralityCubicRelationAndCoefficients
