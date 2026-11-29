import Mathlib.GroupTheory.GroupAction.Quotient
import WreathPresentation.InverseClassSumProduct
import WreathPresentation.WreathConjugacyClassSum

set_option maxHeartbeats 2000000

/-
Ian Xiao, A one-step wreath algebra, §1, Lemma 2, pp. 2–3.
Alphabeta Math, sources/prior-art-and-kernel.md at
a8b0f80b5ff6f2b396350995639dec4b47042dcb, Step 3 isolates the nonidentity
first-coordinate equations. Its complex proof cancels |H| - 1. Over
R = 𝔽₂ and H = C₃, |H| is regular but |H| - 1 vanishes. The article's
arbitrary-ring argument uses orbit–stabilizer and InverseClassSumProduct
so both scalars cancelled are divisors of |H|.

Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17, gives a spanning assertion
and a tensor decomposition. For H = C₂ with nonidentity element a and
swap t, the square of t + (a,a)t is 2(1 + (a,a)), outside the asserted
span over ℂ. The first-branch centralizer has dimension six by orbit
counting, while the asserted tensor product has dimension twelve.
The class-sum calculation uses the finite group algebra alone.
-/

private theorem classSumAnnihilators_card_product {H : Type*} [Group H] [Fintype H]
    (h : H) :
    Nat.card ↥(ConjClasses.mk h).carrier *
        Nat.card ↥(Subgroup.centralizer ({h} : Set H)) = Fintype.card H := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbit (ConjAct H) h)
  let _ := Fintype.ofFinite (MulAction.stabilizer (ConjAct H) h)
  have hCentralizer : Nat.card ↥(Subgroup.centralizer ({h} : Set H)) =
      Nat.card ↥(MulAction.stabilizer (ConjAct H) h) := by
    apply Nat.card_congr
    exact ConjAct.toConjAct.toEquiv.subtypeEquiv fun g => by
      rw [Subgroup.centralizer_eq_comap_stabilizer]
      rfl
  rw [← ConjAct.orbit_eq_carrier_conjClasses h, hCentralizer,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact (MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct H) h).trans
    (Fintype.card_congr ConjAct.toConjAct.toEquiv.symm)

private theorem classSumAnnihilators_cancel {R H : Type*} [CommRing R] [Group H]
    {n d : ℕ} (hRegular : ∀ r : R, (n : R) * r = 0 → r = 0) (hd : d ∣ n)
    {a : MonoidAlgebra R H} (ha : (d : R) • a = 0) : a = 0 := by
  obtain ⟨e, he⟩ := hd
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro x
  have hx : (d : R) * a.coeff x = 0 :=
    congrArg (fun b : MonoidAlgebra R H => b.coeff x) ha
  show a.coeff x = 0
  apply hRegular
  rw [he, Nat.cast_mul, mul_comm (d : R) (e : R), mul_assoc, hx, mul_zero]

theorem ClassSumAnnihilators : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let N : R := (_root_.Fintype.card H : R)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  (∀ r : R, N * r = 0 → r = 0) →
    ∀ c : _root_.MonoidAlgebra R H,
      (∀ h : H, h ≠ 1 →
        (centralizerOrder h : R) • (classSum (classOf h⁻¹) * c) = 0) →
      c = 0
) :=
(by
  classical
  intro R H _ _ _ _ _
  dsimp only
  intro hRegular c hAnn
  let classSum := (WreathConjugacyClassSum (R := R) (H := H)).1
  change ∀ h : H, h ≠ 1 →
    (Nat.card ↥(Subgroup.centralizer ({h} : Set H)) : R) •
      (classSum (ConjClasses.mk h⁻¹) * c) = 0 at hAnn
  have hKill (h : H) (hh : h ≠ 1) : classSum (ConjClasses.mk h) * c = 0 := by
    have hInv : h⁻¹ ≠ 1 := by simpa using hh
    have hd : Nat.card ↥(Subgroup.centralizer ({h⁻¹} : Set H)) ∣ Fintype.card H :=
      ⟨_, (classSumAnnihilators_card_product h⁻¹).symm.trans (Nat.mul_comm _ _)⟩
    apply classSumAnnihilators_cancel hRegular hd
    simpa only [inv_inv] using hAnn h⁻¹ hInv
  have hKillClass (D : {D : ConjClasses H // D ≠ ConjClasses.mk 1}) :
      classSum D.val * c = 0 := by
    obtain ⟨h, hh⟩ := ConjClasses.mk_surjective D.val
    have hne : h ≠ 1 := fun hOne => D.property (hh.symm.trans (congrArg ConjClasses.mk hOne))
    rw [← hh]
    exact hKill h hne
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  have hInv : h⁻¹ ≠ 1 := by simpa using hh
  -- Use the expansion supplied by InverseClassSumProduct for this representative.
  have hExpansion : ∃ weights : {D : ConjClasses H // D ≠ ConjClasses.mk 1} →₀ R,
      classSum (ConjClasses.mk h) * classSum (ConjClasses.mk h⁻¹) =
        (Nat.card ↥(ConjClasses.mk h).carrier : R) • MonoidAlgebra.single (1 : H) (1 : R) +
          Finsupp.linearCombination R
            (fun D : {D : ConjClasses H // D ≠ ConjClasses.mk 1} => classSum D.val) weights :=
    (InverseClassSumProduct (R := R) h hh).2.2.2
  obtain ⟨weights, hExpand⟩ := hExpansion
  have hResidual : (Finsupp.linearCombination R
      (fun D : {D : ConjClasses H // D ≠ ConjClasses.mk 1} => classSum D.val) weights) * c = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun D _ => by rw [smul_mul_assoc, hKillClass D, smul_zero]
  have hProduct := congrArg (fun a : MonoidAlgebra R H => a * c) hExpand
  change (classSum (ConjClasses.mk h) * classSum (ConjClasses.mk h⁻¹)) * c = _ at hProduct
  rw [mul_assoc, hKill h⁻¹ hInv, mul_zero, add_mul, hResidual, add_zero,
    smul_mul_assoc, ← MonoidAlgebra.one_def, one_mul] at hProduct
  exact classSumAnnihilators_cancel hRegular
    ⟨_, (classSumAnnihilators_card_product h).symm⟩ hProduct.symm)

#print axioms ClassSumAnnihilators
