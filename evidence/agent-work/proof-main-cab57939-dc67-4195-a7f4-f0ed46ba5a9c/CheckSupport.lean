import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import WreathPresentation.ExactNormalFormKernel
import WreathPresentation.CentralPolynomialEvaluation
import WreathPresentation.CentralMonicDivision
import WreathPresentation.WreathGeneratedAlgebra
import WreathPresentation.WreathConjugacyClassSum
import WreathPresentation.WreathCommutatorSum
import WreathPresentation.CentralityCubicRelationAndCoefficients
import WreathPresentation.WreathNormalFormMap
namespace WreathPresentationEndpoint

open scoped BigOperators

private noncomputable def normal {A : Type*} [Ring A] (abc : A × A × A) : Polynomial A :=
  Polynomial.C abc.1 + Polynomial.X * Polynomial.C abc.2.1 +
    Polynomial.X ^ 2 * Polynomial.C abc.2.2

private theorem normal_left {A : Type*} [Ring A] (abc : A × A × A) :
    normal abc = Polynomial.C abc.1 * Polynomial.X ^ 0 +
      Polynomial.C abc.2.1 * Polynomial.X ^ 1 +
      Polynomial.C abc.2.2 * Polynomial.X ^ 2 := by
  simp only [normal, pow_zero, mul_one, pow_one]
  rw [(Polynomial.commute_X (Polynomial.C abc.2.1)).eq,
    (Polynomial.commute_X_pow (Polynomial.C abc.2.2) 2).eq]

private theorem normal_injective {A : Type*} [Ring A] :
    Function.Injective (normal (A := A)) := by
  intro a b hab
  rw [normal_left, normal_left] at hab
  have h (i : ℕ) := congrArg (fun p : Polynomial A => p.coeff i) hab
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] using h 0
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] using h 1
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] using h 2

private theorem degree_normal_lt {A : Type*} [Ring A] (abc : A × A × A) :
    (normal abc).degree < 3 := by
  rw [normal_left]
  refine lt_of_le_of_lt (Polynomial.degree_add_le_of_le
    (Polynomial.degree_add_le_of_le (Polynomial.degree_C_mul_X_pow_le 0 _)
      (Polynomial.degree_C_mul_X_pow_le 1 _))
    (Polynomial.degree_C_mul_X_pow_le 2 _)) ?_
  decide

private theorem normal_of_degree_lt {A : Type*} [Ring A] (p : Polynomial A)
    (hp : p.degree < 3) : ∃ abc, normal abc = p := by
  by_cases hz : p = 0
  · exact ⟨(0, 0, 0), by simp [normal, hz]⟩
  have hn : p.natDegree < 3 :=
    (Polynomial.natDegree_lt_iff_degree_lt hz).2 hp
  refine ⟨(p.coeff 0, p.coeff 1, p.coeff 2), ?_⟩
  rw [normal_left]
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using
    (Polynomial.as_sum_range_C_mul_X_pow' p hn).symm

private theorem quotient_normal_forms {A : Type*} [Ring A] (I : TwoSidedIdeal (Polynomial A))
    (hdiv : ∀ p : Polynomial A, ∃! r : Polynomial A, r.degree < 3 ∧ p - r ∈ I) :
    ∀ q : I.ringCon.Quotient, ∃! abc : A × A × A, I.ringCon.mk' (normal abc) = q := by
  intro q
  obtain ⟨p, rfl⟩ := I.ringCon.mk'_surjective q
  have hmk (r : Polynomial A) : I.ringCon.mk' r = I.ringCon.mk' p ↔ p - r ∈ I := by
    rw [eq_comm]
    exact I.ringCon.eq.trans (I.rel_iff p r)
  obtain ⟨r, ⟨hdegree, hrem⟩, huniq⟩ := hdiv p
  obtain ⟨abc, habc⟩ := normal_of_degree_lt r hdegree
  refine ⟨abc, (hmk _).2 (habc ▸ hrem), ?_⟩
  intro abc' habc'
  apply normal_injective
  exact (huniq _ ⟨degree_normal_lt _, (hmk _).1 habc'⟩).trans habc.symm

private theorem eval_normal {A B : Type*} [Ring A] [Ring B]
    (E : Polynomial A →+* B) (beta : A →+* B) (z : B)
    (hX : E Polynomial.X = z) (hC : ∀ a, E (Polynomial.C a) = beta a)
    (abc : A × A × A) :
    E (normal abc) = beta abc.1 + z * beta abc.2.1 + z ^ 2 * beta abc.2.2 := by
  simp only [normal, map_add, map_mul, map_pow, hX, hC]

private theorem normal_scalar_kernel {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (N : R) (c : A) :
    normal (-(N • c), 0, c) =
      (Polynomial.X ^ 2 - Polynomial.C (algebraMap R A N)) * Polynomial.C c := by
  rw [sub_mul, ← map_mul]
  simp only [normal, map_zero, mul_zero, add_zero, Algebra.smul_def, map_neg, sub_eq_add_neg]
  exact add_comm _ _

private theorem ideal_eq_iff_injective {P B D : Type*} [Ring P] [Ring B] [Ring D]
    (I : TwoSidedIdeal P) (E : P →+* B) (Ebar : I.ringCon.Quotient →+* D)
    (incl : D →+* B) (hincl : Function.Injective incl)
    (hfac : ∀ p, incl (Ebar (I.ringCon.mk' p)) = E p) :
    TwoSidedIdeal.ker E = I ↔ Function.Injective Ebar := by
  have hmem (p : P) : p ∈ I ↔ I.ringCon.mk' p = 0 := by
    exact (SetLike.ext_iff.mp (TwoSidedIdeal.ker_ringCon_mk' I) p).symm.trans
      TwoSidedIdeal.mem_ker
  have hzero (p : P) : E p = 0 ↔ Ebar (I.ringCon.mk' p) = 0 := by
    rw [← hfac, ← map_zero incl, hincl.eq_iff]
  constructor
  · intro h
    apply (TwoSidedIdeal.ker_eq_bot Ebar).mp
    apply eq_bot_iff.mpr
    intro q hq
    obtain ⟨p, rfl⟩ := I.ringCon.mk'_surjective q
    rw [TwoSidedIdeal.mem_bot]
    have hp : p ∈ TwoSidedIdeal.ker E := TwoSidedIdeal.mem_ker.mpr
      ((hzero p).mpr (TwoSidedIdeal.mem_ker.mp hq))
    exact (hmem p).mp (h ▸ hp)
  · intro hinj
    ext p
    rw [TwoSidedIdeal.mem_ker, hzero, hmem, ← map_zero Ebar, hinj.eq_iff]

private def tripleEquiv (A : Type*) : (Fin 3 → A) ≃ A × A × A :=
  (Fin.consEquiv (fun _ : Fin 3 => A)).symm.trans
    (Equiv.prodCongr (Equiv.refl A) (piFinTwoEquiv (fun _ => A)))

private theorem basis_of_bijective_sum {S M : Type*} [Semiring S] [AddCommMonoid M]
    [Module S M] (v : Fin 3 → M)
    (hb : Function.Bijective (fun a : Fin 3 → S => ∑ i, a i • v i)) :
    ∃ b : Module.Basis (Fin 3) S M, ∀ i, b i = v i := by
  classical
  let L : (Fin 3 → S) →ₗ[S] M :=
    { toFun := fun a => ∑ i, a i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  let e := LinearEquiv.ofBijective L hb
  refine ⟨Module.Basis.ofEquivFun e.symm, fun i => ?_⟩
  change (⇑(Module.Basis.ofEquivFun e.symm)) i = v i
  rw [Module.Basis.coe_ofEquivFun]
  change (∑ j, Pi.single (M := fun _ : Fin 3 => S) i 1 j • v j) = v i
  simp [Pi.single_apply, ite_smul]

private theorem left_right_bases {A D : Type*} [Ring A] [Ring D]
    (betaD : A →+* D) (zD : D) (hcomm : ∀ a, Commute (betaD a) zD)
    (hbij : Function.Bijective (fun abc : A × A × A =>
      betaD abc.1 + zD * betaD abc.2.1 + zD ^ 2 * betaD abc.2.2)) :
    letI : Module A D := Module.compHom D betaD
    letI : Module (MulOpposite A) D := Module.compHom D (RingHom.op betaD)
    ∃ lb : Module.Basis (Fin 3) A D, ∃ rb : Module.Basis (Fin 3) (MulOpposite A) D,
      ∀ i : Fin 3, lb i = zD ^ i.val ∧ rb i = zD ^ i.val := by
  let : Module A D := Module.compHom D betaD
  let : Module (MulOpposite A) D := Module.compHom D (RingHom.op betaD)
  let v (i : Fin 3) := zD ^ i.val
  have hleft (a : Fin 3 → A) :
      (∑ i, a i • v i) = betaD (a 0) + zD * betaD (a 1) + zD ^ 2 * betaD (a 2) := by
    rw [Fin.sum_univ_three]
    change betaD (a 0) * zD ^ 0 + betaD (a 1) * zD ^ 1 + betaD (a 2) * zD ^ 2 = _
    rw [pow_zero, mul_one, pow_one, (hcomm (a 1)).eq, ((hcomm (a 2)).pow_right 2).eq]
  have hright (a : Fin 3 → MulOpposite A) :
      (∑ i, a i • v i) = betaD (MulOpposite.unop (a 0)) +
        zD * betaD (MulOpposite.unop (a 1)) + zD ^ 2 * betaD (MulOpposite.unop (a 2)) := by
    rw [Fin.sum_univ_three]
    change zD ^ 0 * betaD (MulOpposite.unop (a 0)) +
      zD ^ 1 * betaD (MulOpposite.unop (a 1)) + zD ^ 2 * betaD (MulOpposite.unop (a 2)) = _
    rw [pow_zero, one_mul, pow_one]
  let unopFun : (Fin 3 → MulOpposite A) ≃ (Fin 3 → A) :=
    Equiv.piCongrRight (fun _ => MulOpposite.opEquiv.symm)
  obtain ⟨lb, hl⟩ := basis_of_bijective_sum (S := A) v
    (show Function.Bijective _ from (funext hleft : _ = _) ▸
      hbij.comp (tripleEquiv A).bijective)
  obtain ⟨rb, hr⟩ := basis_of_bijective_sum (S := MulOpposite A) v
    (show Function.Bijective _ from (funext hright : _ = _) ▸
      hbij.comp ((tripleEquiv A).bijective.comp unopFun.bijective))
  exact ⟨lb, rb, fun i => ⟨hl i, hr i⟩⟩

private theorem free_rank {R H M : Type*} [CommRing R] [Nontrivial R] [Group H]
    [Fintype H] [AddCommMonoid M] [Module R M]
    (L : (MonoidAlgebra R H × MonoidAlgebra R H × MonoidAlgebra R H) →ₗ[R] M)
    (hbij : Function.Bijective L) :
    Module.Free R M ∧ Module.finrank R M = 3 * Fintype.card H := by
  let b := MonoidAlgebra.basis H R
  let bM := (b.prod (b.prod b)).map (LinearEquiv.ofBijective L hbij)
  refine ⟨Module.Free.of_basis bM, (Module.finrank_eq_card_basis bM).trans ?_⟩
  simp only [Fintype.card_sum]
  omega

end WreathPresentationEndpoint
