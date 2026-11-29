import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.Subring.Basic
import WreathPresentation.SwapSummandConjugation
import WreathPresentation.SquareExpansionAndConjugationFibres
import WreathPresentation.WreathCommutatorSum

open scoped BigOperators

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

#print axioms rootSwapOrbitSum_mem_center

set_option linter.unusedVariables false in
private theorem endpointFirstConjunct : (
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
  z ∈ _root_.Subring.center B
) := by
  intro R H _ _ _ _ _
  exact rootSwapOrbitSum_mem_center (R := R) (H := H)

#print axioms endpointFirstConjunct
