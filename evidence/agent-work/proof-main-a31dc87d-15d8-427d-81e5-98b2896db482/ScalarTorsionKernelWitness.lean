import WreathPresentation.CentralityCubicRelationAndCoefficients
import WreathPresentation.WreathNormalFormMap
import WreathPresentation.WreathConjugacyClassSum
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

/-
Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel,
§1, p. 3, final paragraph of the proof of Theorem 3.
https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3

Alphabeta Math Steps 2–3 supply the square expansion and the even/odd
coefficient split. CentralityCubicRelationAndCoefficients gives those two
normal-form formulas for the very same WreathNormalFormMap and
BinaryWreathCoordinates, under the reviewed hypotheses on R and H.
https://github.com/Alphabeta-Math/wreath-one-step-presentation-lean/blob/a8b0f80b5ff6f2b396350995639dec4b47042dcb/sources/prior-art-and-kernel.md#L16-L17

MonoidAlgebra.coeff_sum reduces the coefficient of J at q to a sum of
singleton coefficients with a unique contribution at q. Scalar
multiplication makes each coefficient of c equal r, and the coefficient at
1 detects that c is nonzero. As directed by the coordinator, the odd
formula gives a coefficient of the zero second entry. In the even formula
the first entry contributes zero and each of the |H| terms is r, so the
entire coefficient is N * r. This proves the same vanishing that Xiao
obtains by multiplying class sums and counting centralizers. Coordinate
surjectivity covers every group label. The cancellation in Step 3 uses
nonzero complex scalars N and N - 1. Over F₂ with H = C₂, N is zero, and
over F₂ with H = C₃, N - 1 is zero. The witness proof uses the given
annihilation equation directly.

Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17, asserts a span by the right
branch and z and an endomorphism-algebra tensor decomposition. For H = C₂
with nonidentity element a, z² = 2(1 + (a,a)) over ℂ and its (a,a)
coefficient lies outside that span. There are four even singleton orbits
and two odd orbits under first-branch conjugation. The generated algebra
has dimension six, as seen from 1, β(a), z, zβ(a), z² and z²β(a).
The first pair spans the even slice with first coordinate 1. The second
pair spans the odd orbit sums. Subtracting the first-coordinate-1 terms
from the last pair yields the two even basis elements with first
coordinate a. The proposed tensor product with the two-dimensional
center would have dimension twelve. The coefficient proof uses the
actual normal-form map into the ambient group algebra.
https://arxiv.org/pdf/2106.07776v2#page=17
-/

theorem ScalarTorsionKernelWitness : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let N : R := (_root_.Fintype.card H : R)
  let J : A := _root_.Finset.sum (_root_.Finset.univ : _root_.Finset H)
    (fun h => _root_.MonoidAlgebra.single h (1 : R))
  let psi := _root_.WreathNormalFormMap (R := R) (H := H)
  ∀ r : R, r ≠ 0 → N * r = 0 →
    let c : A := r • J
    let witness : A × A × A := (0, 0, c)
    witness ≠ 0 ∧ witness ∈ _root_.LinearMap.ker psi
) :=
(by
  classical
  intro R H _ _ _ _ _ A N J psi r hr hrN c witness
  have hc (q : H) : c.coeff q = r := by
    have hJ : J.coeff q = 1 := by
      change (Finset.univ.sum fun h : H => MonoidAlgebra.single h (1 : R)).coeff q = 1
      simp only [MonoidAlgebra.coeff_sum, Finset.sum_apply', MonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [MonoidAlgebra.coeff_smul_apply, hJ, smul_eq_mul, mul_one]
  constructor
  · intro h
    have hc0 : c = 0 := congrArg (fun x : A × A × A => x.2.2) h
    have hcoeff := congrArg (fun a : A => a.coeff (1 : H)) hc0
    exact hr (by simpa only [hc, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hcoeff)
  · rw [LinearMap.mem_ker]
    apply MonoidAlgebra.coeff_injective
    ext g
    let coord := (BinaryWreathCoordinates (H := H)).1
    obtain ⟨⟨p, q, e⟩, rfl⟩ := coord.surjective g
    have parity : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
    have h := (CentralityCubicRelationAndCoefficients (R := R) (H := H)).2.2.2.1
      (0 : A) (0 : A) c p q
    rcases parity e with rfl | rfl
    · change (psi (0, 0, c)).coeff (coord (p, q, 0)) = (0 : R)
      rw [h.1]
      simpa only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, ite_self, zero_add,
        hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hrN
    · change (psi (0, 0, c)).coeff (coord (p, q, 1)) = (0 : R)
      rw [h.2]
      rfl)

#print axioms ScalarTorsionKernelWitness
