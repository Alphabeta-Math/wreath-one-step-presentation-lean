import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Group.Conj
import WreathPresentation.WreathConjugacyClassSum

private theorem coeff_eq_coeff_conj_of_mem_center
    {R H : Type*} [Ring R] [Group H]
    {z : MonoidAlgebra R H} (hz : z ∈ Subring.center (MonoidAlgebra R H))
    (g x : H) : z.coeff x = z.coeff (g * x * g⁻¹) := by
  have hcomm := Subring.mem_center_iff.mp hz (MonoidAlgebra.single g (1 : R))
  have hcoeff := congrArg (fun a : MonoidAlgebra R H => a.coeff (g * x)) hcomm
  simpa [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply]
    using hcoeff

private theorem coeff_eq_coeff_of_mk_eq
    {R H : Type*} [Ring R] [Group H]
    {z : MonoidAlgebra R H} (hz : z ∈ Subring.center (MonoidAlgebra R H))
    {x y : H} (hxy : ConjClasses.mk x = ConjClasses.mk y) :
    z.coeff x = z.coeff y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
  exact coeff_eq_coeff_conj_of_mem_center hz g x

private theorem inverseClassSumProduct_coeff_eq
    {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]
    (h : H) :
    let classData := WreathConjugacyClassSum (R := R) (H := H)
    let classSum := classData.1
    let classOf := classData.2.1
    let C := classOf h
    let product := classSum C * classSum (classOf h⁻¹)
    product ∈ Subring.center (MonoidAlgebra R H) →
      ∀ x y : H, classOf x = classOf y → product.coeff x = product.coeff y := by
  intro classData classSum classOf C product hcentral x y hxy
  change ConjClasses.mk x = ConjClasses.mk y at hxy
  exact coeff_eq_coeff_of_mk_eq hcentral hxy

#print axioms inverseClassSumProduct_coeff_eq
