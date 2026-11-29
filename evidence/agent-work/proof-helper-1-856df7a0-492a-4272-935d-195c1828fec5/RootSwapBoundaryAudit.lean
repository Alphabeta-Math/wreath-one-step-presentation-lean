import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import WreathPresentation.RootSwapOrbitSum

private theorem boundaryCoordsRight {H : Type*} [Group H]
    (p q : H) (e : ZMod 2) :
    RegularWreathProduct.rightHom
      ((BinaryWreathCoordinates (H := H)).1 (p, q, e)) =
        Multiplicative.ofAdd e := rfl

private theorem boundaryRightInl {H Q : Type*} [Group H] [Group Q] :
    Function.LeftInverse (RegularWreathProduct.rightHom :
      RegularWreathProduct H Q →* Q)
      (RegularWreathProduct.inl : Q →* RegularWreathProduct H Q) :=
  fun q => RegularWreathProduct.fun_id q

private theorem boundaryInlRight {H Q : Type*} [Group H] [Group Q] [Subsingleton H] :
    Function.LeftInverse (RegularWreathProduct.inl : Q →* RegularWreathProduct H Q)
      (RegularWreathProduct.rightHom : RegularWreathProduct H Q →* Q) := by
  intro g
  apply RegularWreathProduct.ext
  · exact Subsingleton.elim _ _
  · rfl

private theorem boundaryRootSwap {R H : Type*} [CommRing R] [Nontrivial R]
    [Group H] [Fintype H] [Subsingleton H] :
    RootSwapOrbitSum (R := R) (H := H) =
      MonoidAlgebra.single (RegularWreathProduct.inl
        (Multiplicative.ofAdd (1 : ZMod 2))) (1 : R) := by
  have huniv : (Finset.univ : Finset H) = {1} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun x _ => Subsingleton.elim x 1⟩
  have hlabel : (BinaryWreathCoordinates (H := H)).1 (1, (1 : H)⁻¹, (1 : ZMod 2)) =
      RegularWreathProduct.inl (Multiplicative.ofAdd (1 : ZMod 2)) := by
    apply RegularWreathProduct.ext
    · exact Subsingleton.elim _ _
    · exact boundaryCoordsRight (1 : H) (1 : H)⁻¹ (1 : ZMod 2)
  rw [RootSwapOrbitSum, huniv, Finset.sum_singleton, hlabel]

private def boundaryGroupEquiv {H Q : Type*} [Group H] [Group Q] [Subsingleton H] :
    RegularWreathProduct H Q ≃* Q where
  toFun := RegularWreathProduct.rightHom
  invFun := RegularWreathProduct.inl
  left_inv := boundaryInlRight
  right_inv := boundaryRightInl
  map_mul' := map_mul RegularWreathProduct.rightHom

private theorem boundaryTransport {R H Q : Type*} [CommRing R] [Group H] [Group Q]
    [Subsingleton H] (x : MonoidAlgebra R (RegularWreathProduct H Q)) :
    MonoidAlgebra.domCongr R R boundaryGroupEquiv x =
      MonoidAlgebra.mapDomainAlgHom R R RegularWreathProduct.rightHom x := rfl

#print axioms boundaryRootSwap
#print axioms boundaryRightInl
#print axioms boundaryInlRight
#print axioms boundaryTransport
