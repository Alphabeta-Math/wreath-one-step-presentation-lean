import WreathNormalFormMap

section
variable {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H]

example (a b c : MonoidAlgebra R H) :
    let beta := WreathCubic.rightAlg (k := R) (H := H)
    let z := _root_.RootSwapOrbitSum (R := R) (H := H)
    _root_.WreathNormalFormMap (a, b, c) = beta a + z * beta b + z ^ 2 * beta c := rfl

example (h : H) (r : R) :
    WreathCubic.rightAlg (MonoidAlgebra.single h r) =
      MonoidAlgebra.single ((_root_.BinaryWreathCoordinates (H := H)).1 (1, h, 0)) r := by
  rw [WreathCubic.rightAlg_single]
  rfl
end

#print axioms WreathNormalFormMap
#print axioms WreathCubic.rightHom
#print axioms WreathCubic.rightAlg
#print axioms WreathCubic.rightAlg_single
