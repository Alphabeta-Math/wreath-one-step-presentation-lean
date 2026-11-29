import Mathlib.Algebra.MonoidAlgebra.Defs

#print MonoidAlgebra.of

example {R G : Type*} [CommRing R] [Group G] (g : G) :
    MonoidAlgebra.of R G g⁻¹ = MonoidAlgebra.of R G (g⁻¹) := rfl

example {R G : Type*} [CommRing R] [Group G] (g : G) :
    MonoidAlgebra.of R G g = MonoidAlgebra.single g (1 : R) := rfl

example {H A : Type*} [Group H] (summand : H → A) (x : H) :
    summand x⁻¹ = summand (x⁻¹) := rfl
