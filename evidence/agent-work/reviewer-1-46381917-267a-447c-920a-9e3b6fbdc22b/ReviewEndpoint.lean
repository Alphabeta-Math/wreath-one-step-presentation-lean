import Proofs.FiniteOrbitSumDiagram
import Proofs.GroupElementDotCriterion
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct

universe u

noncomputable def BinaryWreathCoordinates : ({H : Type u} → [Group H] →
  { coords : (H × H × ZMod 2) ≃ RegularWreathProduct H (Multiplicative (ZMod 2)) //
    (∀ (p q a b : H) (δ : ZMod 2),
      coords (p, q, 0) * coords (a, b, δ) = coords (p * a, q * b, δ)) ∧
    (∀ (p q a b : H) (δ : ZMod 2),
      coords (p, q, 1) * coords (a, b, δ) = coords (p * b, q * a, 1 + δ)) }) :=
(fun {H} [Group H] =>
  let swap : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have swap_ne_one : swap ≠ 1 := by decide
  have index_cases : ∀ k : Multiplicative (ZMod 2), k = 1 ∨ k = swap := by decide
  have swap_inv : swap⁻¹ = swap := by decide
  have swap_mul_swap : swap * swap = 1 := by decide
  let coords : (H × H × ZMod 2) ≃ RegularWreathProduct H (Multiplicative (ZMod 2)) :=
    { toFun := fun (p, q, e) => ⟨fun k => if k = 1 then p else q, Multiplicative.ofAdd e⟩
      invFun := fun g => (g.left 1, g.left swap, Multiplicative.toAdd g.right)
      left_inv := by
        rintro ⟨p, q, e⟩
        simp [swap_ne_one]
      right_inv := by
        intro g
        apply RegularWreathProduct.ext
        · funext k
          rcases index_cases k with rfl | rfl <;> simp [swap_ne_one]
        · rfl }
  ⟨coords,
    show
      (∀ (p q a b : H) (δ : ZMod 2),
        coords (p, q, 0) * coords (a, b, δ) = coords (p * a, q * b, δ)) ∧
      (∀ (p q a b : H) (δ : ZMod 2),
        coords (p, q, 1) * coords (a, b, δ) = coords (p * b, q * a, 1 + δ))
    from by
      constructor
      · intro p q a b δ
        apply RegularWreathProduct.ext
        · funext k
          change (if k = 1 then p else q) * (if 1⁻¹ * k = 1 then a else b) =
            (if k = 1 then p * a else q * b)
          by_cases h : k = 1 <;> simp [h]
        · exact congrArg Multiplicative.ofAdd (zero_add δ)
      · intro p q a b δ
        apply RegularWreathProduct.ext
        · funext k
          change (if k = 1 then p else q) * (if swap⁻¹ * k = 1 then a else b) =
            (if k = 1 then p * b else q * a)
          rcases index_cases k with rfl | rfl <;> simp [swap_inv, swap_mul_swap, swap_ne_one]
        · rfl⟩)

noncomputable def BinaryWreathTower : (Nat → Type) :=
(IteratedWreathProduct (Multiplicative (ZMod 2)))

noncomputable def RootSwapOrbitSum : (∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H],
  MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2)))) :=
(fun {R H} [CommRing R] [Nontrivial R] [Group H] [Fintype H] =>
  Finset.sum Finset.univ fun x : H =>
    MonoidAlgebra.single
      ((_root_.BinaryWreathCoordinates (H := H)).1 (x, x⁻¹, (1 : ZMod 2))) (1 : R))

def WreathGeneratorDiagramRealization : Prop :=
(∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let left : H →* G :=
    { toFun := fun h => coord (h, 1, 0)
      map_one' := by
        change coord (1, 1, 0) = 1
        apply _root_.mul_right_cancel (b := coord (1, 1, 0))
        simpa only [_root_.one_mul] using
          (_root_.BinaryWreathCoordinates (H := H)).2.1 1 1 1 1 0
      map_mul' := by
        intro h k
        simpa only [_root_.one_mul] using
          ((_root_.BinaryWreathCoordinates (H := H)).2.1 h 1 k 1 0).symm }
  let right := fun h : H => coord (1, h, 0)
  let swap := coord (1, 1, 1)
  let conjugate := fun h : H => left h * swap * (left h)⁻¹
  let orbit := @_root_.Finset.image H G (_root_.Classical.decEq G)
    conjugate _root_.Finset.univ
  (∀ h : H, conjugate h = swap ↔ h = 1) ∧
  _root_.Finset.sum orbit (fun g => _root_.MonoidAlgebra.single g (1 : R)) =
    _root_.RootSwapOrbitSum (R := R) (H := H) ∧
  (∀ h k : H, _root_.Commute (left h) (right k)) ∧
  (let L := _root_.MonoidHom.range left
   let U : _root_.Subgroup G := ⊤
   let T : _root_.Subgroup G := ⊥
   letI : _root_.Finite L :=
     _root_.Finite.of_surjective (_root_.MonoidHom.rangeRestrict left)
       (_root_.MonoidHom.rangeRestrict_surjective left)
   let incl : _root_.MackeyDiagrams.ConjEmbedding L U :=
     _root_.MackeyDiagrams.ConjEmbedding.ofConjugator (1 : G)
       (fun _ => _root_.Subgroup.mem_top _)
   let j : _root_.MackeyDiagrams.ConjEmbedding T L :=
     _root_.MackeyDiagrams.ConjEmbedding.ofConjugator (1 : G) (by
       intro t
       have ht : (t : G) = 1 := _root_.Subgroup.mem_bot.mp t.property
       simp [ht])
   let finiteIndex :
       _root_.Subgroup.FiniteIndex
         (_root_.MonoidHom.range (_root_.MackeyDiagrams.ConjEmbedding.toHom j)) :=
     _root_.Subgroup.finiteIndex_of_finite
   let strand := _root_.MackeyDiagrams.Word.up incl
   let up := _root_.MackeyDiagrams.Word.up j
   let down := _root_.MackeyDiagrams.Word.down j
   let label : U := ⟨swap, _root_.Subgroup.mem_top _⟩
   let dot : _root_.MackeyDiagrams.Dot (_root_.MackeyDiagrams.ConjEmbedding.comp incl j)
       (_root_.MackeyDiagrams.ConjEmbedding.comp incl j) :=
     { element := label
       intertwines := by
         intro t
         have ht : t = 1 := _root_.Subtype.ext (_root_.Subgroup.mem_bot.mp t.property)
         simp only [ht, _root_.map_one, _root_.one_mul, _root_.mul_one] }
   let cup := _root_.MackeyDiagrams.Diagram.horizontal
     (_root_.MackeyDiagrams.Diagram.id strand)
     (_root_.MackeyDiagrams.Diagram.reverseCup (R := _root_.Complex) j finiteIndex)
   let merge := _root_.MackeyDiagrams.Diagram.horizontal
     (_root_.MackeyDiagrams.Diagram.mergeUp (R := _root_.Complex) incl j)
     (_root_.MackeyDiagrams.Diagram.id down)
   let dotStep := _root_.MackeyDiagrams.Diagram.horizontal
     (_root_.MackeyDiagrams.Diagram.upDot (R := _root_.Complex) dot)
     (_root_.MackeyDiagrams.Diagram.id down)
   let split := _root_.MackeyDiagrams.Diagram.horizontal
     (_root_.MackeyDiagrams.Diagram.splitUp (R := _root_.Complex) incl j)
     (_root_.MackeyDiagrams.Diagram.id down)
   let cap := _root_.MackeyDiagrams.Diagram.horizontal
     (_root_.MackeyDiagrams.Diagram.id strand)
     (_root_.MackeyDiagrams.Diagram.multiplicationCap (R := _root_.Complex) j)
   let d : _root_.MackeyDiagrams.Diagram _root_.Complex strand strand :=
     _root_.MackeyDiagrams.Diagram.vertical
       (_root_.MackeyDiagrams.Diagram.insertRightUnit strand)
       (_root_.MackeyDiagrams.Diagram.vertical cup
         (_root_.MackeyDiagrams.Diagram.vertical
           (_root_.MackeyDiagrams.Diagram.unassociate strand up down)
           (_root_.MackeyDiagrams.Diagram.vertical merge
             (_root_.MackeyDiagrams.Diagram.vertical dotStep
               (_root_.MackeyDiagrams.Diagram.vertical split
                 (_root_.MackeyDiagrams.Diagram.vertical
                   (_root_.MackeyDiagrams.Diagram.associate strand up down)
                   (_root_.MackeyDiagrams.Diagram.vertical cap
                     (_root_.MackeyDiagrams.Diagram.rightUnit strand))))))))
   let transport := _root_.MonoidAlgebra.domCongr _root_.Complex _root_.Complex
     (_root_.Subgroup.topEquiv (G := G))
   let z := _root_.RootSwapOrbitSum (R := _root_.Complex) (H := H)
   (∀ x : _root_.MonoidAlgebra _root_.Complex U,
     _root_.MackeyDiagrams.Biset.Hom.toLinearMap (_root_.MackeyDiagrams.Diagram.eval d)
       (_root_.MonoidAlgebra.coeff x) =
       _root_.MonoidAlgebra.coeff (x * transport.symm z)) ∧
   (∀ h : H, ∃ t : _root_.MackeyDiagrams.Dot incl incl,
     (_root_.MackeyDiagrams.Dot.element t : G) = right h ∧
     ∀ x : _root_.MonoidAlgebra _root_.Complex U,
       _root_.MackeyDiagrams.Biset.Hom.toLinearMap
         (_root_.MackeyDiagrams.Diagram.eval
           (_root_.MackeyDiagrams.Diagram.upDot (R := _root_.Complex) t))
         (_root_.MonoidAlgebra.coeff x) =
         _root_.MonoidAlgebra.coeff
           (x * transport.symm (_root_.MonoidAlgebra.single (right h) (1 : _root_.Complex)))) ∧
   (∃ h : H, ¬ ∃ t : _root_.MackeyDiagrams.Dot incl incl,
     (_root_.MackeyDiagrams.Dot.element t : G) = coord (h, h⁻¹, 1))))
