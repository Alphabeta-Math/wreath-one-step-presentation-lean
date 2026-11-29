import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct

noncomputable def BinaryWreathTower : (Nat → Type) :=
  (IteratedWreathProduct (Multiplicative (ZMod 2)))

example : BinaryWreathTower 0 = PUnit := rfl

example (n : Nat) :
    BinaryWreathTower (n + 1) =
      RegularWreathProduct (BinaryWreathTower n) (Multiplicative (ZMod 2)) := rfl

example (n : Nat) : Group (BinaryWreathTower n) :=
  inferInstanceAs (Group (IteratedWreathProduct (Multiplicative (ZMod 2)) n))

example (n : Nat) : Finite (BinaryWreathTower n) :=
  inferInstanceAs (Finite (IteratedWreathProduct (Multiplicative (ZMod 2)) n))

example : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  change Nat.card (ZMod 2) = 2
  rw [Nat.card_eq_fintype_card, ZMod.card]

#print axioms BinaryWreathTower
