import WreathPresentation.BinaryWreathCoordinates
import WreathPresentation.BinaryWreathTower
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.OrderOfElement

namespace FreeRootSwapOrbitAudit

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev Tower := BinaryWreathTower
private abbrev W (H : Type*) := RegularWreathProduct H C₂
private local instance towerGroup (n : ℕ) : Group (Tower n) :=
  inferInstanceAs (Group (IteratedWreathProduct C₂ n))

private noncomputable abbrev coord {H : Type*} [Group H] :=
  (BinaryWreathCoordinates (H := H)).1

local notation "c[" p ", " q ", " e "]" => coord (p, q, e)

private theorem mul_even {H : Type*} [Group H] (p q a b : H) (e : ZMod 2) :
    c[p, q, 0] * c[a, b, e] = c[p * a, q * b, e] :=
  (BinaryWreathCoordinates (H := H)).2.1 p q a b e

private theorem mul_odd {H : Type*} [Group H] (p q a b : H) (e : ZMod 2) :
    c[p, q, 1] * c[a, b, e] = c[p * b, q * a, 1 + e] :=
  (BinaryWreathCoordinates (H := H)).2.2 p q a b e

private theorem coord_one {H : Type*} [Group H] : c[(1 : H), 1, 0] = (1 : W H) := by
  apply mul_left_cancel (a := c[(1 : H), 1, 0])
  rw [mul_one]
  simpa only [mul_one] using mul_even (1 : H) 1 1 1 0

private noncomputable def firstBranch {H : Type*} [Group H] : H →* W H where
  toFun h := c[h, 1, 0]
  map_one' := coord_one
  map_mul' a b := by
    change c[a * b, 1, 0] = c[a, 1, 0] * c[b, 1, 0]
    rw [mul_even, mul_one]

private theorem swap_first_swap {H : Type*} [Group H] (h : H) :
    c[(1 : H), 1, 1] * firstBranch h * c[(1 : H), 1, 1] = c[(1 : H), h, 0] := by
  change c[(1 : H), 1, 1] * c[h, 1, 0] * c[(1 : H), 1, 1] = _
  rw [mul_odd, add_zero, mul_odd]
  simp only [one_mul, mul_one, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem even_branches {H : Type*} [Group H] (p q : H) :
    firstBranch p * c[(1 : H), q, 0] = c[p, q, 0] := by
  change c[p, (1 : H), 0] * c[(1 : H), q, 0] = _
  rw [mul_even, mul_one, one_mul]

private theorem odd_branches {H : Type*} [Group H] (p q : H) :
    c[p, q, 0] * c[(1 : H), 1, 1] = c[p, q, 1] := by
  rw [mul_even, mul_one, mul_one]

private theorem parity_cases (e : ZMod 2) : e = 0 ∨ e = 1 := by
  decide +revert

private theorem closure_step {H : Type*} [Group H] (old : Set H)
    (ih : Subgroup.closure old = ⊤) :
    Subgroup.closure
      (Set.image (fun h => c[(h : H), 1, 0]) old ∪ {c[(1 : H), 1, 1]}) = ⊤ := by
  let s : Set (W H) := Set.image (fun h => c[(h : H), 1, 0]) old ∪ {c[(1 : H), 1, 1]}
  let K := Subgroup.closure s
  change K = ⊤
  have hpre : Subgroup.closure old ≤ K.comap firstBranch := by
    rw [Subgroup.closure_le]
    intro h hh
    change firstBranch h ∈ K
    exact Subgroup.subset_closure (Set.mem_union_left _ ⟨h, hh, rfl⟩ : firstBranch h ∈ s)
  have hleft (h : H) : firstBranch h ∈ K := by
    change h ∈ K.comap firstBranch
    apply hpre
    rw [ih]
    exact Subgroup.mem_top h
  have hswap : c[(1 : H), 1, 1] ∈ K :=
    Subgroup.subset_closure (Set.mem_union_right _ rfl : c[(1 : H), 1, 1] ∈ s)
  have hright (h : H) : c[(1 : H), h, 0] ∈ K := by
    rw [← swap_first_swap h]
    exact K.mul_mem (K.mul_mem hswap (hleft h)) hswap
  have heven (p q : H) : c[p, q, 0] ∈ K := by
    rw [← even_branches p q]
    exact K.mul_mem (hleft p) (hright q)
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨⟨p, q, e⟩, rfl⟩ := coord.surjective g
  rcases parity_cases e with rfl | rfl
  · exact heven p q
  · rw [← odd_branches p q]
    exact K.mul_mem (heven p q) hswap

private noncomputable def towerGenerators : (m : ℕ) → Set (Tower m) :=
  Nat.rec (motive := fun m => Set (BinaryWreathTower m))
    ∅ (fun m old =>
      letI : Group (BinaryWreathTower m) :=
        inferInstanceAs (Group (IteratedWreathProduct C₂ m))
      let coords := (BinaryWreathCoordinates (H := BinaryWreathTower m)).1
      Set.image (fun h => coords (h, 1, 0)) old ∪ {coords (1, 1, 1)})

private theorem generated_at_every_height (m : ℕ) :
    Subgroup.closure (towerGenerators m) = ⊤ := by
  induction m with
  | zero =>
    rw [Subgroup.eq_top_iff']
    intro x
    have hx : x = (1 : Tower 0) := by
      exact @Subsingleton.elim PUnit inferInstance x (1 : Tower 0)
    rw [hx]
    exact Subgroup.one_mem _
  | succ m ih =>
    exact closure_step (towerGenerators m) ih

private theorem nontrivial_succ (m : ℕ) : Nontrivial (Tower (m + 1)) := by
  change Nontrivial (W (Tower m))
  refine ⟨⟨c[(1 : Tower m), 1, 0], c[(1 : Tower m), 1, 1], ?_⟩⟩
  intro h
  have hcoords := coord.injective h
  have hparity : (0 : ZMod 2) = 1 := congrArg (fun t => t.2.2) hcoords
  exact zero_ne_one hparity

private theorem nontrivial_at_positive_height (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (Tower n) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m => exact nontrivial_succ m

private theorem reviewed_tower_connection : (∀ n : _root_.Nat, 1 ≤ n →
  let H := _root_.BinaryWreathTower n
  let C₂ := _root_.Multiplicative (_root_.ZMod 2)
  letI : _root_.Group H := _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Finite H := _root_.inferInstanceAs (_root_.Finite (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Fintype H := _root_.Fintype.ofFinite H
  let _G := _root_.RegularWreathProduct H C₂
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let _left := fun h : H => coord (h, 1, 0)
  let _right := fun h : H => coord (1, h, 0)
  let _swap := coord (1, 1, 1)
  let towerGenerators : (m : _root_.Nat) → _root_.Set (_root_.BinaryWreathTower m) :=
    _root_.Nat.rec (motive := fun m => _root_.Set (_root_.BinaryWreathTower m))
      ∅ (fun m old =>
        letI : _root_.Group (_root_.BinaryWreathTower m) :=
          _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ m))
        let coords := (_root_.BinaryWreathCoordinates (H := _root_.BinaryWreathTower m)).1
        _root_.Set.image (fun h => coords (h, 1, 0)) old ∪ {coords (1, 1, 1)})
  _root_.Finite H ∧ _root_.Nontrivial H ∧
  _root_.Subgroup.closure (towerGenerators n) = ⊤ ∧
  _root_.Submonoid.closure (towerGenerators n) = ⊤) := by
  intro n hn
  dsimp only
  let : Finite (Tower n) :=
    inferInstanceAs (Finite (IteratedWreathProduct C₂ n))
  refine ⟨inferInstance, nontrivial_at_positive_height n hn, generated_at_every_height n, ?_⟩
  change Submonoid.closure (towerGenerators n) = ⊤
  rw [← Subgroup.closure_toSubmonoid_of_finite, generated_at_every_height, Subgroup.top_toSubmonoid]

#print axioms reviewed_tower_connection
#print axioms generated_at_every_height
#print axioms nontrivial_at_positive_height

end FreeRootSwapOrbitAudit
