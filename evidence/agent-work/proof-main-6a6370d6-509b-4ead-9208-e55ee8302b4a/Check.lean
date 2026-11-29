import Proofs.FiniteOrbitSumDiagram
import Proofs.GroupElementDotCriterion
import WreathPresentation.FreeRootSwapOrbit
import WreathPresentation.RootSwapOrbitSum
import WreathPresentation.InductionFiniteOrbitBasis
import WreathPresentation.BinaryWreathCoordinates

set_option maxHeartbeats 2000000

theorem WreathGeneratorDiagramRealization : (
∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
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
     (_root_.MackeyDiagrams.Dot.element t : G) = coord (h, h⁻¹, 1)))
) :=
(by
  intro R H _ _ _ _ _ G coord left right swap conjugate orbit
  classical
  -- Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17 asserts a spanning set
  -- consisting of the right branch and the swap-orbit sum, and a tensor
  -- decomposition of the induction endomorphisms. For H = C₂ = {1,a},
  -- with swap t, z = t + (a,a)t gives z² = 2(1 + (a,a)). The coefficient
  -- at (a,a) disproves the spanning claim. The first-branch centralizer
  -- has dimension six (four even orbits and two odd orbits), and the
  -- generated algebra already has all six orbit sums, using the right
  -- branch, z, z² and their right translates. The proposed tensor product
  -- would have dimension twelve. We use the generator labels directly
  -- in the induction strand, without that decomposition.
  --
  -- Alphabeta Math, Step 1: the first coordinate distinguishes the conjugates
  -- of the swap. The existing free-orbit theorem also supplies the distinct
  -- orbit sum and the commutation of the two branches.
  obtain ⟨conjugate_coord, free, orbit_sum, branch_commute⟩ :=
    FreeRootSwapOrbit.1 (R := R) (H := H)
  refine ⟨free, orbit_sum, branch_commute, ?_⟩
  intro L U T incl j finiteIndex strand up down label dot
    cup merge dotStep split cap d transport z
  let branchFinite : Finite L :=
    Finite.of_surjective (MonoidHom.rangeRestrict left)
      (MonoidHom.rangeRestrict_surjective left)
  let branchFintype : Fintype L := @Fintype.ofFinite L branchFinite
  have mem_top (t : L) : (1 : G) * (t : G) * (1 : G)⁻¹ ∈ U :=
    Subgroup.mem_top _
  have incl_val (t : L) : (incl.toHom t : G) = (t : G) := by
    change ((MackeyDiagrams.ConjEmbedding.ofConjugator 1 mem_top).toHom t : G) = _
    simp
  have left_injective : Function.Injective left := by
    intro h k heq
    have hc := coord.injective (show coord (h, 1, 0) = coord (k, 1, 0) from heq)
    exact congrArg Prod.fst hc
  let e : H ≃* L := MonoidHom.ofInjective left_injective
  have e_val (h : H) : (e h : G) = left h := MonoidHom.ofInjective_apply left_injective
  have transport_single (g : G) :
      transport.symm (MonoidAlgebra.single g (1 : Complex)) =
        MonoidAlgebra.single ((Subgroup.topEquiv (G := G)).symm g) 1 := by
    change (MonoidAlgebra.domCongr Complex Complex (Subgroup.topEquiv (G := G))).symm
      (MonoidAlgebra.single g 1) = _
    rw [MonoidAlgebra.domCongr_symm, MonoidAlgebra.domCongr_single]
  -- Xiao, Proposition 3.3 (current Proposition 3.7): the exact composite
  -- evaluates on the sum over the whole first branch. The free orbit in
  -- Step 1 lets us use the unscaled composite. The supplier indexes its
  -- labels by inverse branch elements, so reindex along h ↦ (e h)⁻¹.
  let term (t : L) : MonoidAlgebra Complex U :=
    MonoidAlgebra.single (incl.toHom t⁻¹ * label * incl.toHom t) 1
  have term_eq (h : H) :
      term (e h)⁻¹ =
        transport.symm (MonoidAlgebra.single (coord (h, h⁻¹, 1)) (1 : Complex)) := by
    rw [transport_single]
    apply congrArg (fun g : U => MonoidAlgebra.single g (1 : Complex))
    apply Subtype.ext
    change (incl.toHom ((e h)⁻¹)⁻¹ : G) * swap * (incl.toHom (e h)⁻¹ : G) =
      coord (h, h⁻¹, 1)
    simp only [inv_inv, incl_val, Subgroup.coe_inv, e_val]
    exact conjugate_coord h
  have term_sum : (∑ t : L, term t) = transport.symm z := by
    rw [← Equiv.sum_comp (e.toEquiv.trans (Equiv.inv L)) term]
    change (∑ h : H, term (e h)⁻¹) =
      transport.symm (∑ h : H, MonoidAlgebra.single (coord (h, h⁻¹, 1)) 1)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun h _ => term_eq h)
  -- The supplier composite agrees definitionally with d at these
  -- embeddings, using proof irrelevance for the boundary witnesses.
  obtain ⟨_, _, _, finite_eval⟩ := FiniteOrbitSumDiagram L U 1 1 mem_top mem_top
  have swap_eval (x : MonoidAlgebra Complex U) :
      (MackeyDiagrams.Diagram.eval d).toLinearMap x.coeff =
        (x * ∑ t : L, term t).coeff :=
    ((@finite_eval branchFinite label).2.1 x).1
  refine ⟨fun x => by rw [swap_eval, term_sum], ?_, ?_⟩
  · -- The ordinary dot criterion uses branch commutation from Step 1.
    intro h
    let b : U := ⟨right h, Subgroup.mem_top _⟩
    have dots := GroupElementDotCriterion L U 1 1 mem_top mem_top
    have intertwines (t : L) : incl.toHom t * b = b * incl.toHom t := by
      apply Subtype.ext
      change (incl.toHom t : G) * right h = right h * (incl.toHom t : G)
      rw [incl_val]
      -- The range element comes from H, so it commutes with the right branch.
      obtain ⟨k, hk⟩ := t.property
      rw [← hk]
      exact branch_commute k h
    obtain ⟨t, ht⟩ := (dots.2.1 b).2.2.2.mp intertwines
    refine ⟨t, congrArg Subtype.val ht, ?_⟩
    intro x
    have eval_dot := (dots.2.2.1 t x).1
    rw [ht] at eval_dot
    rw [transport_single]
    exact eval_dot
  · -- The singleton-orbit criterion of the registered induction basis
    -- rules out the swap as an ordinary dot. One nonidentity first-branch
    -- element provides a distinct conjugate, as in Step 1.
    refine ⟨1, ?_⟩
    rintro ⟨t, ht⟩
    have ht_swap : t.element = label := by
      apply Subtype.ext
      simpa only [inv_one] using ht
    obtain ⟨_, _, singleton_dot, _⟩ := InductionFiniteOrbitBasis L U 1 1 mem_top mem_top
    have singleton_orbit :
        Set.range (fun t : L => incl.toHom t * label * (incl.toHom t)⁻¹) = {label} :=
      (singleton_dot label).mp ⟨t, ht_swap⟩
    obtain ⟨k, hk⟩ := exists_ne (1 : H)
    have hm : incl.toHom (e k) * label * (incl.toHom (e k))⁻¹ ∈
        Set.range (fun t : L => incl.toHom t * label * (incl.toHom t)⁻¹) :=
      ⟨e k, rfl⟩
    rw [singleton_orbit] at hm
    have heq := congrArg Subtype.val (Set.mem_singleton_iff.mp hm)
    change (incl.toHom (e k) : G) * swap * (incl.toHom (e k) : G)⁻¹ = swap at heq
    rw [incl_val, e_val] at heq
    exact hk ((free k).mp heq)
)

#print axioms WreathGeneratorDiagramRealization
