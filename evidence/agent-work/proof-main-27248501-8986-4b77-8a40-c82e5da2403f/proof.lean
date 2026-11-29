by
  intro R _ _
  constructor
  · intro H _ _ _
    dsimp only
    let C := Multiplicative (ZMod 2)
    let s : C := Multiplicative.ofAdd (1 : ZMod 2)
    let z := RootSwapOrbitSum (R := R) (H := H)
    let D := WreathGeneratedAlgebra (R := R) (H := H)
    have hz : z = MonoidAlgebra.single (RegularWreathProduct.inl s) (1 : R) :=
      trivialBoundary_swap
    obtain ⟨hD, b, hb0, hb1⟩ := trivialBoundary_top_basis (R := R) (H := H)
    change D = ⊤ at hD
    change (b 1).val = z at hb1
    let d : ↥D ≃ₐ[R] MonoidAlgebra R (RegularWreathProduct H C) :=
      (Subalgebra.equivOfEq D ⊤ hD).trans Subalgebra.topEquiv
    let e := d.trans (MonoidAlgebra.domCongr R R (trivialBoundary_projection H))
    have he (x : ↥D) : e x = MonoidAlgebra.mapDomainAlgHom R R
        RegularWreathProduct.rightHom x.val := rfl
    have ht : (b 1) ^ 2 = 1 := by
      apply Subtype.ext
      have hs : s ^ 2 = 1 := by decide
      change (b 1).val ^ 2 = 1
      rw [hb1, hz, pow_two, MonoidAlgebra.single_mul_single, mul_one,
        ← map_mul, ← pow_two, hs, map_one, MonoidAlgebra.one_def]
    obtain ⟨q, hq⟩ := trivialBoundary_quadratic (b 1) ht b
      (Subtype.ext hb0) rfl
    exact ⟨hz, hD, ⟨e, q, he, (congrArg Subtype.val hq).trans hb1⟩, b, hb0, hb1⟩
  · change Module.finrank R ↥(WreathGeneratedAlgebra (R := R) (H := PUnit)) = 2
    obtain ⟨_, b, _, _⟩ := trivialBoundary_top_basis (R := R) (H := PUnit)
    simpa using Module.finrank_eq_card_basis b
