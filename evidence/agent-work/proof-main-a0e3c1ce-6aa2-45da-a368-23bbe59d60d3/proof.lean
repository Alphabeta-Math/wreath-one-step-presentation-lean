by
  intro R H _ _ _ _ _
  dsimp only
  exact ⟨ExactNormalFormKernelAux.kernel_eq, ExactNormalFormKernelAux.range_eq,
    ExactNormalFormKernelAux.injective_iff⟩
