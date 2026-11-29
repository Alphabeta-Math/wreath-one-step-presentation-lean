# Project

## BinaryWreathCoordinates: Binary wreath coordinates and product

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 1, defining displays for the group and its coordinates.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=1)

### Lean statement

Translation source: portal. The plan gives the group and coordinate multiplication only in Alphabeta Math item BinaryWreathCoordinates, with article null. The selected definition uses the regular wreath product with parity in ZMod 2 and specifies both products on the constructed coordinate equivalence. The owner request defines the one-step algebra by its actual generators and treats the trivial group separately for the presentation. The same coordinate definition applies at that boundary, and the selected portal display has no finiteness, nontriviality or coefficient-ring hypothesis. The supplied defect-report URL redirects to the Im–Oğuz arXiv v2 abstract, so no standalone report was available at that address. [Alphabeta Math portal item, Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 1, defining displays for the group and its coordinates.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=1) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
def BinaryWreathCoordinates : {H : Type u} → [Group H] →
  { coords : (H × H × ZMod 2) ≃ RegularWreathProduct H (Multiplicative (ZMod 2)) //
    (∀ (p q a b : H) (δ : ZMod 2),
      coords (p, q, 0) * coords (a, b, δ) = coords (p * a, q * b, δ)) ∧
    (∀ (p q a b : H) (δ : ZMod 2),
      coords (p, q, 1) * coords (a, b, δ) = coords (p * b, q * a, 1 + δ)) } := fun {H} [Group H] =>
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
        · rfl⟩
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MixedWreathCoordinateAPI, MathlibWreathMultiplication (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BinaryWreathCoordinates.json), [proof](WreathPresentation/BinaryWreathCoordinates.lean), [compilation evidence](evidence/BinaryWreathCoordinates-compile.json).

## RootSwapOrbitSum: Root-swap sum in the group basis

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

$z=\sum_{x\in H}[(x,x^{-1};1)]\in R[G]$.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 1, first line of the display defining $z$, $\omega$ and $J$.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=1)

### Lean statement

Translation source: portal. Alphabeta Math item RootSwapOrbitSum supplies the exact definition because the plan lists article as null. The owner request uses the sum as a generator of the actual generated subalgebra over a nonzero commutative ring. The same definition covers the owner's separate trivial-group boundary. The supplied defect-report URL redirected to the Im–Oğuz arXiv v2 abstract, where a standalone report was unavailable. [Alphabeta Math item RootSwapOrbitSum, Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 1](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=1) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
def RootSwapOrbitSum : ∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H],
  MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2))) := fun {R H} [CommRing R] [Nontrivial R] [Group H] [Fintype H] =>
  Finset.sum Finset.univ fun x : H =>
    MonoidAlgebra.single
      ((_root_.BinaryWreathCoordinates (H := H)).1 (x, x⁻¹, (1 : ZMod 2))) (1 : R)
```

Immediate internal dependencies: BinaryWreathCoordinates.

Existing repository dependencies: none.

Immediate external dependencies: MixedRootSwapSum (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RootSwapOrbitSum.json), [proof](WreathPresentation/RootSwapOrbitSum.lean), [compilation evidence](evidence/RootSwapOrbitSum-compile.json).

## WreathCommutatorSum: Commutator-pair coefficient sum

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

$\omega=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\in R[H]$.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 1, second line of the display defining $z$, $\omega$ and $J$.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=1)

### Lean statement

Translation source: portal. The plan has article: null and selects the Alphabeta Math item WreathCommutatorSum, Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 1, second line of the display defining z, ω and J. The owner's source-scope clarification in input.request attributes the arbitrary-coefficient-ring setting to Xiao's extension and specifies the actual algebra generated by the right branch and the swap orbit sum. The defect-report URL returned the Im–Oğuz v2 abstract page, so the separate report could not be read. The repository's source notes flag the spanning-set and tensor-factorization claims in Im–Oğuz §4.3. This definition uses only the ordered-pair sum. https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=1 [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
def WreathCommutatorSum : ∀ (R : Type*) (H : Type*) [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H], MonoidAlgebra R H := fun R H [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] => Finset.sum (Finset.univ : Finset H) (fun u => Finset.sum (Finset.univ : Finset H) (fun v => MonoidAlgebra.single (v⁻¹ * u⁻¹ * v * u) (1 : R)))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/WreathCommutatorSum.json), [proof](WreathPresentation/WreathCommutatorSum.lean), [compilation evidence](evidence/WreathCommutatorSum-compile.json).

## WreathGeneratedAlgebra: Algebra generated by the right branch and swap sum

Prerequisite; compiled and axiom-checked.

### Article

Let $D_R(H)$ be the actual $R$-subalgebra of $R[G]$ generated by $\beta(R[H])$ and $z$.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 2, first sentence.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2)

### Alphabeta Math

However working in a concrete setting has the advantage of defining $D_{n,n+1}$ as the subalgebra of $\mathbb C A_{n+1}$ generated by $\widehat{B}\cup\{o_n(\beta_{n+1})\}$.

[Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17, final sentence of the paragraph that defines the one-step generated subalgebra.](https://arxiv.org/pdf/2106.07776v2#page=17)

### Lean statement

Translation source: article. Ian Xiao’s §1, p. 2 defines the subalgebra over a nonzero commutative ring using the right-branch image and the swap orbit sum, as clarified in input.request. The finite-group definition also applies to the trivial group, where §2, p. 4 uses the same subalgebra for the separate rank-two boundary. [Definition](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2) [Trivial-group boundary](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4)

The project’s source notes identify defects in the surrounding spanning-set and tensor-decomposition claims in Im–Oğuz §4.3, p. 17. The generated-subalgebra definition is coherent as stated. The supplied defect-report URL redirected to the Im–Oğuz v2 abstract, so a standalone report and any correction there for this endpoint were unavailable. [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects)

The local right-branch algebra map was checked by definitional equality against the pinned WreathCubic.rightAlg. [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
def WreathGeneratedAlgebra : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R] [_root_.Group H] [_root_.Fintype H],
  _root_.Subalgebra R
    (_root_.MonoidAlgebra R (_root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2)))) := fun {R H} [_root_.CommRing R] [_root_.Nontrivial R] [_root_.Group H] [_root_.Fintype H] =>
  let right : H → _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2)) :=
    fun h => ⟨fun q => if q = 1 then 1 else h, 1⟩
  let rightHom : H →* _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2)) :=
    { toFun := right
      map_one' := by ext q <;> simp [right]
      map_mul' := by
        intro a b
        ext q <;> simp [right, _root_.RegularWreathProduct.mul_left]
        split <;> simp_all }
  let β := _root_.MonoidAlgebra.mapDomainAlgHom R R rightHom
  _root_.Algebra.adjoin R
    (_root_.Set.range (⇑β) ∪ {_root_.RootSwapOrbitSum (R := R) (H := H)})
```

Immediate internal dependencies: RootSwapOrbitSum.

Existing repository dependencies: none.

Immediate external dependencies: MixedRightBranchAlgebra, MathlibSubalgebraAdjoin (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/WreathGeneratedAlgebra.json), [proof](WreathPresentation/WreathGeneratedAlgebra.lean), [compilation evidence](evidence/WreathGeneratedAlgebra-compile.json).

## WreathNormalFormMap: Three-term linear normal-form map

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Define the $R$-linear normal-form map
\[
 \Psi:R[H]\oplus R[H]\oplus R[H]\longrightarrow R[G],
 \qquad \Psi(a,b,c)=\beta(a)+z\beta(b)+z^2\beta(c).
\]

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 2, display defining the normal-form map.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2)

### Lean statement

Translation source: portal. Alphabeta Math item WreathNormalFormMap supplies the exact definition because the plan has no article entry for this endpoint. The owner clarification in input.request keeps Xiao’s arbitrary coefficient-ring setting and defines the one-step algebra by the right-branch image and the swap orbit sum. The displayed linear map has the ambient wreath group algebra as its codomain. The supplied defect-report URL redirected to the Im–Oğuz arXiv v2 abstract, which was the only content available there. The repository source notes identify the spanning-set and tensor-factorization claims in Im–Oğuz §4.3 as historical context. [Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 2, display defining the normal-form map.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
def WreathNormalFormMap : ∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
  (MonoidAlgebra R H × MonoidAlgebra R H × MonoidAlgebra R H) →ₗ[R]
    MonoidAlgebra R (RegularWreathProduct H (Multiplicative (ZMod 2))) := fun {R H} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H] =>
  let A := MonoidAlgebra R H
  let beta := AlgHom.toLinearMap (WreathCubic.rightAlg (k := R) (H := H))
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let tail := LinearMap.snd R A (A × A)
  let mulBeta := fun w => LinearMap.comp (LinearMap.mulLeft R w) beta
  LinearMap.comp beta (LinearMap.fst R A (A × A)) +
    LinearMap.comp (mulBeta z) (LinearMap.comp (LinearMap.fst R A A) tail) +
    LinearMap.comp (mulBeta (z ^ 2)) (LinearMap.comp (LinearMap.snd R A A) tail)
```

Immediate internal dependencies: RootSwapOrbitSum.

Existing repository dependencies: none.

Immediate external dependencies: MixedRightBranchAlgebra (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/WreathNormalFormMap.json), [proof](WreathPresentation/WreathNormalFormMap.lean), [compilation evidence](evidence/WreathNormalFormMap-compile.json).

## WreathConjugacyClassSum: Conjugacy-class sum and centralizer order

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

For a conjugacy class $C$ of $H$, put $K_C=\sum_{h\in C}[h]$. For $h\in H$, write $[h]_{\mathrm{cl}}$ for its conjugacy class and $d_h=|C_H(h)|$ for its centralizer order.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 2, paragraph immediately before Lemma 1.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2)

### Lean statement

Translation source: portal. Alphabeta Math item WreathConjugacyClassSum. Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 2, paragraph immediately before Lemma 1. The plan supplies the exact definition in the portal entry. The owner request specifies a finite nontrivial group and a nonzero commutative coefficient ring. The supplied defect-report URL redirects to the Im–Oğuz arXiv abstract, which provides no standalone defect report. https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2 [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
def WreathConjugacyClassSum : ∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
    (ConjClasses H → MonoidAlgebra R H) × (H → ConjClasses H) × (H → Nat) := fun {R H} _ _ _ _ _ => by
    classical
    exact
      (fun C => Finset.sum
        (Finset.filter (fun h : H => h ∈ ConjClasses.carrier C) Finset.univ)
        (fun h => MonoidAlgebra.single h (1 : R)),
       ConjClasses.mk,
       fun h => Nat.card ↥(Subgroup.centralizer (Set.singleton h)))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibConjugacyClasses (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/WreathConjugacyClassSum.json), [proof](WreathPresentation/WreathConjugacyClassSum.lean), [compilation evidence](evidence/WreathConjugacyClassSum-compile.json).

## BinaryWreathTower: Binary wreath tower

Prerequisite; compiled and axiom-checked.

### Article

For the binary wreath tower $A_0=1$, $A_{n+1}=A_n\wr C_2$

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §2, p. 4, opening of the final paragraph of Corollary 5.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4)

### Alphabeta Math

That is, let $A_1=S_2$ and $A_n=A_{n-1}\wr S_2$ for $n\geq2$.

[Im–Oğuz, arXiv:2106.07776v2, §2, p. 3, the tower recursion. The trivial $A_0$ is specified in §1, p. 2.](https://arxiv.org/pdf/2106.07776v2#page=3)

### Lean statement

Translation source: article. Ian Xiao’s §2, p. 4, Corollary 5 defines the tower from the trivial group with a regular wreath product by C₂ at every successor. This follows the owner’s clarification to use the pinned English article. The supplied defect-report URL redirects to the arXiv abstract, and the repository’s source notes give no correction to the tower definition. The base and successor equations compiled by definitional equality. [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
def BinaryWreathTower : Nat → Type := IteratedWreathProduct (Multiplicative (ZMod 2))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibBinaryWreathTower (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BinaryWreathTower.json), [proof](WreathPresentation/BinaryWreathTower.lean), [compilation evidence](evidence/BinaryWreathTower-compile.json).

## InductionFiniteOrbitBasis: Finite-orbit sums in the induction bimodule

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

The space of bimodule maps from $\mathsf I_{\bar\alpha}^{G,H}$ to $\mathsf I_{\bar\beta}^{G,H}$ has a basis given by right multiplication by the sums of the finite orbits of
\[
h\cdot g=\alpha_*(h)g\,\beta_*(h)^{-1}
       \qquad(h\in H,\ g\in G).
\]
The single group-element dots are the singleton orbits. If $H$ is finite, the sum over each orbit is realized by a diagram.

[Ian Xiao, Bimodule String Diagrams and the Generalized Mackey Decomposition, Alphabeta Math web Proposition 3.5, Maps between induction bimodules. The cited paper labels the same paragraph Proposition 3.3, archived p. 10, and Proposition 3.7, current published p. 16.](https://getcurious.cc/articles/math-bimodule-string-diagrams#prop:orbit-hom)

### Lean statement

Translation source: portal. Alphabeta Math item InductionFiniteOrbitBasis selects Ian Xiao’s Bimodule String Diagrams and the Generalized Mackey Decomposition, web Proposition 3.5 (archived PDF Proposition 3.3, p. 10, and current published PDF Proposition 3.7, p. 16). The portal’s induction strands use complex group algebras, with two conjugation embeddings of H into G in an ambient group U. The basis and singleton-dot criterion have no finiteness hypothesis on H. Diagram realization assumes Finite H. The owner clarification in input.request directs reuse of the pinned diagram library and defines D by the right-branch generators and swap orbit sum. The coefficient-ring presentation has its own scope. No amendment request ID was supplied for this portal proposition. The supplied defect-report URL redirects to the Im–Oğuz arXiv v2 abstract, so a standalone report could not be read there. The Lean type was checked against the pinned InductionBimoduleOrbitSumBasis declaration using the existing compiled library. https://getcurious.cc/articles/math-bimodule-string-diagrams#prop:orbit-hom [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem InductionFiniteOrbitBasis : ∀ {U : Type*} [Group U] (H G : Subgroup U) (α β : U)
  (hα : ∀ h : H, α * (h : U) * α⁻¹ ∈ G)
  (hβ : ∀ h : H, β * (h : U) * β⁻¹ ∈ G),
  let A := MonoidAlgebra Complex H
  let B := MonoidAlgebra Complex G
  let a := MackeyDiagrams.ConjEmbedding.ofConjugator α hα
  let b := MackeyDiagrams.ConjEmbedding.ofConjugator β hβ
  let φ := MonoidAlgebra.mapDomainAlgHom Complex Complex (MackeyDiagrams.ConjEmbedding.toHom a)
  let ψ := MonoidAlgebra.mapDomainAlgHom Complex Complex (MackeyDiagrams.ConjEmbedding.toHom b)
  let orbit := fun g : G =>
    Set.range (fun h : H =>
      MackeyDiagrams.ConjEmbedding.toHom a h * g * (MackeyDiagrams.ConjEmbedding.toHom b h)⁻¹)
  let OrbitIndex := {s : Finset G // ∃ g : G, (s : Set G) = orbit g}
  let orbitSum := fun i : OrbitIndex =>
    Finset.sum (Subtype.val i) (fun g => MonoidAlgebra.single g (1 : Complex))
  let HomSpace : Submodule Complex (LinearMap (RingHom.id Complex) B B) :=
    { carrier := { f |
        (∀ s x : B, f (s * x) = s * f x) ∧
        (∀ (r : A) (x : B), f (x * φ r) = f x * ψ r) }
      zero_mem' := by
        simp
      add_mem' := by
        rintro f g ⟨hfL, hfR⟩ ⟨hgL, hgR⟩
        exact ⟨fun s x => by simp [hfL, hgL, mul_add],
          fun r x => by simp [hfR, hgR, add_mul]⟩
      smul_mem' := by
        rintro c f ⟨hfL, hfR⟩
        exact ⟨fun s x => by simp [hfL],
          fun r x => by simp [hfR]⟩ }
  ∃ basis : Module.Basis OrbitIndex Complex HomSpace,
    (∀ (i : OrbitIndex) (x : B), Subtype.val (basis i) x = x * orbitSum i) ∧
    (∀ g : G, (∃ d : MackeyDiagrams.Dot a b, MackeyDiagrams.Dot.element d = g) ↔ orbit g = {g}) ∧
    (Finite H → ∀ i : OrbitIndex,
      ∃ d : MackeyDiagrams.Diagram Complex (MackeyDiagrams.Word.up a) (MackeyDiagrams.Word.up b),
        ∀ x : B,
          MackeyDiagrams.Biset.Hom.toLinearMap (MackeyDiagrams.Diagram.eval d) (MonoidAlgebra.coeff x) =
            MonoidAlgebra.coeff (Subtype.val (basis i) x))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: OwnerInductionOrbitSumBasis (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/InductionFiniteOrbitBasis.json), [proof](WreathPresentation/InductionFiniteOrbitBasis.lean), [compilation evidence](evidence/InductionFiniteOrbitBasis-compile.json).

## CentralityCubicRelationAndCoefficients: Centrality, cubic relation, and coefficients

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

Let $D_R(H)$ be the actual $R$-subalgebra of $R[G]$ generated by $\beta(R[H])$ and $z$. Define the $R$-linear normal-form map
\[
 \Psi:R[H]\oplusR[H]\oplusR[H]\longrightarrowR[G],
 \qquad \Psi(a,b,c)=\beta(a)+z\beta(b)+z^2\beta(c).
\]

For a conjugacy class $C$ of $H$, put $K_C=\sum_{h\in C}[h]$. For $h\in H$, write $[h]_{\mathrm{cl}}$ for its conjugacy class and $d_h=|C_H(h)|$ for its centralizer order. These are group-theoretic classes; they are distinct from group-basis elements.

The elements $z$ and $\omega$ are central in $R[G]$ and $R[H]$, respectively, and
\[
 z^3=\beta(\omega)z.
\]
For $a,b,c\inR[H]$ and $p,q\in H$, the even and odd coefficients of $\Psi$ are
\begin{align*}
 \Psi(a,b,c)(p,q;0)&=\mathbf 1_{p=1}a(q)+\sum_{x\in H}c(x^{-1}pxq),\\
 \Psi(a,b,c)(p,q;1)&=b(qp).
\end{align*}
The even slice at first coordinate $p$ of $z^2\beta(c)$ is the coefficient function of
\[
 \left(\sum_{x\in H}[x^{-1}p^{-1}x]\right)c
   =d_p K_{[p^{-1}]_{\mathrm{cl}}}c.
\]

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 2, Lemma 1 (lem:coefficients). Setting and notation on pp. 1–2.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, §1, p. 2, Lemma 1 (lem:coefficients), supplies the endpoint under the setting on pp. 1–2. The source-scope clarification in input.request selects Xiao’s arbitrary-coefficient-ring result and uses the actual subalgebra generated by the right branch and the swap orbit sum. The repository’s historical defect notes concern Im–Oğuz §4.3. The supplied defect-report URL redirected to the Im–Oğuz v2 abstract, where a standalone report and any correction for Xiao’s Lemma 1 were unavailable. [Article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem CentralityCubicRelationAndCoefficients : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  letI : _root_.DecidableEq H := _root_.Classical.decEq H
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let beta := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega := _root_.WreathCommutatorSum R H
  let psi := _root_.WreathNormalFormMap (R := R) (H := H)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  z ∈ _root_.Subring.center B ∧
  omega ∈ _root_.Subring.center A ∧
  z ^ 3 = beta omega * z ∧
  (∀ (a b c : A) (p q : H),
    _root_.MonoidAlgebra.coeff (psi (a, b, c)) (coord (p, q, 0)) =
      (if p = 1 then _root_.MonoidAlgebra.coeff a q else 0) +
        _root_.Finset.sum _root_.Finset.univ (fun x : H =>
          _root_.MonoidAlgebra.coeff c (x⁻¹ * p * x * q)) ∧
    _root_.MonoidAlgebra.coeff (psi (a, b, c)) (coord (p, q, 1)) =
      _root_.MonoidAlgebra.coeff b (q * p)) ∧
  (∀ (c : A) (p : H),
    let slice :=
      (_root_.Finset.sum _root_.Finset.univ (fun x : H =>
        _root_.MonoidAlgebra.single (x⁻¹ * p⁻¹ * x) (1 : R))) * c
    slice = ((centralizerOrder p : R) • classSum (classOf p⁻¹)) * c ∧
    ∀ q : H,
      _root_.MonoidAlgebra.coeff (z ^ 2 * beta c) (coord (p, q, 0)) =
        _root_.MonoidAlgebra.coeff slice q)
```

Immediate internal dependencies: SwapSummandConjugation, SquareExpansionAndConjugationFibres, WreathNormalFormMap, WreathCommutatorSum, WreathConjugacyClassSum, BinaryWreathCoordinates.

Existing repository dependencies: none.

Immediate external dependencies: MixedWreathCubicRelation, MathlibFiniteReindexing, MixedRightBranchAlgebra, MathlibGroupAlgebraSingleCoefficients (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CentralityCubicRelationAndCoefficients.json), [proof](WreathPresentation/CentralityCubicRelationAndCoefficients.lean), [compilation evidence](evidence/CentralityCubicRelationAndCoefficients-compile.json).

## SwapSummandConjugation: Conjugation of the swap summands

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

Conjugation by $(a,b;0)$ sends the summand indexed by $x$ in $z$ to the summand indexed by $axb^{-1}$, and conjugation by the swap sends it to that indexed by $x^{-1}$.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 2, proof of Lemma 1 (lem:coefficients), first paragraph. Setting on p. 1.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s article gives both conjugation identities in the first paragraph of the proof of Lemma 1 on p. 2, under the hypotheses on p. 1. The owner’s source-scope clarification in input.request selects Xiao’s coefficient-ring endpoint and defines D by the right branch and swap orbit sum. The supplied defect-report URL redirected to the Im–Oğuz arXiv v2 abstract, so no standalone report or correction for this endpoint was available there. [Article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem SwapSummandConjugation : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let basis := _root_.MonoidAlgebra.of R G
  let summand := fun x : H => basis (coord (x, x⁻¹, 1))
  let swap := coord (1, 1, 1)
  (∀ a b x : H,
    let even := coord (a, b, 0)
    basis even * summand x * basis even⁻¹ = summand (a * x * b⁻¹)) ∧
  (∀ x : H, basis swap * summand x * basis swap⁻¹ = summand x⁻¹)
```

Immediate internal dependencies: RootSwapOrbitSum, BinaryWreathCoordinates.

Existing repository dependencies: none.

Immediate external dependencies: MixedOddWreathConjugation (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SwapSummandConjugation.json), [proof](WreathPresentation/SwapSummandConjugation.lean), [compilation evidence](evidence/SwapSummandConjugation-compile.json).

## SquareExpansionAndConjugationFibres: Square expansion and conjugation fibres

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

For a conjugacy class $C$ of $H$, put $K_C=\sum_{h\in C}[h]$. For $h\in H$, write $[h]_{\mathrm{cl}}$ for its conjugacy class and $d_h=|C_H(h)|$ for its centralizer order. These are group-theoretic classes; they are distinct from group-basis elements.

The even slice at first coordinate $p$ of $z^2\beta(c)$ is the coefficient function of
\[
 \left(\sum_{x\in H}[x^{-1}p^{-1}x]\right)c
   =d_p K_{[p^{-1}]_{\mathrm{cl}}}c.
\]

Direct multiplication and the bijection $y=h^{-1}x$ give
\[
 z^2=\sum_{h,x\in H}[(h,x^{-1}h^{-1}x;0)].
\]
Multiplication on the right by $\beta(c)$ gives the even coefficient formula. The conjugation map $x\mapsto x^{-1}p^{-1}x$ has image $[p^{-1}]_{\mathrm{cl}}$ and every fibre has $d_p$ elements, which gives the last equality without division in $R$. Multiplying $z$ by $\beta(b)$ gives terms $(xr,x^{-1};1)$, so $r=qp$, which gives the odd formula.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 2, Lemma 1 (lem:coefficients), final display and second proof paragraph. Setting and notation on pp. 1–2.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, §1, p. 2, Lemma 1, final display and second proof paragraph, gives the square expansion, the conjugation image and fibre cardinalities, and the even and odd coefficient identities. The source-scope clarification in input.request selects Xiao’s coefficient-ring endpoint and specifies the right branch and swap orbit sum as the generators of the actual one-step algebra. The supplied defect-report URL redirected to the Im–Oğuz arXiv v2 abstract, where a standalone report and any correction for this endpoint were unavailable. The repository’s source notes address the historical Im–Oğuz spanning-set and tensor-factorization claims. [Article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem SquareExpansionAndConjugationFibres : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let beta := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  let conjugate := fun p x : H => x⁻¹ * p⁻¹ * x
  let conjugationSum := fun p : H =>
    _root_.Finset.sum _root_.Finset.univ (fun x : H =>
      _root_.MonoidAlgebra.single (conjugate p x) (1 : R))
  z ^ 2 = _root_.Finset.sum _root_.Finset.univ (fun h : H =>
    _root_.Finset.sum _root_.Finset.univ (fun x : H =>
      _root_.MonoidAlgebra.single (coord (h, conjugate h x, 0)) (1 : R))) ∧
  (∀ p : H,
    let inverseClass := _root_.ConjClasses.carrier (classOf p⁻¹)
    _root_.Set.range (conjugate p) = inverseClass ∧
      ∀ q : H, q ∈ inverseClass →
        _root_.Nat.card {x : H // conjugate p x = q} = centralizerOrder p) ∧
  (∀ (c : A) (p : H),
    let slice := conjugationSum p * c
    slice = ((centralizerOrder p : R) • classSum (classOf p⁻¹)) * c ∧
      ∀ q : H,
        _root_.MonoidAlgebra.coeff (z ^ 2 * beta c) (coord (p, q, 0)) =
          _root_.MonoidAlgebra.coeff slice q ∧
        _root_.MonoidAlgebra.coeff slice q =
          _root_.Finset.sum _root_.Finset.univ (fun x : H =>
            _root_.MonoidAlgebra.coeff c (x⁻¹ * p * x * q))) ∧
  (∀ (b : A) (p q : H),
    _root_.MonoidAlgebra.coeff (z * beta b) (coord (p, q, 1)) =
      _root_.MonoidAlgebra.coeff b (q * p))
```

Immediate internal dependencies: RootSwapOrbitSum, WreathConjugacyClassSum, WreathNormalFormMap, BinaryWreathCoordinates.

Existing repository dependencies: none.

Immediate external dependencies: MixedRightBranchAlgebra, MathlibGroupAlgebraEmbedding, MathlibGroupAlgebraSingleCoefficients, MathlibFiniteReindexing, MathlibSumByFibres, MathlibConjugationOrbitAndStabilizer, MathlibOrbitStabilizerCardinality, MathlibFiniteSubtypeCardinality, MathlibFintypeSumProduct, MathlibGroupConjugacyWitness, MathlibSingletonCentralizerMembership, MathlibNatCardEquivalence, MathlibNatCardSubtypeFinset, MathlibFinsetSumBoole (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SquareExpansionAndConjugationFibres.json), [proof](WreathPresentation/SquareExpansionAndConjugationFibres.lean), [compilation evidence](evidence/SquareExpansionAndConjugationFibres-compile.json).

## CubicCoefficientCount: Coefficient count for the cubic

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

For the cubic, the coefficient of $z^3$ at $(p,q;1)$ counts pairs $(h,y)$ with
\[
 y^{-1}h^{-1}y\,p^{-1}hp=qp.
\]
The bijection $(h,y)\mapsto(u,v)=(p^{-1}hp,p^{-1}y)$ turns this equation into $v^{-1}u^{-1}vu=qp$. This is exactly the coefficient of $z\beta(\omega)$, by the odd formula. Both sides have zero even coefficients. All counting identities are identities of finite sums and therefore hold in the specified ring $R$.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 2, proof of Lemma 1 (lem:coefficients), third paragraph. Setting and notation on p. 1.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, §1, p. 2, third paragraph of the proof of Lemma 1, gives the common odd coefficient count and the vanishing even coefficients under the hypotheses on p. 1. The source-scope clarification in input.request selects Xiao’s arbitrary-coefficient-ring endpoint and uses the right-branch embedding and the swap orbit sum. The supplied defect-report URL redirected to the Im–Oğuz arXiv v2 abstract. A standalone report and any correction for this exact endpoint were unavailable there. [Article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem CubicCoefficientCount : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let beta := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega := _root_.WreathCommutatorSum R H
  (∀ p q : H,
    let count : R := (_root_.Nat.card {hy : H × H //
      hy.2⁻¹ * hy.1⁻¹ * hy.2 * p⁻¹ * hy.1 * p = q * p} : R)
    _root_.MonoidAlgebra.coeff (z ^ 3) (coord (p, q, 1)) = count ∧
    _root_.MonoidAlgebra.coeff (z * beta omega) (coord (p, q, 1)) = count) ∧
  (∀ p q : H,
    _root_.MonoidAlgebra.coeff (z ^ 3) (coord (p, q, 0)) = 0 ∧
    _root_.MonoidAlgebra.coeff (z * beta omega) (coord (p, q, 0)) = 0)
```

Immediate internal dependencies: SquareExpansionAndConjugationFibres, RootSwapOrbitSum, WreathCommutatorSum, WreathNormalFormMap, BinaryWreathCoordinates.

Existing repository dependencies: none.

Immediate external dependencies: MathlibGroupAlgebraSingleCoefficients, MathlibFiniteReindexing, MixedRightBranchAlgebra, MathlibNatCardSubtypeFinset, MathlibNatCardEquivalence (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CubicCoefficientCount.json), [proof](WreathPresentation/CubicCoefficientCount.lean), [compilation evidence](evidence/CubicCoefficientCount-compile.json).

## ClassSumAnnihilators: Class-sum annihilators

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

We say that $N$ is \emph{regular on $R$} if $Nr=0$ implies $r=0$ for every $r\in R$. This requires injectivity of scalar multiplication, not invertibility of $N$.

For a conjugacy class $C$ of $H$, put $K_C=\sum_{h\in C}[h]$. For $h\in H$, write $[h]_{\mathrm{cl}}$ for its conjugacy class and $d_h=|C_H(h)|$ for its centralizer order. These are group-theoretic classes; they are distinct from group-basis elements.

Suppose $N$ is regular on $R$. If $c\inR[H]$ satisfies
\[
 d_h K_{[h^{-1}]_{\mathrm{cl}}}c=0\qquad(h\ne1),
\]
then $c=0$.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 2, Lemma 2 (lem:annihilators). Setting and notation on pp. 1–2.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The owner’s source-scope clarification in input.request selects Ian Xiao’s English article for this coefficient-ring endpoint. The supplied defect-report URL redirected to the Im–Oğuz arXiv v2 abstract, so no standalone report or correction for this lemma was available there. Ian Xiao, A one-step wreath algebra, §1, Lemma 2, p. 2. https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=2 [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem ClassSumAnnihilators : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let N : R := (_root_.Fintype.card H : R)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  (∀ r : R, N * r = 0 → r = 0) →
    ∀ c : _root_.MonoidAlgebra R H,
      (∀ h : H, h ≠ 1 →
        (centralizerOrder h : R) • (classSum (classOf h⁻¹) * c) = 0) →
      c = 0
```

Immediate internal dependencies: InverseClassSumProduct, WreathConjugacyClassSum.

Existing repository dependencies: none.

Immediate external dependencies: MathlibConjugationOrbitAndStabilizer, MathlibOrbitStabilizerCardinality (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ClassSumAnnihilators.json), [proof](WreathPresentation/ClassSumAnnihilators.lean), [compilation evidence](evidence/ClassSumAnnihilators-compile.json).

## InverseClassSumProduct: Identity and nonidentity coefficients of the inverse-class product

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

For a conjugacy class $C$ of $H$, put $K_C=\sum_{h\in C}[h]$. For $h\in H$, write $[h]_{\mathrm{cl}}$ for its conjugacy class and $d_h=|C_H(h)|$ for its centralizer order. These are group-theoretic classes; they are distinct from group-basis elements.

Choose a nonidentity class $C$, possible because $H$ is nontrivial. The central product $K_CK_{C^{-1}}$ has identity coefficient $|C|$; its remaining coefficients are constant on each conjugacy class. It is therefore $|C|[1]$ plus an $R$-linear combination of nonidentity class sums.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 3, proof of Lemma 2 (lem:annihilators), second paragraph. Setting and notation on pp. 1–2.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The source-scope clarification in input.request selects Ian Xiao’s pinned English article for this coefficient-ring endpoint. The statement uses a representative h ≠ 1 of the chosen nonidentity conjugacy class and the class of h⁻¹ for its inverse. The supplied defect-report URL redirects to the Im–Oğuz arXiv v2 abstract, so no standalone report or correction for this endpoint was available there. Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 3, proof of Lemma 2, second paragraph. https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3 [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem InverseClassSumProduct : ∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
  let classData := WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  ∀ (h : H), h ≠ 1 →
    let C := classOf h
    let product := classSum C * classSum (classOf h⁻¹)
    let size : R := (Nat.card ↥(ConjClasses.carrier C) : R)
    product ∈ Subring.center (MonoidAlgebra R H) ∧
      product.coeff 1 = size ∧
      (∀ x y : H, classOf x = classOf y → product.coeff x = product.coeff y) ∧
      ∃ weights : {D : ConjClasses H // D ≠ classOf 1} →₀ R,
        product = size • MonoidAlgebra.single (1 : H) (1 : R) +
          Finsupp.linearCombination R
            (fun D : {D : ConjClasses H // D ≠ classOf 1} => classSum D.val) weights
```

Immediate internal dependencies: WreathConjugacyClassSum.

Existing repository dependencies: none.

Immediate external dependencies: MathlibGroupAlgebraSingleCoefficients, MathlibConjugacyClassEquality, MathlibNatCardSubtypeFinset, MathlibFinsuppFintypeLinearCombination (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/InverseClassSumProduct.json), [proof](WreathPresentation/InverseClassSumProduct.lean), [compilation evidence](evidence/InverseClassSumProduct-compile.json).

## ExactNormalFormKernel: Exact normal-form kernel

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

Let $D_R(H)$ be the actual $R$-subalgebra of $R[G]$ generated by $\beta(R[H])$ and $z$. Define the $R$-linear normal-form map
\[
 \Psi:R[H]\oplusR[H]\oplusR[H]\longrightarrowR[G],
 \qquad \Psi(a,b,c)=\beta(a)+z\beta(b)+z^2\beta(c).
\]

We say that $N$ is \emph{regular on $R$} if $Nr=0$ implies $r=0$ for every $r\in R$. This requires injectivity of scalar multiplication, not invertibility of $N$.

For a conjugacy class $C$ of $H$, put $K_C=\sum_{h\in C}[h]$. For $h\in H$, write $[h]_{\mathrm{cl}}$ for its conjugacy class and $d_h=|C_H(h)|$ for its centralizer order. These are group-theoretic classes; they are distinct from group-basis elements.

For all $a,b,c\inR[H]$,
\[
 \Psi(a,b,c)=0\quad\Longleftrightarrow\quad
 b=0,\quad a=-Nc,\quad
 d_hK_{[h^{-1}]_{\mathrm{cl}}}c=0\ \text{for every }h\ne1.
\]
Moreover, $\Psi$ has range exactly $D_R(H)$, and it is injective if and only if $N$ is regular on $R$.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 3, Theorem 3 (thm:kernel). Setting and notation on pp. 1–2.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, §1, p. 3, Theorem 3 (thm:kernel), supplies the exact normal-form kernel, range, and regularity equivalence under the setting on pp. 1–2. The source-scope clarification in input.request selects Xiao’s arbitrary-coefficient-ring endpoint and takes D_R(H) to be the subalgebra generated by the right-branch image and the swap orbit sum. The repository’s historical defect notes concern Im–Oğuz §4.3. The supplied defect-report URL redirected to the Im–Oğuz v2 abstract, where the standalone report and any correction for Xiao’s Theorem 3 were unavailable. [Article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem ExactNormalFormKernel : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let B := _root_.MonoidAlgebra R
    (_root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2)))
  let N : R := (_root_.Fintype.card H : R)
  let psi := _root_.WreathNormalFormMap (R := R) (H := H)
  let D := _root_.WreathGeneratedAlgebra (R := R) (H := H)
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let classSum := classData.1
  let classOf := classData.2.1
  let centralizerOrder := classData.2.2
  (∀ a b c : A, psi (a, b, c) = 0 ↔
    b = 0 ∧ a = -(N • c) ∧
      (∀ h : H, h ≠ 1 →
        (centralizerOrder h : R) • (classSum (classOf h⁻¹) * c) = 0)) ∧
  _root_.Set.range (⇑psi) = (D : _root_.Set B) ∧
  (_root_.Function.Injective (⇑psi) ↔ ∀ r : R, N * r = 0 → r = 0)
```

Immediate internal dependencies: CentralityCubicRelationAndCoefficients, ClassSumAnnihilators, ScalarTorsionKernelWitness, WreathNormalFormMap, WreathGeneratedAlgebra, WreathConjugacyClassSum, BinaryWreathCoordinates.

Existing repository dependencies: none.

Immediate external dependencies: MathlibSubalgebraAdjoinLe, MixedRightBranchAlgebra (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ExactNormalFormKernel.json), [proof](WreathPresentation/ExactNormalFormKernel.lean), [compilation evidence](evidence/ExactNormalFormKernel-compile.json).

## ScalarTorsionKernelWitness: Explicit kernel witness from scalar torsion

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

Let $D_R(H)$ be the actual $R$-subalgebra of $R[G]$ generated by $\beta(R[H])$ and $z$. Define the $R$-linear normal-form map
\[
 \Psi:R[H]\oplusR[H]\oplusR[H]\longrightarrowR[G],
 \qquad \Psi(a,b,c)=\beta(a)+z\beta(b)+z^2\beta(c).
\]

For a conjugacy class $C$ of $H$, put $K_C=\sum_{h\in C}[h]$. For $h\in H$, write $[h]_{\mathrm{cl}}$ for its conjugacy class and $d_h=|C_H(h)|$ for its centralizer order. These are group-theoretic classes; they are distinct from group-basis elements.

Conversely, suppose $0\ne r\in R$ and $Nr=0$. Then $c=rJ$ is nonzero, since its coefficient at every $h$ equals $r$. For any conjugacy class $C$, one has $K_CJ=|C|J$ and $d_h|[h]_{\mathrm{cl}}|=N$. Consequently $Nc=0$ and every required $d_hK_{[h^{-1}]_{\mathrm{cl}}}c$ vanishes. Thus $(0,0,c)$ is a nonzero element of the kernel.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §1, p. 3, proof of Theorem 3 (thm:kernel), last paragraph. Setting and notation on pp. 1–2.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, §1, p. 3, last paragraph of the proof of Theorem 3 (thm:kernel), supplies the explicit nonzero kernel witness under the setting on pp. 1–2. The source-scope clarification in input.request selects Xiao’s arbitrary-coefficient-ring endpoint with the right-branch normal-form map. The supplied defect-report URL redirected to the Im–Oğuz v2 abstract. The separate report and any correction for this witness were unavailable at that address. [Article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem ScalarTorsionKernelWitness : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
  [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let N : R := (_root_.Fintype.card H : R)
  let J : A := _root_.Finset.sum (_root_.Finset.univ : _root_.Finset H)
    (fun h => _root_.MonoidAlgebra.single h (1 : R))
  let psi := _root_.WreathNormalFormMap (R := R) (H := H)
  ∀ r : R, r ≠ 0 → N * r = 0 →
    let c : A := r • J
    let witness : A × A × A := (0, 0, c)
    witness ≠ 0 ∧ witness ∈ _root_.LinearMap.ker psi
```

Immediate internal dependencies: CentralityCubicRelationAndCoefficients, WreathNormalFormMap, WreathConjugacyClassSum, BinaryWreathCoordinates.

Existing repository dependencies: none.

Immediate external dependencies: MathlibGroupAlgebraSingleCoefficients, MathlibFiniteReindexing, MathlibConjugationOrbitAndStabilizer, MathlibOrbitStabilizerCardinality (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ScalarTorsionKernelWitness.json), [proof](WreathPresentation/ScalarTorsionKernelWitness.lean), [compilation evidence](evidence/ScalarTorsionKernelWitness-compile.json).

## CentralPolynomialEvaluation: Central polynomial evaluation and the cubic ideal

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

The coefficient ring $A=R[H]$ is generally noncommutative. In $A[T]$ the indeterminate $T$ is central; no commutativity of $H$ is assumed. Evaluation
\[
 E:A[T]\longrightarrowR[G],\qquad T\longmapsto z,\quad a\longmapsto\beta(a)
\]
is a ring homomorphism because $z$ commutes with the coefficient image. Put $f=T^3-\omega T$. This is a monic central polynomial, and $(f)$ below means its two-sided ideal, equivalently its left or right polynomial multiples.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §2, p. 3, opening paragraph before Theorem 4. Setting and notation on pp. 1–2.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article supplies the exact endpoint in §2, p. 3, in the opening paragraph before Theorem 4, with the setting on pp. 1–2. The owner’s source-scope clarification in input.request selects Xiao’s arbitrary-coefficient-ring result and calls for Polynomial.eval₂RingHom' over the possibly noncommutative group algebra, using the commutation of z with the right-branch image. The supplied defect-report URL redirected to the Im–Oğuz v2 abstract, where a standalone defect report and any correction for this endpoint were unavailable. [Article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem CentralPolynomialEvaluation : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let beta : _root_.AlgHom R A B := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega := _root_.WreathCommutatorSum R H
  let T : _root_.Polynomial A := _root_.Polynomial.X
  let f : _root_.Polynomial A := T ^ 3 - _root_.Polynomial.C omega * T
  let I : _root_.TwoSidedIdeal (_root_.Polynomial A) :=
    _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  T ∈ _root_.Subring.center (_root_.Polynomial A) ∧
  (∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
    let E : _root_.RingHom (_root_.Polynomial A) B :=
      _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
    E T = z ∧ ∀ a : A, E (_root_.Polynomial.C a) = beta a) ∧
  _root_.Polynomial.Monic f ∧
  f ∈ _root_.Subring.center (_root_.Polynomial A) ∧
  (∀ p : _root_.Polynomial A,
    (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = q * f) ∧
    (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = f * q))
```

Immediate internal dependencies: CentralityCubicRelationAndCoefficients, RootSwapOrbitSum, WreathCommutatorSum.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolynomialEvaluation, MathlibPolynomialEvaluationGenerators, MathlibCentralPolynomialVariable, MathlibPolynomialMonomialInduction, MathlibMonicPowerSub, MathlibTwoSidedSpan, MathlibDegreeConstantMulX (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CentralPolynomialEvaluation.json), [proof](WreathPresentation/CentralPolynomialEvaluation.lean), [compilation evidence](evidence/CentralPolynomialEvaluation-compile.json).

## PresentationAndExactModularObstruction: Presentation and exact modular obstruction

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

Let $D_R(H)$ be the actual $R$-subalgebra of $R[G]$ generated by $\beta(R[H])$ and $z$.

We say that $N$ is \emph{regular on $R$} if $Nr=0$ implies $r=0$ for every $r\in R$. This requires injectivity of scalar multiplication, not invertibility of $N$.

For a conjugacy class $C$ of $H$, put $K_C=\sum_{h\in C}[h]$. For $h\in H$, write $[h]_{\mathrm{cl}}$ for its conjugacy class and $d_h=|C_H(h)|$ for its centralizer order. These are group-theoretic classes; they are distinct from group-basis elements.

The coefficient ring $A=R[H]$ is generally noncommutative. In $A[T]$ the indeterminate $T$ is central; no commutativity of $H$ is assumed. Evaluation
\[
 E:A[T]\longrightarrowR[G],\qquad T\longmapsto z,\quad a\longmapsto\beta(a)
\]
is a ring homomorphism because $z$ commutes with the coefficient image. Put $f=T^3-\omega T$. This is a monic central polynomial, and $(f)$ below means its two-sided ideal, equivalently its left or right polynomial multiples.

The evaluation map induces a surjective homomorphism
\[
 \overline E:A[T]/(T^3-\omega T)\longrightarrow D_R(H).
\]
Every class in its source has a unique representative $a+Tb+T^2c$. Its kernel consists exactly of the classes
\[
 (T^2-N)c\quad\text{with}\quad
 d_hK_{[h^{-1}]_{\mathrm{cl}}}c=0\ \text{for every }h\ne1.
\]
In particular, $\overline E$ is an isomorphism if and only if $N$ is regular on $R$. Under that condition $1,z,z^2$ give a left and right $A$-module basis of $D_R(H)$, which is a free $R$-module of rank $3N$. Equivalently, the kernel of $E$ is exactly $(T^3-\omega T)$.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §2, p. 3, Theorem 4 (thm:presentation). Setting and notation on pp. 1–3.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, §2, p. 3, Theorem 4 (thm:presentation), supplies this endpoint under the setting on pp. 1–3. The owner’s source-scope clarification in input.request selects Xiao’s arbitrary-coefficient-ring presentation, with D generated by the right-branch image and the swap orbit sum. Evaluation uses Polynomial.eval₂RingHom' over the potentially noncommutative coefficient algebra. The supplied defect-report URL redirected to the Im–Oğuz v2 abstract. A standalone report and any correction for Xiao’s Theorem 4 were unavailable there. [Article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=3) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem PresentationAndExactModularObstruction : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let beta : _root_.AlgHom R A B := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega : A := _root_.WreathCommutatorSum R H
  let D := _root_.WreathGeneratedAlgebra (R := R) (H := H)
  let N : R := (_root_.Fintype.card H : R)
  let regular := ∀ r : R, N * r = 0 → r = 0
  let classData := _root_.WreathConjugacyClassSum (R := R) (H := H)
  let P := _root_.Polynomial A
  let C : _root_.RingHom A P := _root_.Polynomial.C
  let T : P := _root_.Polynomial.X
  let f : P := T ^ 3 - C omega * T
  let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
  let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
  ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
    let E : _root_.RingHom P B :=
      _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
    ∃ Ebar : _root_.RingHom Q D,
      (∀ p : P, (Ebar (mk p) : B) = E p) ∧
      _root_.Function.Surjective Ebar ∧
      (∀ q : Q, ∃! abc : A × A × A,
        mk (C abc.1 + T * C abc.2.1 + T ^ 2 * C abc.2.2) = q) ∧
      (∀ q : Q, q ∈ _root_.TwoSidedIdeal.ker Ebar ↔
        ∃ c : A, q = mk ((T ^ 2 - C (_root_.Algebra.algebraMap R A N)) * C c) ∧
          ∀ h : H, h ≠ 1 →
            (classData.2.2 h : R) • (classData.1 (classData.2.1 h⁻¹) * c) = 0) ∧
      ((∃ e : _root_.RingEquiv Q D, _root_.RingEquiv.toRingHom e = Ebar) ↔ regular) ∧
      (_root_.TwoSidedIdeal.ker E = I ↔ regular) ∧
      (regular →
        let betaD : _root_.RingHom A D :=
          _root_.RingHom.comp Ebar (_root_.RingHom.comp mk C)
        let zD : D := Ebar (mk T)
        letI : _root_.Module A D := _root_.Module.compHom D betaD
        letI : _root_.Module (_root_.MulOpposite A) D :=
          _root_.Module.compHom D (_root_.RingHom.op betaD)
        (∃ leftBasis : _root_.Module.Basis (_root_.Fin 3) A D,
          ∃ rightBasis : _root_.Module.Basis (_root_.Fin 3) (_root_.MulOpposite A) D,
            ∀ i : _root_.Fin 3,
              leftBasis i = zD ^ i.val ∧ rightBasis i = zD ^ i.val) ∧
        _root_.Module.Free R D ∧ _root_.Module.finrank R D = 3 * _root_.Fintype.card H)
```

Immediate internal dependencies: ExactNormalFormKernel, CentralPolynomialEvaluation, CentralMonicDivision, WreathGeneratedAlgebra, WreathConjugacyClassSum, WreathCommutatorSum, CentralityCubicRelationAndCoefficients, WreathNormalFormMap.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolynomialEvaluationGenerators, MathlibTwoSidedSpan, MathlibTwoSidedIdealCongruence, MathlibTwoSidedKernel, MathlibNoncommutativeQuotientLift, MathlibRingEquivalenceOfBijective, MathlibGroupBasis, MathlibFiniteRankBasis, MathlibPolynomialEvaluation, MathlibCentralPolynomialVariable, MathlibLowDegreePolynomialExpansion, MathlibPolynomialNormalFormCoefficient, MathlibFiniteCoordinateBasis, MathlibProductModuleBasis, MathlibPolynomialMonomialInduction, MathlibFiniteLinearCombination (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/PresentationAndExactModularObstruction.json), [proof](WreathPresentation/PresentationAndExactModularObstruction.lean), [compilation evidence](evidence/PresentationAndExactModularObstruction-compile.json).

## CentralMonicDivision: Monic division over the associative coefficient ring

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

The coefficient ring $A=R[H]$ is generally noncommutative. In $A[T]$ the indeterminate $T$ is central; no commutativity of $H$ is assumed.

Put $f=T^3-\omega T$. This is a monic central polynomial, and $(f)$ below means its two-sided ideal, equivalently its left or right polynomial multiples.

Monic division works over the associative coefficient ring with central indeterminate: subtracting the appropriate leading-coefficient multiple of $f$ reduces the degree until it is at most two. A nonzero multiple of a monic degree-three polynomial has degree at least three, so the remainder is unique, even when $R$ has zero divisors. The centrality of $f$ identifies left multiples, right multiples, and the generated two-sided ideal.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §2, p. 4, proof of Theorem 4 (thm:presentation), first paragraph. Setting and polynomial convention on pp. 1 and 3.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, §2, p. 4, first paragraph of the proof of Theorem 4 (thm:presentation), supplies this endpoint under the standing hypotheses on pp. 1–3. The owner’s source-scope clarification in input.request selects this coefficient-ring endpoint and requires monic division and two-sided multiples over the potentially noncommutative group algebra. The supplied defect-report URL redirects to the Im–Oğuz v2 abstract. A standalone report and any correction for Xiao’s monic-division endpoint were unavailable there. [Article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem CentralMonicDivision : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let T : _root_.Polynomial A := _root_.Polynomial.X
  let f : _root_.Polynomial A := T ^ 3 - _root_.Polynomial.C (_root_.WreathCommutatorSum R H) * T
  let I : _root_.TwoSidedIdeal (_root_.Polynomial A) :=
    _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  T ∈ _root_.Subring.center (_root_.Polynomial A) ∧
  _root_.Polynomial.Monic f ∧
  _root_.Polynomial.degree f = 3 ∧
  f ∈ _root_.Subring.center (_root_.Polynomial A) ∧
  (∀ p : _root_.Polynomial A,
    (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = q * f) ∧
    (p ∈ I ↔ ∃ q : _root_.Polynomial A, p = f * q)) ∧
  (∀ p : _root_.Polynomial A, p ∈ I → p ≠ 0 → 3 ≤ _root_.Polynomial.degree p) ∧
  (∀ p : _root_.Polynomial A,
    ∃! r : _root_.Polynomial A, _root_.Polynomial.degree r < 3 ∧ p - r ∈ I)
```

Immediate internal dependencies: CentralPolynomialEvaluation, WreathCommutatorSum.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMonicPolynomialDivision, MathlibMonicRemainderDegree, MathlibMonicProductDegree, MathlibLowDegreePolynomialExpansion, MathlibTwoSidedSpan, MathlibTwoSidedIdealCongruence, MathlibDegreeConstantMulX (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CentralMonicDivision.json), [proof](WreathPresentation/CentralMonicDivision.lean), [compilation evidence](evidence/CentralMonicDivision-compile.json).

## PowersIntegralAndFieldCoefficients: Powers, integral and field coefficients

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

Let $D_R(H)$ be the actual $R$-subalgebra of $R[G]$ generated by $\beta(R[H])$ and $z$.

The coefficient ring $A=R[H]$ is generally noncommutative. In $A[T]$ the indeterminate $T$ is central; no commutativity of $H$ is assumed. Evaluation
\[
 E:A[T]\longrightarrowR[G],\qquad T\longmapsto z,\quad a\longmapsto\beta(a)
\]
is a ring homomorphism because $z$ commutes with the coefficient image. Put $f=T^3-\omega T$. This is a monic central polynomial, and $(f)$ below means its two-sided ideal, equivalently its left or right polynomial multiples.

For every $j\ge0$, over every coefficient ring in the setting above,
\[
 z^{2j+1}=\beta(\omega)^jz,\qquad
 z^{2j+2}=\beta(\omega)^jz^2.
\]
The presentation of Theorem 4 holds over $\mathbb Z$. Over a field it holds exactly when its characteristic does not divide $N$, including characteristic zero. If a field has positive characteristic dividing $N$, then $T^2J$ is a nonzero kernel class.

For the binary wreath tower $A_0=1$, $A_{n+1}=A_n\wr C_2$, the choice $H=A_n$ gives, for every $n\ge1$, the one-step algebra generated by the right copy of $\mathbb C[A_n]$ and the root-swap orbit sum in [1, §4.3, p. 17]. It has the cubic presentation above and dimension $3|A_n|$.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §2, p. 4, Corollary 5 (cor:powers). Setting and notation on pp. 1–3. The binary tower clause cites Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4)

### Alphabeta Math

In particular, the only relation missing in order to give a complete generators and relations description $D_{n,n+1}$ is the expression of $o_n(\beta_{n+1})^k$ in terms of the generators.

[Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17, one-step relations and powers question. §5, p. 19, second bullet asks the broader $D_{n,n+k}$ presentation question.](https://arxiv.org/pdf/2106.07776v2#page=17)

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, §2, p. 4, Corollary 5 (cor:powers), supplies the endpoint with the setting on pp. 1–3 and the cubic presentation of Theorem 4. The owner’s source-scope clarification in input.request selects this coefficient-ring result and the actual generated subalgebra. The tower clause uses Im–Oğuz’s right-branch generators and distinct root-swap orbit sum. The supplied defect-report URL redirected to the Im–Oğuz v2 abstract. The separate report and any correction for Xiao’s Corollary 5 were unavailable at that URL. [Xiao article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4) [Im–Oğuz §4.3](https://arxiv.org/pdf/2106.07776v2#page=17) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem PowersIntegralAndFieldCoefficients : (∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra R H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra R G
  let beta : _root_.AlgHom R A B := _root_.WreathCubic.rightAlg (k := R) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := R) (H := H)
  let omega : A := _root_.WreathCommutatorSum R H
  ∀ j : _root_.Nat,
    z ^ (2 * j + 1) = (beta omega) ^ j * z ∧
    z ^ (2 * j + 2) = (beta omega) ^ j * z ^ 2) ∧
(∀ {H : Type*} [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let A := _root_.MonoidAlgebra _root_.Int H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra _root_.Int G
  let beta : _root_.AlgHom _root_.Int A B := _root_.WreathCubic.rightAlg (k := _root_.Int) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := _root_.Int) (H := H)
  let omega : A := _root_.WreathCommutatorSum _root_.Int H
  let D := _root_.WreathGeneratedAlgebra (R := _root_.Int) (H := H)
  let P := _root_.Polynomial A
  let C : _root_.RingHom A P := _root_.Polynomial.C
  let T : P := _root_.Polynomial.X
  let f : P := T ^ 3 - C omega * T
  let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
  let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
  ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
    let E : _root_.RingHom P B :=
      _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
    ∃ e : _root_.RingEquiv Q D,
      (∀ p : P, (e (mk p) : B) = E p) ∧
      _root_.TwoSidedIdeal.ker E = I ∧
      let Ebar := _root_.RingEquiv.toRingHom e
      let betaD : _root_.RingHom A D :=
        _root_.RingHom.comp Ebar (_root_.RingHom.comp mk C)
      let zD : D := Ebar (mk T)
      letI : _root_.Module A D := _root_.Module.compHom D betaD
      letI : _root_.Module (_root_.MulOpposite A) D :=
        _root_.Module.compHom D (_root_.RingHom.op betaD)
      (∃ leftBasis : _root_.Module.Basis (_root_.Fin 3) A D,
        ∃ rightBasis : _root_.Module.Basis (_root_.Fin 3) (_root_.MulOpposite A) D,
          ∀ i : _root_.Fin 3, leftBasis i = zD ^ i.val ∧ rightBasis i = zD ^ i.val) ∧
      _root_.Module.Free _root_.Int D ∧ _root_.Module.finrank _root_.Int D = 3 * _root_.Fintype.card H) ∧
(∀ {K H : Type*} [_root_.Field K] [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H]
    (p : _root_.Nat) [_root_.CharP K p],
  let A := _root_.MonoidAlgebra K H
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let B := _root_.MonoidAlgebra K G
  let beta : _root_.AlgHom K A B := _root_.WreathCubic.rightAlg (k := K) (H := H)
  let z : B := _root_.RootSwapOrbitSum (R := K) (H := H)
  let omega : A := _root_.WreathCommutatorSum K H
  let D := _root_.WreathGeneratedAlgebra (R := K) (H := H)
  let P := _root_.Polynomial A
  let C : _root_.RingHom A P := _root_.Polynomial.C
  let T : P := _root_.Polynomial.X
  let f : P := T ^ 3 - C omega * T
  let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
  let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
  let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
  let N := _root_.Fintype.card H
  let J : A := _root_.Finset.sum (_root_.Finset.univ : _root_.Finset H)
    (fun h => _root_.MonoidAlgebra.single h (1 : K))
  ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
    let E : _root_.RingHom P B :=
      _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
    ∃ Ebar : _root_.RingHom Q D,
      (∀ q : P, (Ebar (mk q) : B) = E q) ∧
      _root_.Function.Surjective Ebar ∧
      ((∃ e : _root_.RingEquiv Q D, _root_.RingEquiv.toRingHom e = Ebar) ↔ ¬ p ∣ N) ∧
      (_root_.TwoSidedIdeal.ker E = I ↔ ¬ p ∣ N) ∧
      (¬ p ∣ N →
        let betaD : _root_.RingHom A D :=
          _root_.RingHom.comp Ebar (_root_.RingHom.comp mk C)
        let zD : D := Ebar (mk T)
        letI : _root_.Module A D := _root_.Module.compHom D betaD
        letI : _root_.Module (_root_.MulOpposite A) D :=
          _root_.Module.compHom D (_root_.RingHom.op betaD)
        (∃ leftBasis : _root_.Module.Basis (_root_.Fin 3) A D,
          ∃ rightBasis : _root_.Module.Basis (_root_.Fin 3) (_root_.MulOpposite A) D,
            ∀ i : _root_.Fin 3, leftBasis i = zD ^ i.val ∧ rightBasis i = zD ^ i.val) ∧
        _root_.Module.Free K D ∧ _root_.Module.finrank K D = 3 * _root_.Fintype.card H) ∧
      (0 < p → p ∣ N →
        let witness := mk (T ^ 2 * C J)
        witness ≠ 0 ∧ Ebar witness = 0)) ∧
(∀ n : _root_.Nat, 1 ≤ n →
  let H := _root_.BinaryWreathTower n
  let C₂ := _root_.Multiplicative (_root_.ZMod 2)
  letI : _root_.Group H :=
    _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Finite H :=
    _root_.inferInstanceAs (_root_.Finite (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Fintype H := _root_.Fintype.ofFinite H
  ∃ hH : _root_.Nontrivial H,
    letI : _root_.Nontrivial H := hH
    let A := _root_.MonoidAlgebra _root_.Complex H
    let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
    let B := _root_.MonoidAlgebra _root_.Complex G
    let beta : _root_.AlgHom _root_.Complex A B := _root_.WreathCubic.rightAlg (k := _root_.Complex) (H := H)
    let z : B := _root_.RootSwapOrbitSum (R := _root_.Complex) (H := H)
    let omega : A := _root_.WreathCommutatorSum _root_.Complex H
    let D := _root_.WreathGeneratedAlgebra (R := _root_.Complex) (H := H)
    let P := _root_.Polynomial A
    let C : _root_.RingHom A P := _root_.Polynomial.C
    let T : P := _root_.Polynomial.X
    let f : P := T ^ 3 - C omega * T
    let I : _root_.TwoSidedIdeal P := _root_.TwoSidedIdeal.span (_root_.Set.singleton f)
    let Q := _root_.RingCon.Quotient (_root_.TwoSidedIdeal.ringCon I)
    let mk : _root_.RingHom P Q := _root_.RingCon.mk' (_root_.TwoSidedIdeal.ringCon I)
    let coord := (_root_.BinaryWreathCoordinates (H := H)).1
    let left := fun h : H => coord (h, 1, 0)
    let right := fun h : H => coord (1, h, 0)
    let swap := coord (1, 1, 1)
    let towerGenerators : (m : _root_.Nat) → _root_.Set (_root_.BinaryWreathTower m) :=
      _root_.Nat.rec (motive := fun m => _root_.Set (_root_.BinaryWreathTower m))
        ∅ (fun m old =>
          letI : _root_.Group (_root_.BinaryWreathTower m) :=
            _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ m))
          let coords := (_root_.BinaryWreathCoordinates (H := _root_.BinaryWreathTower m)).1
          _root_.Set.image (fun h => coords (h, 1, 0)) old ∪ {coords (1, 1, 1)})
    let orbit := @_root_.Finset.image H G (_root_.Classical.decEq G)
      (fun h => left h * swap * (left h)⁻¹) _root_.Finset.univ
    let sourceSum := _root_.Finset.sum orbit
      (fun g => _root_.MonoidAlgebra.single g (1 : _root_.Complex))
    let sourceD := _root_.Algebra.adjoin _root_.Complex
      (_root_.Set.image (fun h => _root_.MonoidAlgebra.single (right h) (1 : _root_.Complex))
        (towerGenerators n) ∪ {sourceSum})
    sourceSum = z ∧ sourceD = D ∧
    _root_.Module.finrank _root_.Complex D = 3 * _root_.Fintype.card H ∧
    ∃ hcomm : ∀ a : A, _root_.Commute (beta a) z,
      let E : _root_.RingHom P B :=
        _root_.Polynomial.eval₂RingHom' (_root_.AlgHom.toRingHom beta) z hcomm
      ∃ e : _root_.RingEquiv Q D, ∀ p : P, (e (mk p) : B) = E p)
```

Immediate internal dependencies: CentralityCubicRelationAndCoefficients, PresentationAndExactModularObstruction, ScalarTorsionKernelWitness, FreeRootSwapOrbit, BinaryWreathTower, RootSwapOrbitSum, WreathCommutatorSum, WreathGeneratedAlgebra, WreathNormalFormMap.

Existing repository dependencies: none.

Immediate external dependencies: MathlibCharacteristicCast (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/PowersIntegralAndFieldCoefficients.json), [proof](WreathPresentation/PowersIntegralAndFieldCoefficients.lean), [compilation evidence](evidence/PowersIntegralAndFieldCoefficients-compile.json).

## FreeRootSwapOrbit: Free root-swap orbit and the source’s distinct-orbit sum

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

Let $D_R(H)$ be the actual $R$-subalgebra of $R[G]$ generated by $\beta(R[H])$ and $z$.

For the binary wreath tower $A_0=1$, $A_{n+1}=A_n\wr C_2$, the choice $H=A_n$ gives, for every $n\ge1$, the one-step algebra generated by the right copy of $\mathbb C[A_n]$ and the root-swap orbit sum in [1, §4.3, p. 17].

For $n\ge1$, the tower group is finite and nontrivial. Conjugating the swap by $(h,1;0)$ gives $(h,h^{-1};1)$, and its stabilizer is trivial, so the source's distinct-orbit sum is exactly $z$, with no normalization factor. Its right-branch generators generate precisely the $D$ used here.

The first branch of $H$ acts by conjugation on $G$. The swap has a free orbit with sum $z$, while every right-branch element commutes with the first branch.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, p. 4, §2, proof of Corollary 5 (cor:powers), and §3, first two sentences. The source is Im–Oğuz, arXiv:2106.07776v2, §4.3, p. 17. Setting and notation on pp. 1–2.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4)

### Alphabeta Math

Let $O_n(\beta_{n+1}):=\{h\beta_{n+1}h^{-1}:h\in A_n\}$ be the orbit of $\beta_{n+1}$ under the conjugation action of $A_n$ on $A_{n+1}$, and let $O_{n+1}(\beta_{n+1}):=\{g\beta_{n+1}g^{-1}:g\in A_{n+1}\}$ be the orbit of $\beta_{n+1}$ under the conjugation action of $A_{n+1}$ on $A_{n+1}$, i.e., the conjugacy class of $\beta_{n+1}$ in $A_{n+1}$. Then $O_n(\beta_{n+1})=O_{n+1}(\beta_{n+1})$.

Let $o_n(g)$ denote the sum of the elements in the orbit $O_n(g)$, i.e., $o_n(g)=\sum_{g\in O_n(g)}g$.

[Im–Oğuz, arXiv:2106.07776v2, §3, p. 11, Proposition 3.11 and first sentence of Remark 3.12. Source counterpart for the tower orbit and distinct-orbit sum.](https://arxiv.org/pdf/2106.07776v2#page=11)

### Lean statement

Translation source: article. Ian Xiao’s pinned English article gives the tower identification in the closing sentences of the proof of Corollary 5 and the general free-orbit and branch-commutation statements at the start of §3, all on p. 4 under the hypotheses on pp. 1–2. The source-scope clarification in input.request selects this article and specifies the actual subalgebra generated by the right branch and swap orbit sum. The tower clause uses the right-branch images of the iterated root-swap generators specified by Im–Oğuz. The sum indexes the finite image of the conjugation map, so each distinct orbit element contributes once. The supplied defect-report URL redirected to the Im–Oğuz v2 abstract. The standalone report and any correction for this endpoint at that address were unavailable. [Xiao article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4) [Im–Oğuz tower generators](https://arxiv.org/pdf/2106.07776v2#page=6) [Im–Oğuz orbit convention](https://arxiv.org/pdf/2106.07776v2#page=11) [Im–Oğuz one-step algebra](https://arxiv.org/pdf/2106.07776v2#page=17) [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem FreeRootSwapOrbit : (∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
    [_root_.Group H] [_root_.Fintype H] [_root_.Nontrivial H],
  let G := _root_.RegularWreathProduct H (_root_.Multiplicative (_root_.ZMod 2))
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let left := fun h : H => coord (h, 1, 0)
  let right := fun h : H => coord (1, h, 0)
  let swap := coord (1, 1, 1)
  let orbitMap := fun h : H => left h * swap * (left h)⁻¹
  let orbit := @_root_.Finset.image H G (_root_.Classical.decEq G)
    orbitMap _root_.Finset.univ
  (∀ h : H, orbitMap h = coord (h, h⁻¹, 1)) ∧
  (∀ h : H, orbitMap h = swap ↔ h = 1) ∧
  _root_.Finset.sum orbit (fun g => _root_.MonoidAlgebra.single g (1 : R)) =
    _root_.RootSwapOrbitSum (R := R) (H := H) ∧
  (∀ h k : H, _root_.Commute (left h) (right k))) ∧
(∀ n : _root_.Nat, 1 ≤ n →
  let H := _root_.BinaryWreathTower n
  let C₂ := _root_.Multiplicative (_root_.ZMod 2)
  letI : _root_.Group H := _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Finite H := _root_.inferInstanceAs (_root_.Finite (_root_.IteratedWreathProduct C₂ n))
  letI : _root_.Fintype H := _root_.Fintype.ofFinite H
  let G := _root_.RegularWreathProduct H C₂
  let coord := (_root_.BinaryWreathCoordinates (H := H)).1
  let left := fun h : H => coord (h, 1, 0)
  let right := fun h : H => coord (1, h, 0)
  let swap := coord (1, 1, 1)
  let towerGenerators : (m : _root_.Nat) → _root_.Set (_root_.BinaryWreathTower m) :=
    _root_.Nat.rec (motive := fun m => _root_.Set (_root_.BinaryWreathTower m))
      ∅ (fun m old =>
        letI : _root_.Group (_root_.BinaryWreathTower m) :=
          _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct C₂ m))
        let coords := (_root_.BinaryWreathCoordinates (H := _root_.BinaryWreathTower m)).1
        _root_.Set.image (fun h => coords (h, 1, 0)) old ∪ {coords (1, 1, 1)})
  let orbit := @_root_.Finset.image H G (_root_.Classical.decEq G)
    (fun h => left h * swap * (left h)⁻¹) _root_.Finset.univ
  let sourceSum := _root_.Finset.sum orbit (fun g => _root_.MonoidAlgebra.single g (1 : _root_.Complex))
  _root_.Finite H ∧ _root_.Nontrivial H ∧
  sourceSum = _root_.RootSwapOrbitSum (R := _root_.Complex) (H := H) ∧
  _root_.Algebra.adjoin _root_.Complex
    (_root_.Set.image (fun h => _root_.MonoidAlgebra.single (right h) (1 : _root_.Complex))
      (towerGenerators n) ∪ {sourceSum}) =
    _root_.WreathGeneratedAlgebra (R := _root_.Complex) (H := H))
```

Immediate internal dependencies: RootSwapOrbitSum, BinaryWreathTower, WreathGeneratedAlgebra, BinaryWreathCoordinates.

Existing repository dependencies: none.

Immediate external dependencies: MixedFirstBranchEmbedding, MathlibFiniteReindexing, MathlibFinsetSumImage, MathlibFiniteGroupSubmonoidClosure, MathlibMonoidAlgebraInduction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FreeRootSwapOrbit.json), [proof](WreathPresentation/FreeRootSwapOrbit.lean), [compilation evidence](evidence/FreeRootSwapOrbit-compile.json).

## TrivialGroupBoundary: Trivial-group presentation and rank-two tower boundary

Main result; compiled and axiom-checked.

### Article

If $H=1$, excluded from the preceding nontrivial-group assertions, then $z$ is the swap itself and $D_R(1)=R[C_2]\cong R[T]/(T^2-1)$ for every nonzero commutative $R$. The two group elements give the basis $1,z$. Thus the $n=0$ tower boundary has rank two, not three.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §2, p. 4, unnumbered paragraph immediately after the proof of Corollary 5 (cor:powers). Ring convention on p. 1.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s §2, p. 4, immediately after Corollary 5 gives the separate trivial-group boundary over every nonzero commutative ring with identity. The owner clarification in input.request selects this coefficient-ring endpoint and uses the actual subalgebra generated by the right copy and the swap orbit sum. The cyclic group algebra is identified by the wreath projection, and the quadratic quotient sends the class of T to the swap sum. [Article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4)

The supplied defect-report URL redirected to the Im–Oğuz v2 abstract. A standalone report was unavailable, and the repository’s source notes supply no correction to this endpoint. [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem TrivialGroupBoundary : ∀ {R : Type*} [_root_.CommRing R] [_root_.Nontrivial R],
  (∀ {H : Type*} [_root_.Group H] [_root_.Fintype H] [_root_.Subsingleton H],
    let s := _root_.Multiplicative.ofAdd (1 : _root_.ZMod 2)
    let z := _root_.RootSwapOrbitSum (R := R) (H := H)
    let D := _root_.WreathGeneratedAlgebra (R := R) (H := H)
    let I := _root_.Ideal.span
      {((_root_.Polynomial.X : _root_.Polynomial R) ^ 2 - 1)}
    z = _root_.MonoidAlgebra.single (_root_.RegularWreathProduct.inl s) (1 : R) ∧
    D = ⊤ ∧
    (∃ (e : ↥D ≃ₐ[R] _root_.MonoidAlgebra R (_root_.Multiplicative (_root_.ZMod 2)))
        (q : (_root_.Polynomial R ⧸ I) ≃ₐ[R] ↥D),
      (∀ d : ↥D, e d = _root_.MonoidAlgebra.mapDomainAlgHom R R
        _root_.RegularWreathProduct.rightHom d.val) ∧
      (q (_root_.Ideal.Quotient.mk I _root_.Polynomial.X)).val = z) ∧
    (∃ b : _root_.Module.Basis (_root_.Fin 2) R ↥D, (b 0).val = 1 ∧ (b 1).val = z)) ∧
  (letI : _root_.Group (_root_.BinaryWreathTower 0) :=
      _root_.inferInstanceAs (_root_.Group (_root_.IteratedWreathProduct
        (_root_.Multiplicative (_root_.ZMod 2)) 0));
    letI : _root_.Fintype (_root_.BinaryWreathTower 0) :=
      _root_.inferInstanceAs (_root_.Fintype _root_.PUnit);
    _root_.Module.finrank R
      ↥(_root_.WreathGeneratedAlgebra (R := R) (H := _root_.BinaryWreathTower 0)) = 2)
```

Immediate internal dependencies: RootSwapOrbitSum, WreathGeneratedAlgebra, BinaryWreathTower.

Existing repository dependencies: none.

Immediate external dependencies: MathlibWreathSplitProjection, MathlibGroupAlgebraTransport, MathlibPolynomialEvaluation, MathlibPolynomialEvaluationGenerators, MathlibMonicPowerSub, MathlibMonicPolynomialDivision, MathlibMonicRemainderDegree, MathlibMonicProductDegree, MathlibLowDegreePolynomialExpansion, MathlibTwoSidedSpan, MathlibTwoSidedIdealCongruence, MathlibTwoSidedKernel, MathlibNoncommutativeQuotientLift, MathlibRingEquivalenceOfBijective, MathlibGroupBasis, MathlibFiniteRankBasis, MathlibTrivialBoundaryPolynomialAeval, MathlibTrivialBoundaryQuotientLift, MathlibMonoidAlgebraInduction, MathlibTrivialBoundaryRemainderDvd, MathlibTrivialBoundaryStrongRankInstance (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TrivialGroupBoundary.json), [proof](WreathPresentation/TrivialGroupBoundary.lean), [compilation evidence](evidence/TrivialGroupBoundary-compile.json).

## WreathGeneratorDiagramRealization: Diagram realization of the swap orbit sum and right-branch generators

Main result; compiled and axiom-checked.

### Article

Let $H$ be a finite nontrivial group, let $R$ be a nonzero commutative ring with identity, and put $N=|H|$. Natural numbers in scalar expressions are interpreted in $R$. Define

Define
\[
 G=(H\times H)\rtimes C_2,
\]
where the nonidentity element interchanges the two factors. We write $(p,q;\varepsilon)$ for its elements, with $\varepsilon\in\{0,1\}$, and use
\[
 (p,q;0)(u,v;\delta)=(pu,qv;\delta),\qquad
 (p,q;1)(u,v;\delta)=(pv,qu;1+\delta),
\]
where parity is modulo two. The symbol $[g]$ denotes a group-basis element in a group algebra.

Let
\[
 \beta:R[H]\longrightarrowR[G],\qquad [h]\longmapsto[(1,h;0)]
\]
be the injective $R$-algebra map from the right branch. For $a\inR[H]$, write $a(q)$ for its coefficient at $q\in H$. Define
\begin{align*}
 z&=\sum_{x\in H}[(x,x^{-1};1)]\inR[G],\\
 \omega&=\sum_{u,v\in H}[v^{-1}u^{-1}vu]\inR[H],\qquad J=\sum_{h\in H}[h]\inR[H].
\end{align*}

The first branch of $H$ acts by conjugation on $G$. The swap has a free orbit with sum $z$, while every right-branch element commutes with the first branch.

Over $\mathbb C$, the orbit-sum realization for induction-bimodule maps in [3, Proposition 3.3] represents multiplication by $z$ by a cup–dot–cap diagram and multiplication by each right-branch element by an ordinary eligible dot. Individual summands of $z$ need not be eligible dots at that boundary. Their complete orbit sum is realized by the orbit construction.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §3, p. 4, first paragraph. Setting on p. 1. Reference [3] is Ian Xiao, Bimodule String Diagrams and the Generalized Mackey Decomposition, Proposition 3.3, archived p. 10, renumbered Proposition 3.7 in the currently linked PDF, §3.6, p. 16.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article gives the selected generator realization in §3, p. 4, with the group and coefficient conventions in §1, p. 1. The free-orbit sum and branch commutation use the general coefficient-ring setting, and diagram evaluation uses complex coefficients and right multiplication. The composite uses the reverse cup, merge, root-swap dot at the trivial boundary, split, and multiplication cap from the cited orbit construction in Proposition 3.3, numbered Proposition 3.7 in the current diagram paper. [One-step article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4) [Diagram paper](https://getcurious.cc/downloads/mackey-bimodules.pdf#page=16)

The source-scope clarification in input.request fixes D as the subalgebra generated by the right branch and the swap orbit sum, following the concrete generator definition in Im–Oğuz §4.3. [Im–Oğuz, p. 17](https://arxiv.org/pdf/2106.07776v2#page=17)

The supplied defect-report URL redirected to the Im–Oğuz v2 abstract. The standalone report and any correction for this exact endpoint were unavailable at that address. [Defect-report URL](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects) [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem WreathGeneratorDiagramRealization : ∀ {R H : Type*} [_root_.CommRing R] [_root_.Nontrivial R]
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
```

Immediate internal dependencies: FreeRootSwapOrbit, RootSwapOrbitSum, InductionFiniteOrbitBasis, BinaryWreathCoordinates.

Existing repository dependencies: none.

Immediate external dependencies: OwnerFiniteOrbitSumDiagram, OwnerOrdinaryGroupDot, MixedFirstBranchEmbedding, MathlibBranchImageEquivalence, MathlibTopSubgroupEquivalence, MathlibGroupAlgebraTransport, OwnerInductionOrbitSumBasis, MathlibFiniteReindexing (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/WreathGeneratorDiagramRealization.json), [proof](WreathPresentation/WreathGeneratorDiagramRealization.lean), [compilation evidence](evidence/WreathGeneratorDiagramRealization-compile.json).

## RightMultiplicationAntihomomorphism: Right multiplication and diagram stacking order

Main result; compiled and axiom-checked.

### Article

Right multiplication is an antihomomorphism to endomorphisms with the usual function-composition convention: $(x\mapsto xa)$ followed by $(x\mapsto xb)$ is $x\mapsto xab$. Diagram stacking must retain that order.

[Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §3, p. 4, first paragraph, composition convention.](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, A one-step wreath algebra: integral presentation and modular kernel, §3, p. 4, first paragraph. The owner’s source-scope clarification in input.request selects the pinned English article for this endpoint. The regular endomorphisms use R[G], and the diagram clause uses the complex induction strand, representing G by its top subgroup. The supplied defect-report URL redirects to the Im–Oğuz arXiv abstract. The report was inaccessible, and the repository’s source notes give no correction to Xiao’s composition statement. https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf#page=4 [Defect report](https://arxiv.org/abs/2106.07776v2/prerequisite-omissions-and-potential-defects).

```lean
theorem RightMultiplicationAntihomomorphism : ∀ {R H : Type*} [CommRing R] [Nontrivial R] [Group H] [Fintype H] [Nontrivial H],
  let G := RegularWreathProduct H (Multiplicative (ZMod 2))
  let A := MonoidAlgebra R G
  let rightMul := fun a : A => RingEquiv.moduleEndSelf (R := A) (MulOpposite.op a)
  (∀ a x : A, rightMul a x = x * a) ∧
  (∀ a b : A, LinearMap.comp (rightMul b) (rightMul a) = rightMul (a * b)) ∧
  (∀ (K : Subgroup G) (i : MackeyDiagrams.ConjEmbedding K (⊤ : Subgroup G)),
    let w := MackeyDiagrams.Word.up i
    let B := MonoidAlgebra Complex (⊤ : Subgroup G)
    let applyDiagram := fun (d : MackeyDiagrams.Diagram Complex w w) (x : B) =>
      MackeyDiagrams.Biset.Hom.toLinearMap (MackeyDiagrams.Diagram.eval d)
        (MonoidAlgebra.coeff x)
    ∀ (a b : B) (d e : MackeyDiagrams.Diagram Complex w w),
      (∀ x : B, applyDiagram d x = MonoidAlgebra.coeff (x * a)) →
      (∀ x : B, applyDiagram e x = MonoidAlgebra.coeff (x * b)) →
      ∀ x : B,
        applyDiagram (MackeyDiagrams.Diagram.vertical d e) x =
          MonoidAlgebra.coeff (x * (a * b)))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibOppositeRegularEndomorphisms, OwnerDiagramVerticalEvaluation (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RightMultiplicationAntihomomorphism.json), [proof](WreathPresentation/RightMultiplicationAntihomomorphism.lean), [compilation evidence](evidence/RightMultiplicationAntihomomorphism-compile.json).
