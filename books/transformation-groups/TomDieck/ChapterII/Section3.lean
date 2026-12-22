module

public import TopComb.GCW.ObstructionExtension

/-!
# Chapter II, Section 3: obstruction theory

T. tom Dieck, *Transformation Groups*, Section II.3, pp. 111–116, for a discrete group `G` (the
book: a compact Lie group; for a discrete group `G₀ = 1`, so the `ℤ[G/G₀]`-modules of the book are
`ℤG`-modules and (3.4) is the identity). A relative `G`-complex `(X, A)` is
`TopComb.RelGCWComplex G C D` (the book's `(X, A)` is `(univ, A)`), with skeleta
`Xₙ = K.skeletonLT (n + 1)`.

* (3.1): the cellular chain complex `Hₙ(Xₙ, Xₙ₋₁)` with the boundary of the triple
  `(Xₙ₊₁, Xₙ, Xₙ₋₁)`, as a complex of `ℤG`-modules (`TopComb.RelGCWComplex.cellularChains`);
* (3.2), (3.3): the cochains `Hom_G(Cₙ(X, A), M)` and the groups `𝔥ⁿ_G(X, A; M)`;
* p. 113: for free action on `X ∖ A`, `Cₙ(X, A)` is free over `ℤG` with the canonical basis given
  by the characteristic maps, cochains are functions on the cells, and `𝔥ⁿ_G` vanishes above the
  cellular dimension;
* (3.5): cellular `G`-maps induce maps of cochains and of cohomology;
* (3.11), (3.12): the obstruction cochain of a `G`-map `h : Xₙ → Y`, in homological form with
  values in `Hₙ(Y)` (the book's `πₙ Y` for `(n − 1)`-connected `n`-simple `Y`, by the Hurewicz
  theorem), its cellular description, its vanishing when `h` extends over `Xₙ₊₁`, its naturality
  in `Y` and in the complex, and the cocycle property;
* (3.11), the converse: for `n ≥ 2`, `(n − 1)`-connected `Y` and free `(n + 1)`-cells, `h` extends
  over `Xₙ₊₁` if and only if `c^{n+1}(h) = 0`.

The statements use the classical CW structure with the same skeleta
(`TopComb.RelGCWComplex.toRelCWComplex`), through which the cellular homology of TauCeti applies.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TopComb

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex G C D)

/-- **Display II(3.1)** (p. 111), for discrete `G`. The skeleta of the classical CW structure are
those of `K`, the group `Cₙ(X, A)` is `Hₙ(Xₙ, Xₙ₋₁)` with `g` acting by the homology map of the
translation by `g`, and the differential is the boundary of the triple `(Xₙ₊₁, Xₙ, Xₙ₋₁)`. -/
theorem display_II_3_1 (n : ℕ) :
    letI := K.toRelCWComplex
    ((Topology.RelCWComplex.skeletonLT C (n : ℕ∞) : Set X) = K.skeletonLT n) ∧
      (∀ g : G, ((K.cellularChains ℤ).X n).ρ g =
        (TauCeti.cellularChainGroupMap C C (K.isCellular_smulHom g)
          (ModuleCat.of ℤ ℤ) n).hom) ∧
      ((K.cellularChains ℤ).d (n + 1) n).hom.toLinearMap =
        ((TauCeti.skeletonTriple C n).singularHomologyδ (ModuleCat.of ℤ ℤ) (n + 1) n).hom := by
  let := K.toRelCWComplex
  exact ⟨K.coe_skeletonLT_toRelCWComplex n, fun g ↦ K.cellularChains_ρ ℤ n g,
    (K.cellularChains_d_hom ℤ n).trans (congrArg ModuleCat.Hom.hom
      (TauCeti.cellularDifferential_eq_singularHomologyδ C (ModuleCat.of ℤ ℤ) n))⟩

/-- **Display II(3.2)** (p. 112). The equivariant cochains in degree `n` are the `ℤG`-linear
maps `f : Cₙ(X, A) → M`, and the coboundary is composition with the boundary of `C_*(X, A)`. -/
theorem display_II_3_2 (M : Rep ℤ G) (n : ℕ) (f : (K.cellularChains ℤ).X n ⟶ M) :
    (K.cellularCochains ℤ M).d n (n + 1) f = (K.cellularChains ℤ).d (n + 1) n ≫ f :=
  rfl

/-- **Display II(3.3)** (p. 112). `𝔥ⁿ_G(X, A; M)` is the cohomology of the cochain complex
(3.2). -/
theorem display_II_3_3 (M : Rep ℤ G) (n : ℕ) :
    K.cellularCohomology ℤ M n = (K.cellularCochains ℤ M).homology n :=
  rfl

/-- **p. 113, the canonical basis.** The characteristic maps give a basis of `Cₙ(X, A)`, one
vector for each ordinary cell `(j, gH_j)`, and `G` permutes it: translation by `g` carries the
vector of `(j, qH_j)` to that of `(j, gqH_j)`. -/
theorem display_II_3_3_basis (n : ℕ) (g : G) (i : K.OrdCell n) :
    ((K.cellularChains ℤ).X n).ρ g (K.cellularBasis ℤ n i) =
      K.cellularBasis ℤ n ⟨i.1, g • i.2⟩ :=
  K.cellularChains_basis ℤ n g i

/-- **p. 113.** For free action on `X ∖ A`, `Cₙ(X, A)` is a free `ℤG`-module on the `n`-cells. -/
theorem display_II_3_3_free (n : ℕ) (hfree : ∀ j, K.isotropy n j = ⊥) :
    Nonempty (Rep.free ℤ G (K.cell n) ≅ (K.cellularChains ℤ).X n) :=
  ⟨K.cellularChainsIsoFree ℤ n hfree⟩

/-- **p. 113.** For free action on `X ∖ A`, an element of `C^n_G(X, A; M)` is a function on the
`n`-cells with values in `M`. -/
theorem display_II_3_3_cochains (M : Rep ℤ G) (n : ℕ) (hfree : ∀ j, K.isotropy n j = ⊥) :
    Nonempty ((K.cellularCochains ℤ M).X n ≃+ (K.cell n → M)) :=
  ⟨{ (K.cellularCochainsEquiv ℤ M n hfree).toEquiv with
    map_add' := (K.cellularCochainsEquiv ℤ M n hfree).map_add }⟩

/-- **p. 113.** `𝔥ⁿ_G(X, A; M) = 0` in a dimension `n` without cells, in particular above the
cellular dimension of `(X, A)`. -/
theorem display_II_3_3_vanishing (M : Rep ℤ G) (n : ℕ) [IsEmpty (K.cell n)] :
    Limits.IsZero (K.cellularCohomology ℤ M n) :=
  K.isZero_cellularCohomology_of_isEmpty ℤ M n

/-- **Display II(3.5)** (p. 113). A cellular `G`-map `f : (X, A) → (Y, B)` induces
`f^♯ : C_G(Y, B; M) → C_G(X, A; M)`, composition with the induced map of cellular chains, and
hence `f^* : 𝔥ⁿ_G(Y, B; M) → 𝔥ⁿ_G(X, A; M)`
(`TopComb.RelGCWComplex.cellularCohomologyMap`). -/
theorem display_II_3_5 {Y : Type} [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
    [ContinuousSMul G Y] {C' D' : Set Y} {L : RelGCWComplex G C' D'}
    (f : RelGCWComplex.CellularGMap K L) (M : Rep ℤ G) (n : ℕ)
    (φ : (L.cellularChains ℤ).X n ⟶ M) :
    (RelGCWComplex.cellularCochainsMap ℤ f M).f n φ =
      (RelGCWComplex.cellularChainsMap ℤ f).f n ≫ φ :=
  rfl

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- **Display II(3.11), cellular description** (p. 116). The obstruction cochain
`c^{n+1}(h) = h_* ∂` of a `G`-map `h : Xₙ → Y` takes the basis vector of an `(n + 1)`-cell to the
class of `h` composed with its attaching map on the generator of `Hₙ(Sⁿ)`. -/
theorem display_II_3_11 {n : ℕ} (h : RelGCWComplex.SkeletonGMap K (Y := Y) n)
    (i : K.OrdCell (n + 1)) :
    letI := K.toRelCWComplex
    (K.obstructionCochain ℤ h).hom (K.cellularBasis ℤ (n + 1) i) =
      SSet.homologyMap (TopCat.toSSet.map (TauCeti.cellAttachingMap (C := C) i ≫ h.top))
        (ModuleCat.of ℤ ℤ) n
        ((TauCeti.reducedSingularHomologyι (ModuleCat.of ℤ ℤ) n).app
          (TopCat.diskBoundary.{0} (n + 1))
          ((TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) n).inv 1)) :=
  K.obstructionCochain_basis ℤ h i

/-- **Display II(3.11), one half of the exactness** (p. 116). If `h : Xₙ → Y` extends over
`Xₙ₊₁`, its obstruction cochain vanishes. -/
theorem display_II_3_11_extends {n : ℕ} (h : RelGCWComplex.SkeletonGMap K (Y := Y) n)
    (h' : C(K.skeletonLT (n + 2), Y))
    (hext : ∀ x : K.skeletonLT (n + 1),
      h' ⟨x.1, K.skeletonLT_subset_succ (n + 1) x.2⟩ = h.toFun x) :
    K.obstructionCochain ℤ h = 0 :=
  K.obstructionCochain_eq_zero_of_extends ℤ h h' hext

/-- **Display II(3.11), naturality** (p. 116), in `Y`: `c^{n+1}(k h) = k_* c^{n+1}(h)`. -/
theorem display_II_3_11_naturality {Y' : Type} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousConstSMul G Y'] {n : ℕ} (h : RelGCWComplex.SkeletonGMap K (Y := Y) n)
    (k : C(Y, Y')) (hk : ∀ (g : G) y, k (g • y) = g • k y) :
    (K.obstructionCochain ℤ (RelGCWComplex.SkeletonGMap.postcomp K h k hk)).hom.toLinearMap =
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom k)) (ModuleCat.of ℤ ℤ) n).hom ∘ₗ
        (K.obstructionCochain ℤ h).hom.toLinearMap :=
  K.obstructionCochain_comp ℤ h k hk

/-- **Display II(3.11), naturality** (p. 116), in the complex: for a cellular `G`-map
`f : (X', A') → (X, A)`, `c^{n+1}(h f) = c^{n+1}(h) ∘ f_♯`. -/
theorem display_II_3_11_naturality_complex {X' : Type} [TopologicalSpace X'] [T2Space X']
    [MulAction G X'] [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex G C' D'}
    {n : ℕ} (h : RelGCWComplex.SkeletonGMap K (Y := Y) n) (f : RelGCWComplex.CellularGMap K' K) :
    K'.obstructionCochain ℤ (h.precomp f) =
      (RelGCWComplex.cellularChainsMap ℤ f).f (n + 1) ≫ K.obstructionCochain ℤ h :=
  RelGCWComplex.obstructionCochain_precomp ℤ h f

/-- **Display II(3.11), exactness** (pp. 115–116), for `n ≥ 2` (here `n = m + 2`), an
`(n − 1)`-connected `Y` and a complex whose `(n + 1)`-cells are free: a `G`-map `h : Xₙ → Y`
extends to a `G`-map `Xₙ₊₁ → Y` if and only if its obstruction cochain vanishes. The direction
"if" is the converse half proved on p. 116 (the attaching spheres composed with `h` are
null-homotopic and `h` extends over the cells). -/
theorem display_II_3_11_exact [ContinuousSMul G Y] {m : ℕ} {y₀ : Y}
    (hY : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) Y y₀))
    (hfree : ∀ j, K.isotropy (m + 3) j = ⊥) (h : RelGCWComplex.SkeletonGMap K (Y := Y) (m + 2)) :
    K.obstructionCochain ℤ h = 0 ↔ ∃ h' : RelGCWComplex.SkeletonGMap K (Y := Y) (m + 3),
      ∀ x : K.skeletonLT (m + 3),
        h'.toFun ⟨x.1, K.skeletonLT_subset_succ (m + 3) x.2⟩ = h.toFun x :=
  K.obstructionCochain_eq_zero_iff_exists_extend hY hfree h

/-- **Lemma II(3.12)** (p. 116). The obstruction cochain is a cocycle of
`C_G(X, A; Hₙ Y)`. -/
theorem lemma_II_3_12 {n : ℕ} (h : RelGCWComplex.SkeletonGMap K (Y := Y) n) :
    (K.cellularCochains ℤ (homologyRep G ℤ Y n)).d (n + 1) (n + 2)
      (K.obstructionCochain ℤ h) = 0 :=
  K.obstructionCochain_mem_cycles ℤ h

end TomDieck
