module

public import TopComb.GCW.Obstruction
public import TopComb.GCW.CellAttachmentHomotopy
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.DiskBoundary

/-!
# Vanishing obstruction cochains and the extension of equivariant maps

T. tom Dieck, *Transformation Groups*, II(3.11), for a discrete group `G`, the converse half of the
exactness and the naturality in the complex. Let `(X, A)` be a relative `G`-complex with skeleta
`Xₖ` and let `h : Xₙ → Y` be a `G`-map, with obstruction cochain
`c^{n+1}(h) = h_* ∘ ∂ : Hₙ₊₁(Xₙ₊₁, Xₙ) → Hₙ(Y; ℤ)` (`TopComb.RelGCWComplex.obstructionCochain`).

* **Extension.** If `n ≥ 2`, `Y` is `(n − 1)`-connected, the `(n + 1)`-cells are free and
  `c^{n+1}(h) = 0`, then `h` extends to a `G`-map `Xₙ₊₁ → Y`
  (`TopComb.RelGCWComplex.exists_extend_of_obstructionCochain_eq_zero`). On the basis vector of an
  ordinary cell the cochain is the image of the generator of `Hₙ(Sⁿ)` under `h` composed with the
  attaching map (`TopComb.RelGCWComplex.obstructionCochain_basis`); by TauCeti's form of the
  Hurewicz theorem a map `Sⁿ → Y` into an `(n − 1)`-connected space with vanishing class is
  null-homotopic (`TopCat.Hom.nullhomotopic_iff_singularHomologyMap_eq_zero`), so it extends over
  the disk, and for free cells these extensions on the cells `1 × Dⁿ⁺¹` are translated to `G`-maps
  on the equivariant cells (`TopComb.GCellAttachment.exists_extend_prod`). Together with the
  converse (`TopComb.RelGCWComplex.obstructionCochain_eq_zero_of_extends`) this is the exactness
  of (3.11): `h` extends over `Xₙ₊₁` if and only if `c^{n+1}(h) = 0`
  (`TopComb.RelGCWComplex.obstructionCochain_eq_zero_iff_exists_extend`).
* **Naturality in the complex** (p. 116). For a cellular `G`-map `f : (X', A') → (X, A)`,
  `c^{n+1}(h ∘ f) = c^{n+1}(h) ∘ f_♯` (`TopComb.RelGCWComplex.obstructionCochain_precomp`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex Metric

namespace TopComb

namespace RelGCWComplex

section Naturality

universe u

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{u, u} G C D} (R : Type u) [CommRing R]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {X' : Type u} [TopologicalSpace X'] [T2Space X'] [MulAction G X'] [ContinuousSMul G X']
  {C' D' : Set X'} {K' : RelGCWComplex.{u, u} G C' D'}

/-- The composite `h ∘ f : X'ₙ → Y` of an equivariant map `h` on the `n`-skeleton with a cellular
`G`-map `f : (X', A') → (X, A)`. -/
def SkeletonGMap.precomp {n : ℕ} (h : SkeletonGMap K (Y := Y) n) (f : CellularGMap K' K) :
    SkeletonGMap K' (Y := Y) n where
  toFun := h.toFun.comp ⟨fun x ↦ ⟨(f.toFun ⟨x.1, K'.skeletonLT_subset (n + 1) x.2⟩ : X),
      f.mapsTo_skeletonLT (n + 1) _ x.2⟩,
    (continuous_subtype_val.comp (f.toFun.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
  map_smul g x := (congrArg h.toFun (Subtype.ext (f.map_smul g
    ⟨x.1, K'.skeletonLT_subset (n + 1) x.2⟩))).trans (h.map_smul g _)

/-- **tom Dieck II(3.11), naturality in the complex** (p. 116). For a cellular `G`-map
`f : (X', A') → (X, A)`, the obstruction cochain of `h ∘ f` is `c^{n+1}(h) ∘ f_♯`. -/
theorem obstructionCochain_precomp {n : ℕ} (h : SkeletonGMap K (Y := Y) n)
    (f : CellularGMap K' K) :
    K'.obstructionCochain R (h.precomp f) =
      (cellularChainsMap R f).f (n + 1) ≫ K.obstructionCochain R h := by
  let := K.toRelCWComplex
  let := K'.toRelCWComplex
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  dsimp only
  rw [Rep.hom_comp_toLinearMap, obstructionCochain_hom, obstructionCochain_hom]
  change _ = (TauCeti.skeletonPairδ C (ModuleCat.of R R) n ≫
      SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n).hom ∘ₗ
    (TauCeti.cellularChainGroupMap C' C f.isCellular (ModuleCat.of R R) (n + 1)).hom
  rw [← ModuleCat.hom_comp]
  congr 1
  have hn0 := TopPair.singularHomologyδ_naturality
    (f := TauCeti.skeletonPairMap C' C f.isCellular (n + 1))
    (R := ModuleCat.of R R) (n := n + 1) (m := n)
  have htop : TauCeti.skeletonMap C' C f.isCellular (n + 1) ≫ h.top = (h.precomp f).top := by
    ext x
    change h.top ((TauCeti.skeletonMap C' C f.isCellular (n + 1)).hom.toFun x) = _
    rw [TauCeti.skeletonMap_apply]
    rfl
  have e1 : SSet.homologyMap (TopCat.toSSet.map
      (TauCeti.skeletonMap C' C f.isCellular (n + 1))) (ModuleCat.of R R) n ≫
      SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n =
      SSet.homologyMap (TopCat.toSSet.map (h.precomp f).top) (ModuleCat.of R R) n := by
    rw [← SSet.homologyMap_comp, ← Functor.map_comp, htop]
  rw [TauCeti.skeletonPairMap_snd] at hn0
  rw [← e1, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [TauCeti.cellularChainGroupMap_def]
  exact hn0

end Naturality

section Extension

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D)
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- If the obstruction cochain vanishes on the basis vector of an ordinary `(n + 1)`-cell and `Y`
is `(n − 1)`-connected, `n ≥ 2`, then `h` composed with the attaching map of the cell is
null-homotopic. -/
theorem nullhomotopic_cellAttachingMap_comp_top {m : ℕ} {y₀ : Y}
    (hY : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) Y y₀))
    (h : SkeletonGMap K (Y := Y) (m + 2)) (i : K.OrdCell (m + 3))
    (hc : (K.obstructionCochain ℤ h).hom (K.cellularBasis ℤ (m + 3) i) = 0) :
    letI := K.toRelCWComplex
    (TauCeti.cellAttachingMap (C := C) i ≫ h.top).hom.Nullhomotopic := by
  let := K.toRelCWComplex
  rw [K.obstructionCochain_basis ℤ h i] at hc
  exact (TopCat.Hom.nullhomotopic_iff_singularHomologyMap_eq_zero (Z := TopCat.of Y) (z := y₀)
    hY (TauCeti.cellAttachingMap (C := C) i ≫ h.top)).2 hc

omit [ContinuousSMul G Y] in
/-- A map `h` on the `n`-skeleton whose composite with the attaching map of the ordinary cell
`(j, H_j)` extends over the disk is, on the closed cell, the restriction of a map on `Dⁿ⁺¹`. -/
theorem exists_cubeDisk_extension {n : ℕ} (h : SkeletonGMap K (Y := Y) n) (j : K.cell (n + 1))
    (hnull : letI := K.toRelCWComplex
      (TauCeti.cellAttachingMap (C := C)
        (⟨j, ((1 : G) : G ⧸ K.isotropy (n + 1) j)⟩ : K.OrdCell (n + 1)) ≫
          h.top).hom.Nullhomotopic) :
    ∃ k : C(CubeDisk (n + 1), Y), ∀ (x : CubeDisk (n + 1)) (hx : ‖(x : Fin (n + 1) → ℝ)‖ = 1),
      k x = h.toFun ⟨K.charMap (n + 1) j x, (K.cells (n + 1)).charMap_mem_base j x hx⟩ := by
  let := K.toRelCWComplex
  obtain ⟨F, hF⟩ := (TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq _).1 hnull
  refine ⟨F.hom.comp ⟨(TauCeti.diskHomeomorphClosedBall (n + 1)).symm,
    (TauCeti.diskHomeomorphClosedBall (n + 1)).symm.continuous⟩, fun x hx ↦ ?_⟩
  set z := (TauCeti.diskHomeomorphClosedBall.{0} (n + 1)).symm x with hz
  have hzx : TauCeti.diskHomeomorphClosedBall (n + 1) z = x := by
    rw [hz, Homeomorph.apply_symm_apply]
  have hzb : z ∈ Set.range (TopCat.diskBoundaryInclusion.{0} (n + 1)) := by
    rw [← TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff, hzx]
    exact hx
  obtain ⟨s, hs⟩ := hzb
  have h1 := congrArg (fun φ ↦ φ.hom s) hF
  simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at h1
  change F.hom z = _
  rw [← hs]
  refine h1.trans (congrArg h.toFun (Subtype.ext ?_))
  refine (TauCeti.coe_cellAttachingMap_apply _ s).trans ?_
  rw [hs, hzx]
  exact ((K.cells (n + 1)).ordMap_mk j 1 x).trans (one_smul G _)

omit [DiscreteTopology G] [T2Space X] in
/-- A `G`-map on the `(n + 1)`-skeleton `Xₙ₊₁` extending `h : Xₙ → Y`, built from extensions of
`h ∘ φ_j` over the cells `Dⁿ⁺¹` of the free `(n + 1)`-cells. -/
theorem exists_extend_of_cubeDisk_extension {n : ℕ}
    (hfree : ∀ j, K.isotropy (n + 1) j = ⊥) (h : SkeletonGMap K (Y := Y) n)
    (k : K.cell (n + 1) → C(CubeDisk (n + 1), Y))
    (hk : ∀ j (x : CubeDisk (n + 1)) (hx : ‖(x : Fin (n + 1) → ℝ)‖ = 1),
      k j x = h.toFun ⟨K.charMap (n + 1) j x, (K.cells (n + 1)).charMap_mem_base j x hx⟩) :
    ∃ h' : SkeletonGMap K (Y := Y) (n + 1), ∀ x : K.skeletonLT (n + 1),
      h'.toFun ⟨x.1, K.skeletonLT_subset_succ (n + 1) x.2⟩ = h.toFun x := by
  classical
  let c := K.cells (n + 1)
  by_cases hcell : Nonempty (K.cell (n + 1))
  · obtain ⟨j₀⟩ := hcell
    let y₀ : Y := k j₀ ⟨0, mem_closedBall_self zero_le_one⟩
    let a : Unit × X → Y := fun p ↦
      if hp : p.2 ∈ K.skeletonLT (n + 1) then h.toFun ⟨p.2, hp⟩ else y₀
    have ha : ContinuousOn a (univ ×ˢ K.skeletonLT (n + 1)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (univ ×ˢ K.skeletonLT (n + 1)).domRestrict a =
          fun p ↦ h.toFun ⟨p.1.2, p.2.2⟩ := by
        funext p
        simp only [domRestrict_apply, a, p.2.2, ↓reduceDIte]
      rw [this]
      exact h.toFun.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have haG : ∀ (g : G) w, ∀ x ∈ K.skeletonLT (n + 1), a (w, g • x) = g • a (w, x) := by
      intro g w x hx
      simp only [a, K.smul_mem_skeletonLT g hx, hx, ↓reduceDIte]
      exact h.map_smul g ⟨x, hx⟩
    let kk : c.ι → C(Unit × CubeDisk (n + 1), Y) := fun j ↦ (k j).comp ContinuousMap.snd
    have hkfix : ∀ j, ∀ g ∈ c.isotropy j, ∀ p, g • kk j p = kk j p := by
      intro j g hg p
      have hg' : g ∈ K.isotropy (n + 1) j := hg
      rw [hfree j, Subgroup.mem_bot] at hg'
      rw [hg', one_smul]
    have hk' : ∀ j w (x : CubeDisk (n + 1)), ‖(x : Fin (n + 1) → ℝ)‖ = 1 →
        kk j (w, x) = a (w, c.charMap j x) := by
      intro j w x hx
      simp only [kk, a, ContinuousMap.comp_apply, ContinuousMap.snd_apply,
        c.charMap_mem_base j x hx, ↓reduceDIte]
      exact hk j x hx
    obtain ⟨F, hFc, hFG, hFA, -⟩ :=
      c.exists_extend_prod (W := Unit) (K.isClosed_skeletonLT _) a ha haG kk hkfix hk'
    refine ⟨⟨⟨fun x ↦ F ((), x.1), hFc.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun x ↦ ⟨trivial, x.2⟩⟩,
      fun g x ↦ hFG g () x.1 x.2⟩, fun x ↦ ?_⟩
    change F ((), x.1) = _
    rw [hFA () x.1 x.2]
    simp only [a, x.2, ↓reduceDIte]
  · have hsub : K.skeletonLT (n + 1 + 1) ⊆ K.skeletonLT (n + 1) := by
      intro y hy
      by_contra hyA
      obtain ⟨j, -⟩ := c.exists_eq y hy hyA
      exact hcell ⟨j⟩
    refine ⟨⟨h.toFun.comp ⟨Set.inclusion hsub, continuous_inclusion hsub⟩, fun g x ↦ ?_⟩,
      fun x ↦ rfl⟩
    exact h.map_smul g ⟨x.1, hsub x.2⟩

/-- **tom Dieck II(3.11), the converse half of the exactness**, for `n ≥ 2` and free
`(n + 1)`-cells. If `Y` is `(n − 1)`-connected and the obstruction cochain of the `G`-map
`h : Xₙ → Y` vanishes, then `h` extends to a `G`-map `Xₙ₊₁ → Y`. Here `n = m + 2`. -/
theorem exists_extend_of_obstructionCochain_eq_zero {m : ℕ} {y₀ : Y}
    (hY : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) Y y₀))
    (hfree : ∀ j, K.isotropy (m + 3) j = ⊥) (h : SkeletonGMap K (Y := Y) (m + 2))
    (hc : K.obstructionCochain ℤ h = 0) :
    ∃ h' : SkeletonGMap K (Y := Y) (m + 3), ∀ x : K.skeletonLT (m + 3),
      h'.toFun ⟨x.1, K.skeletonLT_subset_succ (m + 3) x.2⟩ = h.toFun x := by
  have hnull : ∀ j : K.cell (m + 3), letI := K.toRelCWComplex
      (TauCeti.cellAttachingMap (C := C)
        (⟨j, ((1 : G) : G ⧸ K.isotropy (m + 3) j)⟩ : K.OrdCell (m + 3)) ≫
          h.top).hom.Nullhomotopic := fun j ↦
    K.nullhomotopic_cellAttachingMap_comp_top hY h _ (by rw [hc]; rfl)
  choose k hk using fun j ↦ K.exists_cubeDisk_extension h j (hnull j)
  exact K.exists_extend_of_cubeDisk_extension hfree h k hk

/-- **tom Dieck II(3.11), exactness** (pp. 115–116), for `n ≥ 2`, `(n − 1)`-connected `Y` and free
`(n + 1)`-cells: a `G`-map `h : Xₙ → Y` extends over `Xₙ₊₁` if and only if `c^{n+1}(h) = 0`. Here
`n = m + 2`. -/
theorem obstructionCochain_eq_zero_iff_exists_extend {m : ℕ} {y₀ : Y}
    (hY : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) Y y₀))
    (hfree : ∀ j, K.isotropy (m + 3) j = ⊥) (h : SkeletonGMap K (Y := Y) (m + 2)) :
    K.obstructionCochain ℤ h = 0 ↔ ∃ h' : SkeletonGMap K (Y := Y) (m + 3),
      ∀ x : K.skeletonLT (m + 3),
        h'.toFun ⟨x.1, K.skeletonLT_subset_succ (m + 3) x.2⟩ = h.toFun x :=
  ⟨K.exists_extend_of_obstructionCochain_eq_zero hY hfree h, fun ⟨h', hext⟩ ↦
    K.obstructionCochain_eq_zero_of_extends ℤ h h'.toFun hext⟩

end Extension

end RelGCWComplex

end TopComb
