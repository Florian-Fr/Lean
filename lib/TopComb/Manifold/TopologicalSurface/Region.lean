module

public import TopComb.Manifold.TopologicalSurface.Tiling
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Regions of a surface with polygon models

Let `Z` be a subset of a compact Hausdorff space `M`. A region is a closed subset `N`, the closure
of its interior, that contains `Z` in its interior and has a polygon complex model with free
boundary `frontier N ∪ Z`. This file gives three ways to enlarge a region inside a plane chart: by
a disc that lies along a straight piece of the frontier (`TopComb.Surface.Region.addBox`), by a tile
of the brick tiling when the frontier is carried by the sides of the tiles
(`TopComb.Surface.Region.addTile`), and by the inside of a frontier curve contained in the chart
(`TopComb.Surface.Region.fill`).

## Main definitions and results

* `TopComb.Surface.Region`: closed regular subsets with a polygon complex model.
* `TopComb.Surface.Anchored`: every point of `N` lies in a connected subset of `N` that meets `K`.
* `TopComb.Surface.Region.attach`: a criterion for the union of a region and a closed set.
* `TopComb.Surface.Region.addTile`, `TopComb.Surface.Region.fill`, `TopComb.Surface.Region.addBox`.
-/

@[expose] public section

open Set Topology Function TauCeti

noncomputable section

universe u

namespace TopComb.Surface

variable {M : Type u} [TopologicalSpace M] {Z K N P L : Set M}

/-! ### Connected sets and frontiers -/

/-- A preconnected set that misses the frontier of a closed set `N` lies in the interior of `N` or
is disjoint from `N`. -/
theorem _root_.IsPreconnected.subset_interior_or_disjoint {X : Type*} [TopologicalSpace X]
    {A N : Set X} (hA : IsPreconnected A) (hN : IsClosed N) (h : Disjoint A (frontier N)) :
    A ⊆ interior N ∨ Disjoint A N := by
  have hcov : A ⊆ interior N ∪ Nᶜ := by
    intro x hx
    by_cases hxN : x ∈ N
    · refine .inl (by_contra fun h' => disjoint_left.1 h hx ⟨subset_closure hxN, h'⟩)
    · exact .inr hxN
  rcases hA.subset_or_subset isOpen_interior hN.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcov with h' | h'
  · exact .inl h'
  · exact .inr (disjoint_left.2 fun x hx hx' => h' hx hx')

/-- A preconnected set `C` that meets a closed set `F`, and whose trace on an open neighbourhood
`U` of `F` lies in `F`, is contained in `F`. -/
theorem _root_.IsPreconnected.subset_of_inter_subset {X : Type*} [TopologicalSpace X]
    {C F U : Set X} (hC : IsPreconnected C) (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U)
    (h : C ∩ U ⊆ F) (hne : (C ∩ F).Nonempty) : C ⊆ F := by
  by_contra hnot
  obtain ⟨y, hy, hyF⟩ := not_subset.1 hnot
  obtain ⟨x, hx, hxF⟩ := hne
  obtain ⟨w, hwC, hwU, hwF⟩ := hC U Fᶜ hU hF.isOpen_compl
    (fun w _ => (em (w ∈ F)).imp (fun h' => hFU h') id) ⟨x, hx, hFU hxF⟩ ⟨y, hy, hyF⟩
  exact hwF (h ⟨hwC, hwU⟩)

/-! ### Regions -/

/-- **Regions.** A closed subset `N` of `M`, the closure of its interior, with `Z` in its interior
and with a polygon complex model with free boundary `frontier N ∪ Z`. -/
structure Region (Z N : Set M) : Prop where
  closed : IsClosed N
  regular : N ⊆ closure (interior N)
  bdry : Z ⊆ interior N
  model : ModelOn N (frontier N ∪ Z)

/-- Every point of `N` lies in a preconnected subset of `N` that meets `K`. -/
def Anchored (K N : Set M) : Prop :=
  ∀ x ∈ N, ∃ C ⊆ N, IsPreconnected C ∧ x ∈ C ∧ (C ∩ K).Nonempty

/-- Adding a preconnected set that meets `N` keeps `N` anchored. -/
theorem Anchored.union (h : Anchored K N) (hP : IsPreconnected P) (hne : (N ∩ P).Nonempty) :
    Anchored K (N ∪ P) := by
  rintro x (hx | hx)
  · obtain ⟨C, hC, h'⟩ := h x hx
    exact ⟨C, hC.trans subset_union_left, h'⟩
  · obtain ⟨y, hyN, hyP⟩ := hne
    obtain ⟨C, hC, hCc, hyC, k, hkC, hkK⟩ := h y hyN
    exact ⟨C ∪ P, union_subset_union hC subset_rfl, hCc.union y hyC hyP hP, .inr hx,
      k, .inl hkC, hkK⟩

/-- **Enlarging a region.** Let `P` be a closed subset, disjoint from `Z` and contained in the
closure of its interior, and let `L ⊆ P` be such that the points of `P` off `L` are interior to
`N ∪ P` and the points of `L` are limits of points off `N ∪ P`. Then the frontier of `N ∪ P` is
`(frontier N \ P) ∪ L`, and `N ∪ P` is a region if it has a model with this free boundary. -/
theorem Region.attach (h : Region Z N) (hPc : IsClosed P) (hP : P ⊆ closure (interior P))
    (hZP : Disjoint Z P) (hLP : L ⊆ P) (hi : ∀ x ∈ P, x ∉ L → N ∪ P ∈ 𝓝 x)
    (hL : ∀ x ∈ L, x ∈ closure (N ∪ P)ᶜ)
    (hmod : ModelOn (N ∪ P) ((frontier N ∪ Z) \ P ∪ L)) :
    Region Z (N ∪ P) ∧ frontier (N ∪ P) = frontier N \ P ∪ L := by
  have hcl : IsClosed (N ∪ P) := h.closed.union hPc
  have hfr : frontier (N ∪ P) = frontier N \ P ∪ L := by
    ext x
    by_cases hxP : x ∈ P
    · by_cases hxL : x ∈ L
      · refine ⟨fun _ => .inr hxL, fun _ => ?_⟩
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure (.inr hxP), hL x hxL⟩
      · refine ⟨fun h' => absurd (mem_interior_iff_mem_nhds.2 (hi x hxP hxL)) h'.2, ?_⟩
        rintro (h' | h')
        · exact absurd hxP h'.2
        · exact absurd h' hxL
    · have hnear : ∀ᶠ y in 𝓝 x, (y ∈ N ∪ P ↔ y ∈ N) := by
        filter_upwards [hPc.isOpen_compl.mem_nhds hxP] with y hy
        exact ⟨fun h' => h'.resolve_right hy, .inl⟩
      have hint : x ∈ interior (N ∪ P) ↔ x ∈ interior N := by
        rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
        exact Filter.eventually_congr hnear
      rw [hcl.frontier_eq, h.closed.frontier_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact .inl ⟨⟨h1.resolve_right hxP, fun h' => h2 (hint.2 h')⟩, hxP⟩
      · rintro (⟨⟨h1, h2⟩, -⟩ | h')
        · exact ⟨.inl h1, fun h' => h2 (hint.1 h')⟩
        · exact absurd (hLP h') hxP
  refine ⟨⟨hcl, ?_, h.bdry.trans (interior_mono subset_union_left), ?_⟩, hfr⟩
  · exact union_subset (h.regular.trans (closure_mono (interior_mono subset_union_left)))
      (hP.trans (closure_mono (interior_mono subset_union_right)))
  · refine hmod.congr rfl fun x _ => ?_
    rw [hfr]
    constructor
    · rintro (⟨h1 | h1, h2⟩ | h1)
      · exact .inl (.inl ⟨h1, h2⟩)
      · exact .inr h1
      · exact .inl (.inr h1)
    · rintro ((h1 | h1) | h1)
      · exact .inl ⟨.inl h1.1, h1.2⟩
      · exact .inr h1
      · exact .inl ⟨.inr h1, disjoint_left.1 hZP h1⟩

theorem frontier_union_subset' {X : Type*} [TopologicalSpace X] (s t : Set X) :
    frontier (s ∪ t) ⊆ frontier s ∪ frontier t := by
  refine (frontier_union_subset s t).trans ?_
  exact union_subset_union inter_subset_left inter_subset_right

/-- The frontier and `Z` lie in a region. -/
theorem Region.free_subset (h : Region Z N) : frontier N ∪ Z ⊆ N :=
  union_subset h.closed.frontier_subset (h.bdry.trans interior_subset)

variable [T2Space M] [CompactSpace M] {φ : ℂ → M}

/-- **Adding a tile.** Let `φ` be a plane chart off `Z` in which the frontier of the region `N` is
carried by the sides of the tiles, near the tile `Tile δ p`. Then the union of `N` and the image of
the tile is a region. -/
theorem Region.addTile (h : Region Z N) (hφ : IsOpenEmbedding φ) (hZ : Disjoint Z (range φ))
    {δ : ℝ} (hδ : 0 < δ) (p : ℤ × ℤ)
    (hE : ∀ q, (q = p ∨ ∃ i, q = tileNbr i p) → ∀ z ∈ Tile δ q, φ z ∈ frontier N →
      z ∈ tileEdges δ) : Region Z (N ∪ φ '' Tile δ p) := by
  have dich : ∀ q, (q = p ∨ ∃ i, q = tileNbr i p) →
      φ '' Tile δ q ⊆ N ∨ Disjoint (φ '' tileInt δ q) N := by
    intro q hq
    have hpre : IsPreconnected (φ '' tileInt δ q) :=
      (convex_tileInt δ q).isPreconnected.image φ hφ.continuous.continuousOn
    rcases hpre.subset_interior_or_disjoint h.closed (by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzf
      exact (mem_tileEdges_iff (tileInt_subset δ q hz)).1
        (hE q hq z (tileInt_subset δ q hz) hzf) hz) with h' | h'
    · left
      rintro _ ⟨z, hz, rfl⟩
      exact h.closed.closure_subset_iff.2 (h'.trans interior_subset)
        (image_closure_subset_closure_image hφ.continuous ⟨z, tile_subset_closure hδ q hz, rfl⟩)
    · exact .inr h'
  rcases dich p (.inl rfl) with hp | hp
  · rw [union_eq_left.2 hp]; exact h
  obtain ⟨τ, t1, t2, t3, t4⟩ := exists_tileMap hδ p
  let S : Fin 6 → Prop := fun i => φ '' Tile δ (tileNbr i p) ⊆ N
  have hχr : range (φ ∘ τ) = φ '' Tile δ p := by rw [range_comp, t3]
  have hτ : ∀ z, τ z ∈ Tile δ p := fun z => t3 ▸ ⟨z, rfl⟩
  -- the tiles at a point of `N` in the closed tile
  have hd : ∀ z, (φ ∘ τ) z ∈ N ↔ ∃ i, S i ∧ z ∈ hexArc i := by
    intro z
    constructor
    · intro hz
      have h1 : ∃ᶠ w in 𝓝 (τ z), φ w ∈ interior N := by
        have h2 : ∃ᶠ x in 𝓝 (φ (τ z)), x ∈ interior N := mem_closure_iff_frequently.1
          (h.regular hz)
        rwa [← hφ.map_nhds_eq, Filter.frequently_map] at h2
      obtain ⟨w, hwN, hw⟩ := (h1.and_eventually (eventually_mem_tile δ (τ z))).exists
      obtain ⟨r, hr⟩ := exists_mem_tile δ w
      obtain ⟨w', hw'N, hw'r⟩ := mem_closure_iff.1 (tile_subset_closure hδ r hr)
        (φ ⁻¹' interior N) (isOpen_interior.preimage hφ.continuous) hwN
      have hzr := hw r hr
      have hrp : r ≠ p := by
        rintro rfl
        exact disjoint_left.1 hp ⟨w', hw'r, rfl⟩ (interior_subset hw'N)
      obtain ⟨i, rfl⟩ := exists_tileNbr hrp (hτ z) hzr
      exact ⟨i, (dich _ (.inr ⟨i, rfl⟩)).resolve_right fun h' =>
        disjoint_left.1 h' ⟨w', hw'r, rfl⟩ (interior_subset hw'N), (t4 i z).1 hzr⟩
    · rintro ⟨i, hi, hz⟩
      exact hi ⟨τ z, (t4 i z).2 hz, rfl⟩
  have hoff : ∀ x ∈ φ '' Tile δ p, x ∈ closure Nᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact closure_mono (show φ '' tileInt δ p ⊆ Nᶜ from fun x hx hxN => disjoint_left.1 hp hx hxN)
      (image_closure_subset_closure_image hφ.continuous ⟨z, tile_subset_closure hδ p hz, rfl⟩)
  have hmod := h.model.attach_hexagon h.closed.isCompact h.free_subset S (φ ∘ τ)
    (hφ.continuous.comp t1) (hφ.injective.comp t2) hd (fun z hz => .inl (by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure ((hd z).2 hz), hoff _ ⟨τ z, hτ z, rfl⟩⟩))
  rw [hχr] at hmod
  refine (h.attach ((isCompact_tile hδ p).image hφ.continuous).isClosed ?_ ?_ ?_ ?_ ?_ hmod).1
  · rintro _ ⟨z, hz, rfl⟩
    refine closure_mono (interior_maximal (image_mono (tileInt_subset δ p))
      (hφ.isOpenMap _ (isOpen_tileInt δ p))) ?_
    exact image_closure_subset_closure_image hφ.continuous ⟨z, tile_subset_closure hδ p hz, rfl⟩
  · exact hZ.mono_right (image_subset_range _ _)
  · rintro _ ⟨z, -, rfl⟩; exact ⟨τ z, hτ z, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩ hnL
    obtain ⟨z, rfl⟩ := t3 ▸ hw
    rw [← hφ.map_nhds_eq, Filter.mem_map]
    filter_upwards [eventually_mem_tile δ (τ z)] with w' hw'
    obtain ⟨r, hr⟩ := exists_mem_tile δ w'
    by_cases hrp : r = p
    · subst hrp; exact .inr ⟨w', hr, rfl⟩
    · obtain ⟨i, rfl⟩ := exists_tileNbr hrp (hτ z) (hw' r hr)
      have hSi : S i := by
        by_contra hS
        exact hnL ⟨z, ⟨i, hS, (t4 i z).1 (hw' _ hr)⟩, rfl⟩
      exact .inl (hSi ⟨w', hr, rfl⟩)
  · rintro _ ⟨z, ⟨i, hS, hz⟩, rfl⟩
    have hdis := (dich _ (.inr ⟨i, rfl⟩)).resolve_left hS
    refine closure_mono ?_ (image_closure_subset_closure_image hφ.continuous
      ⟨τ z, tile_subset_closure hδ _ ((t4 i z).2 hz), rfl⟩)
    rintro _ ⟨w, hw, rfl⟩ (hwN | ⟨w', hw', hww⟩)
    · exact disjoint_left.1 hdis ⟨w, hw, rfl⟩ hwN
    · rw [hφ.injective hww] at hw'
      exact tileNbr_ne i p (eq_of_mem_tileInt hw hw').symm

omit [CompactSpace M] in
/-- The frontier of the image of a tile lies in the sides of the tile. -/
theorem frontier_image_tile (hφ : IsOpenEmbedding φ) {δ : ℝ} (hδ : 0 < δ) (p : ℤ × ℤ) :
    frontier (φ '' Tile δ p) ⊆ φ '' (Tile δ p ∩ tileEdges δ) := by
  rw [((isCompact_tile hδ p).image hφ.continuous).isClosed.frontier_eq]
  rintro _ ⟨⟨z, hz, rfl⟩, h⟩
  refine ⟨z, ⟨hz, (mem_tileEdges_iff hz).2 fun h' => h ?_⟩, rfl⟩
  exact interior_maximal (image_mono (tileInt_subset δ p)) (hφ.isOpenMap _ (isOpen_tileInt δ p))
    ⟨z, h', rfl⟩

/-! ### Filling a frontier curve inside a chart -/

/-- A round open annulus in the plane is preconnected. -/
theorem isPreconnected_annulus (a b : ℝ) (ha : 0 ≤ a) :
    IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  have h1 : IsPreconnected (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) _ _
  have h2 : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} =
      (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Ioo a b ×ˢ Metric.sphere (0 : ℂ) 1) := by
    ext z
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨w, hw⟩ := exists_eq_mul z
      exact ⟨(‖z‖, w), ⟨⟨h, h'⟩, w.2⟩, hw.symm⟩
    · rintro ⟨⟨r, w⟩, ⟨hr, hw⟩, rfl⟩
      have h0 : 0 < r := ha.trans_lt hr.1
      have : ‖(r : ℂ) * w‖ = r := by
        rw [norm_mul, mem_sphere_zero_iff_norm.1 hw, mul_one, Complex.norm_of_nonneg h0.le]
      exact ⟨by rw [this]; exact hr.1, by rw [this]; exact hr.2⟩
  rw [h2]
  exact (isPreconnected_Ioo.prod h1).image _
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).continuousOn

/-- **Filling a frontier curve.** Let `φ` be a plane chart off `Z` and `K`, and suppose that the
image of the unit circle is an open and closed part of the frontier of the region `N`, every point
of which is joined to `K` inside `N`. Then `N` lies outside the circle, and the union of `N` and
the image of the closed unit disc is a region without this part of the frontier. -/
theorem Region.fill (h : Region Z N) (ha : Anchored K N) (hφ : IsOpenEmbedding φ)
    (hZ : Disjoint Z (range φ)) (hK : Disjoint K (range φ))
    (h1 : φ '' Metric.sphere 0 1 ⊆ frontier N)
    (h2 : IsClosed (frontier N \ φ '' Metric.sphere 0 1)) :
    Region Z (N ∪ φ '' Metric.closedBall 0 1) ∧
      frontier (N ∪ φ '' Metric.closedBall 0 1) = frontier N \ φ '' Metric.sphere 0 1 ∧
      Anchored K (N ∪ φ '' Metric.closedBall 0 1) := by
  -- an annulus that meets the frontier in the circle only
  obtain ⟨ε, hε, hε1, hεf⟩ : ∃ ε > 0, ε < 1 ∧
      ∀ z : ℂ, |‖z‖ - 1| < ε → φ z ∈ frontier N → ‖z‖ = 1 := by
    have hopen : IsOpen (φ ⁻¹' (frontier N \ φ '' Metric.sphere 0 1)ᶜ) :=
      h2.isOpen_compl.preimage hφ.continuous
    obtain ⟨ε, hε, hεs⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hopen
      fun z hz h' => h'.2 ⟨z, hz, rfl⟩
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun z hz hzf => ?_⟩
    obtain ⟨w, hw⟩ := exists_eq_mul z
    have hzt : z ∈ Metric.thickening ε (Metric.sphere (0 : ℂ) 1) := by
      refine Metric.mem_thickening_iff.2 ⟨w, w.2, ?_⟩
      rw [dist_eq_norm]
      have : z - w = ((‖z‖ - 1 : ℝ) : ℂ) * w := by
        conv_lhs => rw [hw]
        push_cast; ring
      rw [this, norm_mul, norm_coe_S1, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hz.trans_le (min_le_left _ _)
    by_contra hne
    refine hεs hzt ⟨hzf, ?_⟩
    rintro ⟨z', hz', hzz⟩
    rw [hφ.injective hzz] at hz'
    exact hne (mem_sphere_zero_iff_norm.1 hz')
  have hside : ∀ a b : ℝ, 0 ≤ a → (∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → |‖z‖ - 1| < ε ∧ ‖z‖ ≠ 1) →
      (∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → φ z ∈ interior N) ∨
        ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → φ z ∉ N := by
    intro a b ha' hab
    rcases ((isPreconnected_annulus a b ha').image φ
      hφ.continuous.continuousOn).subset_interior_or_disjoint h.closed (by
        rw [disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ hzf
        exact (hab z hz.1 hz.2).2 (hεf z (hab z hz.1 hz.2).1 hzf)) with h' | h'
    · exact .inl fun z hz hz' => h' ⟨z, ⟨hz, hz'⟩, rfl⟩
    · exact .inr fun z hz hz' hzN => disjoint_left.1 h' ⟨z, ⟨hz, hz'⟩, rfl⟩ hzN
  have hin := hside (1 - ε) 1 (by linarith) fun z hz hz' =>
    ⟨abs_lt.2 ⟨by linarith, by linarith⟩, hz'.ne⟩
  have hout := hside 1 (1 + ε) zero_le_one fun z hz hz' =>
    ⟨abs_lt.2 ⟨by linarith, by linarith⟩, hz.ne'⟩
  have hann : ∀ {z : ℂ}, ‖z‖ = 1 → ∀ᶠ w in 𝓝 z, |‖w‖ - 1| < ε := fun {z} hz => by
    have : Continuous fun w : ℂ => |‖w‖ - 1| := (continuous_norm.sub continuous_const).abs
    exact this.continuousAt.eventually_lt continuousAt_const (by simp [hz, hε])
  have hfN : ∀ z : ℂ, ‖z‖ = 1 → φ z ∈ N := fun z hz =>
    h.closed.frontier_subset (h1 ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩)
  have hfi : ∀ z : ℂ, ‖z‖ = 1 → φ z ∉ interior N := fun z hz =>
    (h1 ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩).2
  have hclosed : ∀ r : ℝ, IsClosed (φ '' Metric.closedBall 0 r) := fun r =>
    ((isCompact_closedBall (0 : ℂ) r).image hφ.continuous).isClosed
  have hopen : ∀ r : ℝ, IsOpen (φ '' Metric.ball 0 r) := fun r => hφ.isOpenMap _ Metric.isOpen_ball
  -- no preconnected subset of `N` that meets `K` lies in the chart
  have hKC : ∀ C : Set M, (C ∩ K).Nonempty → ∀ r, ¬ C ⊆ φ '' Metric.closedBall 0 r := by
    rintro C ⟨k, hkC, hkK⟩ r hC
    exact disjoint_left.1 hK hkK (image_subset_range _ _ (hC hkC))
  have hex : ∃ z : ℂ, ‖z‖ = 1 := ⟨1, by simp⟩
  obtain ⟨hin', hout'⟩ : (∀ z : ℂ, 1 - ε < ‖z‖ → ‖z‖ < 1 → φ z ∉ N) ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < 1 + ε → φ z ∈ interior N := by
    rcases hin with hin | hin <;> rcases hout with hout | hout
    · obtain ⟨z, hz⟩ := hex
      refine absurd ?_ (hfi z hz)
      rw [mem_interior_iff_mem_nhds, ← hφ.map_nhds_eq, Filter.mem_map]
      filter_upwards [hann hz] with w hw
      obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
      rcases lt_trichotomy ‖w‖ 1 with h' | h' | h'
      · have := hin w (by linarith) h'
        exact (interior_subset this : φ w ∈ N)
      · exact hfN w h'
      · have := hout w h' (by linarith)
        exact (interior_subset this : φ w ∈ N)
    · -- the region would lie inside the circle
      exfalso
      have hz : ‖((1 - ε / 2 : ℝ) : ℂ)‖ = 1 - ε / 2 := Complex.norm_of_nonneg (by linarith)
      obtain ⟨C, hCN, hCc, hzC, hCK⟩ := ha _ (interior_subset
        (hin ((1 - ε / 2 : ℝ) : ℂ) (by rw [hz]; linarith) (by rw [hz]; linarith)))
      refine hKC C hCK 1 (hCc.subset_of_inter_subset (hclosed 1) (hopen (1 + ε))
        (image_mono (Metric.closedBall_subset_ball (by linarith))) ?_
        ⟨_, hzC, _, mem_closedBall_zero_iff.2 (by rw [hz]; linarith), rfl⟩)
      rintro _ ⟨hwC, w, hw, rfl⟩
      refine ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 fun h' => ?_), rfl⟩
      exact hout w h' (mem_ball_zero_iff.1 hw) (hCN hwC)
    · exact ⟨hin, hout⟩
    · exfalso
      obtain ⟨z, hz⟩ := hex
      have h3 : ∃ᶠ w in 𝓝 z, φ w ∈ interior N := by
        have h4 : ∃ᶠ x in 𝓝 (φ z), x ∈ interior N := mem_closure_iff_frequently.1
          (h.regular (hfN z hz))
        rwa [← hφ.map_nhds_eq, Filter.frequently_map] at h4
      obtain ⟨w, hwN, hw⟩ := (h3.and_eventually (hann hz)).exists
      obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
      rcases lt_trichotomy ‖w‖ 1 with h' | h' | h'
      · exact hin w (by linarith) h' (interior_subset hwN)
      · exact hfi w h' hwN
      · exact hout w h' (by linarith) (interior_subset hwN)
  -- the region does not meet the inside of the circle
  have hball : ∀ z : ℂ, ‖z‖ < 1 → φ z ∉ N := by
    intro z hz hzN
    have hz' : ‖z‖ ≤ 1 - ε := not_lt.1 fun h' => hin' z h' hz hzN
    obtain ⟨C, hCN, hCc, hzC, hCK⟩ := ha _ hzN
    refine hKC C hCK (1 - ε / 2) (hCc.subset_of_inter_subset (hclosed _) (hopen 1)
      (image_mono (Metric.closedBall_subset_ball (by linarith))) ?_
      ⟨_, hzC, _, mem_closedBall_zero_iff.2 (by linarith), rfl⟩)
    rintro _ ⟨hwC, w, hw, rfl⟩
    refine ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 fun h' => ?_), rfl⟩
    exact hin' w (by linarith) (mem_ball_zero_iff.1 hw) (hCN hwC)
  have hr : range (fun z : Disk => φ z) = φ '' Metric.closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  have hdN : ∀ z : Disk, φ z ∈ N ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    refine ⟨fun hzN => ?_, hfN z⟩
    exact le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun h' => hball z h' hzN)
  have hmod := h.model.cap h.closed.isCompact (fun z : Disk => φ z)
    (hφ.continuous.comp continuous_subtype_val) (hφ.injective.comp Subtype.val_injective) hdN
    fun z hz => .inl (h1 ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩)
  rw [hr] at hmod
  obtain ⟨hR, hF⟩ := h.attach (L := ∅) (hclosed 1) (by
    rintro _ ⟨z, hz, rfl⟩
    refine closure_mono (interior_maximal (image_mono Metric.ball_subset_closedBall) (hopen 1)) ?_
    refine image_closure_subset_closure_image hφ.continuous ⟨z, ?_, rfl⟩
    rwa [closure_ball _ one_ne_zero])
    (hZ.mono_right (image_subset_range _ _)) (empty_subset _) (by
      rintro _ ⟨z, hz, rfl⟩ -
      rw [← hφ.map_nhds_eq, Filter.mem_map]
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h' | h'
      · filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h')] with w hw
        exact .inr ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
      · filter_upwards [hann h'] with w hw
        obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
        rcases le_or_gt ‖w‖ 1 with h5 | h5
        · exact .inr ⟨w, mem_closedBall_zero_iff.2 h5, rfl⟩
        · exact .inl (interior_subset (hout' w h5 (by linarith))))
    (fun x hx => absurd hx (notMem_empty x)) (by rwa [union_empty])
  refine ⟨hR, ?_, ha.union ((convex_closedBall (0 : ℂ) 1).isPreconnected.image φ
    hφ.continuous.continuousOn) ?_⟩
  · rw [hF, union_empty]
    ext x
    refine and_congr_right fun hx => not_congr ⟨?_, fun h' =>
      image_mono Metric.sphere_subset_closedBall h'⟩
    rintro ⟨z, hz, rfl⟩
    exact ⟨z, mem_sphere_zero_iff_norm.2
      ((hdN ⟨z, hz⟩).1 (h.closed.frontier_subset hx)), rfl⟩
  · obtain ⟨z, hz⟩ := hex
    exact ⟨φ z, hfN z hz, z, mem_closedBall_zero_iff.2 hz.le, rfl⟩

/-! ### Adding a disc along a straight piece of the frontier -/

theorem interior_brick : interior Brick = {z | z.re ∈ Ioo (0 : ℝ) 2 ∧ z.im ∈ Ioo (0 : ℝ) 1} := by
  have : Brick = Icc (0 : ℝ) 2 ×ℂ Icc (0 : ℝ) 1 := rfl
  rw [this, Complex.interior_reProdIm, interior_Icc, interior_Icc]; rfl

/-- The points of the brick are interior points, points of the bottom side, or points of the other
three sides. -/
theorem brick_cases {z : ℂ} (hz : z ∈ Brick) :
    z ∈ interior Brick ∨ z.im = 0 ∨ z ∈ brickUpper := by
  rw [interior_brick]
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  rcases c.lt_or_eq with c' | c'
  swap
  · exact .inr (.inl c'.symm)
  rcases a.lt_or_eq with a' | a'
  swap
  · obtain ⟨v, hv, h⟩ := (brick_left_iff ⟨⟨a, b⟩, c, d⟩).1 a'.symm
    exact .inr (.inr ⟨v, ⟨by linarith [hv.1], hv.2⟩, h⟩)
  rcases b.lt_or_eq with b' | b'
  swap
  · obtain ⟨v, hv, h⟩ := (brick_right_iff ⟨⟨a, b⟩, c, d⟩).1 b'
    exact .inr (.inr ⟨v, ⟨hv.1, by linarith [hv.2]⟩, h⟩)
  rcases d.lt_or_eq with d' | d'
  swap
  · obtain ⟨v, hv, h⟩ := (brick_top_iff ⟨⟨a, b⟩, c, d⟩).1 d'
    exact .inr (.inr ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, h⟩)
  exact .inl ⟨⟨a', b'⟩, c', d'⟩

theorem brickUpper_subset : brickUpper ⊆ Brick \ interior Brick := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨brickLoop_mem ⟨hv.1, by linarith [hv.2]⟩, fun h => ?_⟩
  rw [interior_brick] at h
  rcases brickLoop_cases (v := v) ⟨hv.1, by linarith [hv.2]⟩ with ⟨-, b, c⟩ | ⟨-, b, c⟩ |
    ⟨-, b, c⟩ | ⟨a, b, c⟩
  · exact h.1.2.ne b
  · exact h.2.2.ne c
  · exact h.1.1.ne' b
  · exact h.2.1.ne' c

theorem brick_subset_closure : Brick ⊆ closure (interior Brick) := by
  have h : (interior Brick).Nonempty := by
    rw [interior_brick]
    exact ⟨⟨1, 1 / 2⟩, by constructor <;> constructor <;> norm_num⟩
  rw [convex_brick.closure_interior_eq_closure_of_nonempty_interior h]
  exact subset_closure

/-- **Adding a disc along a straight piece of the frontier.** Let `φ` be a plane chart off `Z` in
which the region `N` is, near the segment `[x₀, x₁]` of the real axis, the lower half-plane, and let
`g` be an arc in the rectangle `[x₀, x₁] × [0, η']` from one end point of the segment to the other,
with positive height in between. Then `N` is contained in a region `N ∪ P`, where `P` is a connected
subset of the image of the rectangle that meets `N`, and the frontier of `N ∪ P` consists of points
of the frontier of `N` off the open segment and of points of the arc. -/
theorem Region.addBox (h : Region Z N) (hφ : IsOpenEmbedding φ) (hZ : Disjoint Z (range φ))
    {x₀ x₁ η η' : ℝ} (hx : x₀ < x₁) (hη : 0 < η') (hη' : η' < η)
    (hN : ∀ z : ℂ, z.re ∈ Icc (x₀ - η) (x₁ + η) → z.im ∈ Icc (-η) η → (φ z ∈ N ↔ z.im ≤ 0))
    {g : ℝ → ℂ} {c d : ℝ} (hg : IsArc univ g c d) (hgc : g c = ⟨x₀, 0⟩) (hgd : g d = ⟨x₁, 0⟩)
    (hgi : ∀ t ∈ Ioo c d, (g t).re ∈ Icc x₀ x₁ ∧ (g t).im ∈ Ioc 0 η') :
    ∃ P, P ⊆ φ '' {z | z.re ∈ Icc x₀ x₁ ∧ z.im ∈ Icc 0 η'} ∧ Region Z (N ∪ P) ∧
      IsPreconnected P ∧ (N ∩ P).Nonempty ∧
      frontier (N ∪ P) ⊆
        frontier N \ φ '' {z | z.re ∈ Ioo x₀ x₁ ∧ z.im = 0} ∪ φ '' (g '' Icc c d) := by
  have hcd := hg.lt
  have hseg : IsArc univ (fun x : ℝ => (⟨x, 0⟩ : ℂ)) x₀ x₁ :=
    ⟨hx, (continuous_mkPair.comp (continuous_id.prodMk continuous_const)).continuousOn,
      fun a _ b _ hab => congrArg Complex.re hab, mapsTo_univ _ _⟩
  obtain ⟨E, hE1, hE2⟩ := exists_homeomorph_theta hseg hg hgc.symm hgd.symm (by
    intro s _ t ht hst
    have := (hgi t ht).2.1
    rw [← hst] at this
    exact lt_irrefl _ this)
  set Δ : Set ℂ := E '' Brick with hΔ
  have hbot : ∀ w ∈ Brick, w.im = 0 → E w = ⟨x₀ + w.re / 2 * (x₁ - x₀), 0⟩ := fun w hw hw0 => by
    rw [← hE1 w.re hw.1]; congr 1; exact Complex.ext rfl hw0
  have hΔcomp : IsCompact Δ := isCompact_brick.image E.continuous
  have hΔint : interior Δ = E '' interior Brick := (E.image_interior _).symm
  -- the points of `Δ`
  have hcases : ∀ y ∈ Δ, y ∈ interior Δ ∨ (∃ t ∈ Icc x₀ x₁, y = ⟨t, 0⟩) ∨ y ∈ g '' Icc c d := by
    rintro _ ⟨w, hw, rfl⟩
    rcases brick_cases hw with h' | h' | h'
    · exact .inl (hΔint ▸ ⟨w, h', rfl⟩)
    · refine .inr (.inl ⟨_, ?_, hbot w hw h'⟩)
      have := hw.1
      constructor <;> nlinarith [this.1, this.2]
    · exact .inr (.inr (hE2 ▸ ⟨w, h', rfl⟩))
  have hgΔ : ∀ t ∈ Icc c d, g t ∈ Δ ∧ g t ∉ interior Δ := by
    intro t ht
    have : g t ∈ E '' brickUpper := hE2 ▸ ⟨t, ht, rfl⟩
    obtain ⟨w, hw, hwt⟩ := this
    obtain ⟨h1, h2⟩ := brickUpper_subset hw
    refine ⟨⟨w, h1, hwt⟩, fun h' => h2 ?_⟩
    rw [hΔint, ← hwt] at h'
    exact E.injective.mem_set_image.1 h'
  have hgR : ∀ t ∈ Icc c d, (g t).re ∈ Icc x₀ x₁ ∧ (g t).im ∈ Icc 0 η' := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h1
    · rw [hgc]; exact ⟨⟨le_rfl, hx.le⟩, le_rfl, hη.le⟩
    rcases ht.2.eq_or_lt with rfl | h2
    · rw [hgd]; exact ⟨⟨hx.le, le_rfl⟩, le_rfl, hη.le⟩
    · exact ⟨(hgi t ⟨h1, h2⟩).1, Ioc_subset_Icc_self (hgi t ⟨h1, h2⟩).2⟩
  -- the disc lies in the rectangle
  have hΔR : Δ ⊆ Icc x₀ x₁ ×ℂ Icc 0 η' := by
    have hfr : frontier Δ ⊆ Icc x₀ x₁ ×ℂ Icc 0 η' := by
      rw [hΔcomp.isClosed.frontier_eq]
      rintro y ⟨hy, hy'⟩
      rcases hcases y hy with h' | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact absurd h' hy'
      · exact ⟨ht, le_rfl, hη.le⟩
      · exact hgR t ht
    have hconv : Convex ℝ (Icc x₀ x₁ ×ℂ Icc 0 η') :=
      ((convex_Icc x₀ x₁).linear_preimage Complex.reCLM.toLinearMap).inter
        ((convex_Icc 0 η').linear_preimage Complex.imCLM.toLinearMap)
    refine (subset_filledHull_of_frontier_subset hΔcomp.isBounded subset_rfl).trans
      (filledHull_subset_of_convex ?_ hconv (isClosed_Icc.reProdIm isClosed_Icc) hfr)
    refine ⟨g c, ?_⟩
    rw [hΔcomp.isClosed.frontier_eq]
    exact hgΔ c ⟨le_rfl, hcd.le⟩
  have hΔi : interior Δ ⊆ Ioo x₀ x₁ ×ℂ Ioo 0 η' := by
    have := interior_mono hΔR
    rwa [Complex.interior_reProdIm, interior_Icc, interior_Icc] at this
  have hΔcl : Δ ⊆ closure (interior Δ) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hΔint]
    exact image_closure_subset_closure_image E.continuous ⟨w, brick_subset_closure hw, rfl⟩
  have hbox : ∀ y ∈ Δ, y.re ∈ Icc (x₀ - η) (x₁ + η) ∧ y.im ∈ Icc (-η) η := fun y hy => by
    have := hΔR hy
    exact ⟨⟨by linarith [this.1.1], by linarith [this.1.2]⟩, by linarith [this.2.1],
      by linarith [this.2.2]⟩
  have hNΔ : ∀ y ∈ Δ, φ y ∈ N ↔ ∃ t ∈ Icc x₀ x₁, y = ⟨t, 0⟩ := by
    intro y hy
    rw [hN y (hbox y hy).1 (hbox y hy).2]
    constructor
    · intro hy0
      rcases hcases y hy with h' | h' | ⟨t, ht, rfl⟩
      · exact absurd hy0 (not_le.2 (hΔi h').2.1)
      · exact h'
      · rcases ht.1.eq_or_lt with rfl | h1
        · exact ⟨x₀, ⟨le_rfl, hx.le⟩, hgc⟩
        rcases ht.2.eq_or_lt with rfl | h2
        · exact ⟨x₁, ⟨hx.le, le_rfl⟩, hgd⟩
        · exact absurd hy0 (not_le.2 (hgi t ⟨h1, h2⟩).2.1)
    · rintro ⟨t, -, rfl⟩; exact le_rfl
  -- the frontier of the region on the segment
  have hopen : IsOpen (Ioo (x₀ - η) (x₁ + η) ×ℂ Ioo (-η) η) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hoff : ∀ t ∈ Icc x₀ x₁, φ ⟨t, 0⟩ ∈ closure Nᶜ := by
    intro t ht
    have hmem : (⟨t, 0⟩ : ℂ) ∈ closure (Ioo (x₀ - η) (x₁ + η) ×ℂ Ioo 0 η) := by
      rw [Complex.closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by linarith)]
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, le_rfl, by linarith⟩
    refine closure_mono ?_ (image_closure_subset_closure_image hφ.continuous ⟨_, hmem, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩ hzN
    have := (hN z (Ioo_subset_Icc_self hz.1) ⟨by linarith [hz.2.1], hz.2.2.le⟩).1 hzN
    exact absurd hz.2.1 (not_lt.2 this)
  -- the parametrization of the disc
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := exists_brickMap
  have hβB : ∀ z, β z ∈ Brick := fun z => b3 ▸ ⟨z, rfl⟩
  have hbotarc : ∀ z, (β z).im = 0 ↔ z ∈ arcSet (2 / 3) 1 := by
    intro z
    rw [brick_bottom_iff (hβB z)]
    constructor
    · rintro ⟨v, hv, hvz⟩
      rw [b5 v ⟨by linarith [hv.1], hv.2⟩ z hvz.symm]
      exact ⟨v / 6, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨6 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        (b4 t ⟨by linarith [ht.1], ht.2⟩).symm⟩
  have hχr : range (φ ∘ E ∘ β) = φ '' Δ := by rw [range_comp, range_comp, b3]
  have hfree : (φ ∘ E ∘ β) '' arcSet 1 (2 / 3 + 1) = φ '' (g '' Icc c d) := by
    rw [image_comp, ← hE2]
    congr 1
    rw [image_comp]
    congr 1
    have : arcSet 1 (2 / 3 + 1) = arcSet 0 (2 / 3) := by
      rw [← arcSet_add_one 0 (2 / 3)]; norm_num
    rw [this]
    ext w
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨6 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        (b4 t ⟨ht.1, by linarith [ht.2]⟩).symm⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, ⟨v / 6, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩, ?_⟩
      rw [b4 _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]; congr 1; ring
  have hd : ∀ z, (φ ∘ E ∘ β) z ∈ N ↔ z ∈ arcSet (2 / 3) 1 := by
    intro z
    rw [← hbotarc]
    refine (hNΔ _ ⟨_, hβB z, rfl⟩).trans ⟨?_, fun h' => ?_⟩
    · rintro ⟨t, ht, hte⟩
      have h0 : 0 < x₁ - x₀ := by linarith
      have hB : (⟨2 * ((t - x₀) / (x₁ - x₀)), 0⟩ : ℂ) ∈ Brick := by
        have h1 : 0 ≤ (t - x₀) / (x₁ - x₀) := div_nonneg (by linarith [ht.1]) h0.le
        have h2 : (t - x₀) / (x₁ - x₀) ≤ 1 := by rw [div_le_one h0]; linarith [ht.2]
        exact ⟨⟨by change 0 ≤ 2 * _; linarith, by change 2 * _ ≤ 2; linarith⟩, le_rfl, zero_le_one⟩
      have h3 := hbot _ hB rfl
      have h4 : β z = ⟨2 * ((t - x₀) / (x₁ - x₀)), 0⟩ := by
        refine E.injective (hte.trans (h3.trans ?_).symm)
        congr 1; simp only; field_simp; ring
      rw [h4]
    · refine ⟨_, ?_, hbot _ (hβB z) h'⟩
      have := (hβB z).1
      constructor <;> nlinarith [this.1, this.2]
  have hmod := h.model.attach_one h.closed.isCompact h.free_subset (by norm_num) (by norm_num)
    (φ ∘ E ∘ β) (hφ.continuous.comp (E.continuous.comp b1))
    (hφ.injective.comp (E.injective.comp b2)) hd (fun z hz => by
      have hzN := (hd z).2 hz
      obtain ⟨t, ht, hte⟩ := (hNΔ _ ⟨_, hβB z, rfl⟩).1 hzN
      left
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure hzN, ?_⟩
      change φ (E (β z)) ∈ _
      rw [hte]; exact hoff t ht)
  rw [hχr, hfree] at hmod
  -- the open upper rectangle
  have hup : ∀ y : ℂ, y ∈ Ioo (x₀ - η) (x₁ + η) ×ℂ Ioo 0 η → y ∉ Δ → φ y ∉ N ∪ φ '' Δ := by
    rintro y hy hyΔ (h' | ⟨y', hy', hyy⟩)
    · have := (hN y (Ioo_subset_Icc_self hy.1) ⟨by linarith [hy.2.1], hy.2.2.le⟩).1 h'
      exact absurd hy.2.1 (not_lt.2 this)
    · exact hyΔ (hφ.injective hyy ▸ hy')
  have hlim : ∀ t ∈ Icc c d, φ (g t) ∈ closure (N ∪ φ '' Δ)ᶜ := by
    have hi : ∀ t ∈ Ioo c d, φ (g t) ∈ closure (N ∪ φ '' Δ)ᶜ := by
      intro t ht
      have ht' : t ∈ Icc c d := Ioo_subset_Icc_self ht
      obtain ⟨h1, h2⟩ := hgi t ht
      have hO : IsOpen (Ioo (x₀ - η) (x₁ + η) ×ℂ Ioo 0 η) := isOpen_Ioo.reProdIm isOpen_Ioo
      have hmem : g t ∈ Ioo (x₀ - η) (x₁ + η) ×ℂ Ioo 0 η :=
        ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2.1, by linarith [h2.2]⟩
      have h3 : g t ∈ closure Δᶜ := by
        rw [closure_compl]; exact (hgΔ t ht').2
      have h4 := hO.inter_closure ⟨hmem, h3⟩
      refine closure_mono ?_ (image_closure_subset_closure_image hφ.continuous ⟨_, h4, rfl⟩)
      rintro _ ⟨y, ⟨hy, hyΔ⟩, rfl⟩
      exact hup y hy hyΔ
    intro t ht
    have hcont : ContinuousOn (φ ∘ g) (closure (Ioo c d)) := by
      rw [closure_Ioo hcd.ne]; exact hφ.continuous.comp_continuousOn hg.cont
    have h1 : (φ ∘ g) t ∈ closure ((φ ∘ g) '' Ioo c d) :=
      hcont.image_closure ⟨t, by rwa [closure_Ioo hcd.ne], rfl⟩
    refine closure_minimal ?_ isClosed_closure h1
    rintro _ ⟨s, hs, rfl⟩; exact hi s hs
  obtain ⟨hR, hF⟩ := h.attach (hΔcomp.image hφ.continuous).isClosed (by
    rintro _ ⟨y, hy, rfl⟩
    refine closure_mono (interior_maximal (image_mono interior_subset)
      (hφ.isOpenMap _ isOpen_interior)) ?_
    exact image_closure_subset_closure_image hφ.continuous ⟨y, hΔcl hy, rfl⟩)
    (hZ.mono_right (image_subset_range _ _)) (image_mono (by
      rintro _ ⟨t, ht, rfl⟩; exact (hgΔ t ht).1)) (by
      rintro _ ⟨y, hy, rfl⟩ hyL
      have hyg : y ∉ g '' Icc c d := fun h' => hyL ⟨y, h', rfl⟩
      rw [← hφ.map_nhds_eq, Filter.mem_map]
      rcases hcases y hy with h' | ⟨t, ht, rfl⟩ | h'
      · filter_upwards [isOpen_interior.mem_nhds h'] with w hw
        exact .inr ⟨w, interior_subset hw, rfl⟩
      · -- a small half disc over an interior point of the segment lies in `Δ`
        have hO : IsOpen ((Ioo (x₀ - η) (x₁ + η) ×ℂ Ioo (-η) η) ∩ (g '' Icc c d)ᶜ) :=
          hopen.inter hg.isCompact_image.isClosed.isOpen_compl
        obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO ⟨t, 0⟩
          ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith, by linarith⟩, hyg⟩
        have hD : IsPreconnected (Metric.ball (⟨t, 0⟩ : ℂ) r ∩ {z | 0 < z.im}) :=
          ((convex_ball _ r).inter ((convex_Ioi (0 : ℝ)).linear_preimage
            Complex.imCLM.toLinearMap)).isPreconnected
        have hDΔ : Metric.ball (⟨t, 0⟩ : ℂ) r ∩ {z | 0 < z.im} ⊆ interior Δ := by
          refine (hD.subset_interior_or_disjoint hΔcomp.isClosed ?_).resolve_right ?_
          · rw [disjoint_left, hΔcomp.isClosed.frontier_eq]
            rintro w ⟨hw, hw0⟩ ⟨hwΔ, hwi⟩
            rcases hcases w hwΔ with h' | ⟨s, -, rfl⟩ | h'
            · exact hwi h'
            · exact lt_irrefl (0 : ℝ) hw0
            · exact (hrO hw).2 h'
          · intro hdis
            obtain ⟨w, hw, hwi⟩ := mem_closure_iff.1 (hΔcl hy) _ Metric.isOpen_ball
              (Metric.mem_ball_self hr)
            exact disjoint_left.1 hdis ⟨hw, (hΔi hwi).2.1⟩ (interior_subset hwi)
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
        rcases le_or_gt w.im 0 with h0 | h0
        · have := (hrO hw).1
          exact .inl ((hN w (Ioo_subset_Icc_self this.1) (Ioo_subset_Icc_self this.2)).2 h0)
        · exact .inr ⟨w, interior_subset (hDΔ ⟨hw, h0⟩), rfl⟩
      · exact absurd h' hyg)
    (by rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact hlim t ht) hmod
  have hsegΔ : ∀ t ∈ Icc x₀ x₁, (⟨t, 0⟩ : ℂ) ∈ Δ := by
    intro t ht
    have h0 : 0 < x₁ - x₀ := by linarith
    have h1 : 0 ≤ (t - x₀) / (x₁ - x₀) := div_nonneg (by linarith [ht.1]) h0.le
    have h2 : (t - x₀) / (x₁ - x₀) ≤ 1 := by rw [div_le_one h0]; linarith [ht.2]
    have hB : (⟨2 * ((t - x₀) / (x₁ - x₀)), 0⟩ : ℂ) ∈ Brick :=
      ⟨⟨by change 0 ≤ 2 * _; linarith, by change 2 * _ ≤ 2; linarith⟩, le_rfl, zero_le_one⟩
    refine ⟨_, hB, (hbot _ hB rfl).trans ?_⟩
    congr 1; simp only; field_simp; ring
  refine ⟨φ '' Δ, image_mono hΔR, hR, (convex_brick.isPreconnected.image E
    E.continuous.continuousOn).image φ hφ.continuous.continuousOn, ?_, ?_⟩
  · have hy := hsegΔ x₀ ⟨le_rfl, hx.le⟩
    exact ⟨_, (hNΔ _ hy).2 ⟨x₀, ⟨le_rfl, hx.le⟩, rfl⟩, _, hy, rfl⟩
  · rw [hF]
    refine union_subset_union (sdiff_subset_sdiff_right (image_mono ?_)) subset_rfl
    rintro z ⟨hz, hz0⟩
    have : z = ⟨z.re, 0⟩ := Complex.ext rfl hz0
    rw [this]; exact hsegΔ _ (Ioo_subset_Icc_self hz)

end TopComb.Surface
