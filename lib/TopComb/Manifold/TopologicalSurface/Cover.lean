module

public import TopComb.Manifold.TopologicalSurface.Straighten

/-!
# Covering a compact space by regions

A region that meets the closed unit disc of a plane chart is contained in a region that contains
this disc (`TopComb.Surface.Region.exists_cover_disc`): after the frontier of the region has been
made to run in the sides of the tiles of a brick tiling, the tiles that meet the disc are added one
after the other. Hence a compact connected Hausdorff space covered by the interior of a region and
finitely many plane discs has a polygon complex model (`TopComb.Surface.Region.hasModel`).
-/

@[expose] public section

open Set Topology Function

noncomputable section

universe u

namespace TopComb.Surface

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] {Z K N : Set M} {φ : ℂ → M}

theorem isPreconnected_tile {δ : ℝ} (hδ : 0 < δ) (p : ℤ × ℤ) : IsPreconnected (Tile δ p) :=
  (convex_tileInt δ p).isPreconnected.subset_closure (tileInt_subset δ p) (tile_subset_closure hδ p)

/-- Neighbouring tiles have a common point. -/
theorem tile_inter_tileNbr {δ : ℝ} (hδ : 0 < δ) (p : ℤ × ℤ) (i : Fin 6) :
    (Tile δ p ∩ Tile δ (tileNbr i p)).Nonempty := by
  obtain ⟨χ, -, -, h3, h4⟩ := exists_tileMap hδ p
  have h : circPt ((i : ℕ) / 6) ∈ hexArc i := ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩
  exact ⟨χ (circPt ((i : ℕ) / 6)), h3 ▸ ⟨_, rfl⟩, (h4 i _).2 h⟩

/-- **Covering a disc of a chart.** Let `N` be a region every point of which is joined to `K` inside
`N`, and let `φ` be a plane chart off `Z` and `K` whose closed unit disc meets `N`. Then `N` is
contained in a region with the same property that contains the disc and is contained in the union of
`N` and the chart. -/
theorem Region.exists_cover_disc (h : Region Z N) (ha : Anchored K N) (hZc : IsClosed Z)
    (hφ : IsOpenEmbedding φ) (hZ : Disjoint Z (range φ)) (hK : Disjoint K (range φ))
    (hne : (N ∩ φ '' Metric.closedBall 0 1).Nonempty) :
    ∃ N', N ⊆ N' ∧ N' ⊆ N ∪ range φ ∧ φ '' Metric.closedBall 0 1 ⊆ N' ∧ Region Z N' ∧
      Anchored K N' := by
  classical
  obtain ⟨N₁, δ, hδ, hδ', hN₁, hN₁', h₁, ha₁, hE⟩ :=
    h.exists_straighten ha hZc hφ hZ hK (show (0 : ℝ) < 1 / 10 by norm_num)
  let F : Finset (ℤ × ℤ) := (finite_tile hδ 1).toFinset
  have hF : ∀ p, p ∈ F ↔ (Tile δ p ∩ Metric.closedBall 0 1).Nonempty := fun p => by
    simp only [F, Finite.mem_toFinset]; rfl
  have hsmall : ∀ p ∈ F, ∀ q, (q = p ∨ ∃ i, q = tileNbr i p) →
      Tile δ q ⊆ Metric.closedBall 0 2 := by
    intro p hp q hq z hz
    obtain ⟨w, hw, hw1⟩ := (hF p).1 hp
    have hw' : dist w 0 ≤ 1 := hw1
    obtain ⟨y, hyp, hyq⟩ : (Tile δ p ∩ Tile δ q).Nonempty := by
      rcases hq with rfl | ⟨i, rfl⟩
      · exact ⟨w, hw, hw⟩
      · exact tile_inter_tileNbr hδ p i
    have h1 := dist_le_of_mem_tile hδ hz hyq
    have h2 := dist_le_of_mem_tile hδ hyp hw
    have h3 := dist_triangle4 z y w 0
    rw [Metric.mem_closedBall]; linarith
  have key : ∀ T ⊆ F, Region Z (N₁ ∪ ⋃ p ∈ T, φ '' Tile δ p) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 2, φ z ∈ frontier (N₁ ∪ ⋃ p ∈ T, φ '' Tile δ p) →
        z ∈ tileEdges δ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] using
        ⟨h₁, hE⟩
    | insert p T hpT ih =>
      intro hT
      obtain ⟨i1, i2⟩ := ih fun q hq => hT (Finset.mem_insert_of_mem hq)
      have hp : p ∈ F := hT (Finset.mem_insert_self _ _)
      have e : N₁ ∪ ⋃ q ∈ insert p T, φ '' Tile δ q =
          (N₁ ∪ ⋃ q ∈ T, φ '' Tile δ q) ∪ φ '' Tile δ p := by
        rw [Finset.set_biUnion_insert, union_comm (φ '' Tile δ p), union_assoc]
      rw [e]
      refine ⟨i1.addTile hφ hZ hδ p fun q hq z hz hzf => i2 z (hsmall p hp q hq hz) hzf, ?_⟩
      intro z hz hzf
      rcases frontier_union_subset' _ _ hzf with h' | h'
      · exact i2 z hz h'
      · obtain ⟨w, hw, hwz⟩ := frontier_image_tile hφ hδ p h'
        rw [← hφ.injective hwz]; exact hw.2
  obtain ⟨hR, -⟩ := key F subset_rfl
  have hU : ⋃ p ∈ F, φ '' Tile δ p = φ '' ⋃ p ∈ F, Tile δ p := by rw [image_iUnion₂]
  have hcov : Metric.closedBall (0 : ℂ) 1 ⊆ ⋃ p ∈ F, Tile δ p := by
    intro z hz
    obtain ⟨p, hp⟩ := exists_mem_tile δ z
    exact mem_iUnion₂.2 ⟨p, (hF p).2 ⟨z, hp, hz⟩, hp⟩
  have hconn : IsPreconnected (⋃ p ∈ F, Tile δ p) := by
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have e : ⋃ p ∈ F, Tile δ p = ⋃ p : F, (Metric.closedBall 0 1 ∪ Tile δ p) := by
      ext z
      constructor
      · intro hz
        obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 hz
        exact mem_iUnion.2 ⟨⟨p, hp⟩, .inr hz⟩
      · intro hz
        obtain ⟨⟨p, hp⟩, hz | hz⟩ := mem_iUnion.1 hz
        · exact hcov hz
        · exact mem_iUnion₂.2 ⟨p, hp, hz⟩
    rw [e]
    refine isPreconnected_iUnion ⟨0, mem_iInter.2 fun p => mem_union_left _ h0⟩ fun p => ?_
    obtain ⟨w, hw, hw1⟩ := (hF p).1 p.2
    exact (convex_closedBall (0 : ℂ) 1).isPreconnected.union w hw1 hw (isPreconnected_tile hδ p)
  refine ⟨_, hN₁.trans subset_union_left, union_subset hN₁' (iUnion₂_subset fun p _ =>
    (image_subset_range _ _).trans subset_union_right), ?_, hR, ?_⟩
  · rw [hU]; exact (image_mono hcov).trans subset_union_right
  · rw [hU]
    refine ha₁.union (hconn.image φ hφ.continuous.continuousOn) ?_
    obtain ⟨x, hx, hx'⟩ := hne
    exact ⟨x, hN₁ hx, image_mono hcov hx'⟩

/-- **A space covered by a region and plane discs.** Let `M` be a connected compact Hausdorff space
covered by a nonempty region `N`, every point of which is joined to `K` inside `N`, and by
the closed unit discs of finitely many plane charts off `Z` and `K`. Then `M` has a polygon
complex model with free boundary `Z`. -/
theorem Region.hasModel [PreconnectedSpace M] (h : Region Z N) (ha : Anchored K N)
    (hZc : IsClosed Z) (hne : N.Nonempty) {ι : Type*} [Finite ι] (φ : ι → ℂ → M)
    (hφ : ∀ i, IsOpenEmbedding (φ i)) (hZ : ∀ i, Disjoint Z (range (φ i)))
    (hK : ∀ i, Disjoint K (range (φ i))) (hcov : N ∪ ⋃ i, φ i '' Metric.closedBall 0 1 = univ) :
    HasModel M Z := by
  classical
  have := Fintype.ofFinite ι
  let good : Finset ι → Prop := fun T => ∃ N', N ⊆ N' ∧
    (∀ i ∈ T, φ i '' Metric.closedBall 0 1 ⊆ N') ∧
    Region Z N' ∧ Anchored K N'
  have h0 : good ∅ := ⟨N, subset_rfl, by simp, h, ha⟩
  obtain ⟨T, hT, hmax⟩ := (Finset.univ.filter good).exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨N', hNN', hTN', hR, hA⟩ := (Finset.mem_filter.1 hT).2
  have huniv : N' = univ := by
    by_contra hneq
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem N').1 hneq
    let G : Set M := ⋃ i : {i // ¬ φ i '' Metric.closedBall 0 1 ⊆ N'}, φ i '' Metric.closedBall 0 1
    have hG : IsClosed G := isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall (0 : ℂ) 1).image (hφ i).continuous).isClosed
    have hall : ∀ y, y ∉ N' → y ∈ G := by
      intro y hy
      have : y ∈ N ∪ ⋃ i, φ i '' Metric.closedBall 0 1 := hcov ▸ mem_univ y
      obtain ⟨i, hi⟩ := mem_iUnion.1 (this.resolve_left fun h' => hy (hNN' h'))
      exact mem_iUnion.2 ⟨⟨i, fun h' => hy (h' hi)⟩, hi⟩
    obtain ⟨y, -, hyN, hyG⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := M)) N' G
      hR.closed hG (fun y _ => or_iff_not_imp_left.2 (hall y))
      (by obtain ⟨y, hy⟩ := hne; exact ⟨y, mem_univ _, hNN' hy⟩) ⟨x, mem_univ _, hall x hx⟩
    obtain ⟨⟨i, hi⟩, hyi⟩ := mem_iUnion.1 hyG
    obtain ⟨N'', k1, -, k2, k3, k4⟩ :=
      hR.exists_cover_disc hA hZc (hφ i) (hZ i) (hK i) ⟨y, hyN, hyi⟩
    have hiT : i ∉ T := fun h' => hi (hTN' i h')
    have hgood : good (insert i T) := by
      refine ⟨N'', hNN'.trans k1, fun j hj => ?_, k3, k4⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact k2
      · exact (hTN' j hj).trans k1
    have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood⟩)
    rw [Finset.card_insert_of_notMem hiT] at this
    omega
  subst huniv
  have hmod := hR.model
  rw [frontier_univ, empty_union] at hmod
  have := singleHandleClosed_hasModel.of_homeomorph (univ : Set M) M (Homeomorph.Set.univ M) _ hmod
  have e : Homeomorph.Set.univ M '' (Subtype.val ⁻¹' Z) = Z := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, mem_univ x⟩, hx, rfl⟩
  rwa [e] at this

end TopComb.Surface
