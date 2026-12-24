module

public import TopComb.Manifold.TopologicalSurface.Cover
public import TopComb.Manifold.CompactCircle
public import TopComb.Cech.DoubleCoverBoundary
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological

/-!
# Compact surfaces with boundary have polygon models

A compact connected surface with boundary is homeomorphic to a finite polygon complex, that is, to a
finite family of polygonal discs with some of the sides glued in pairs, in such a way that the
boundary corresponds to the free sides (`TopComb.Surface.hasModel_of_isManifoldWithBoundaryOfDim`).
The proof does not use a triangulation. A collar of the boundary, or a small disc when the boundary
is empty, is a region with a model, and the rest of the surface is covered by finitely many discs
of plane charts.
-/

@[expose] public section

open Set Topology Function
open scoped Manifold

noncomputable section

universe u

namespace TopComb.Surface

/-! ### Closed curves in compact one-manifolds -/

/-- A space homeomorphic to the circle is the range of a simple closed curve. -/
theorem exists_isClosedCurve_of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ Circle) :
    ∃ g : ℝ → Y, IsClosedCurve g ∧ range g = univ := by
  let k : AddCircle (1 : ℝ) ≃ₜ Y := (AddCircle.homeomorphCircle one_ne_zero).trans e.symm
  refine ⟨fun t => k (t : AddCircle (1 : ℝ)), ⟨k.continuous.comp (AddCircle.continuous_mk' 1),
    fun t => ?_, fun s hs t ht hst => ?_⟩, ?_⟩
  · simp only [AddCircle.coe_add_period]
  · have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hs)
      (by simpa using ht)).1 (k.injective hst)
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (k.symm y)
    exact ⟨t, by simp only []; erw [ht]; exact k.apply_symm_apply y⟩

/-- **Compact one-manifolds without boundary** are finite disjoint unions of simple closed
curves. -/
theorem exists_isClosedCurve_of_chartedSpace (Y : Type*) [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y] :
    ∃ (n : ℕ) (g : Fin n → ℝ → Y), (∀ i, IsClosedCurve (g i)) ∧
      (∀ i j s t, g i s = g j t → i = j) ∧ ⋃ i, range (g i) = univ := by
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Y
  let L : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hcomp : ∀ y : Y, ∃ g : ℝ → Y, IsClosedCurve g ∧ range g = connectedComponent y := by
    intro y
    let U : TopologicalSpace.Opens Y := ⟨connectedComponent y, isOpen_connectedComponent⟩
    have h1 : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have h2 : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    obtain ⟨e⟩ := OneManifold.nonempty_homeomorph_circle_of_compactSpace (Y := U) fun z => by
      let d : OpenPartialHomeomorph U ℝ :=
        (chartAt (EuclideanSpace ℝ (Fin 1)) z).trans L.toOpenPartialHomeomorph
      have hz : z ∈ d.source := by simp [d]
      obtain ⟨k₁, k₂, hk, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.1 (d.open_target.mem_nhds (d.map_source hz))
      refine ⟨d.symm.restrOpen (Ioo k₁ k₂) isOpen_Ioo, k₁, k₂, ?_, ?_⟩
      · rw [OpenPartialHomeomorph.restrOpen_source]
        exact inter_eq_right.2 hsub
      · have h3 : d z ∈ (d.symm.restrOpen (Ioo k₁ k₂) isOpen_Ioo).source := by
          rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨d.map_source hz, hk⟩
        have h4 := OpenPartialHomeomorph.map_source _ h3
        have h5 : d.symm.restrOpen (Ioo k₁ k₂) isOpen_Ioo (d z) = z := d.left_inv hz
        rwa [h5] at h4
    obtain ⟨g, hg, hr⟩ := exists_isClosedCurve_of_homeomorph e
    refine ⟨fun t => g t, ⟨continuous_subtype_val.comp hg.cont,
      fun t => congrArg Subtype.val (hg.per t),
      fun s hs t ht hst => hg.inj hs ht (Subtype.ext hst)⟩, ?_⟩
    rw [show (fun t => (g t : Y)) = Subtype.val ∘ g from rfl, range_comp, hr, image_univ]
    exact Subtype.range_val
  choose g hg hr using hcomp
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents Y)
  let r : Fin n → Y := fun i => (σ.symm i).exists_rep.choose
  have hrep : ∀ i, (r i : ConnectedComponents Y) = σ.symm i := fun i =>
    (σ.symm i).exists_rep.choose_spec
  refine ⟨n, fun i => g (r i), fun i => hg _, fun i j s t hst => ?_, eq_univ_of_forall fun y => ?_⟩
  · have h1 : g (r i) s ∈ connectedComponent (r i) := hr _ ▸ mem_range_self s
    have h2 : g (r i) s ∈ connectedComponent (r j) := by
      rw [show g (r i) s = g (r j) t from hst, ← hr]; exact mem_range_self t
    refine σ.symm.injective ?_
    rw [← hrep, ← hrep, ConnectedComponents.coe_eq_coe, connectedComponent_eq h1,
      connectedComponent_eq h2]
  · refine mem_iUnion.2 ⟨σ (y : ConnectedComponents Y), ?_⟩
    rw [hr, ← connectedComponent_eq_iff_mem, ← ConnectedComponents.coe_eq_coe, hrep,
      Equiv.symm_apply_apply]

variable {M : Type u} [TopologicalSpace M] {Z K N B : Set M}

/-! ### Annuli -/

/-- **A disjoint annulus.** Let `G` parametrize an annulus disjoint from `N` by the strip of points
`(x, y)` with `0 ≤ y ≤ 1 / 2`, with period `1` in `x`. If `N` has a polygon complex model, then so
does the union of `N` with the annulus, and both boundary circles of the annulus are free. -/
theorem ModelOn.annulus [T2Space M] (h : ModelOn N B) (hN : IsCompact N) (hBN : B ⊆ N)
    (G : ℝ × ℝ → M) (hG : ContinuousOn G (univ ×ˢ Icc 0 (1 / 2)))
    (hper : ∀ x y, G (x + 1, y) = G (x, y))
    (hi : InjOn G (Ico 0 1 ×ˢ Icc 0 (1 / 2))) (hd : Disjoint N (G '' (univ ×ˢ Icc 0 (1 / 2)))) :
    ModelOn (N ∪ G '' (univ ×ˢ Icc 0 (1 / 2))) (B ∪ G '' (univ ×ˢ {0, 1 / 2})) := by
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := exists_brickMap
  have bmem : ∀ z, β z ∈ Brick := fun z => b3 ▸ mem_range_self z
  let q : Disk → ℝ × ℝ := fun z => ((β z).re / 4, (β z).im / 2)
  have hq : Continuous q := ((Complex.continuous_re.comp b1).div_const _).prodMk
    ((Complex.continuous_im.comp b1).div_const _)
  have hqm : ∀ z, q z ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2) := fun z => by
    have h1 := (bmem z).1
    have h2 := (bmem z).2
    exact ⟨⟨by change 0 ≤ (β z).re / 4; linarith [h1.1],
      by change (β z).re / 4 ≤ 1 / 2; linarith [h1.2]⟩,
      by change 0 ≤ (β z).im / 2; linarith [h2.1], by change (β z).im / 2 ≤ 1 / 2; linarith [h2.2]⟩
  have hqs : ∀ p ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2), ∃ z, q z = p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have : (⟨4 * x, 2 * y⟩ : ℂ) ∈ Brick := ⟨⟨by change 0 ≤ 4 * x; linarith [hx.1],
      by change 4 * x ≤ 2; linarith [hx.2]⟩, by change 0 ≤ 2 * y; linarith [hy.1],
      by change 2 * y ≤ 1; linarith [hy.2]⟩
    rw [← b3] at this
    obtain ⟨z, hz⟩ := this
    refine ⟨z, ?_⟩
    simp only [q, hz, Prod.mk.injEq]
    constructor <;> ring
  have hqb : ∀ z : Disk, ‖(z : ℂ)‖ = 1 ↔
      ((q z).1 = 0 ∨ (q z).1 = 1 / 2) ∨ (q z).2 = 0 ∨ (q z).2 = 1 / 2 := by
    intro z
    have e : (((q z).1 = 0 ∨ (q z).1 = 1 / 2) ∨ (q z).2 = 0 ∨ (q z).2 = 1 / 2) ↔
        (((β z).re = 0 ∨ (β z).re = 2) ∨ (β z).im = 0 ∨ (β z).im = 1) := by
      simp only [q]
      constructor
      · rintro ((h | h) | h | h)
        · exact .inl (.inl (by linarith))
        · exact .inl (.inr (by linarith))
        · exact .inr (.inl (by linarith))
        · exact .inr (.inr (by linarith))
      · rintro ((h | h) | h | h)
        · exact .inl (.inl (by linarith))
        · exact .inl (.inr (by linarith))
        · exact .inr (.inl (by linarith))
        · exact .inr (.inr (by linarith))
    rw [e]
    constructor
    · intro hz
      obtain ⟨t, ht, rfl⟩ := exists_circPt 0 hz
      rw [zero_add] at ht
      rw [b4 t (Ico_subset_Icc_self ht)]
      rcases brickLoop_cases (v := 6 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ with
        h | h | h | h
      · exact .inl (.inr h.2.1)
      · exact .inr (.inr h.2.2)
      · exact .inl (.inl h.2.1)
      · exact .inr (.inl h.2.2)
    · have key : ∀ v ∈ Icc (0 : ℝ) 6, brickLoop v = β z → ‖(z : ℂ)‖ = 1 := fun v hv hvz => by
        rw [b5 v hv z hvz.symm]; exact norm_circPt _
      rintro ((h | h) | h | h)
      · obtain ⟨v, hv, hvz⟩ := (brick_left_iff (bmem z)).1 h
        exact key v ⟨by linarith [hv.1], by linarith [hv.2]⟩ hvz
      · obtain ⟨v, hv, hvz⟩ := (brick_right_iff (bmem z)).1 h
        exact key v ⟨by linarith [hv.1], by linarith [hv.2]⟩ hvz
      · obtain ⟨v, hv, hvz⟩ := (brick_bottom_iff (bmem z)).1 h
        exact key v ⟨by linarith [hv.1], by linarith [hv.2]⟩ hvz
      · obtain ⟨v, hv, hvz⟩ := (brick_top_iff (bmem z)).1 h
        exact key v ⟨by linarith [hv.1], by linarith [hv.2]⟩ hvz
  have hqi : Injective q := fun z w hzw => b2 (Complex.ext
    (by have := congrArg Prod.fst hzw; simp only [q] at this; linarith)
    (by have := congrArg Prod.snd hzw; simp only [q] at this; linarith))
  have hGrange : range (G ∘ q) = G '' (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, hqm z, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨z, rfl⟩ := hqs p hp
      exact ⟨z, rfl⟩
  have hsubI : Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ Ico 0 1 ×ˢ Icc 0 (1 / 2) :=
    prod_mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) subset_rfl
  have hχ : Continuous (G ∘ q) := hG.comp_continuous hq fun z => ⟨mem_univ _, (hqm z).2⟩
  have h1 := h.disc hN hBN (G ∘ q) hχ
    (fun z w hzw => hqi (hi (hsubI (hqm z)) (hsubI (hqm w)) hzw))
    (hd.mono_right (hGrange ▸ image_mono (prod_mono (subset_univ _) subset_rfl)))
  -- the second half of the annulus
  have hG1 : ∀ y, G (1, y) = G (0, y) := fun y => by rw [← hper 0 y, zero_add]
  have hN1 : IsCompact (N ∪ range (G ∘ q)) := hN.union (isCompact_range hχ)
  have hnotN : ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) (1 / 2) → G p ∉ N := fun p hp h' =>
    disjoint_left.1 hd h' ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  have hi' : ∀ {x y x' y' : ℝ}, x ∈ Ico (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) (1 / 2) → x' ∈ Ico (0 : ℝ) 1 →
      y' ∈ Icc (0 : ℝ) (1 / 2) → G (x, y) = G (x', y') → x = x' ∧ y = y' :=
    fun hx hy hx' hy' h => Prod.mk.inj (hi ⟨hx, hy⟩ ⟨hx', hy'⟩ h)
  have h01 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hinj' : InjOn G (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ hxy
    rcases hx.2.eq_or_lt with h2 | h2 <;> rcases hx'.2.eq_or_lt with h3 | h3 <;>
      simp only at h2 h3
    · subst h2 h3
      rw [hG1, hG1] at hxy
      exact Prod.ext rfl (hi' h01 hy h01 hy' hxy).2
    · subst h2
      rw [hG1] at hxy
      have h4 : (1 / 2 : ℝ) ≤ x' := hx'.1
      linarith [(hi' h01 hy ⟨by linarith, h3⟩ hy' hxy).1]
    · subst h3
      rw [hG1] at hxy
      have h4 : (1 / 2 : ℝ) ≤ x := hx.1
      linarith [(hi' ⟨by linarith, h2⟩ hy h01 hy' hxy).1]
    · exact hi ⟨⟨by linarith [hx.1], h2⟩, hy⟩ ⟨⟨by linarith [hx'.1], h3⟩, hy'⟩ hxy
  have hiff : ∀ p ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2),
      G p ∈ N ∪ range (G ∘ q) ↔ p.1 = 1 / 2 ∨ p.1 = 1 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [hGrange]
    constructor
    · rintro (h' | ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hxy⟩)
      · exact absurd h' (hnotN _ hy)
      · rcases hx.2.eq_or_lt with h2 | h2
        · exact .inr h2
        · have := hi (hsubI ⟨hx', hy'⟩) ⟨⟨by linarith [hx.1], h2⟩, hy⟩ hxy
          simp only [Prod.mk.injEq] at this
          exact .inl (le_antisymm (this.1 ▸ hx'.2) hx.1)
    · rintro (h' | h') <;> simp only at h' <;> subst h'
      · exact .inr ⟨(1 / 2, y), ⟨⟨by norm_num, le_rfl⟩, hy⟩, rfl⟩
      · exact .inr ⟨(0, y), ⟨⟨le_rfl, by norm_num⟩, hy⟩, (hG1 y).symm⟩
  have hside : ∀ p ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2), p.1 = 1 / 2 ∨ p.1 = 1 →
      G p ∈ B ∪ (G ∘ q) '' {z | ‖(z : ℂ)‖ = 1} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ (h' | h') <;> simp only at h' <;> subst h'
    · obtain ⟨z, hz⟩ := hqs (1 / 2, y) ⟨⟨by norm_num, le_rfl⟩, hy⟩
      exact .inr ⟨z, (hqb z).2 (.inl (.inr (by rw [hz]))), congrArg G hz⟩
    · obtain ⟨z, hz⟩ := hqs (0, y) ⟨⟨le_rfl, by norm_num⟩, hy⟩
      exact .inr ⟨z, (hqb z).2 (.inl (.inl (by rw [hz]))), (congrArg G hz).trans (hG1 y).symm⟩
  have h2 := h1.band hN1 (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) G
    (hG.mono (prod_mono (subset_univ _) subset_rfl)) hinj' hiff hside
  -- a general point of the strip
  have hfrac : ∀ x y : ℝ, G (x, y) = G (Int.fract x, y) := by
    intro x y
    conv_lhs => rw [← Int.fract_add_floor x]
    exact periodic_int (g := fun x => G (x, y)) (fun x => hper x y) _ _
  have hstrip : ∀ s ⊆ Icc (0 : ℝ) (1 / 2), G '' (univ ×ˢ s) =
      G '' (Icc (0 : ℝ) (1 / 2) ×ˢ s) ∪ G '' (Icc (1 / 2 : ℝ) 1 ×ˢ s) := by
    intro s _
    refine subset_antisymm ?_ (union_subset (image_mono (prod_mono (subset_univ _) subset_rfl))
      (image_mono (prod_mono (subset_univ _) subset_rfl)))
    rintro _ ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
    rw [show G (x, y) = _ from hfrac x y]
    rcases le_total (Int.fract x) (1 / 2) with h' | h'
    · exact .inl ⟨(Int.fract x, y), ⟨⟨Int.fract_nonneg x, h'⟩, hy⟩, rfl⟩
    · exact .inr ⟨(Int.fract x, y), ⟨⟨h', (Int.fract_lt_one x).le⟩, hy⟩, rfl⟩
  refine h2.congr ?_ fun x hx => ?_
  · rw [hGrange, union_assoc, ← hstrip _ subset_rfl]
  have hends : ({0, 1 / 2} : Set ℝ) ⊆ Icc 0 (1 / 2) := by
    rintro y (rfl | rfl) <;> constructor <;> norm_num
  constructor
  · rintro (⟨h' | ⟨z, hz, rfl⟩, h''⟩ | h')
    · exact .inl h'
    · refine .inr ⟨q z, ⟨mem_univ _, ?_⟩, rfl⟩
      rcases (hqb z).1 hz with (h3 | h3) | h3
      · refine absurd ⟨(1, (q z).2), ⟨⟨by norm_num, le_rfl⟩, (hqm z).2⟩, ?_⟩ h''
        rw [hG1, ← h3]; rfl
      · exact absurd ⟨q z, ⟨by rw [h3]; exact ⟨le_rfl, by norm_num⟩, (hqm z).2⟩, rfl⟩ h''
      · exact h3
    · exact .inr (image_mono (prod_mono (subset_univ _) subset_rfl) h')
  · rintro (h' | h')
    · refine .inl ⟨.inl h', ?_⟩
      rintro ⟨p, hp, rfl⟩
      exact hnotN p hp.2 (hBN h')
    · rw [hstrip _ hends] at h'
      rcases h' with ⟨p, hp, rfl⟩ | h'
      · by_cases h3 : G p ∈ G '' (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2))
        · obtain ⟨⟨x', y'⟩, hp', hpp⟩ := h3
          refine .inr ⟨(x', y'), ⟨hp'.1, ?_⟩, hpp⟩
          have h4 : p ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2) := ⟨hp.1, hends hp.2⟩
          have h5 : y' = p.2 := by
            rcases (show x' ≤ 1 from hp'.1.2).eq_or_lt with h6 | h6
            · subst h6
              rw [hG1] at hpp
              exact (hi' h01 hp'.2 (hsubI h4).1 (hsubI h4).2 hpp).2
            · have h7 : (1 / 2 : ℝ) ≤ x' := hp'.1.1
              exact (hi' ⟨by linarith, h6⟩ hp'.2 (hsubI h4).1 (hsubI h4).2 hpp).2
          change y' ∈ ({0, 1 / 2} : Set ℝ)
          rw [h5]; exact hp.2
        · obtain ⟨z, hz⟩ := hqs p ⟨hp.1, hends hp.2⟩
          exact .inl ⟨.inr ⟨z, (hqb z).2 (.inr (by rw [hz]; exact hp.2)), congrArg G hz⟩, h3⟩
      · exact .inr h'

/-- **The collar region.** Let `Z` be a compact one-manifold in a Hausdorff space with a collar
`c`. Then the closed half of the collar has a polygon complex model, whose free boundary is formed
by the two ends of the closed half. -/
theorem modelOn_collar [T2Space M] {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y] {c : Y × Ico (0 : ℝ) 1 → M} (hc : Continuous c)
    (hi : Injective c) :
    ModelOn (c '' {p | (p.2 : ℝ) ≤ 1 / 2}) (c '' {p | (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 / 2}) := by
  classical
  obtain ⟨n, g, hg, hgd, hgu⟩ := exists_isClosedCurve_of_chartedSpace Y
  let P : ℝ → Ico (0 : ℝ) 1 := fun y => ⟨max 0 (min y (1 / 2)), le_max_left _ _,
    max_lt one_pos ((min_le_right _ _).trans_lt (by norm_num))⟩
  have hP : Continuous P := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hPv : ∀ y ∈ Icc (0 : ℝ) (1 / 2), (P y : ℝ) = y := fun y hy => by
    simp only [P, min_eq_left hy.2, max_eq_right hy.1]
  let G : Fin n → ℝ × ℝ → M := fun i p => c (g i p.1, P p.2)
  have hGc : ∀ i, Continuous (G i) := fun i =>
    hc.comp (((hg i).cont.comp continuous_fst).prodMk (hP.comp continuous_snd))
  have him : ∀ (i : Fin n) (s : Set ℝ), s ⊆ Icc 0 (1 / 2) →
      G i '' (univ ×ˢ s) = c '' {p | p.1 ∈ range (g i) ∧ (p.2 : ℝ) ∈ s} := by
    intro i s hs
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩
      exact ⟨_, ⟨⟨a, rfl⟩, by change (P b : ℝ) ∈ s; rw [hPv b (hs hb)]; exact hb⟩, rfl⟩
    · rintro ⟨⟨z, t⟩, ⟨⟨a, ha⟩, ht⟩, rfl⟩
      refine ⟨(a, t), ⟨mem_univ _, ht⟩, ?_⟩
      simp only [G]
      rw [ha, show P t = t from Subtype.ext (hPv t (hs ht))]
  have key : ∀ s : Finset (Fin n),
      ModelOn (⋃ i ∈ s, G i '' (univ ×ˢ Icc 0 (1 / 2))) (⋃ i ∈ s, G i '' (univ ×ˢ {0, 1 / 2})) := by
    have hends : ({0, 1 / 2} : Set ℝ) ⊆ Icc 0 (1 / 2) := by
      rintro y (rfl | rfl) <;> constructor <;> norm_num
    have hcomp : ∀ i, IsCompact (G i '' (univ ×ˢ Icc 0 (1 / 2))) := by
      intro i
      have : G i '' (univ ×ˢ Icc 0 (1 / 2)) = G i '' (Icc 0 1 ×ˢ Icc 0 (1 / 2)) := by
        refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
        rintro _ ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩
        refine ⟨(Int.fract a, b), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hb⟩, ?_⟩
        simp only [G, (hg i).fract]
      rw [this]
      exact (isCompact_Icc.prod isCompact_Icc).image (hGc i)
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] using modelOn_empty _
    | insert i s his ih =>
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, union_comm, union_comm (G i '' _)]
      refine ih.annulus (s.finite_toSet.isCompact_biUnion fun i _ => hcomp i)
        (iUnion₂_mono fun i _ => image_mono (prod_mono subset_rfl hends)) (G i)
        (hGc i).continuousOn (fun x y => ?_) ?_ ?_
      · simp only [G, (hg i).per]
      · rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ hab
        have h1 := hi hab
        simp only [Prod.mk.injEq] at h1
        have h2 := congrArg Subtype.val h1.2
        rw [hPv b hb, hPv b' hb'] at h2
        exact Prod.ext ((hg i).inj ha ha' h1.1) h2
      · rw [disjoint_left]
        rintro x hx ⟨⟨a, b⟩, -, rfl⟩
        obtain ⟨j, hj, ⟨a', b'⟩, -, hab⟩ := mem_iUnion₂.1 hx
        have h1 := congrArg Prod.fst (hi hab)
        exact his (hgd j i _ _ h1 ▸ hj)
  have h1 := key Finset.univ
  have hall : ∀ s ⊆ Icc (0 : ℝ) (1 / 2),
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), G i '' (univ ×ˢ s) = c '' {p | (p.2 : ℝ) ∈ s} := by
    intro s hs
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      rw [him i s hs] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p, hp.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hgu ▸ mem_univ p.1 : p.1 ∈ ⋃ i, range (g i))
      exact ⟨i, by rw [him i s hs]; exact ⟨p, ⟨hi, hp⟩, rfl⟩⟩
  rw [hall _ subset_rfl, hall _ (by rintro y (rfl | rfl) <;> constructor <;> norm_num)] at h1
  have e : {p : Y × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ 1 / 2} = {p | (p.2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)} := by
    ext p
    exact ⟨fun hp => ⟨p.2.2.1, hp⟩, fun hp => hp.2⟩
  rw [e]
  exact h1

/-! ### Charts at interior points -/

/-- An interior point of a surface with boundary is the centre of arbitrarily small plane charts
that avoid the boundary. -/
theorem exists_planeChart (h : IsManifoldWithBoundaryOfDim M 1) {x : M}
    (hx : x ∉ manifoldBoundary M 1) {O : Set M} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ φ : ℂ → M, IsOpenEmbedding φ ∧ φ 0 = x ∧ range φ ⊆ O ∧
      Disjoint (manifoldBoundary M 1) (range φ) := by
  obtain ⟨V, D, j, -, hxV, hVO, hD, -, -, hj, hr⟩ :=
    Cech.exists_isOpenEmbedding_compl_manifoldBoundary h x (hO.mem_nhds hxO)
  obtain ⟨⟨s, hs⟩, hsx⟩ : x ∈ range j := hr ▸ ⟨hxV, hx⟩
  obtain ⟨r, hr0, hrD⟩ := Metric.isOpen_iff.1 hD s hs
  let b := OpenPartialHomeomorph.univBall (E := EuclideanSpace ℝ (Fin 2)) s r
  have hb : ∀ v, b v ∈ D := fun v => hrD (by
    rw [← OpenPartialHomeomorph.univBall_target s hr0]
    exact b.map_source (by simp [b]))
  have hbo : IsOpenEmbedding b := b.isOpenEmbedding (by simp [b])
  have hbD : IsOpenEmbedding fun v => (⟨b v, hb v⟩ : D) :=
    .of_comp _ hD.isOpenEmbedding_subtypeVal hbo
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph
  refine ⟨fun z => j ⟨b (e z), hb _⟩, hj.comp (hbD.comp e.isOpenEmbedding), ?_, ?_, ?_⟩
  · have h1 : e 0 = 0 := Complex.orthonormalBasisOneI.repr.map_zero
    have h2 : b 0 = s := OpenPartialHomeomorph.univBall_apply_zero s r
    simp only [h1, h2, hsx]
  · rintro _ ⟨z, rfl⟩
    have : j ⟨b (e z), hb _⟩ ∈ V ∩ (manifoldBoundary M 1)ᶜ := hr ▸ mem_range_self _
    exact hVO this.1
  · rw [disjoint_right]
    rintro _ ⟨z, rfl⟩
    have : j ⟨b (e z), hb _⟩ ∈ V ∩ (manifoldBoundary M 1)ᶜ := hr ▸ mem_range_self _
    exact this.2

/-! ### The theorem -/

variable [T2Space M] [CompactSpace M]

/-- A connected surface that contains a nonempty region around its boundary has a model. -/
theorem Region.hasModel_of_isManifoldWithBoundaryOfDim [PreconnectedSpace M]
    (h : IsManifoldWithBoundaryOfDim M 1) (hN : Region (manifoldBoundary M 1) N)
    (ha : Anchored K N) (hK : IsClosed K) (hKN : K ⊆ interior N) (hne : N.Nonempty) :
    HasModel M (manifoldBoundary M 1) := by
  have hc : IsCompact (interior N)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have hch : ∀ x : ↥((interior N)ᶜ), ∃ φ : ℂ → M, IsOpenEmbedding φ ∧ φ 0 = x ∧ range φ ⊆ Kᶜ ∧
      Disjoint (manifoldBoundary M 1) (range φ) := fun x =>
    exists_planeChart h (fun h' => x.2 (hN.bdry h')) hK.isOpen_compl fun h' => x.2 (hKN h')
  choose φ h1 h2 h3 h4 using hch
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover (fun x => φ x '' Metric.ball 0 1)
    (fun x => (h1 x).isOpenMap _ Metric.isOpen_ball) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, 0, by simp, h2 _⟩
  refine hN.hasModel ha (isClosed_manifoldBoundary h) hne (fun i : T => φ i) (fun i => h1 i)
    (fun i => h4 i) (fun i => disjoint_right.2 fun x hx hxK => h3 i hx hxK) ?_
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ interior N
  · exact .inl (interior_subset hx)
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hT hx)
    exact .inr (mem_iUnion.2 ⟨⟨i, hi⟩, image_mono Metric.ball_subset_closedBall hxi⟩)

omit [CompactSpace M] in
/-- **A disc is a region.** The closed unit disc of a plane chart is a region. -/
theorem region_disc {φ : ℂ → M} (h1 : IsOpenEmbedding φ) :
    Region ∅ (φ '' Metric.closedBall 0 1) := by
  let χ : Disk → M := fun z => φ z
  have hr : range χ = φ '' Metric.closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  have hcl : IsClosed (range χ) := by
    rw [hr]; exact ((isCompact_closedBall (0 : ℂ) 1).image h1.continuous).isClosed
  have hpre : φ ⁻¹' range χ = Metric.closedBall 0 1 := by
    rw [hr, preimage_image_eq _ h1.injective]
  have hint : φ '' Metric.ball 0 1 ⊆ interior (range χ) := by
    rw [hr]
    exact interior_maximal (image_mono Metric.ball_subset_closedBall)
      (h1.isOpenMap _ Metric.isOpen_ball)
  have hfr : ∀ z, φ z ∈ frontier (range χ) ↔ ‖z‖ = 1 := fun z => by
    have := h1.isOpenMap.preimage_frontier_eq_frontier_preimage h1.continuous (range χ)
    rw [hpre, frontier_closedBall _ one_ne_zero] at this
    rw [← mem_preimage, this, mem_sphere_zero_iff_norm]
  have hχ : Continuous χ := h1.continuous.comp continuous_subtype_val
  have hχi : Injective χ := h1.injective.comp Subtype.val_injective
  have hmod := (modelOn_empty (∅ : Set M)).disc isCompact_empty (empty_subset _) χ hχ hχi
    (empty_disjoint _)
  have hR : Region ∅ (range χ) := by
    refine ⟨hcl, ?_, empty_subset _, hmod.congr (empty_union _) fun x hx => ?_⟩
    · rw [hr, ← closure_ball (0 : ℂ) one_ne_zero, closure_ball (0 : ℂ) one_ne_zero, ← hr]
      refine Subset.trans ?_ (closure_mono hint)
      rw [hr, ← closure_ball (0 : ℂ) one_ne_zero]
      exact image_closure_subset_closure_image h1.continuous
    · rw [empty_union, union_empty]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hfr z).2 hz
      · intro hxf
        obtain ⟨z, rfl⟩ := hcl.frontier_subset hxf
        exact ⟨z, (hfr z).1 hxf, rfl⟩
  rwa [hr] at hR

/-- **Compact surfaces with boundary have polygon models.** A compact connected Hausdorff surface
with boundary is homeomorphic to a finite polygon complex, by a homeomorphism that carries the
boundary onto the free sides. -/
theorem hasModel_of_isManifoldWithBoundaryOfDim [ConnectedSpace M]
    (h : IsManifoldWithBoundaryOfDim M 1) : HasModel M (manifoldBoundary M 1) := by
  rcases (manifoldBoundary M 1).eq_empty_or_nonempty with hZ | hZ
  · -- a small disc
    obtain ⟨p⟩ := (inferInstance : Nonempty M)
    obtain ⟨φ, h1, h2, -, -⟩ := exists_planeChart h (x := p) (by simp [hZ]) isOpen_univ (mem_univ _)
    have hR : Region (manifoldBoundary M 1) (φ '' Metric.closedBall 0 1) := hZ ▸ region_disc h1
    have hint : φ '' Metric.ball 0 1 ⊆ interior (φ '' Metric.closedBall 0 1) :=
      interior_maximal (image_mono Metric.ball_subset_closedBall)
        (h1.isOpenMap _ Metric.isOpen_ball)
    have hp : p ∈ φ '' Metric.ball 0 1 := ⟨0, by simp, h2⟩
    refine hR.hasModel_of_isManifoldWithBoundaryOfDim h (K := {p}) (fun x hx => ?_)
      isClosed_singleton (singleton_subset_iff.2 (hint hp)) ⟨p, interior_subset (hint hp)⟩
    refine ⟨_, subset_rfl, ?_, hx, p, interior_subset (hint hp), rfl⟩
    exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ h1.continuous.continuousOn
  · -- half of a collar of the boundary
    have := h.chartedSpace
    have hbd : manifoldBoundary M 1 = (𝓡∂ 2).boundary M := manifoldBoundary_eq_boundary
    have hYc : CompactSpace ((𝓡∂ 2).boundary M) := isCompact_iff_compactSpace.1
      (hbd ▸ (isClosed_manifoldBoundary h).isCompact)
    obtain ⟨c, hco, hc0⟩ :=
      TauCeti.isCollared_iff.1
        (TauCeti.isCollared_subtypeVal_boundary_of_compactSpace (n := 1) (M := M))
    have hmod := modelOn_collar hco.continuous hco.injective
    let N : Set M := c '' {p | (p.2 : ℝ) ≤ 1 / 2}
    let f : (𝓡∂ 2).boundary M → ℝ → (𝓡∂ 2).boundary M × Ico (0 : ℝ) 1 := fun y u =>
      (y, ⟨max 0 (min u (3 / 4)), le_max_left _ _,
        max_lt one_pos ((min_le_right _ _).trans_lt (by norm_num))⟩)
    have hf : ∀ y, Continuous (f y) := fun y => continuous_const.prodMk (by
      refine Continuous.subtype_mk ?_ _
      fun_prop)
    have hfv : ∀ y u, ((f y u).2 : ℝ) = max 0 (min u (3 / 4)) := fun _ _ => rfl
    have hfp : ∀ p : (𝓡∂ 2).boundary M × Ico (0 : ℝ) 1, (p.2 : ℝ) ≤ 1 / 2 → f p.1 p.2 = p := by
      intro p hp
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [hfv, min_eq_left (by linarith), max_eq_right p.2.2.1]
    have hsnd : Continuous fun p : (𝓡∂ 2).boundary M × Ico (0 : ℝ) 1 => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hcl : IsClosed N := by
      have hG : N = c '' ((fun p : (𝓡∂ 2).boundary M × Icc (0 : ℝ) (1 / 2) =>
          (p.1, (⟨p.2, p.2.2.1, p.2.2.2.trans_lt (by norm_num)⟩ : Ico (0 : ℝ) 1))) '' univ) := by
        refine congrArg (image c) (Subset.antisymm (fun p hp => ?_) ?_)
        · exact ⟨(p.1, ⟨p.2, p.2.2.1, hp⟩), mem_univ _, rfl⟩
        · rintro _ ⟨p, -, rfl⟩; exact p.2.2.2
      rw [hG]
      refine ((isCompact_univ.image ?_).image hco.continuous).isClosed
      exact continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    have hpre : c ⁻¹' N = {p | (p.2 : ℝ) ≤ 1 / 2} := preimage_image_eq _ hco.injective
    have hint : c '' {p | (p.2 : ℝ) < 1 / 2} ⊆ interior N :=
      interior_maximal (image_mono fun p (hp : (p.2 : ℝ) < 1 / 2) => hp.le)
        (hco.isOpenMap _ (isOpen_lt hsnd continuous_const))
    have hfr : ∀ p, c p ∈ frontier N ↔ (p.2 : ℝ) = 1 / 2 := by
      intro p
      have h1 := hco.isOpenMap.preimage_frontier_eq_frontier_preimage hco.continuous N
      rw [hpre] at h1
      rw [← mem_preimage, h1]
      refine ⟨fun hp => frontier_le_subset_eq hsnd continuous_const hp, fun hp => ?_⟩
      refine ⟨subset_closure (by exact hp.le), fun hp' => ?_⟩
      have h2 : (p.2 : ℝ) ∈ interior (Iic (1 / 2 : ℝ)) := by
        refine interior_maximal (fun u hu => ?_) (isOpen_interior.preimage (hf p.1))
          (show f p.1 p.2 ∈ interior _ by rw [hfp p hp.le]; exact hp')
        have h3 : ((f p.1 u).2 : ℝ) ≤ 1 / 2 := interior_subset (mem_preimage.1 hu)
        rw [hfv] at h3
        have h4 := (le_max_right _ _).trans h3
        rcases min_le_iff.1 h4 with h5 | h5
        · exact h5
        · norm_num at h5
      rw [interior_Iic, hp] at h2
      exact lt_irrefl _ h2
    have hZc : ∀ p, c p ∈ manifoldBoundary M 1 ↔ (p.2 : ℝ) = 0 := by
      intro p
      constructor
      · intro hp
        rw [hbd] at hp
        have := hco.injective (hc0 ⟨c p, hp⟩)
        rw [← this]
      · intro hp
        have h3 : p = (p.1, ⟨0, by norm_num⟩) := Prod.ext rfl (Subtype.ext hp)
        rw [h3, hc0, hbd]; exact p.1.2
    have hZN : manifoldBoundary M 1 ⊆ interior N := by
      intro x hx
      have hx' := hx
      rw [hbd] at hx
      refine hint ⟨(⟨x, hx⟩, ⟨0, by norm_num⟩), ?_, hc0 ⟨x, hx⟩⟩
      change (0 : ℝ) < 1 / 2; norm_num
    have hR : Region (manifoldBoundary M 1) N := by
      refine ⟨hcl, ?_, hZN, hmod.congr rfl ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        refine closure_mono hint ?_
        have h3 : (p.2 : ℝ) ∈ closure (Iio (1 / 2 : ℝ)) := by rw [closure_Iio]; exact hp
        have h4 := image_closure_subset_closure_image (hco.continuous.comp (hf p.1))
          (mem_image_of_mem _ h3)
        rw [comp_apply, hfp p hp] at h4
        refine closure_mono ?_ h4
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨_, ?_, rfl⟩
        change ((f p.1 u).2 : ℝ) < 1 / 2
        rw [hfv]
        exact max_lt (by norm_num) ((min_le_left _ _).trans_lt hu)
      · rintro _ ⟨p, hp, rfl⟩
        rw [mem_union, hfr, hZc, hco.injective.mem_set_image]
        exact or_comm
    refine hR.hasModel_of_isManifoldWithBoundaryOfDim h (K := manifoldBoundary M 1) ?_
      (isClosed_manifoldBoundary h) hZN (hZ.mono (hZN.trans interior_subset))
    rintro _ ⟨p, hp, rfl⟩
    have hp' : (p.2 : ℝ) ≤ 1 / 2 := hp
    refine ⟨(c ∘ f p.1) '' Icc 0 p.2, ?_,
      isPreconnected_Icc.image _ (hco.continuous.comp (hf p.1)).continuousOn,
      ⟨p.2, ⟨p.2.2.1, le_rfl⟩, by rw [comp_apply, hfp p hp']⟩,
      (c ∘ f p.1) 0, ⟨0, ⟨le_rfl, p.2.2.1⟩, rfl⟩, (hZc _).2 ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨_, ?_, rfl⟩
      change ((f p.1 u).2 : ℝ) ≤ 1 / 2
      rw [hfv]
      exact max_le (by norm_num) ((min_le_left _ _).trans (hu.2.trans hp'))
    · rw [hfv]; norm_num

end TopComb.Surface
