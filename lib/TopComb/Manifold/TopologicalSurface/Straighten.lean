module

public import TopComb.Manifold.TopologicalSurface.Curves

/-!
# Straightening the frontier of a region in a chart

Let `N` be a region of a compact Hausdorff space and `φ` a plane chart. In the chart the frontier of
`N` can be a wild curve. This file encloses `N` in a region whose frontier runs, over the closed
disc of radius `2`, in the sides of the tiles of a brick tiling of small mesh
(`TopComb.Surface.Region.exists_straighten`). Every arc of the frontier is flat in the chart, with
the region on one side of it (`TopComb.Surface.Region.exists_box`). On the other side two short
cuts at the ends of the arc and a path in the sides of the tiles close to the arc bound a disc
with it (`TopComb.Surface.eventually_exists_edgeArc`), which is added to the region.
-/

@[expose] public section

open Set Topology Function Filter

noncomputable section

universe u

namespace TopComb.Surface

/-- The closed rectangle with half-height `η` around the segment `[a, b]` of the real axis. -/
def box (a b η : ℝ) : Set ℂ := Icc (a - η) (b + η) ×ℂ Icc (-η) η

/-- A neighbourhood of a segment of the real axis contains the thin rectangles around it. -/
theorem eventually_box_subset {a b : ℝ} (hab : a ≤ b) {O : Set ℂ} (hO : IsOpen O)
    (h : ∀ x ∈ Icc a b, (⟨x, 0⟩ : ℂ) ∈ O) : ∀ᶠ η in 𝓝[>] (0 : ℝ), box a b η ⊆ O := by
  have hK : IsCompact ((fun x : ℝ => (⟨x, 0⟩ : ℂ)) '' Icc a b) :=
    isCompact_Icc.image (continuous_mkPair.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ε, hε, hεO⟩ := hK.exists_thickening_subset_open hO
    (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 2 by linarith)] with η hη z hz
  refine hεO (Metric.mem_thickening_iff.2 ⟨_, ⟨max a (min z.re b), ⟨le_max_left _ _,
    max_le hab (min_le_right _ _)⟩, rfl⟩, ?_⟩)
  have h1 : |z.re - max a (min z.re b)| ≤ η := by
    have h2 := hz.1.1
    have h3 := hz.1.2
    rw [abs_le]
    rcases le_total z.re b with h4 | h4
    · rw [min_eq_left h4]
      rcases le_total a z.re with h5 | h5
      · rw [max_eq_right h5]; constructor <;> linarith [hη.1]
      · rw [max_eq_left h5]; constructor <;> linarith [hη.1]
    · rw [min_eq_right h4, max_eq_right hab]; constructor <;> linarith [hη.1]
  have h2 : |z.im| ≤ η := abs_le.2 hz.2
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [Complex.sub_re, Complex.sub_im, sub_zero]
  linarith [hη.2]

theorem box_mono {a b η η' : ℝ} (h : η' ≤ η) : box a b η' ⊆ box a b η := fun _ hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-! ### Short cuts in the sides of the tiles -/

/-- **An arc in the sides of the tiles.** Let `E` be a homeomorphism of the plane, `[a, b]` a
segment of the real axis and `η' > 0`. For a tiling of small mesh there is an arc from `(a, 0)` to
`(b, 0)` that runs in the open upper rectangle over the segment, of height `η'`, except for its end
points, and every point of which lies on one of the two vertical sides of the rectangle or is
carried by `E` into the sides of the tiles. -/
theorem eventually_exists_edgeArc (E : ℂ ≃ₜ ℂ) {a b η' : ℝ} (hab : a < b) (hη : 0 < η') :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (γ : ℝ → ℂ) (c d : ℝ), IsArc univ γ c d ∧ γ c = ⟨a, 0⟩ ∧
      γ d = ⟨b, 0⟩ ∧ (∀ t ∈ Ioo c d, (γ t).re ∈ Icc a b ∧ (γ t).im ∈ Ioc 0 η') ∧
      ∀ t ∈ Icc c d, E (γ t) ∈ tileEdges δ ∨ (γ t).re = a ∨ (γ t).re = b := by
  let σ : ℝ → ℂ := fun x => E ⟨x, η' / 2⟩
  have hσ : Continuous σ := E.continuous.comp
    (continuous_mkPair.comp (continuous_id.prodMk continuous_const))
  have hab' : a - 1 ≤ b + 1 := by linarith
  have hW : IsOpen (E '' (univ ×ℂ Ioo 0 η')) :=
    E.isOpenMap _ (isOpen_univ.reProdIm isOpen_Ioo)
  obtain ⟨ε, hε, hεW⟩ := (isCompact_Icc.image hσ).exists_thickening_subset_open hW
    (show σ '' Icc (a - 1) (b + 1) ⊆ _ by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨_, ⟨mem_univ _, by change 0 < η' / 2; linarith, by change η' / 2 < η'; linarith⟩, rfl⟩)
  obtain ⟨ε₁, hε₁, hW₁⟩ := Metric.isOpen_iff.1
    (E.isOpenMap _ (isOpen_Iio.preimage Complex.continuous_re : IsOpen {z : ℂ | z.re < a}))
    (σ (a - 1)) ⟨_, by change a - 1 < a; linarith, rfl⟩
  obtain ⟨ε₂, hε₂, hW₂⟩ := Metric.isOpen_iff.1
    (E.isOpenMap _ (isOpen_Ioi.preimage Complex.continuous_re : IsOpen {z : ℂ | b < z.re}))
    (σ (b + 1)) ⟨_, by change b < b + 1; linarith, rfl⟩
  have hm : 0 < min ε (min ε₁ ε₂) := lt_min hε (lt_min hε₁ hε₂)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min ε (min ε₁ ε₂) / 3 by linarith)] with δ hδ'
  obtain ⟨hδ, hδm⟩ := hδ'
  have hδ3 : 3 * δ < min ε (min ε₁ ε₂) := by linarith
  have k1 : 3 * δ < ε := hδ3.trans_le (min_le_left _ _)
  have k2 : 3 * δ < ε₁ := hδ3.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : 3 * δ < ε₂ := hδ3.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨p, hp⟩ := exists_mem_tile δ (σ (a - 1))
  obtain ⟨q, hq⟩ := exists_mem_tile δ (σ (b + 1))
  obtain ⟨z, hz, hz'⟩ := exists_mem_tileEdges hδ p
  obtain ⟨w, hw, hw'⟩ := exists_mem_tileEdges hδ q
  have hpath := exists_edgePath hδ hab' hσ.continuousOn hp hq hz hz' hw hw'
  have hza : (E.symm z).re < a := by
    obtain ⟨y, hy, hyz⟩ := hW₁ (Metric.mem_ball.2 ((dist_le_of_mem_tile hδ hz hp).trans_lt k2))
    rw [← hyz, E.symm_apply_apply]; exact hy
  have hwb : b < (E.symm w).re := by
    obtain ⟨y, hy, hyz⟩ := hW₂ (Metric.mem_ball.2 ((dist_le_of_mem_tile hδ hw hq).trans_lt k3))
    rw [← hyz, E.symm_apply_apply]; exact hy
  have hpath' : ArcJoined {y : ℂ | y.im ∈ Ioo 0 η' ∧ E y ∈ tileEdges δ} (E.symm z) (E.symm w) := by
    refine hpath.map E.symm.continuous.continuousOn E.symm.injective.injOn ?_
    rintro y ⟨hy, r, hyr, t, ht, htr⟩
    have : y ∈ Metric.thickening ε (σ '' Icc (a - 1) (b + 1)) :=
      Metric.mem_thickening_iff.2 ⟨σ t, ⟨t, ht, rfl⟩,
        (dist_le_of_mem_tile hδ hyr htr).trans_lt k1⟩
    obtain ⟨x, hx, hxy⟩ := hεW this
    refine ⟨?_, by rwa [E.apply_symm_apply]⟩
    rw [← hxy, E.symm_apply_apply]; exact hx.2
  obtain ⟨k, c, d, hk, hkc, hkd⟩ := hpath'.exists_isArc fun h => by
    rw [h] at hza; linarith
  obtain ⟨s, t, hcs, hst, htd, hsa, htb, hu⟩ := exists_trim hk.lt.le hk.cont
    (isClosed_Iic.preimage Complex.continuous_re : IsClosed {z : ℂ | z.re ≤ a})
    (isClosed_Ici.preimage Complex.continuous_re : IsClosed {z : ℂ | b ≤ z.re})
    (disjoint_left.2 fun x hx hx' => by
      have h1 : x.re ≤ a := hx
      have h2 : b ≤ x.re := hx'
      linarith)
    (by rw [hkc]; exact hza.le) (by rw [hkd]; exact hwb.le)
  have hk' := hk.sub hcs hst htd
  have hu' : ∀ u ∈ Ioo s t, a < (k u).re ∧ (k u).re < b := fun u hu₁ =>
    ⟨not_le.1 (hu u hu₁).1, not_le.1 (hu u hu₁).2⟩
  -- by continuity the end points of the piece lie over the end points of the segment
  have hre : ∀ u ∈ Icc s t, (k u).re ∈ Icc a b := by
    intro u hu₁
    have hcont : ContinuousOn (fun u => (k u).re) (closure (Ioo s t)) := by
      rw [closure_Ioo hst.ne]; exact Complex.continuous_re.comp_continuousOn hk'.cont
    have h1 := hcont.image_closure ⟨u, by rwa [closure_Ioo hst.ne], rfl⟩
    refine closure_minimal ?_ isClosed_Icc h1
    rintro _ ⟨v, hv, rfl⟩; exact ⟨(hu' v hv).1.le, (hu' v hv).2.le⟩
  have hs : (k s).re = a := le_antisymm hsa (hre s ⟨le_rfl, hst.le⟩).1
  have ht : (k t).re = b := le_antisymm (hre t ⟨hst.le, le_rfl⟩).2 htb
  let X : Set ℂ := {z | (z = ⟨a, 0⟩ ∨ z = ⟨b, 0⟩ ∨ z.re ∈ Icc a b ∧ z.im ∈ Ioc 0 η') ∧
    (E z ∈ tileEdges δ ∨ z.re = a ∨ z.re = b)}
  have hvert : ∀ (x : ℝ), (x = a ∨ x = b) → ∀ y : ℂ, y.re = x → y.im ∈ Ioo 0 η' →
      ArcJoined X ⟨x, 0⟩ y := by
    intro x hx y hy hy'
    refine arcJoined_of_segment ?_
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    have e1 : ((⟨x, 0⟩ : ℂ) + θ • (y - ⟨x, 0⟩)).re = x := by simp [hy]
    have e2 : ((⟨x, 0⟩ : ℂ) + θ • (y - ⟨x, 0⟩)).im = θ * y.im := by simp
    refine ⟨?_, ?_⟩
    · rcases hθ.1.eq_or_lt with rfl | h0
      · rcases hx with rfl | rfl <;> simp
      · refine .inr (.inr ⟨?_, ?_⟩)
        · rw [e1]; rcases hx with rfl | rfl
          exacts [⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩]
        · rw [e2]; constructor
          · exact mul_pos h0 hy'.1
          · nlinarith [hθ.2, hy'.1, hy'.2]
    · rw [e1]; exact .inr hx
  have hmid : ArcJoined X (k s) (k t) := by
    refine (IsArc.arcJoined (S := X) ⟨hst, hk'.cont, hk'.inj, fun u hu₁ => ?_⟩)
    have := hk'.mem hu₁
    exact ⟨.inr (.inr ⟨hre u hu₁, this.1.1, this.1.2.le⟩), .inl this.2⟩
  have hall : ArcJoined X ⟨a, 0⟩ ⟨b, 0⟩ :=
    ((hvert a (.inl rfl) (k s) hs (hk'.mem ⟨le_rfl, hst.le⟩).1).trans hmid).trans
      (hvert b (.inr rfl) (k t) ht (hk'.mem ⟨hst.le, le_rfl⟩).1).symm
  obtain ⟨γ, c', d', hγ, hγc, hγd⟩ := hall.exists_isArc fun h => hab.ne (congrArg Complex.re h)
  refine ⟨γ, c', d', hγ.mono (subset_univ _), hγc, hγd, fun u hu₁ => ?_, fun u hu₁ => ?_⟩
  · have hm := Ioo_subset_Icc_self hu₁
    rcases (hγ.mem hm).1 with h' | h' | h'
    · rw [← hγc] at h'
      exact absurd (hγ.inj hm ⟨le_rfl, hγ.lt.le⟩ h') hu₁.1.ne'
    · rw [← hγd] at h'
      exact absurd (hγ.inj hm ⟨hγ.lt.le, le_rfl⟩ h') hu₁.2.ne
    · exact h'
  · exact (hγ.mem hu₁).2

/-! ### The frontier is flat -/

variable {M : Type u} [TopologicalSpace M] {Z K N : Set M} {φ : ℂ → M}

/-- **Flatness of the frontier.** Let `g` be an arc of the frontier of the region `N` in a plane
chart, parametrized by `[a', b']` and open in the frontier, and let `a' < a < b < b'`. After a
homeomorphism `E` of the plane the arc runs along the real axis with its own parameter over
`[a, b]`, and in thin rectangles around `[a, b]` the region is the lower half-plane. -/
theorem Region.exists_box [T2Space M] (h : Region Z N) (hφ : IsOpenEmbedding φ) {g : ℝ → M}
    {a' a b b' : ℝ} (hg : IsArc (range φ) g a' b') (h1 : a' < a) (h2 : a < b) (h3 : b < b')
    (hfr : g '' Icc a' b' ⊆ frontier N) (hcl : IsClosed (frontier N \ g '' Ioo a' b')) :
    ∃ E : ℂ ≃ₜ ℂ, (∀ x ∈ Icc a b, φ (E ⟨x, 0⟩) = g x) ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ z ∈ box a b η, φ (E z) ∈ N ↔ z.im ≤ 0 := by
  let f : ℝ → ℂ := fun t => invFun φ (g t)
  have hfg : ∀ t ∈ Icc a' b', φ (f t) = g t := fun t ht => invFun_eq (hg.mem ht)
  have hf : IsArc univ f a' b' := by
    refine ⟨hg.lt, ?_, fun s hs t ht hst => hg.inj hs ht ?_, mapsTo_univ _ _⟩
    · rw [hφ.isEmbedding.isInducing.continuousOn_iff]
      exact hg.cont.congr hfg
    · rw [← hfg s hs, ← hfg t ht, hst]
  obtain ⟨E₀, a₂, b₂, k1, k2, k3, k4, hE₀⟩ := exists_homeomorph_arc hf h1 h2 h3
  have hψ : IsOpenEmbedding (φ ∘ E₀) := hφ.comp E₀.isOpenEmbedding
  have hψg : ∀ x ∈ Icc a₂ b₂, (φ ∘ E₀) ⟨x, 0⟩ = g x := fun x hx => by
    rw [comp_apply, hE₀ x hx, hfg x ⟨k1.trans hx.1, hx.2.trans k4⟩]
  -- the rest of the frontier
  let F : Set M := frontier N \ g '' Ioo a' b' ∪ (g '' Icc a' a₂ ∪ g '' Icc b₂ b')
  have hF : IsClosed F := by
    refine hcl.union (IsClosed.union ?_ ?_)
    · exact (isCompact_Icc.image_of_continuousOn (hg.cont.mono (Icc_subset_Icc le_rfl
        (by linarith)))).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (hg.cont.mono (Icc_subset_Icc (by linarith)
        le_rfl))).isClosed
  have hFO : ∀ x ∈ frontier N, x ∉ F → ∃ t ∈ Ioo a₂ b₂, x = g t := by
    intro x hx hxF
    have h4 : x ∈ g '' Ioo a' b' := by_contra fun h' => hxF (.inl ⟨hx, h'⟩)
    obtain ⟨t, ht, rfl⟩ := h4
    refine ⟨t, ⟨not_le.1 fun h' => hxF (.inr (.inl ⟨t, ⟨ht.1.le, h'⟩, rfl⟩)),
      not_le.1 fun h' => hxF (.inr (.inr ⟨t, ⟨h', ht.2.le⟩, rfl⟩))⟩, rfl⟩
  have hO : IsOpen ((φ ∘ E₀) ⁻¹' Fᶜ ∩ (Ioo a₂ b₂ ×ℂ univ)) :=
    (hF.isOpen_compl.preimage hψ.continuous).inter (isOpen_Ioo.reProdIm isOpen_univ)
  have hseg : ∀ x ∈ Icc a b, (⟨x, 0⟩ : ℂ) ∈ (φ ∘ E₀) ⁻¹' Fᶜ ∩ (Ioo a₂ b₂ ×ℂ univ) := by
    intro x hx
    refine ⟨?_, ⟨k2.trans_le hx.1, hx.2.trans_lt k3⟩, mem_univ _⟩
    have hx' : x ∈ Icc a' b' := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [mem_preimage, hψg x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    rintro (h' | ⟨t, ht, htx⟩ | ⟨t, ht, htx⟩)
    · exact h'.2 ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    · have := hg.inj ⟨ht.1, by linarith [ht.2]⟩ hx' htx
      linarith [ht.2, hx.1]
    · have := hg.inj ⟨by linarith [ht.1], ht.2⟩ hx' htx
      linarith [ht.1, hx.2]
  obtain ⟨η₁, hη₁, hη₁0⟩ := ((eventually_box_subset h2.le hO hseg).and
    self_mem_nhdsWithin).exists
  have hη₁0 : 0 < η₁ := hη₁0
  have hfront : ∀ z ∈ box a b η₁, (φ ∘ E₀) z ∈ frontier N ↔ z.im = 0 := by
    intro z hz
    obtain ⟨hzF, hzr, -⟩ := hη₁ hz
    constructor
    · intro hzf
      obtain ⟨t, ht, htz⟩ := hFO _ hzf hzF
      rw [← hψg t (Ioo_subset_Icc_self ht)] at htz
      rw [hψ.injective htz]
    · intro h0
      have : z = ⟨z.re, 0⟩ := Complex.ext rfl h0
      rw [this, hψg _ (Ioo_subset_Icc_self hzr)]
      exact hfr ⟨_, ⟨by linarith [hzr.1], by linarith [hzr.2]⟩, rfl⟩
  -- the two halves of the rectangle
  have half : ∀ l r : ℝ, (∀ y ∈ Ioo l r, y ∈ Icc (-η₁) η₁ ∧ y ≠ 0) →
      (∀ z ∈ Ioo (a - η₁) (b + η₁) ×ℂ Ioo l r, (φ ∘ E₀) z ∈ interior N) ∨
        ∀ z ∈ Ioo (a - η₁) (b + η₁) ×ℂ Ioo l r, (φ ∘ E₀) z ∉ N := by
    intro l r hlr
    have hpre : IsPreconnected (Ioo (a - η₁) (b + η₁) ×ℂ Ioo l r) :=
      (((convex_Ioo (a - η₁) (b + η₁)).linear_preimage Complex.reCLM.toLinearMap).inter
        ((convex_Ioo l r).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected
    rcases (hpre.image _ hψ.continuous.continuousOn).subset_interior_or_disjoint h.closed (by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzf
      exact (hlr _ hz.2).2 ((hfront z ⟨Ioo_subset_Icc_self hz.1, (hlr _ hz.2).1⟩).1 hzf)) with
      h' | h'
    · exact .inl fun z hz => h' ⟨z, hz, rfl⟩
    · exact .inr fun z hz hzN => disjoint_left.1 h' ⟨z, hz, rfl⟩ hzN
  have hup := half 0 η₁ fun y hy => ⟨⟨by linarith [hy.1], hy.2.le⟩, hy.1.ne'⟩
  have hlo := half (-η₁) 0 fun y hy => ⟨⟨hy.1.le, by linarith [hy.2]⟩, hy.2.ne⟩
  have hc0 : (⟨a, 0⟩ : ℂ) ∈ Ioo (a - η₁) (b + η₁) ×ℂ Ioo (-η₁) η₁ :=
    ⟨⟨by change a - η₁ < a; linarith, by change a < b + η₁; linarith⟩,
      by change -η₁ < 0; linarith, hη₁0⟩
  have hbo : IsOpen (Ioo (a - η₁) (b + η₁) ×ℂ Ioo (-η₁) η₁) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hzero : ∀ z ∈ Ioo (a - η₁) (b + η₁) ×ℂ Ioo (-η₁) η₁, z.im = 0 →
      (φ ∘ E₀) z ∈ frontier N := fun z hz h0 =>
    (hfront z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩).2 h0
  -- exactly one half lies in the region
  have hcases : (∀ z ∈ Ioo (a - η₁) (b + η₁) ×ℂ Ioo (-η₁) η₁, (φ ∘ E₀) z ∈ N ↔ z.im ≤ 0) ∨
      ∀ z ∈ Ioo (a - η₁) (b + η₁) ×ℂ Ioo (-η₁) η₁, (φ ∘ E₀) z ∈ N ↔ 0 ≤ z.im := by
    rcases hup with hup | hup <;> rcases hlo with hlo | hlo
    · refine absurd ?_ (hzero _ hc0 rfl).2
      rw [mem_interior_iff_mem_nhds, ← hψ.map_nhds_eq, mem_map]
      filter_upwards [hbo.mem_nhds hc0] with w hw
      rcases lt_trichotomy w.im 0 with h' | h' | h'
      · have := hlo w ⟨hw.1, hw.2.1, h'⟩
        exact (interior_subset this : (φ ∘ E₀) w ∈ N)
      · exact h.closed.frontier_subset (hzero w hw h')
      · have := hup w ⟨hw.1, h', hw.2.2⟩
        exact (interior_subset this : (φ ∘ E₀) w ∈ N)
    · right
      intro z hz
      refine ⟨fun hzN => not_lt.1 fun h' => hlo z ⟨hz.1, hz.2.1, h'⟩ hzN, fun h' => ?_⟩
      rcases h'.eq_or_lt with h' | h'
      · exact h.closed.frontier_subset (hzero z hz h'.symm)
      · exact interior_subset (hup z ⟨hz.1, h', hz.2.2⟩)
    · left
      intro z hz
      refine ⟨fun hzN => not_lt.1 fun h' => hup z ⟨hz.1, h', hz.2.2⟩ hzN, fun h' => ?_⟩
      rcases h'.eq_or_lt with h' | h'
      · exact h.closed.frontier_subset (hzero z hz h')
      · exact interior_subset (hlo z ⟨hz.1, hz.2.1, h'⟩)
    · exfalso
      have h5 : ∃ᶠ w in 𝓝 (⟨a, 0⟩ : ℂ), (φ ∘ E₀) w ∈ interior N := by
        have h6 : ∃ᶠ x in 𝓝 ((φ ∘ E₀) ⟨a, 0⟩), x ∈ interior N := mem_closure_iff_frequently.1
          (h.regular (h.closed.frontier_subset (hzero _ hc0 rfl)))
        rwa [← hψ.map_nhds_eq, frequently_map] at h6
      obtain ⟨w, hwN, hw⟩ := (h5.and_eventually (hbo.mem_nhds hc0)).exists
      rcases lt_trichotomy w.im 0 with h' | h' | h'
      · exact hlo w ⟨hw.1, hw.2.1, h'⟩ (interior_subset hwN)
      · exact (hzero w hw h').2 hwN
      · exact hup w ⟨hw.1, h', hw.2.2⟩ (interior_subset hwN)
  have hsub : ∀ η, 0 < η → η < η₁ → box a b η ⊆ Ioo (a - η₁) (b + η₁) ×ℂ Ioo (-η₁) η₁ :=
    fun η _ hη z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
      by linarith [hz.2.2]⟩
  rcases hcases with hc | hc
  · refine ⟨E₀, fun x hx => hψg x ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hη₁0] with η hη z hz
    exact hc z (hsub η hη.1 hη.2 hz)
  · have hconj : ∀ x : ℝ, Complex.conjLIE.toHomeomorph (⟨x, 0⟩ : ℂ) = ⟨x, 0⟩ := fun x => by
      change (starRingEnd ℂ) _ = _
      apply Complex.ext <;> simp
    refine ⟨Complex.conjLIE.toHomeomorph.trans E₀, fun x hx => ?_, ?_⟩
    · change (φ ∘ E₀) (Complex.conjLIE.toHomeomorph ⟨x, 0⟩) = _
      rw [hconj]; exact hψg x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · filter_upwards [Ioo_mem_nhdsGT hη₁0] with η hη z hz
      have e : ((starRingEnd ℂ) z).im = -z.im := Complex.conj_im z
      have hz' : (starRingEnd ℂ) z ∈ box a b η := by
        refine ⟨show ((starRingEnd ℂ) z).re ∈ Icc (a - η) (b + η) by
          rw [Complex.conj_re]; exact hz.1, show ((starRingEnd ℂ) z).im ∈ Icc (-η) η from ?_⟩
        rw [e]; exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩
      have := hc _ (hsub η hη.1 hη.2 hz')
      rw [e] at this
      exact this.trans neg_nonneg

/-! ### Adding the discs along all arcs -/

variable [T2Space M] [CompactSpace M]

/-- Adding discs along finitely many pieces of the frontier with disjoint rectangles around
them. -/
theorem Region.addBoxes (h : Region Z N) (ha : Anchored K N) (hφ : IsOpenEmbedding φ)
    (hZ : Disjoint Z (range φ)) {ι : Type*} (E : ι → ℂ ≃ₜ ℂ) {a b c d : ι → ℝ} {η η' : ℝ}
    (hη : 0 < η') (hη' : η' < η) (hab : ∀ i, a i < b i)
    (hN : ∀ i, ∀ z ∈ box (a i) (b i) η, φ (E i z) ∈ N ↔ z.im ≤ 0)
    (hdis : ∀ i j, i ≠ j → Disjoint (E i '' box (a i) (b i) η) (E j '' box (a j) (b j) η))
    {γ : ι → ℝ → ℂ} (hγ : ∀ i, IsArc univ (γ i) (c i) (d i)) (hγc : ∀ i, γ i (c i) = ⟨a i, 0⟩)
    (hγd : ∀ i, γ i (d i) = ⟨b i, 0⟩)
    (hγi : ∀ i, ∀ t ∈ Ioo (c i) (d i), (γ i t).re ∈ Icc (a i) (b i) ∧ (γ i t).im ∈ Ioc 0 η')
    (s : Finset ι) : ∃ N', N ⊆ N' ∧ N' ⊆ N ∪ range φ ∧ Region Z N' ∧ Anchored K N' ∧
      (∀ i ∉ s, ∀ z ∈ box (a i) (b i) η, φ (E i z) ∈ N' ↔ z.im ≤ 0) ∧
      ∀ x ∈ frontier N', (x ∈ frontier N ∧
          ∀ i ∈ s, x ∉ (φ ∘ E i) '' {z | z.re ∈ Ioo (a i) (b i) ∧ z.im = 0}) ∨
        ∃ i ∈ s, ∃ t ∈ Icc (c i) (d i), x = φ (E i (γ i t)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨N, subset_rfl, subset_union_left, h, ha, fun i _ => hN i,
      fun x hx => .inl ⟨hx, by simp⟩⟩
  | insert i s his ih =>
    obtain ⟨N₁, n1, n1', n2, n3, n4, n5⟩ := ih
    have hψ : IsOpenEmbedding (φ ∘ E i) := hφ.comp (E i).isOpenEmbedding
    obtain ⟨P, p1, p2, p3, p4, p5⟩ := n2.addBox hψ (hZ.mono_right (range_comp_subset_range _ _))
      (hab i) hη hη' (fun z hz hz' => n4 i his z ⟨hz, hz'⟩) (hγ i) (hγc i) (hγd i) (hγi i)
    have hPbox : P ⊆ φ '' (E i '' box (a i) (b i) η) := by
      refine p1.trans ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
        by linarith [hz.2.2]⟩, rfl⟩, rfl⟩
    refine ⟨N₁ ∪ P, n1.trans subset_union_left, union_subset n1'
      ((hPbox.trans (image_subset_range _ _)).trans subset_union_right), p2, n3.union p3 p4,
      fun j hj z hz => ?_,
      fun x hx => ?_⟩
    · rw [Finset.mem_insert, not_or] at hj
      rw [← n4 j hj.2 z hz]
      refine ⟨fun h' => h'.resolve_right fun hP => ?_, .inl⟩
      obtain ⟨w, hw, hwz⟩ := hPbox hP
      rw [hφ.injective hwz] at hw
      exact disjoint_left.1 (hdis i j (Ne.symm hj.1)) hw ⟨z, hz, rfl⟩
    · rcases p5 hx with ⟨h1, h2⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      · rcases n5 x h1 with ⟨h3, h4⟩ | ⟨j, hj, t, ht, rfl⟩
        · refine .inl ⟨h3, fun j hj => ?_⟩
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact h2
          · exact h4 j hj
        · exact .inr ⟨j, Finset.mem_insert_of_mem hj, t, ht, rfl⟩
      · exact .inr ⟨i, Finset.mem_insert_self _ _, t, ht, rfl⟩

/-- **Straightening the frontier.** Let `N` be a region every point of which is joined to `K` inside
`N`, and let `φ` be a plane chart off `Z` and `K`. For every `δ₀ > 0` there are `δ < δ₀` and a
region containing `N`, with the same property, whose frontier runs in the sides of the tiles
of mesh `δ` over the closed disc of radius `2`. -/
theorem Region.exists_straighten (h : Region Z N) (ha : Anchored K N) (hZc : IsClosed Z)
    (hφ : IsOpenEmbedding φ) (hZ : Disjoint Z (range φ)) (hK : Disjoint K (range φ)) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) : ∃ (N' : Set M) (δ : ℝ), 0 < δ ∧ δ < δ₀ ∧ N ⊆ N' ∧
      N' ⊆ N ∪ range φ ∧ Region Z N' ∧ Anchored K N' ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 2, φ z ∈ frontier N' → z ∈ tileEdges δ := by
  classical
  obtain ⟨n, g, s, hg, hgd, hs⟩ := h.exists_curves hZc
  obtain ⟨N₁, s₁, hN₁, hN₁', h₁, ha₁, hs₁, hnot⟩ := h.exists_fill hφ hZ hK hg hgd s ha hs
  have hDc : IsClosed (φ '' Metric.closedBall 0 2) :=
    ((isCompact_closedBall (0 : ℂ) 2).image hφ.continuous).isClosed
  -- the arcs of all curves
  choose m a' a b b' e1 e2 e3 e4 e5 e6 using fun i : s₁ => (hg i).exists_arcs hφ.isOpen_range hDc
    (image_subset_range _ _) (hnot i i.2)
  let ι : Type := Σ i : s₁, Fin (m i)
  have hsub : ∀ i : s₁, range (g i) ⊆ frontier N₁ := fun i => by
    rw [hs₁]; exact subset_biUnion_of_mem (u := fun i => range (g i)) (Finset.mem_coe.2 i.2)
  have hcl : ∀ i : ι, IsClosed (frontier N₁ \ g i.1 '' Ioo (a' i.1 i.2) (b' i.1 i.2)) := by
    intro i
    have : frontier N₁ \ g i.1 '' Ioo (a' i.1 i.2) (b' i.1 i.2) =
        (range (g i.1) \ g i.1 '' Ioo (a' i.1 i.2) (b' i.1 i.2)) ∪
          ⋃ j ∈ s₁.erase i.1, range (g j) := by
      rw [← biUnion_range_sdiff hgd, ← hs₁]
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        by_cases hxi : x ∈ range (g i.1)
        · exact .inl ⟨hxi, hx'⟩
        · exact .inr ⟨hx, hxi⟩
      · rintro (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
        · exact ⟨hsub i.1 hx, hx'⟩
        · exact ⟨hx, fun h' => hx' (image_subset_range _ _ h')⟩
    rw [this]
    exact (e6 i.1 i.2).union (isClosed_biUnion_range hg _)
  choose E hE hEη using fun i : ι => h₁.exists_box hφ (e2 i.1 i.2) (e1 i.1 i.2).1
    (e1 i.1 i.2).2.1 (e1 i.1 i.2).2.2 ((image_subset_range _ _).trans (hsub i.1)) (hcl i)
  let A : ι → ℝ := fun i => a i.1 i.2
  let B : ι → ℝ := fun i => b i.1 i.2
  have hAB : ∀ i, A i < B i := fun i => (e1 i.1 i.2).2.1
  let J : ι → Set ℂ := fun i => (fun x : ℝ => E i ⟨x, 0⟩) '' Icc (A i) (B i)
  have hJc : ∀ i, IsCompact (J i) := fun i => isCompact_Icc.image ((E i).continuous.comp
    (continuous_mkPair.comp (continuous_id.prodMk continuous_const)))
  have hJd : ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
    intro i j hij
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 : g i.1 x = g j.1 y := by
      rw [← hE i x hx, ← hE j y hy]; exact congrArg φ hxy.symm
    obtain ⟨i₁, i₂⟩ := i
    obtain ⟨j₁, j₂⟩ := j
    have h2 : i₁ = j₁ := Subtype.ext (hgd _ _ _ _ h1)
    subst h2
    have h3 : i₂ ≠ j₂ := fun h => hij (by rw [h])
    refine disjoint_left.1 (e3 i₁ i₂ j₂ h3) ⟨x, ⟨?_, ?_⟩, rfl⟩ ⟨y, ⟨?_, ?_⟩, h1.symm⟩
    · exact (e1 i₁ i₂).1.le.trans hx.1
    · exact hx.2.trans (e1 i₁ i₂).2.2.le
    · exact (e1 i₁ j₂).1.le.trans hy.1
    · exact hy.2.trans (e1 i₁ j₂).2.2.le
  -- a common height of the rectangles
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ i, ∀ z ∈ box (A i) (B i) η, φ (E i z) ∈ N₁ ↔ z.im ≤ 0) ∧
      (∀ i j, i ≠ j → Disjoint (E i '' box (A i) (B i) η) (E j '' box (A j) (B j) η)) ∧
      ∀ i, ∀ y ∈ Icc 0 η, E i ⟨A i, y⟩ ∉ Metric.closedBall 0 2 ∧
        E i ⟨B i, y⟩ ∉ Metric.closedBall 0 2 := by
    refine (eventually_all.2 hEη).and ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      (eventually_all.2 fun i => ?_))
    · by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      obtain ⟨U, V, hU, hV, hUi, hVj, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hJc i) (hJc j) (hJd i j hij)
      filter_upwards [eventually_box_subset (hAB i).le (hU.preimage (E i).continuous)
          fun x hx => hUi ⟨x, hx, rfl⟩,
        eventually_box_subset (hAB j).le (hV.preimage (E j).continuous)
          fun x hx => hVj ⟨x, hx, rfl⟩] with η h1 h2 _
      exact hUV.mono (image_subset_iff.2 h1) (image_subset_iff.2 h2)
    · have key : ∀ x ∈ Icc (A i) (B i), g i.1 x ∉ φ '' Metric.closedBall 0 2 →
          ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y ∈ Icc 0 η, E i ⟨x, y⟩ ∉ Metric.closedBall (0 : ℂ) 2 := by
        intro x hx hx'
        have hO : IsOpen (E i ⁻¹' (Metric.closedBall 0 2)ᶜ) :=
          Metric.isClosed_closedBall.isOpen_compl.preimage (E i).continuous
        filter_upwards [eventually_box_subset (le_refl x) hO (fun y hy hy' => by
          obtain rfl : y = x := le_antisymm hy.2 hy.1
          exact hx' ⟨_, hy', hE i y hx⟩), self_mem_nhdsWithin] with η hη hη0 y hy
        have hη0 : 0 < η := hη0
        exact hη (show (⟨x, y⟩ : ℂ) ∈ box x x η from ⟨⟨by change x - η ≤ x; linarith,
          by change x ≤ x + η; linarith⟩, by change -η ≤ y; linarith [hy.1], hy.2⟩)
      filter_upwards [key (A i) ⟨le_rfl, (hAB i).le⟩ (e5 i.1 i.2).1,
        key (B i) ⟨(hAB i).le, le_rfl⟩ (e5 i.1 i.2).2] with η h1 h2 y hy
      exact ⟨h1 y hy, h2 y hy⟩
  obtain ⟨η, ⟨hη1, hη2, hη3⟩, hη0⟩ := (hη.and self_mem_nhdsWithin).exists
  have hη0 : 0 < η := hη0
  -- a common mesh of the tilings
  obtain ⟨δ, hδ, hδ'⟩ := ((eventually_all.2 fun i => eventually_exists_edgeArc (E i) (hAB i)
    (show 0 < η / 2 by linarith)).and (Ioo_mem_nhdsGT hδ₀)).exists
  choose γ c d hγ hγc hγd hγi hγe using hδ
  obtain ⟨N₂, k1, k1', k2, k3, -, k5⟩ := h₁.addBoxes ha₁ hφ hZ E (show 0 < η / 2 by linarith)
    (show η / 2 < η by linarith) hAB hη1 hη2 hγ hγc hγd hγi (Finset.univ : Finset ι)
  refine ⟨N₂, δ, hδ'.1, hδ'.2, hN₁.trans k1,
    k1'.trans (union_subset hN₁' subset_union_right), k2, k3, fun z hz hzf => ?_⟩
  rcases k5 _ hzf with ⟨h1, h2⟩ | ⟨i, -, t, ht, hzt⟩
  · exfalso
    have h3 := h1
    rw [hs₁] at h3
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h3
    obtain ⟨j, x, hx, hxz⟩ := mem_iUnion.1 (e4 ⟨i, hi⟩ ⟨hzi, z, hz, rfl⟩)
    refine h2 ⟨⟨i, hi⟩, j⟩ (Finset.mem_univ _) ⟨⟨x, 0⟩, ⟨hx, rfl⟩, ?_⟩
    rw [← hxz]; exact hE ⟨⟨i, hi⟩, j⟩ x (Ioo_subset_Icc_self hx)
  · have h1 := hφ.injective hzt
    rw [h1]
    have him : (γ i t).im ∈ Icc 0 η := by
      rcases ht.1.eq_or_lt with rfl | h3
      · rw [hγc]; exact ⟨le_rfl, hη0.le⟩
      rcases ht.2.eq_or_lt with rfl | h4
      · rw [hγd]; exact ⟨le_rfl, hη0.le⟩
      · have := (hγi i t ⟨h3, h4⟩).2
        exact ⟨this.1.le, by linarith [this.2]⟩
    rcases hγe i t ht with h2 | h2 | h2
    · exact h2
    · refine absurd hz ?_
      rw [h1, show γ i t = ⟨A i, (γ i t).im⟩ from Complex.ext h2 rfl]
      exact (hη3 i _ him).1
    · refine absurd hz ?_
      rw [h1, show γ i t = ⟨B i, (γ i t).im⟩ from Complex.ext h2 rfl]
      exact (hη3 i _ him).2

end TopComb.Surface
