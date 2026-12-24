module

public import TopComb.Manifold.TopologicalSurface.Compact

/-!
# Compact neighbourhoods in surfaces

Let `M` be a connected surface without boundary.

* `TopComb.Surface.Region.exists_halfChart`: at a frontier point of a region there is a plane chart
  in which the region is the half-plane `{z | im z ≤ 0}`.
* `TopComb.Surface.exists_compact_neighborhood`: every compact subset of `M` lies in the interior of
  a compact connected set `P` that has such charts at its frontier points (`HasHalfCharts`).
* `TopComb.Surface.exists_filling`: in a connected, locally connected, locally compact space with
  at most one end, a compact connected set together with the relatively compact
  components of its complement is a compact connected set with connected complement.
-/

@[expose] public section

open Set Topology Function Filter

noncomputable section

universe u

namespace TopComb.Surface

/-- **Half-plane charts.** At every frontier point of `P` there is a plane chart in which `P` is the
half-plane `{z | im z ≤ 0}`. -/
def HasHalfCharts {M : Type*} [TopologicalSpace M] (P : Set M) : Prop :=
  ∀ x ∈ frontier P, ∃ ψ : ℂ → M, IsOpenEmbedding ψ ∧ ψ 0 = x ∧ ∀ z, ψ z ∈ P ↔ z.im ≤ 0

/-- An open embedding of the plane onto the disc of radius `η` about the real point `s`, that keeps
the sign of the imaginary part. -/
theorem exists_shrink (s : ℝ) {η : ℝ} (hη : 0 < η) : ∃ k : ℂ → ℂ, IsOpenEmbedding k ∧
    k 0 = ⟨s, 0⟩ ∧ (∀ z, |(k z).re - s| ≤ η ∧ |(k z).im| ≤ η) ∧
      ∀ z, ∃ t : ℝ, 0 < t ∧ (k z).im = t * z.im := by
  let u : ℂ → ℂ := OpenPartialHomeomorph.univUnitBall
  have hu : IsOpenEmbedding u := OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  have huz : ∀ z, u z = (√(1 + ‖z‖ ^ 2))⁻¹ • z := fun z => rfl
  have hub : ∀ z, ‖u z‖ < 1 := fun z => mem_ball_zero_iff.1
    (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z))
  have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  let m : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (η : ℂ) hη0).trans (Homeomorph.addLeft (s : ℂ))
  have hm : ∀ z, m z = s + η * z := fun z => rfl
  have hre : ∀ z, (m (u z)).re = s + η * (u z).re := fun z => by simp [hm]
  have him : ∀ z, (m (u z)).im = η * (u z).im := fun z => by simp [hm]
  refine ⟨m ∘ u, m.isOpenEmbedding.comp hu, ?_, fun z => ⟨?_, ?_⟩, fun z => ?_⟩
  · apply Complex.ext
    · simp [huz, hm]
    · simp [huz, hm]
  · rw [comp_apply, hre, add_sub_cancel_left, abs_mul, abs_of_pos hη]
    nlinarith [Complex.abs_re_le_norm (u z), hub z]
  · rw [comp_apply, him, abs_mul, abs_of_pos hη]
    nlinarith [Complex.abs_im_le_norm (u z), hub z]
  · have h1 : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := by positivity
    exact ⟨_, mul_pos hη h1, by rw [comp_apply, him, huz, Complex.smul_im, smul_eq_mul, mul_assoc]⟩

/-- **Half-plane charts of a region.** Let `x` be a frontier point of a region `N` in the image of
the plane chart `φ`. There is an open embedding `κ` of the plane in itself such that `φ (κ 0) = x`
and `N` corresponds to the half-plane `{z | im z ≤ 0}` under `φ ∘ κ`. -/
theorem Region.exists_halfChart {M : Type u} [TopologicalSpace M] [T2Space M] {Z N : Set M}
    (h : Region Z N) (hZ : IsClosed Z) {φ : ℂ → M} (hφ : IsOpenEmbedding φ) {x : M}
    (hx : x ∈ frontier N) (hxφ : x ∈ range φ) :
    ∃ κ : ℂ → ℂ, IsOpenEmbedding κ ∧ φ (κ 0) = x ∧ ∀ z, φ (κ z) ∈ N ↔ z.im ≤ 0 := by
  classical
  obtain ⟨n, g, s, hg, hgd, hs⟩ := h.exists_curves hZ
  obtain ⟨i, hi, t₀, rfl⟩ := mem_iUnion₂.1 (hs ▸ hx)
  let V : Set M := range φ \ {g i (t₀ + 1 / 2)}
  have hV : IsOpen V := hφ.isOpen_range.sdiff isClosed_singleton
  have hne : g i t₀ ≠ g i (t₀ + 1 / 2) := fun h' => by
    have := (hg i).injOn t₀ (show t₀ ∈ Ico t₀ (t₀ + 1) from ⟨le_rfl, by linarith⟩)
      (show t₀ + 1 / 2 ∈ Ico t₀ (t₀ + 1) from ⟨by linarith, by linarith⟩) h'
    linarith
  obtain ⟨m, a', a, b, b', e1, e2, -, e4, -, e6⟩ := (hg i).exists_arcs hV
    (isClosed_singleton (x := g i t₀)) (singleton_subset_iff.2 ⟨hxφ, hne⟩)
    fun h' => (h' ⟨t₀ + 1 / 2, rfl⟩).2 rfl
  obtain ⟨j, t, ht, htx⟩ := mem_iUnion.1 (e4 ⟨⟨t₀, rfl⟩, rfl⟩)
  have hsub : range (g i) ⊆ frontier N := by
    rw [hs]; exact subset_biUnion_of_mem (u := fun i => range (g i)) (Finset.mem_coe.2 hi)
  have hcl : IsClosed (frontier N \ g i '' Ioo (a' j) (b' j)) := by
    have : frontier N \ g i '' Ioo (a' j) (b' j) =
        (range (g i) \ g i '' Ioo (a' j) (b' j)) ∪ ⋃ l ∈ s.erase i, range (g l) := by
      rw [← biUnion_range_sdiff hgd, ← hs]
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        by_cases hxi : x ∈ range (g i)
        · exact .inl ⟨hxi, hx'⟩
        · exact .inr ⟨hx, hxi⟩
      · rintro (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
        · exact ⟨hsub hx, hx'⟩
        · exact ⟨hx, fun h' => hx' (image_subset_range _ _ h')⟩
    rw [this]
    exact (e6 j).union (isClosed_biUnion_range hg _)
  obtain ⟨E, hE, hEη⟩ := h.exists_box hφ ((e2 j).mono sdiff_subset) (e1 j).1 (e1 j).2.1 (e1 j).2.2
    ((image_subset_range _ _).trans hsub) hcl
  obtain ⟨η, hη, hη0⟩ := (hEη.and self_mem_nhdsWithin).exists
  obtain ⟨k, k1, k2, k3, k4⟩ := exists_shrink t (show (0 : ℝ) < η from hη0)
  refine ⟨E ∘ k, E.isOpenEmbedding.comp k1, ?_, fun z => ?_⟩
  · rw [comp_apply, k2, hE t (Ioo_subset_Icc_self ht), htx]
  · obtain ⟨c, hc, hcz⟩ := k4 z
    rw [comp_apply, hη, hcz]
    · exact ⟨fun h' => nonpos_of_mul_nonpos_right h' hc,
        fun h' => mul_nonpos_of_nonneg_of_nonpos hc.le h'⟩
    have h1 := abs_le.1 (k3 z).1
    have h2 := abs_le.1 (k3 z).2
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, h2.1, h2.2⟩

/-- **Compact neighbourhoods with half-plane charts.** Every compact subset of a connected surface
`M` without boundary lies in the interior of a compact connected set with half-plane charts. -/
theorem exists_compact_neighborhood {M : Type u} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] [ConnectedSpace M] (h : IsManifoldWithBoundaryOfDim M 1)
    (hb : manifoldBoundary M 1 = ∅) {A : Set M} (hA : IsCompact A) :
    ∃ P : Set M, IsCompact P ∧ IsPreconnected P ∧ P.Nonempty ∧ A ⊆ interior P ∧
      HasHalfCharts P := by
  classical
  have hι : IsOpenEmbedding ((↑) : M → OnePoint M) := OnePoint.isOpenEmbedding_coe
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  have hch : ∀ x : M, ∀ O, IsOpen O → x ∈ O → ∃ φ : ℂ → M, IsOpenEmbedding φ ∧ φ 0 = x ∧
      range φ ⊆ O := fun x O hO hx => by
    obtain ⟨φ, h1, h2, h3, -⟩ := exists_planeChart h (x := x) (by simp [hb]) hO hx
    exact ⟨φ, h1, h2, h3⟩
  obtain ⟨φ₀, h1, h2, -⟩ := hch p univ isOpen_univ (mem_univ _)
  let Φ : (ℂ → M) → ℂ → OnePoint M := fun φ z => (φ z : OnePoint M)
  have hΦ : ∀ {φ : ℂ → M}, IsOpenEmbedding φ → IsOpenEmbedding (Φ φ) := fun hφ => hι.comp hφ
  have hΦr : ∀ φ : ℂ → M, range (Φ φ) ⊆ range ((↑) : M → OnePoint M) := fun φ =>
    range_comp_subset_range _ _
  let N₀ : Set (OnePoint M) := Φ φ₀ '' Metric.closedBall 0 1
  have hball : ∀ {φ : ℂ → M}, IsOpenEmbedding φ → ∀ {N : Set (OnePoint M)},
      Φ φ '' Metric.closedBall 0 1 ⊆ N → ∀ z ∈ Metric.ball (0 : ℂ) 1, (φ z : OnePoint M) ∈
        interior N := fun hφ N hN z hz =>
    interior_maximal ((image_mono Metric.ball_subset_closedBall).trans hN)
      ((hΦ hφ).isOpenMap _ Metric.isOpen_ball) ⟨z, hz, rfl⟩
  let good : Set (OnePoint M) → Prop := fun N => N₀ ⊆ N ∧ N ⊆ range ((↑) : M → OnePoint M) ∧
    Region ∅ N ∧ Anchored {(p : OnePoint M)} N
  have hgood₀ : good N₀ := by
    refine ⟨subset_rfl, (image_subset_range _ _).trans (hΦr _), region_disc (hΦ h1), ?_⟩
    exact fun x hx => ⟨N₀, subset_rfl, (convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      (hΦ h1).continuous.continuousOn, hx, p, ⟨0, by simp, by simp [Φ, h2]⟩, rfl⟩
  -- the sets that are contained in the interior of large regions
  let Q : Set M → Prop := fun S => ∀ N, good N → ∃ N', N ⊆ N' ∧ good N' ∧
    ∀ x ∈ S, (x : OnePoint M) ∈ interior N'
  have hext : ∀ {φ : ℂ → M}, IsOpenEmbedding φ → p ∉ range φ → ∀ N, good N →
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (φ z : OnePoint M) ∈ N → ∃ N', N ⊆ N' ∧ good N' ∧
        ∀ x ∈ φ '' Metric.ball 0 1, (x : OnePoint M) ∈ interior N' := by
    intro φ hφ hp N hN z hz hzN
    obtain ⟨N', k1, k2, k3, k4, k5⟩ := hN.2.2.1.exists_cover_disc hN.2.2.2 isClosed_empty (hΦ hφ)
      (empty_disjoint _) (by
        rw [disjoint_singleton_left]
        rintro ⟨w, hw⟩
        exact hp ⟨w, OnePoint.coe_injective hw⟩) ⟨_, hzN, z, hz, rfl⟩
    refine ⟨N', k1, ⟨hN.1.trans k1, k2.trans (union_subset hN.2.1 (hΦr φ)), k4, k5⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hball hφ k3 w hw
  have hloc₀ : Q (φ₀ '' Metric.ball 0 1) := fun N hN => ⟨N, subset_rfl, hN, by
    rintro _ ⟨w, hw, rfl⟩
    exact hball h1 hN.1 w hw⟩
  have hloc : ∀ x, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ((∃ y ∈ O, Q {y}) → Q O) := by
    intro x
    by_cases hxp : x = p
    · subst hxp
      exact ⟨_, h1.isOpenMap _ Metric.isOpen_ball, ⟨0, by simp, h2⟩, fun _ => hloc₀⟩
    · obtain ⟨φ, k1, k2, k3⟩ := hch x {p}ᶜ isOpen_compl_singleton hxp
      refine ⟨φ '' Metric.ball 0 1, k1.isOpenMap _ Metric.isOpen_ball, ⟨0, by simp, k2⟩, ?_⟩
      rintro ⟨_, ⟨z, hz, rfl⟩, hQ⟩ N hN
      obtain ⟨N₁, l1, l2, l3⟩ := hQ N hN
      obtain ⟨N₂, m1, m2, m3⟩ := hext k1 (fun hp => k3 hp rfl) N₁ l2 z
        (Metric.ball_subset_closedBall hz) (interior_subset (l3 _ rfl))
      exact ⟨N₂, l1.trans m1, m2, m3⟩
  have hmono : ∀ {S T : Set M}, S ⊆ T → Q T → Q S := fun hST hT N hN => by
    obtain ⟨N', k1, k2, k3⟩ := hT N hN
    exact ⟨N', k1, k2, fun x hx => k3 x (hST hx)⟩
  have hall : ∀ x, Q {x} := by
    have hcl : IsClopen {x | Q {x}} := by
      constructor
      · refine isClosed_of_closure_subset fun x hx => ?_
        obtain ⟨O, hO, hxO, hQ⟩ := hloc x
        obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hx O hO hxO
        exact hmono (singleton_subset_iff.2 hxO) (hQ ⟨y, hyO, hy⟩)
      · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
        obtain ⟨O, hO, hxO, hQ⟩ := hloc x
        filter_upwards [hO.mem_nhds hxO] with y hy
        exact hmono (singleton_subset_iff.2 hy) (hQ ⟨x, hxO, hx⟩)
    have := hcl.eq_univ ⟨p, hmono (singleton_subset_iff.2
      (⟨0, by simp, h2⟩ : p ∈ φ₀ '' Metric.ball 0 1)) hloc₀⟩
    exact fun x => this.symm.subset (mem_univ x)
  have hQA : Q A := by
    refine hA.induction_on (p := Q) (fun N hN => ⟨N, subset_rfl, hN, by simp⟩)
      (fun S T hST hT => hmono hST hT) (fun S T hS hT N hN => ?_) fun x _ => ?_
    · obtain ⟨N₁, l1, l2, l3⟩ := hS N hN
      obtain ⟨N₂, m1, m2, m3⟩ := hT N₁ l2
      exact ⟨N₂, l1.trans m1, m2, fun x hx => hx.elim (fun h' => interior_mono m1 (l3 x h')) (m3 x)⟩
    · obtain ⟨O, hO, hxO, hQ⟩ := hloc x
      exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), hQ ⟨x, hxO, hall x⟩⟩
  obtain ⟨N, -, ⟨n1, n2, n3, n4⟩, n5⟩ := hQA N₀ hgood₀
  have himg : ((↑) : M → OnePoint M) '' (((↑) : M → OnePoint M) ⁻¹' N) = N :=
    image_preimage_eq_of_subset n2
  have hp : p ∈ ((↑) : M → OnePoint M) ⁻¹' N := n1 ⟨0, by simp, by simp [Φ, h2]⟩
  have hNc : IsPreconnected N := isPreconnected_of_forall (p : OnePoint M) fun x hx => by
    obtain ⟨C, c1, c2, c3, y, c4, rfl⟩ := n4 x hx
    exact ⟨C, c1, c4, c3, c2⟩
  refine ⟨((↑) : M → OnePoint M) ⁻¹' N, ?_, ?_, ⟨p, hp⟩, fun x hx => ?_, fun x hx => ?_⟩
  · exact hι.isEmbedding.isInducing.isCompact_preimage' n3.closed.isCompact n2
  · rwa [← hι.isEmbedding.isInducing.isPreconnected_image, himg]
  · exact preimage_interior_subset_interior_preimage hι.continuous (n5 x hx)
  · rw [← hι.isOpenMap.preimage_frontier_eq_frontier_preimage hι.continuous] at hx
    obtain ⟨φ, k1, k2, -⟩ := hch x univ isOpen_univ (mem_univ _)
    obtain ⟨κ, l1, l2, l3⟩ := n3.exists_halfChart isClosed_empty (hΦ k1) hx ⟨0, by simp [Φ, k2]⟩
    exact ⟨φ ∘ κ, k1.comp l1, OnePoint.coe_injective l2, l3⟩

/-! ### Filling the relatively compact components of the complement -/

/-- **Filling.** Let `M` be connected, locally connected and locally compact, and
suppose that the complement of a compact set is never the union of two disjoint open sets neither
of which is contained in a compact set. Every compact connected set `P ≠ ∅` is contained in a
compact connected set `Q` with connected complement, such that a preconnected subset of the
complement of `P` that meets `Q` is contained in `Q`. -/
theorem exists_filling {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [LocallyConnectedSpace M] [ConnectedSpace M]
    (hone : ∀ K V R : Set M, IsCompact K → IsOpen V → IsOpen R → Disjoint V R → V ∪ R = Kᶜ →
      ∃ L, IsCompact L ∧ (V ⊆ L ∨ R ⊆ L)) {P : Set M} (hP : IsCompact P) (hPc : IsPreconnected P)
    (hPn : P.Nonempty) : ∃ Q : Set M, P ⊆ Q ∧ IsCompact Q ∧ IsPreconnected Q ∧
      IsPreconnected Qᶜ ∧ ∀ C ⊆ Pᶜ, IsPreconnected C → (C ∩ Q).Nonempty → C ⊆ Q := by
  classical
  have hPo : IsOpen Pᶜ := hP.isClosed.isOpen_compl
  let c : M → Set M := connectedComponentIn Pᶜ
  have hco : ∀ x, IsOpen (c x) := fun x => hPo.connectedComponentIn
  have hcP : ∀ x, c x ⊆ Pᶜ := fun x => connectedComponentIn_subset _ _
  have hcc : ∀ {x y}, y ∈ c x → c y = c x := fun h => (connectedComponentIn_eq h).symm
  have hself : ∀ {x}, x ∉ P → x ∈ c x := fun hx => mem_connectedComponentIn hx
  have hpre : ∀ x, IsPreconnected (c x) := fun x => isPreconnected_connectedComponentIn
  -- the closure of a component of the complement meets `P`
  have hclsub : ∀ x, closure (c x) ⊆ c x ∪ P := by
    intro x y hy
    by_cases hyP : y ∈ P
    · exact .inr hyP
    · obtain ⟨z, hz, hzx⟩ := mem_closure_iff.1 hy _ (hco y) (hself hyP)
      left
      rw [← hcc hzx, hcc hz]; exact hself hyP
  have hmeet : ∀ x ∉ P, (closure (c x) ∩ P).Nonempty := by
    intro x hx
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hcl : IsClosed (c x) := isClosed_of_closure_subset fun y hy =>
      (hclsub x hy).resolve_right fun h => (hne.subset ⟨hy, h⟩ : y ∈ (∅ : Set M))
    have := IsClopen.eq_univ ⟨hcl, hco x⟩ ⟨x, hself hx⟩
    obtain ⟨y, hy⟩ := hPn
    exact hcP x (this.symm.subset (mem_univ y)) hy
  let Q : Set M := P ∪ {x | x ∉ P ∧ ∃ L, IsCompact L ∧ c x ⊆ L}
  have hQ : ∀ {x}, x ∉ P → (x ∈ Q ↔ ∃ L, IsCompact L ∧ c x ⊆ L) := fun {x} hx =>
    ⟨fun h => (h.resolve_left hx).2, fun h => .inr ⟨hx, h⟩⟩
  have hQc : ∀ {x y}, y ∈ c x → (y ∈ Q ↔ x ∈ Q) := by
    intro x y hy
    have hx : x ∉ P := by
      by_contra h'
      have : c x = ∅ := connectedComponentIn_eq_empty fun h'' => h'' h'
      exact (this.subset hy : y ∈ (∅ : Set M))
    rw [hQ hx, hQ (hcP x hy), hcc hy]
  have hQco : ∀ x ∉ P, x ∈ Q → c x ⊆ Q := fun x _ h y hy => (hQc hy).2 h
  have hQcl : IsClosed Q := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hxP : x ∉ P := fun h => hx (.inl h)
    filter_upwards [(hco x).mem_nhds (hself hxP)] with y hy h
    exact hx ((hQc hy).1 h)
  -- compactness
  have hQk : IsCompact Q := by
    obtain ⟨L, hL, hPL⟩ := exists_compact_superset hP
    have hfr : IsCompact (frontier L) := hL.of_isClosed_subset isClosed_frontier
      hL.isClosed.frontier_subset
    have hfrP : ∀ x ∈ frontier L, x ∉ P := fun x hx h => hx.2 (hPL h)
    obtain ⟨t, ht, htc⟩ := hfr.elim_nhds_subcover c fun x hx => (hco x).mem_nhds (hself (hfrP x hx))
    have hb : ∀ x, ∃ B, IsCompact B ∧ (x ∈ Q → x ∉ P → c x ⊆ B) := fun x => by
      by_cases h : x ∈ Q ∧ x ∉ P
      · obtain ⟨B, hB, hB'⟩ := (hQ h.2).1 h.1
        exact ⟨B, hB, fun _ _ => hB'⟩
      · exact ⟨∅, isCompact_empty, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose B hB hB' using hb
    refine (hL.union (t.isCompact_biUnion fun x _ => hB x)).of_isClosed_subset hQcl fun x hx => ?_
    by_cases hxP : x ∈ P
    · exact .inl (interior_subset (hPL hxP))
    by_cases hd : Disjoint (c x) (frontier L)
    · rcases (hpre x).subset_interior_or_disjoint hL.isClosed hd with h' | h'
      · exact .inl (interior_subset (h' (hself hxP)))
      · obtain ⟨y, hy, hyP⟩ := hmeet x hxP
        obtain ⟨z, hz, hzx⟩ := mem_closure_iff.1 hy _ isOpen_interior (hPL hyP)
        exact absurd (interior_subset hz) (disjoint_left.1 h' hzx)
    · obtain ⟨y, hyx, hyL⟩ := not_disjoint_iff.1 hd
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (htc hyL)
      have h1 : c x = c z := (hcc hyx).symm.trans (hcc hyz)
      have h2 : x ∈ c z := h1 ▸ hself hxP
      exact .inr (mem_iUnion₂.2 ⟨z, hz, hB' z ((hQc h2).1 hx) (hfrP z (ht z hz)) h2⟩)
  obtain ⟨p, hp⟩ := hPn
  refine ⟨Q, subset_union_left, hQk, ?_, ?_, ?_⟩
  · refine isPreconnected_of_forall p fun x hx => ?_
    by_cases hxP : x ∈ P
    · exact ⟨P, subset_union_left, hp, hxP, hPc⟩
    · obtain ⟨y, hy, hyP⟩ := hmeet x hxP
      refine ⟨closure (c x) ∪ P, union_subset (fun z hz => ?_) subset_union_left, .inr hp,
        .inl (subset_closure (hself hxP)), (hpre x).closure.union y hy hyP hPc⟩
      exact (hclsub x hz).elim (fun h' => hQco x hxP hx h') .inl
  · refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hxP : x ∉ P := fun h => hx (.inl h)
    have hyP : y ∉ P := fun h => hy (.inl h)
    have hsub : c x ⊆ Qᶜ := fun z hz h => hx ((hQc hz).1 h)
    refine ⟨c x, hsub, hself hxP, ?_, hpre x⟩
    by_contra hyx
    have hR : Qᶜ \ c x = ⋃ z : {z // z ∉ Q ∧ z ∉ c x}, c z := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.2 ⟨⟨w, hw⟩, hself fun h => hw.1 (.inl h)⟩
      · intro hw
        obtain ⟨⟨z, hz, hzx⟩, hwz⟩ := mem_iUnion.1 hw
        refine ⟨fun h => hz ((hQc hwz).1 h), fun h => hzx ?_⟩
        rw [← hcc h, hcc hwz]
        exact hself fun h => hz (.inl h)
    obtain ⟨L, hL, h' | h'⟩ := hone Q (c x) (Qᶜ \ c x) hQk (hco x)
      (hR ▸ isOpen_iUnion fun z => hco z) disjoint_sdiff_right (union_sdiff_cancel hsub)
    · exact hx ((hQ hxP).2 ⟨L, hL, h'⟩)
    · refine hy ((hQ hyP).2 ⟨L, hL, fun z hz => h' ⟨fun h => hy ((hQc hz).1 h), fun h => hyx ?_⟩⟩)
      rw [← hcc h, hcc hz]; exact hself hyP
  · rintro C hC hCp ⟨y, hyC, hyQ⟩ z hz
    exact hQco y (hC hyC) hyQ (hCp.subset_connectedComponentIn hyC hC hz)

/-- The filled set has half-plane charts if the given set has. -/
theorem HasHalfCharts.of_filling {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    {P Q : Set M} (hP : IsClosed P) (h : HasHalfCharts P) (hPQ : P ⊆ Q) (hQ : IsClosed Q)
    (hC : ∀ C ⊆ Pᶜ, IsPreconnected C → (C ∩ Q).Nonempty → C ⊆ Q) : HasHalfCharts Q := by
  intro x hx
  have hxQ : x ∈ Q := hQ.frontier_subset hx
  have hxP : x ∈ P := by
    by_contra hxP
    have h1 := hC (connectedComponentIn Pᶜ x) (connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn ⟨x, mem_connectedComponentIn hxP, hxQ⟩
    exact hx.2 (interior_maximal h1 hP.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hxP))
  obtain ⟨ψ, h1, h2, h3⟩ := h x ⟨subset_closure hxP, fun h' => hx.2 (interior_mono hPQ h')⟩
  refine ⟨ψ, h1, h2, fun z => ⟨fun hz => ?_, fun hz => hPQ ((h3 z).2 hz)⟩⟩
  by_contra hz0
  push Not at hz0
  have hsub := hC (ψ '' {z | 0 < z.im}) (by
    rintro _ ⟨w, hw, rfl⟩ hwP
    exact absurd ((h3 w).1 hwP) (not_le.2 hw))
    (((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm).isPreconnected.image ψ
      h1.continuous.continuousOn)
    ⟨ψ z, ⟨z, hz0, rfl⟩, hz⟩
  refine hx.2 (mem_interior.2 ⟨range ψ, ?_, h1.isOpen_range, 0, h2⟩)
  rintro _ ⟨w, rfl⟩
  by_cases hw : w.im ≤ 0
  · exact hPQ ((h3 w).2 hw)
  · exact hsub ⟨w, not_le.1 hw, rfl⟩

end TopComb.Surface
