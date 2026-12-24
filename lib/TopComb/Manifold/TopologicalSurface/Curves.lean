module

public import TopComb.Manifold.TopologicalSurface.Region

/-!
# The frontier curves of a region

The frontier of a region `N` is a finite union of disjoint simple closed curves
(`TopComb.Surface.Region.exists_curves`). The curves contained in a given plane chart can be filled
(`TopComb.Surface.Region.exists_fill`), so that a larger region has no frontier curve in the
chart. A curve that is not contained in the chart meets a given compact subset of the chart in a set
covered by finitely many disjoint arcs (`TopComb.Surface.IsClosedCurve.exists_arcs`).
-/

@[expose] public section

open Set Topology Function

noncomputable section

universe u

namespace TopComb.Surface

/-- A simple closed curve: a continuous map on `ℝ` of period `1`, injective on `[0, 1)`. -/
structure IsClosedCurve {X : Type*} [TopologicalSpace X] (g : ℝ → X) : Prop where
  cont : Continuous g
  per : ∀ t, g (t + 1) = g t
  inj : InjOn g (Ico 0 1)

namespace IsClosedCurve

variable {X : Type*} [TopologicalSpace X] {g : ℝ → X}

theorem fract (h : IsClosedCurve g) (t : ℝ) : g (Int.fract t) = g t := by
  conv_rhs => rw [← Int.fract_add_floor t]
  exact (periodic_int h.per _ _).symm

theorem eq_add_int (h : IsClosedCurve g) {s t : ℝ} (hst : g s = g t) : ∃ k : ℤ, s = t + k := by
  rw [← h.fract s, ← h.fract t] at hst
  have := h.inj ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ hst
  exact ⟨⌊s⌋ - ⌊t⌋, by
    have h1 := Int.fract_add_floor s
    have h2 := Int.fract_add_floor t
    push_cast; linarith⟩

theorem injOn (h : IsClosedCurve g) (a : ℝ) : InjOn g (Ico a (a + 1)) := by
  intro s hs t ht hst
  obtain ⟨k, hk⟩ := h.eq_add_int hst
  have h1 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
  have : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [hk, this]; simp

theorem range_eq (h : IsClosedCurve g) (a : ℝ) : range g = g '' Icc a (a + 1) := by
  refine subset_antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  refine ⟨toIcoMod one_pos a t, Ico_subset_Icc_self (toIcoMod_mem_Ico one_pos a t), ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul one_pos a t
  rw [zsmul_eq_mul, mul_one] at this
  conv_rhs => rw [← this]
  exact (periodic_int h.per _ _).symm

theorem isCompact_range (h : IsClosedCurve g) : IsCompact (range g) := by
  rw [h.range_eq 0]; exact isCompact_Icc.image h.cont

theorem isPreconnected_range (h : IsClosedCurve g) : IsPreconnected (range g) :=
  _root_.isPreconnected_range h.cont

end IsClosedCurve

variable {M : Type u} [TopologicalSpace M] {Z K N B : Set M}

/-- The free boundary of a model is a finite disjoint union of simple closed curves. -/
theorem ModelOn.exists_curves (h : ModelOn N B) (hBN : B ⊆ N) :
    ∃ (n : ℕ) (g : Fin n → ℝ → M), (∀ i, IsClosedCurve (g i)) ∧
      (∀ i j s t, g i s = g j t → i = j) ∧ ⋃ i, range (g i) = B := by
  obtain ⟨m⟩ := h
  have hfin : Finite {L // L ∈ m.bd.cyc} := List.finite_toSet m.bd.cyc
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin {L // L ∈ m.bd.cyc}
  let c : {L // L ∈ m.bd.cyc} → ℝ → m.C.Space := fun L => m.C.curve L.1 (m.bd.ne_nil L.1 L.2)
  let g : Fin n → ℝ → M := fun i t => (m.e.symm (c (σ.symm i) t) : M)
  have hval : ∀ {p q : m.C.Space}, (m.e.symm p : M) = m.e.symm q → p = q := fun h =>
    m.e.symm.injective (Subtype.ext h)
  refine ⟨n, g, fun i => ⟨?_, fun t => ?_, fun s hs t ht hst => ?_⟩, fun i j s t hst => ?_, ?_⟩
  · exact continuous_subtype_val.comp (m.e.symm.continuous.comp
      (m.C.continuous_curve _ (m.bd.link _ (σ.symm i).2)))
  · simp only [g, c, PolyComplex.curve_add_one]
  · exact m.bd.curve_injOn (σ.symm i).2 hs ht (hval hst)
  · exact σ.symm.injective (Subtype.ext
      (m.bd.curve_eq_curve (σ.symm i).2 (σ.symm j).2 (hval hst)).1)
  · have hfree : ∀ p, p ∈ m.C.freeBoundary ↔ (m.e.symm p : M) ∈ B := by
      intro p
      rw [← m.he]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [m.e.symm_apply_apply]; exact hx
      · intro hp; exact ⟨m.e.symm p, hp, m.e.apply_symm_apply p⟩
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact (hfree _).1 (m.bd.curve_mem_freeBoundary (σ.symm i).2 t)
    · intro hx
      have h1 : m.e ⟨x, hBN hx⟩ ∈ m.C.freeBoundary := (hfree _).2 (by simpa using hx)
      obtain ⟨L, hL, t, ht⟩ := m.bd.exists_curve_of_mem_freeBoundary h1
      refine ⟨σ ⟨L, hL⟩, t, ?_⟩
      simp only [g, c, Equiv.symm_apply_apply]
      rw [← ht, m.e.symm_apply_apply]

/-- **The frontier curves of a region.** The frontier of a region is a finite disjoint union of
simple closed curves. -/
theorem Region.exists_curves (h : Region Z N) (hZ : IsClosed Z) :
    ∃ (n : ℕ) (g : Fin n → ℝ → M) (s : Finset (Fin n)), (∀ i, IsClosedCurve (g i)) ∧
      (∀ i j s t, g i s = g j t → i = j) ∧ frontier N = ⋃ i ∈ s, range (g i) := by
  classical
  obtain ⟨n, g, h1, h2, h3⟩ := h.model.exists_curves h.free_subset
  have hd : ∀ x ∈ frontier N, x ∉ Z := fun x hx hxZ => hx.2 (h.bdry hxZ)
  have hcase : ∀ i, range (g i) ⊆ Zᶜ ∨ range (g i) ⊆ interior N := by
    intro i
    have hsub : range (g i) ⊆ frontier N ∪ Z := h3 ▸ subset_iUnion (fun i => range (g i)) i
    have hdis : ¬ (range (g i) ∩ (Zᶜ ∩ interior N)).Nonempty := by
      rintro ⟨x, hx, hxZ, hxN⟩
      rcases hsub hx with h' | h'
      · exact h'.2 hxN
      · exact hxZ h'
    by_contra hne
    push Not at hne
    obtain ⟨h4, h5⟩ := hne
    obtain ⟨x, hx, hxZ⟩ := not_subset.1 h4
    obtain ⟨y, hy, hyN⟩ := not_subset.1 h5
    refine hdis ((h1 i).isPreconnected_range _ _ hZ.isOpen_compl isOpen_interior ?_ ?_ ?_)
    · intro w hw
      exact (hsub hw).imp (fun h' => hd w h') fun h' => h.bdry h'
    · exact ⟨y, hy, fun h' => hyN (h.bdry h')⟩
    · exact ⟨x, hx, h.bdry (by simpa using hxZ)⟩
  refine ⟨n, g, Finset.univ.filter fun i => range (g i) ⊆ Zᶜ, h1, h2, ?_⟩
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · intro hx
    have : x ∈ ⋃ i, range (g i) := h3 ▸ .inl hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    refine ⟨i, (hcase i).resolve_right fun h' => hx.2 (h' hi), hi⟩
  · rintro ⟨i, hi, hx⟩
    have : x ∈ frontier N ∪ Z := h3 ▸ mem_iUnion.2 ⟨i, hx⟩
    exact this.resolve_right (hi hx)

variable {φ : ℂ → M}

theorem isClosed_biUnion_range [T2Space M] {n : ℕ} {g : Fin n → ℝ → M}
    (hg : ∀ i, IsClosedCurve (g i))
    (s : Finset (Fin n)) : IsClosed (⋃ i ∈ s, range (g i)) :=
  s.finite_toSet.isClosed_biUnion fun i _ => (hg i).isCompact_range.isClosed

omit [TopologicalSpace M] in
theorem biUnion_range_sdiff {n : ℕ} {g : Fin n → ℝ → M}
    (hd : ∀ i j s t, g i s = g j t → i = j) (s : Finset (Fin n)) (i : Fin n) :
    (⋃ j ∈ s, range (g j)) \ range (g i) = ⋃ j ∈ s.erase i, range (g j) := by
  ext x
  simp only [mem_sdiff, mem_iUnion, Finset.mem_erase, exists_prop]
  constructor
  · rintro ⟨⟨j, hj, hx⟩, hxi⟩
    exact ⟨j, ⟨fun h => hxi (h ▸ hx), hj⟩, hx⟩
  · rintro ⟨j, ⟨hji, hj⟩, t, rfl⟩
    exact ⟨⟨j, hj, t, rfl⟩, fun ⟨s, hs⟩ => hji (hd _ _ _ _ hs).symm⟩

/-- **Filling the frontier curves in a chart.** A region, every point of which is joined to `K`, is
contained in a region with the same property, larger only inside the chart, whose frontier is the
union of those among finitely many given disjoint curves that are not contained in the chart. -/
theorem Region.exists_fill [T2Space M] [CompactSpace M] (hφ : IsOpenEmbedding φ)
    (hZ : Disjoint Z (range φ))
    (hK : Disjoint K (range φ)) {n : ℕ} {g : Fin n → ℝ → M} (hg : ∀ i, IsClosedCurve (g i))
    (hd : ∀ i j s t, g i s = g j t → i = j) (s : Finset (Fin n)) {N : Set M} (h : Region Z N)
    (ha : Anchored K N) (hs : frontier N = ⋃ i ∈ s, range (g i)) :
    ∃ (N' : Set M) (s' : Finset (Fin n)), N ⊆ N' ∧ N' ⊆ N ∪ range φ ∧ Region Z N' ∧
      Anchored K N' ∧
      frontier N' = ⋃ i ∈ s', range (g i) ∧ ∀ i ∈ s', ¬ range (g i) ⊆ range φ := by
  classical
  induction s using Finset.strongInduction generalizing N with
  | H s ih =>
    by_cases hall : ∀ i ∈ s, ¬ range (g i) ⊆ range φ
    · exact ⟨N, s, subset_rfl, subset_union_left, h, ha, hs, hall⟩
    push Not at hall
    obtain ⟨i, his, hi⟩ := hall
    -- straighten the curve to the unit circle
    let b : S1 → M := circLift (g i)
    have hb : Continuous b := continuous_circLift (hg i).per (hg i).cont
    have hbi : Injective b := injective_circLift (hg i).per (hg i).inj
    have hbr : range b = range (g i) := range_circLift (hg i).per
    choose f hf using fun w : S1 => hi (hbr ▸ ⟨w, rfl⟩ : b w ∈ range (g i))
    have hfc : Continuous f := by
      rw [hφ.isEmbedding.isInducing.continuous_iff]
      exact hb.congr fun w => (hf w).symm
    have hfi : Injective f := fun v w hvw => hbi (by rw [← hf, ← hf, hvw])
    obtain ⟨E, hE⟩ := exists_homeomorph_circle hfc hfi
    have hψ : IsOpenEmbedding (φ ∘ E) := hφ.comp E.isOpenEmbedding
    have hψr : range (φ ∘ E) ⊆ range φ := range_comp_subset_range _ _
    have hcirc : (φ ∘ E) '' Metric.sphere 0 1 = range (g i) := by
      rw [← hbr]
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, by rw [← hf, ← hE]; rfl⟩
      · rintro ⟨w, rfl⟩
        exact ⟨w, w.2, by rw [← hf w, ← hE w]; rfl⟩
    have hsub : range (g i) ⊆ frontier N := by
      rw [hs]; exact subset_biUnion_of_mem (u := fun i => range (g i)) (Finset.mem_coe.2 his)
    obtain ⟨h1, h2, h3⟩ := h.fill ha hψ (hZ.mono_right hψr) (hK.mono_right hψr)
      (hcirc ▸ hsub) (by
        rw [hcirc, hs, biUnion_range_sdiff hd]; exact isClosed_biUnion_range hg _)
    rw [hcirc, hs, biUnion_range_sdiff hd] at h2
    obtain ⟨N', s', h4, h4', h5⟩ := ih (s.erase i) (Finset.erase_ssubset his) h1 h3 h2
    exact ⟨N', s', subset_union_left.trans h4, h4'.trans (union_subset (union_subset_union_right N
      ((image_subset_range _ _).trans hψr)) subset_union_right), h5⟩

/-! ### Arcs of a curve in a chart -/

/-- **Covering a compact subset of the line by disjoint intervals.** A compact subset `A` of an open
subset `U` of the real line is covered by the interiors of finitely many intervals `[a, b]`, each
contained in the interior of an interval `[a', b']`, where the intervals `[a', b']` are disjoint
and contained in `U`. -/
theorem exists_disjoint_intervals {A U : Set ℝ} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ (n : ℕ) (a' a b b' : Fin n → ℝ), (∀ i, a' i < a i ∧ a i < b i ∧ b i < b' i) ∧
      (∀ i, Icc (a' i) (b' i) ⊆ U) ∧
      (∀ i j, i ≠ j → Disjoint (Icc (a' i) (b' i)) (Icc (a' j) (b' j))) ∧
      A ⊆ ⋃ i, Ioo (a i) (b i) := by
  classical
  let S : Set (Set ℝ) := {C | ∃ x ∈ A, C = connectedComponentIn U x}
  have hSo : ∀ C ∈ S, IsOpen C := by rintro _ ⟨x, -, rfl⟩; exact hU.connectedComponentIn
  have hSd : ∀ C ∈ S, ∀ D ∈ S, C ≠ D → Disjoint C D := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    rw [disjoint_left]
    intro z hz hz'
    exact hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  have hcov : A ⊆ ⋃₀ S := fun x hx =>
    ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn (hAU hx)⟩
  have hSf : S.Finite := by
    obtain ⟨T, hT⟩ := hA.elim_finite_subcover (fun x : A => connectedComponentIn U x)
      (fun x => hU.connectedComponentIn) fun x hx =>
        mem_iUnion.2 ⟨⟨x, hx⟩, mem_connectedComponentIn (hAU hx)⟩
    refine (T.finite_toSet.image fun x : A => connectedComponentIn U x).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hT hx)
    exact ⟨y, hy, connectedComponentIn_eq hxy⟩
  have hint : ∀ C ∈ S, ∃ a' a b b' : ℝ, a' < a ∧ a < b ∧ b < b' ∧ Icc a' b' ⊆ C ∧
      A ∩ C ⊆ Ioo a b := by
    intro C hC
    have hc : IsCompact (A ∩ C) := by
      have : A ∩ C = A \ ⋃₀ (S \ {C}) := by
        ext x
        refine and_congr_right fun hx => ⟨?_, fun h => ?_⟩
        · rintro hxC ⟨D, ⟨hD, hDC⟩, hxD⟩
          exact disjoint_left.1 (hSd D hD C hC hDC) hxD hxC
        · obtain ⟨D, hD, hxD⟩ := hcov hx
          by_cases hDC : D = C
          · exact hDC ▸ hxD
          · exact absurd ⟨D, ⟨hD, hDC⟩, hxD⟩ h
      have hO : IsOpen (⋃₀ (S \ {C})) := isOpen_sUnion fun D hD => hSo D hD.1
      rw [this]
      exact hA.inter_right hO.isClosed_compl
    have hne : (A ∩ C).Nonempty := by
      obtain ⟨x, hx, rfl⟩ := hC
      exact ⟨x, hx, mem_connectedComponentIn (hAU hx)⟩
    have hord : OrdConnected C := by
      obtain ⟨x, -, rfl⟩ := hC
      exact isPreconnected_connectedComponentIn.ordConnected
    obtain ⟨m, hm, hmin⟩ := hc.exists_isLeast hne
    obtain ⟨M, hM, hmax⟩ := hc.exists_isGreatest hne
    obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.1 (hSo C hC) m hm.2
    obtain ⟨r', hr', hrC'⟩ := Metric.isOpen_iff.1 (hSo C hC) M hM.2
    have hmM : m ≤ M := hmin hM
    refine ⟨m - r / 2, m - r / 4, M + r' / 4, M + r' / 2, by linarith, by linarith, by linarith,
      hord.out (hrC ?_) (hrC' ?_), fun x hx => ⟨by linarith [hmin hx], by linarith [hmax hx]⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have := hSf.to_subtype
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin S
  choose a' a b b' h1 h2 h3 h4 h5 using fun C : S => hint C C.2
  refine ⟨n, fun i => a' (σ.symm i), fun i => a (σ.symm i), fun i => b (σ.symm i),
    fun i => b' (σ.symm i), fun i => ⟨h1 _, h2 _, h3 _⟩, fun i => ?_, fun i j hij => ?_, ?_⟩
  · obtain ⟨x, -, hx⟩ := (σ.symm i).2
    exact (h4 _).trans (hx ▸ connectedComponentIn_subset _ _)
  · exact (hSd _ (σ.symm i).2 _ (σ.symm j).2 fun h =>
      hij (σ.symm.injective (Subtype.ext h))).mono (h4 _) (h4 _)
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := hcov hx
    refine mem_iUnion.2 ⟨σ ⟨C, hC⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact h5 ⟨C, hC⟩ ⟨hx, hxC⟩

/-- **Arcs of a curve in an open set.** Let `g` be a simple closed curve not contained in the open
set `V`, and `D ⊆ V` closed. Then finitely many disjoint arcs of the curve in `V` cover the
intersection of the curve with `D`, even without their end points, and the end points lie off
`D`. The arcs are the images of intervals `[a, b]`, and can be prolonged in both directions to
disjoint arcs `[a', b']` in `V`. -/
theorem IsClosedCurve.exists_arcs [T2Space M] {g : ℝ → M} (hg : IsClosedCurve g)
    {V D : Set M} (hV : IsOpen V)
    (hD : IsClosed D) (hDV : D ⊆ V) (hgV : ¬ range g ⊆ V) :
    ∃ (n : ℕ) (a' a b b' : Fin n → ℝ), (∀ i, a' i < a i ∧ a i < b i ∧ b i < b' i) ∧
      (∀ i, IsArc V g (a' i) (b' i)) ∧
      (∀ i j, i ≠ j → Disjoint (g '' Icc (a' i) (b' i)) (g '' Icc (a' j) (b' j))) ∧
      range g ∩ D ⊆ ⋃ i, g '' Ioo (a i) (b i) ∧ (∀ i, g (a i) ∉ D ∧ g (b i) ∉ D) ∧
      ∀ i, IsClosed (range g \ g '' Ioo (a' i) (b' i)) := by
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := not_subset.1 hgV
  have ht₁ : g (t₀ + 1) ∉ V := by rwa [hg.per]
  have hU : IsOpen (g ⁻¹' V ∩ Ioo t₀ (t₀ + 1)) := (hV.preimage hg.cont).inter isOpen_Ioo
  have hA : IsCompact (Icc t₀ (t₀ + 1) ∩ g ⁻¹' D) := isCompact_Icc.inter_right (hD.preimage hg.cont)
  have hAU : Icc t₀ (t₀ + 1) ∩ g ⁻¹' D ⊆ g ⁻¹' V ∩ Ioo t₀ (t₀ + 1) := by
    rintro t ⟨ht, htD⟩
    refine ⟨hDV htD, lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl; exact ht₀ (hDV htD)
    · rintro rfl; exact ht₁ (hDV htD)
  obtain ⟨n, a', a, b, b', h1, h2, h3, h4⟩ := exists_disjoint_intervals hA hU hAU
  have hI : ∀ i, Icc (a' i) (b' i) ⊆ Ico t₀ (t₀ + 1) := fun i t ht =>
    Ioo_subset_Ico_self (h2 i ht).2
  -- a parameter in one interval, but not in the open middle part, is off `D`
  have hend : ∀ i, ∀ t ∈ Icc (a' i) (b' i), t ∉ Ioo (a i) (b i) → g t ∉ D := by
    intro i t ht hn hD'
    have ht' := Ico_subset_Icc_self (hI i ht)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h4 ⟨ht', hD'⟩)
    by_cases hij : i = j
    · subst hij; exact hn hj
    · exact disjoint_left.1 (h3 i j hij) ht
        ⟨(h1 j).1.le.trans hj.1.le, hj.2.le.trans (h1 j).2.2.le⟩
  refine ⟨n, a', a, b, b', h1, fun i => ⟨?_, hg.cont.continuousOn, (hg.injOn t₀).mono (hI i),
    fun t ht => (h2 i ht).1⟩, fun i j hij => ?_, ?_, fun i => ⟨hend i _ ?_ ?_, hend i _ ?_ ?_⟩,
    fun i => ?_⟩
  · linarith [h1 i]
  · rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    exact disjoint_left.1 (h3 i j hij) hs (hg.injOn t₀ (hI j ht) (hI i hs) hst ▸ ht)
  · rintro _ ⟨⟨t, rfl⟩, ht⟩
    obtain ⟨s, hs, hst⟩ : g t ∈ g '' Icc t₀ (t₀ + 1) := hg.range_eq t₀ ▸ ⟨t, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h4 ⟨hs, by rwa [mem_preimage, hst]⟩)
    exact mem_iUnion.2 ⟨j, s, hj, hst⟩
  · exact ⟨(h1 i).1.le, by linarith [h1 i]⟩
  · exact fun h => lt_irrefl _ h.1
  · exact ⟨by linarith [h1 i], (h1 i).2.2.le⟩
  · exact fun h => lt_irrefl _ h.2
  · have hlt : a' i < b' i := by linarith [h1 i]
    have h5 := hI i ⟨le_rfl, hlt.le⟩
    have h6 := hI i ⟨hlt.le, le_rfl⟩
    have : range g \ g '' Ioo (a' i) (b' i) =
        g '' Icc t₀ (a' i) ∪ g '' Icc (b' i) (t₀ + 1) := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        obtain ⟨s, hs, rfl⟩ : x ∈ g '' Icc t₀ (t₀ + 1) := hg.range_eq t₀ ▸ hx
        rcases le_or_gt s (a' i) with h | h
        · exact .inl ⟨s, ⟨hs.1, h⟩, rfl⟩
        rcases le_or_gt (b' i) s with h' | h'
        · exact .inr ⟨s, ⟨h', hs.2⟩, rfl⟩
        · exact absurd ⟨s, ⟨h, h'⟩, rfl⟩ hx'
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · refine ⟨⟨s, rfl⟩, ?_⟩
          rintro ⟨t, ht, hts⟩
          have := hg.injOn t₀ (hI i (Ioo_subset_Icc_self ht)) ⟨hs.1, by linarith [hs.2, h5.2]⟩ hts
          linarith [hs.2, ht.1]
        · refine ⟨⟨s, rfl⟩, ?_⟩
          rintro ⟨t, ht, hts⟩
          have ht' := hI i (Ioo_subset_Icc_self ht)
          rcases hs.2.lt_or_eq with h | rfl
          · have := hg.injOn t₀ ht' ⟨by linarith [hs.1, h6.1], h⟩ hts
            linarith [hs.1, ht.2]
          · rw [hg.per] at hts
            have := hg.injOn t₀ ht' ⟨le_rfl, by linarith⟩ hts
            linarith [h5.1, ht.1]
    rw [this]
    exact ((isCompact_Icc.image hg.cont).union (isCompact_Icc.image hg.cont)).isClosed

end TopComb.Surface
