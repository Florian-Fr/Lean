module

public import TopComb.Arrangement.PlaneSegments.SegmentArrangements

@[expose] public section

/-!
# Zones and cells in arrangements of segments

Let `E` be a real normed space of dimension `2`. The zone of a segment `g` in an arrangement of `n`
segments consists of the faces in the closures of the cells that meet `g`. This file compares the
maximal number of vertices and edges in a zone with the maximal number of vertices and edges on the
boundary of one cell: the zone of a point is a cell with its boundary, and if a small neighbourhood
of `g` is removed from all segments, then the cells that meet `g` become parts of one cell in an
arrangement of `2 n` segments.

All segments are arbitrary. For the second part `g` is translated by a small vector first, so that
it meets the same cells and avoids a chosen point of every vertex and edge of the zone.

## Main definitions

* `TopComb.SegmentArrangement.maxCellComplexity E n`: the maximal number of vertices and edges on
  the boundary of a cell of `n` segments in `E`.
* `TopComb.SegmentArrangement.maxZoneComplexity E n`: the maximal number of vertices and edges in
  the zone of a segment in an arrangement of `n` segments in `E`.

## Main results

* `TopComb.SegmentArrangement.maxCellComplexity_le`: **`maxCellComplexity E n ≤ 2558 n α(n)`.**
* `TopComb.SegmentArrangement.ncard_zone_le`: **a zone among `n` segments has at most as many
  vertices and edges as a cell of `2 n` segments can have.**
* `TopComb.SegmentArrangement.maxCellComplexity_le_maxZoneComplexity`,
  `TopComb.SegmentArrangement.maxZoneComplexity_le_maxCellComplexity`: the comparison of the maxima.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.4.
-/

noncomputable section

open Set Metric Topology Filter Module

namespace TopComb.SegmentArrangement

/-! ### A segment without a convex open set -/

private theorem exists_eq_uIcc_union {V : Set ℝ} (hV : IsOpen V) (hc : Convex ℝ V)
    (hne : (Icc 0 1 \ V).Nonempty) :
    ∃ s t s' t' : ℝ, Icc 0 1 \ V = uIcc s t ∪ uIcc s' t' := by
  by_cases hm : (Icc 0 1 ∩ V).Nonempty
  · obtain ⟨m, hm, hmV⟩ := hm
    have hcomp : IsCompact (Icc (0 : ℝ) 1 \ V) :=
      isCompact_Icc.inter_right hV.isClosed_compl
    have hdec : Icc 0 1 \ V = (Icc 0 1 \ V) ∩ Iic m ∪ (Icc 0 1 \ V) ∩ Ici m := by
      rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
    have hL : (Icc 0 1 \ V) ∩ Iic m = ∅ ∨ ∃ s, (Icc 0 1 \ V) ∩ Iic m = uIcc 0 s := by
      refine (eq_empty_or_nonempty _).imp_right fun h => ?_
      obtain ⟨s, hs, hmax⟩ := (hcomp.inter_right isClosed_Iic).exists_isGreatest h
      refine ⟨s, ?_⟩
      rw [uIcc_of_le hs.1.1.1]
      refine Subset.antisymm (fun t ht => ⟨ht.1.1.1, hmax ht⟩) fun t ht => ?_
      refine ⟨⟨⟨ht.1, ht.2.trans hs.1.1.2⟩, fun htV => hs.1.2 ?_⟩, ht.2.trans hs.2⟩
      exact hc.ordConnected.out htV hmV ⟨ht.2, hs.2⟩
    have hR : (Icc 0 1 \ V) ∩ Ici m = ∅ ∨ ∃ s, (Icc 0 1 \ V) ∩ Ici m = uIcc s 1 := by
      refine (eq_empty_or_nonempty _).imp_right fun h => ?_
      obtain ⟨s, hs, hmin⟩ := (hcomp.inter_right isClosed_Ici).exists_isLeast h
      refine ⟨s, ?_⟩
      rw [uIcc_of_le hs.1.1.2]
      refine Subset.antisymm (fun t ht => ⟨hmin ht, ht.1.1.2⟩) fun t ht => ?_
      refine ⟨⟨⟨hs.1.1.1.trans ht.1, ht.2⟩, fun htV => hs.1.2 ?_⟩, le_trans hs.2 ht.1⟩
      exact hc.ordConnected.out hmV htV ⟨hs.2, ht.1⟩
    rcases hL with hL | ⟨s, hL⟩ <;> rcases hR with hR | ⟨t, hR⟩
    · rw [hdec, hL, hR, union_empty] at hne
      exact absurd hne not_nonempty_empty
    · exact ⟨t, 1, t, 1, by rw [hdec, hL, hR, empty_union, union_self]⟩
    · exact ⟨0, s, 0, s, by rw [hdec, hL, hR, union_empty, union_self]⟩
    · exact ⟨0, s, t, 1, by rw [hdec, hL, hR]⟩
  · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hm
    exact ⟨0, 1, 0, 1, by rw [hm.sdiff_eq_left, union_self, uIcc_of_le zero_le_one]⟩

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A segment without a convex open set** is empty or the union of two segments, which may be
equal. -/
theorem exists_segments_sdiff {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) (p q : E)
    (hne : (segment ℝ p q \ U).Nonempty) :
    ∃ p₁ q₁ p₂ q₂ : E, segment ℝ p q \ U = segment ℝ p₁ q₁ ∪ segment ℝ p₂ q₂ := by
  let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p q
  have hγ : segment ℝ p q \ U = γ '' (Icc 0 1 \ γ ⁻¹' U) := by
    rw [image_sdiff_preimage, segment_eq_image_lineMap]
  rw [hγ, image_nonempty] at hne
  obtain ⟨s, t, s', t', h⟩ := exists_eq_uIcc_union (hU.preimage AffineMap.lineMap_continuous)
    (hc.affine_preimage γ) hne
  exact ⟨γ s, γ t, γ s', γ t', by
    rw [hγ, h, image_union, ← segment_eq_uIcc, ← segment_eq_uIcc, image_segment, image_segment]⟩

/-! ### The zone of a segment -/

variable {a b : ι → E}

/-- **The zone of a segment and the cells of twice as many segments.** If every cell of an
arrangement of segments that are indexed by `ι × Bool` has at most `k` vertices and edges on its
boundary, then the zone of a segment has at most `k` vertices and edges in every arrangement of
segments that are indexed by `ι`. -/
theorem ncard_zone_sdiff_cells_le [Finite ι] (hE : finrank ℝ E = 2) (a b : ι → E) (c d : E) {k : ℕ}
    (hk : ∀ a' b' : ι × Bool → E, ∀ C ∈ SetArrangement.cells (segments a' b'),
      (SetArrangement.boundaryFaces (segments a' b') C).ncard ≤ k) :
    (SetArrangement.zone (segments a b) (segment ℝ c d) \
      SetArrangement.cells (segments a b)).ncard ≤ k := by
  classical
  have _ := Fintype.ofFinite ι
  have _ : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  set Z := SetArrangement.zone (segments a b) (segment ℝ c d) \
    SetArrangement.cells (segments a b) with hZ
  have hZfin : Z.Finite := (ncard_faces_le hE a b).1.subset fun F hF => hF.1.1
  rcases Z.eq_empty_or_nonempty with h0 | ⟨F₀, hF₀⟩
  · simp [h0]
  -- a point of every face, a cell of the zone, and a point of the cell on the segment
  have hex : ∀ F ∈ Z, ∃ p ∈ F, ∃ C y, C ∈ SetArrangement.cells (segments a b) ∧ y ∈ C ∧
      y ∈ segment ℝ c d ∧ F ⊆ closure C := by
    rintro F ⟨⟨hF, C, hC, ⟨y, hy, hy'⟩, h⟩, -⟩
    obtain ⟨p, hp⟩ := SetArrangement.nonempty_of_mem_faces hF
    exact ⟨p, hp, C, y, hC, hy, hy', h⟩
  choose! p hp D y hD hy hy' hcl using hex
  have hpS (F : Set E) (hF : F ∈ Z) : ∃ i, p F ∈ segments a b i :=
    mem_iUnion.1 (SetArrangement.subset_iUnion_of_notMem_cells hF.1.1 hF.2 (hp F hF))
  -- the translation
  obtain ⟨u, hu⟩ : ∃ u, u ∉ Submodule.span ℝ {d - c} := by
    by_contra! h
    have h1 : Submodule.span ℝ {d - c} = ⊤ := eq_top_iff.2 fun u _ => h u
    have h2 := finrank_span_le_card (R := ℝ) ({d - c} : Set E)
    rw [h1, finrank_top, hE, toFinset_card, Fintype.card_unique] at h2
    omega
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ F ∈ Z, t • u + y F ∈ D F ∧
      p F ∉ segment ℝ (t • u + c) (t • u + d) := by
    rw [hZfin.eventually_all]
    intro F hF
    have h1 : Continuous fun t : ℝ => t • u + y F := by fun_prop
    refine (((h1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      ((SetArrangement.isOpen_of_mem_cells (isClosed_segments a b) (hD F hF)).mem_nhds
        (by simpa using hy F hF))).and ?_
    have hB : {t : ℝ | p F ∈ segment ℝ (t • u + c) (t • u + d)}.Subsingleton := by
      intro t ht s hs
      by_contra hne
      have h2 (t : ℝ) (ht : p F ∈ segment ℝ (t • u + c) (t • u + d)) :
          p F - t • u - c ∈ Submodule.span ℝ {d - c} := by
        rw [segment_eq_image'] at ht
        obtain ⟨r, -, hr⟩ := ht
        rw [Submodule.mem_span_singleton]
        exact ⟨r, by rw [← hr]; module⟩
      have h3 := Submodule.sub_mem _ (h2 s hs) (h2 t ht)
      have h4 : p F - s • u - c - (p F - t • u - c) = (t - s) • u := by module
      rw [h4] at h3
      exact hu ((Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 h3)
    have h5 : IsClosed ({t : ℝ | p F ∈ segment ℝ (t • u + c) (t • u + d)} \ {0}) :=
      (hB.finite.subset sdiff_subset).isClosed
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h5.isOpen_compl.mem_nhds (by simp)),
      self_mem_nhdsWithin] with t ht ht0 hmem
    exact ht ⟨hmem, ne_of_gt ht0⟩
  obtain ⟨t, ht⟩ := hev.exists
  set G := segment ℝ (t • u + c) (t • u + d) with hG
  -- the neighbourhood of the translated segment
  have hdisj : Disjoint (p '' Z) G := by
    rw [disjoint_left]
    rintro _ ⟨F, hF, rfl⟩
    exact (ht F hF).2
  obtain ⟨δ, hδ, hd⟩ := hdisj.exists_thickenings (hZfin.image p).isCompact
    (isCompact_segment _ _).isClosed
  set U := thickening δ G with hUdef
  have hUo : IsOpen U := isOpen_thickening
  have hUc : Convex ℝ U := (convex_segment _ _).thickening δ
  have hGU : G ⊆ U := self_subset_thickening hδ G
  have hpU (F : Set E) (hF : F ∈ Z) : p F ∉ U := fun h =>
    disjoint_left.1 hd (self_subset_thickening hδ _ (mem_image_of_mem p hF)) h
  -- the segments without the neighbourhood
  obtain ⟨j₀, hj₀⟩ := hpS F₀ hF₀
  have hsplit (i : ι) : ∃ p₁ q₁ p₂ q₂ : E, (segments a b i \ U).Nonempty →
      segments a b i \ U = segment ℝ p₁ q₁ ∪ segment ℝ p₂ q₂ := by
    by_cases h : (segments a b i \ U).Nonempty
    · obtain ⟨p₁, q₁, p₂, q₂, h1⟩ := exists_segments_sdiff hUo hUc _ _ h
      exact ⟨p₁, q₁, p₂, q₂, fun _ => h1⟩
    · exact ⟨c, c, c, c, fun h' => (h h').elim⟩
  choose p₁ q₁ p₂ q₂ hpq using hsplit
  let f : ι → ι := fun i => if (segments a b i \ U).Nonempty then i else j₀
  have hf (i : ι) : (segments a b (f i) \ U).Nonempty := by
    by_cases h : (segments a b i \ U).Nonempty
    · simpa only [f, ite_eq_left h] using h
    · have h1 : f i = j₀ := ite_eq_right h
      rw [h1]
      exact ⟨p F₀, hj₀, hpU F₀ hF₀⟩
  let a' : ι × Bool → E := fun e => cond e.2 (p₁ (f e.1)) (p₂ (f e.1))
  let b' : ι × Bool → E := fun e => cond e.2 (q₁ (f e.1)) (q₂ (f e.1))
  have hsub (e : ι × Bool) : segments a' b' e ⊆ segments a b (f e.1) \ U := by
    rw [hpq _ (hf e.1)]
    rcases e with ⟨i, _ | _⟩
    exacts [subset_union_right, subset_union_left]
  have hsup {i : ι} {x : E} (hx : x ∈ segments a b i) (hxU : x ∉ U) :
      ∃ e, x ∈ segments a' b' e ∧ f e.1 = i := by
    have h1 : f i = i := ite_eq_left ⟨x, hx, hxU⟩
    have h2 : x ∈ segment ℝ (p₁ i) (q₁ i) ∪ segment ℝ (p₂ i) (q₂ i) :=
      (hpq i ⟨x, hx, hxU⟩).le ⟨hx, hxU⟩
    rcases h2 with h2 | h2
    · exact ⟨(i, true), by simpa only [segments, a', b', h1, Bool.cond_true] using h2, h1⟩
    · exact ⟨(i, false), by simpa only [segments, a', b', h1, Bool.cond_false] using h2, h1⟩
  have hcompl {A : Set E} (hA : ∀ i, ∀ x ∈ A, x ∈ segments a b i → x ∈ U) :
      A ⊆ (⋃ e, segments a' b' e)ᶜ := by
    intro x hx hx'
    obtain ⟨e, he⟩ := mem_iUnion.1 hx'
    have h1 := hsub e he
    exact h1.2 (hA _ x hx h1.1)
  -- the cell that contains the neighbourhood
  have hy₀ : t • u + c ∈ U := hGU (left_mem_segment ℝ _ _)
  have hUS : U ⊆ (⋃ e, segments a' b' e)ᶜ := hcompl fun _ _ hx _ => hx
  set C' := SetArrangement.face (segments a' b') (t • u + c) with hC'def
  have hC' : C' ∈ SetArrangement.cells (segments a' b') :=
    SetArrangement.face_mem_cells (hUS hy₀)
  have hDC (F : Set E) (hF : F ∈ Z) : D F ⊆ C' := by
    have h1 : IsPreconnected (D F) := by
      obtain ⟨x, hx⟩ := (hD F hF).1
      exact hx ▸ SetArrangement.isConnected_face.isPreconnected
    have h2 : t • u + y F ∈ U := hGU ((mem_segment_translate ℝ (t • u)).2 (hy' F hF))
    have h3 : IsPreconnected (D F ∪ U) :=
      IsPreconnected.union _ (ht F hF).1 h2 h1 hUc.isPreconnected
    have h4 : D F ∪ U ⊆ (⋃ e, segments a' b' e)ᶜ := by
      refine union_subset (hcompl fun i x hx hxi => ?_) hUS
      exact (disjoint_left.1 ((hD F hF).2 i) hx hxi).elim
    refine subset_union_left.trans (SetArrangement.subset_face h3 (Or.inr hy₀) ?_)
    rwa [SetArrangement.membershipClass_of_notMem (hUS hy₀)]
  -- the faces of the points
  have hpS' (F : Set E) (hF : F ∈ Z) : ∃ e, p F ∈ segments a' b' e := by
    obtain ⟨i, hi⟩ := hpS F hF
    obtain ⟨e, he, -⟩ := hsup hi (hpU F hF)
    exact ⟨e, he⟩
  have hmaps : MapsTo (fun F => SetArrangement.face (segments a' b') (p F)) Z
      (SetArrangement.boundaryFaces (segments a' b') C') := by
    intro F hF
    have hmem : SetArrangement.face (segments a' b') (p F) ∈
      SetArrangement.faces (segments a' b') := ⟨p F, rfl⟩
    refine (SetArrangement.mem_boundaryFaces_iff (isClosed_segments a' b') hC' hmem).2 ⟨?_, ?_⟩
    · intro h
      obtain ⟨e, he⟩ := hpS' F hF
      exact disjoint_left.1 (hC'.2 e) (h ▸ SetArrangement.mem_face_self) he
    · exact subset_closure_of_mem hE hC' hmem SetArrangement.mem_face_self
        (closure_mono (hDC F hF) (hcl F hF (hp F hF)))
  have hface (F : Set E) (hF : F ∈ Z) : SetArrangement.face (segments a' b') (p F) ⊆ F := by
    rw [SetArrangement.eq_face_of_mem hF.1.1 (hp F hF)]
    conv_lhs => rw [← SetArrangement.eq_face_of_mem hF.1.1 (hp F hF)]
    refine SetArrangement.subset_face SetArrangement.isConnected_face.isPreconnected
      SetArrangement.mem_face_self fun z hz i => ?_
    have hz' := SetArrangement.face_subset hz
    have hzU : z ∉ U := by
      obtain ⟨e, he⟩ := hpS' F hF
      exact (hsub e ((hz' e).2 he)).2
    constructor
    · intro h
      obtain ⟨e, he, rfl⟩ := hsup h hzU
      exact (hsub e ((hz' e).1 he)).1
    · intro h
      obtain ⟨e, he, rfl⟩ := hsup h (hpU F hF)
      exact (hsub e ((hz' e).2 he)).1
  have hinj : InjOn (fun F => SetArrangement.face (segments a' b') (p F)) Z := by
    intro F hF F' hF' h
    have h1 : p F' ∈ SetArrangement.face (segments a' b') (p F) :=
      (show SetArrangement.face (segments a' b') (p F) = _ from h) ▸ SetArrangement.mem_face_self
    exact SetArrangement.eq_of_mem_of_mem hF.1.1 hF'.1.1 (hface F hF h1) (hp F' hF')
  exact (ncard_le_ncard_of_injOn _ hmaps hinj
    ((ncard_faces_le hE a' b').1.subset fun _ h => h.1)).trans (hk a' b' C' hC')

/-! ### The maximal complexity of cells and zones -/

variable (E) in
/-- **The maximal complexity of a cell**: the maximal number of vertices and edges on the boundary
of a cell in an arrangement of `n` segments in `E`. -/
def maxCellComplexity (n : ℕ) : ℕ :=
  sSup {k | ∃ a b : Fin n → E, ∃ C ∈ SetArrangement.cells (segments a b),
    (SetArrangement.boundaryFaces (segments a b) C).ncard = k}

variable (E) in
/-- **The maximal complexity of a zone**: the maximal number of vertices and edges in the zone of a
segment in an arrangement of `n` segments in `E`. -/
def maxZoneComplexity (n : ℕ) : ℕ :=
  sSup {k | ∃ (a b : Fin n → E) (c d : E), (SetArrangement.zone (segments a b) (segment ℝ c d) \
    SetArrangement.cells (segments a b)).ncard = k}

/-- **The maximal complexity of a cell of `n` segments is `O(n α(n))`.** -/
theorem maxCellComplexity_le (hE : finrank ℝ E = 2) (n : ℕ) :
    maxCellComplexity E n ≤ 2558 * n * inverseAckermann n := by
  refine csSup_le' ?_
  rintro _ ⟨a, b, C, hC, rfl⟩
  simpa using ncard_boundaryFaces_le hE hC

/-- The complexity of a cell is at most the maximum for the number of the segments. -/
theorem ncard_boundaryFaces_le_maxCellComplexity [Fintype ι] (hE : finrank ℝ E = 2) {C : Set E}
    (hC : C ∈ SetArrangement.cells (segments a b)) :
    (SetArrangement.boundaryFaces (segments a b) C).ncard ≤
      maxCellComplexity E (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  have h1 : SetArrangement.faces (segments (a ∘ e) (b ∘ e)) =
      SetArrangement.faces (segments a b) := by
    refine congrArg range (funext fun x => ?_)
    have h2 : SetArrangement.membershipClass (segments (a ∘ e) (b ∘ e)) x =
        SetArrangement.membershipClass (segments a b) x :=
      Set.ext fun y => ⟨fun h i => by
        obtain ⟨j, rfl⟩ := e.surjective i
        exact h j, fun h i => h (e i)⟩
    rw [SetArrangement.face, h2]
    rfl
  have h3 : SetArrangement.boundaryFaces (segments a b) C =
      SetArrangement.boundaryFaces (segments (a ∘ e) (b ∘ e)) C := by
    rw [SetArrangement.boundaryFaces, SetArrangement.boundaryFaces, h1]
  refine le_csSup ⟨2558 * Fintype.card ι * inverseAckermann (Fintype.card ι), ?_⟩
    ⟨a ∘ e, b ∘ e, C, ⟨h1 ▸ hC.1, fun i => hC.2 (e i)⟩, by rw [h3]⟩
  rintro _ ⟨a, b, C, hC, rfl⟩
  simpa using ncard_boundaryFaces_le hE hC

/-- **The zone of a segment and the cells of twice as many segments**: the zone of a segment in an
arrangement of `n` segments has at most as many vertices and edges as a cell in an arrangement of
`2 n` segments can have on its boundary. -/
theorem ncard_zone_le [Fintype ι] (hE : finrank ℝ E = 2) (a b : ι → E) (c d : E) :
    (SetArrangement.zone (segments a b) (segment ℝ c d) \
      SetArrangement.cells (segments a b)).ncard ≤ maxCellComplexity E (2 * Fintype.card ι) := by
  refine ncard_zone_sdiff_cells_le hE a b c d fun a' b' C hC => ?_
  have h := ncard_boundaryFaces_le_maxCellComplexity hE hC
  rwa [Fintype.card_prod, Fintype.card_bool, mul_comm] at h

theorem maxZoneComplexity_le_maxCellComplexity (hE : finrank ℝ E = 2) (n : ℕ) :
    maxZoneComplexity E n ≤ maxCellComplexity E (2 * n) := by
  refine csSup_le' ?_
  rintro _ ⟨a, b, c, d, rfl⟩
  simpa using ncard_zone_le hE a b c d

/-- The vertices and edges in the zone of a point of a cell are those on the boundary of the
cell. -/
theorem zone_segment_self_sdiff_cells [Finite ι] {C : Set E}
    (hC : C ∈ SetArrangement.cells (segments a b)) {x : E} (hx : x ∈ C) :
    SetArrangement.zone (segments a b) (segment ℝ x x) \ SetArrangement.cells (segments a b) =
      SetArrangement.boundaryFaces (segments a b) C := by
  have hxS : x ∉ ⋃ i, segments a b i :=
    disjoint_left.1 (SetArrangement.disjoint_iUnion_of_mem_cells hC) hx
  rw [segment_same, SetArrangement.zone_singleton (isClosed_segments a b) hxS,
    ← SetArrangement.eq_face_of_mem hC.1 hx]
  ext F
  constructor
  · rintro ⟨rfl | hF, h⟩
    exacts [(h hC).elim, hF]
  · exact fun hF => ⟨Or.inr hF,
      SetArrangement.notMem_cells_of_mem_boundaryFaces (isClosed_segments a b) hC hF⟩

theorem maxCellComplexity_le_maxZoneComplexity (hE : finrank ℝ E = 2) (n : ℕ) :
    maxCellComplexity E n ≤ maxZoneComplexity E n := by
  refine csSup_le' ?_
  rintro _ ⟨a, b, C, hC, rfl⟩
  obtain ⟨x, hx⟩ := SetArrangement.nonempty_of_mem_faces hC.1
  refine le_csSup ⟨maxCellComplexity E (2 * n), ?_⟩
    ⟨a, b, x, x, by rw [zone_segment_self_sdiff_cells hC hx]⟩
  rintro _ ⟨a, b, c, d, rfl⟩
  simpa using ncard_zone_le hE a b c d

end TopComb.SegmentArrangement
