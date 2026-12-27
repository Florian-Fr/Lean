module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import TopComb.LowerEnvelopes.Segments

/-!
# Vertices of the lower envelope of segments

Let `n` segments in the plane be given such that no segment is vertical and any two of them have at
most one common point. The common points of two segments on the lower envelope are the vertices of
the envelope apart from ends of segments. If such a point is not above or below an end of a segment,
then different segments are lowest immediately before and after it. Hence there are at most
`σ(n) - 1 + 2 n` vertices of this kind, where `σ(n)` is the largest number of pieces of the lower
envelope. Since `n ≤ σ(n)`, the number of vertices is of the same order as `σ(n)`.

## Main definitions

* `TopComb.LowerEnvelopes.segmentVertices S`: the first coordinates of the common points of two
  segments on the lower envelope.

## Main results

* `TopComb.LowerEnvelopes.ncard_segmentVertices_add_one_le`: at most `σ(n) - 1 + 2 n` points.
* `TopComb.LowerEnvelopes.ncard_segmentVertices_le`: at most `3 σ(n)` points.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.1.
-/

@[expose] public section

open List Filter Topology TopComb.DavenportSchinzel

namespace TopComb.LowerEnvelopes

variable {ι : Type*} {S : ι → PlaneSegment}

/-- The points of the line above which at least two of the segments have a common point on the lower
envelope. -/
def segmentVertices (S : ι → PlaneSegment) : Set ℝ :=
  {x | ∃ i j, i ≠ j ∧ x ∈ (S i).dom ∧ x ∈ (S j).dom ∧ (S i).eval x = (S j).eval x ∧
    ∀ k, x ∈ (S k).dom → (S i).eval x ≤ (S k).eval x}

theorem finite_segmentVertices [Finite ι] (hS : ∀ i j, i ≠ j →
    {x ∈ (S i).dom ∩ (S j).dom | (S i).eval x = (S j).eval x}.Subsingleton) :
    (segmentVertices S).Finite := by
  refine (Set.finite_iUnion fun p : {p : ι × ι // p.1 ≠ p.2} => (hS p.1.1 p.1.2 p.2).finite).subset
    ?_
  rintro x ⟨i, j, hij, hi, hj, hx, -⟩
  exact Set.mem_iUnion.2 ⟨⟨(i, j), hij⟩, ⟨hi, hj⟩, hx⟩

/-- A segment with a common point of the lower envelope that lies below all other segments through
this point on one side is the lowest one near the point on this side. -/
private theorem eventually_isLowestAt [Finite ι] {x : ℝ} {F : Filter ℝ} (hF : F ≤ 𝓝 x)
    (hx : ∀ i, x ≠ (S i).left ∧ x ≠ (S i).right) {a : ι} (ha : x ∈ (S a).dom)
    (hmin : ∀ k, x ∈ (S k).dom → (S a).eval x ≤ (S k).eval x)
    (h : ∀ j, j ≠ a → x ∈ (S j).dom → (S j).eval x = (S a).eval x →
      ∀ᶠ y in F, (S a).eval y < (S j).eval y) :
    ∀ᶠ y in F, IsLowestAt (fun i => (S i).dom) (fun i => (S i).eval) a y := by
  refine Filter.Eventually.and (hF (Icc_mem_nhds (ha.1.lt_of_ne (hx a).1.symm)
    (ha.2.lt_of_ne (hx a).2))) (eventually_all.2 fun j => ?_)
  by_cases hj : j = a
  · exact Eventually.of_forall fun y h => absurd hj h
  by_cases hxj : x ∈ (S j).dom
  · rcases (hmin j hxj).eq_or_lt with h1 | h1
    · exact (h j hj hxj h1.symm).mono fun y hy _ _ => hy
    · have h2 : ∀ᶠ y in 𝓝 x, (S a).eval y < (S j).eval y :=
        (S a).continuous_eval.continuousAt.eventually_lt (S j).continuous_eval.continuousAt h1
      exact (h2.filter_mono hF).mono fun y hy _ _ => hy
  · have h2 : ∀ᶠ y in 𝓝 x, y ∈ (S j).domᶜ := isClosed_Icc.isOpen_compl.mem_nhds hxj
    exact (h2.filter_mono hF).mono fun y hy _ hy' => absurd hy' hy

/-- Different segments are lowest immediately before and after a vertex. -/
private theorem exists_lowest_ne [Finite ι] (hS : ∀ i j, i ≠ j →
    {x ∈ (S i).dom ∩ (S j).dom | (S i).eval x = (S j).eval x}.Subsingleton) {x : ℝ}
    (hx : ∀ i, x ≠ (S i).left ∧ x ≠ (S i).right) (hV : x ∈ segmentVertices S) :
    ∃ a b, a ≠ b ∧
      (∀ᶠ y in 𝓝[<] x, IsLowestAt (fun i => (S i).dom) (fun i => (S i).eval) a y) ∧
      ∀ᶠ y in 𝓝[>] x, IsLowestAt (fun i => (S i).dom) (fun i => (S i).eval) b y := by
  obtain ⟨i, j, hij, hi, hj, hxij, hmin⟩ := hV
  set M : Set ι := {k | x ∈ (S k).dom ∧ (S k).eval x = (S i).eval x} with hM
  have hiM : i ∈ M := ⟨hi, rfl⟩
  have hjM : j ∈ M := ⟨hj, hxij.symm⟩
  -- the segments through the point have different slopes
  have hslope : ∀ k ∈ M, ∀ l ∈ M, k ≠ l → (S k).slope ≠ (S l).slope := by
    intro k hk l hl hkl h
    have h1 : ∀ y, (S k).eval y = (S l).eval y := by
      have := hk.2.trans hl.2.symm
      simp only [PlaneSegment.eval, h] at this ⊢
      exact fun y => by linarith
    have h2 : ∀ᶠ y in 𝓝 x, y ∈ (S k).dom ∩ (S l).dom :=
      inter_mem (Icc_mem_nhds (hk.1.1.lt_of_ne (hx k).1.symm) (hk.1.2.lt_of_ne (hx k).2))
        (Icc_mem_nhds (hl.1.1.lt_of_ne (hx l).1.symm) (hl.1.2.lt_of_ne (hx l).2))
    obtain ⟨y, hy, hy'⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi x))).exists
    exact (ne_of_gt hy') (hS k l hkl ⟨hy, h1 y⟩ ⟨⟨hk.1, hl.1⟩, h1 x⟩)
  obtain ⟨a, haM, ha⟩ := M.toFinite.exists_maximalFor (fun k => (S k).slope) M ⟨i, hiM⟩
  obtain ⟨b, hbM, hb⟩ := M.toFinite.exists_minimalFor (fun k => (S k).slope) M ⟨i, hiM⟩
  have ha' : ∀ k ∈ M, k ≠ a → (S k).slope < (S a).slope := fun k hk hka =>
    lt_of_le_of_ne (le_of_not_gt fun h => h.not_ge (ha hk h.le)) (hslope k hk a haM hka)
  have hb' : ∀ k ∈ M, k ≠ b → (S b).slope < (S k).slope := fun k hk hkb =>
    lt_of_le_of_ne (le_of_not_gt fun h => h.not_ge (hb hk h.le)) (hslope k hk b hbM hkb).symm
  refine ⟨a, b, ?_, eventually_isLowestAt nhdsWithin_le_nhds hx haM.1
    (fun k hk => haM.2.trans_le (hmin k hk)) fun k hk hxk hk' => ?_,
    eventually_isLowestAt nhdsWithin_le_nhds hx hbM.1
    (fun k hk => hbM.2.trans_le (hmin k hk)) fun k hk hxk hk' => ?_⟩
  · rintro rfl
    by_cases hia : i = a
    · exact lt_asymm (ha' j hjM fun h => hij (hia.trans h.symm))
        (hb' j hjM fun h => hij (hia.trans h.symm))
    · exact lt_asymm (ha' i hiM hia) (hb' i hiM hia)
  · refine eventually_nhdsWithin_of_forall fun y (hy : y < x) => ?_
    have h1 := ha' k ⟨hxk, hk'.trans haM.2⟩ hk
    simp only [PlaneSegment.eval] at hk' ⊢
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hy)]
  · refine eventually_nhdsWithin_of_forall fun y (hy : x < y) => ?_
    have h1 := hb' k ⟨hxk, hk'.trans hbM.2⟩ hk
    simp only [PlaneSegment.eval] at hk' ⊢
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hy)]

private theorem exists_word_segments [Finite ι] (hS : ∀ i j, i ≠ j →
    {x ∈ (S i).dom ∩ (S j).dom | (S i).eval x = (S j).eval x}.Subsingleton) (l : List ℝ) :
    ∀ p : ℝ, (p :: l).Pairwise (· < ·) →
      (∀ x ∈ l, x ∈ segmentVertices S ∧ ∀ i, x ≠ (S i).left ∧ x ≠ (S i).right) →
      ∃ (w : List ι) (t : List ℝ), l.length + min 1 l.length ≤ w.length ∧ w.IsChain (· ≠ ·) ∧
        (p :: t).Pairwise (· < ·) ∧
          Forall₂ (IsLowestAt (fun i => (S i).dom) (fun i => (S i).eval)) w t := by
  induction l with
  | nil => exact fun p _ _ => ⟨[], [], by simp, isChain_nil, pairwise_singleton _ p, Forall₂.nil⟩
  | cons v l ih =>
    intro p hl hV
    obtain ⟨hpv, hl'⟩ := pairwise_cons.1 hl
    replace hpv := hpv v mem_cons_self
    obtain ⟨hvl, hl''⟩ := pairwise_cons.1 hl'
    obtain ⟨q, hvq, hq⟩ : ∃ q, v < q ∧ ∀ u ∈ l, q < u := by
      cases l with
      | nil => exact ⟨v + 1, lt_add_one v, by simp⟩
      | cons u l =>
        obtain ⟨q, h1, h2⟩ := exists_between (hvl u mem_cons_self)
        refine ⟨q, h1, fun u' hu' => ?_⟩
        rcases mem_cons.1 hu' with rfl | hu'
        exacts [h2, h2.trans ((pairwise_cons.1 hl'').1 u' hu')]
    obtain ⟨a, b, hab, ha, hb⟩ := exists_lowest_ne hS (hV v mem_cons_self).2 (hV v mem_cons_self).1
    obtain ⟨y, hy, hy'⟩ := (ha.and (Ioo_mem_nhdsLT hpv)).exists
    obtain ⟨z, hz, hz'⟩ := (hb.and (Ioo_mem_nhdsGT hvq)).exists
    obtain ⟨w, t, h1, h2, h3, h4⟩ := ih z (pairwise_cons.2
      ⟨fun u hu => hz'.2.trans (hq u hu), hl''⟩) fun x hx => hV x (mem_cons_of_mem _ hx)
    have hyz : y < z := hy'.2.trans hz'.1
    obtain ⟨h5, h6⟩ := pairwise_cons.1 h3
    by_cases hbw : b ∈ w.head?
    · refine ⟨a :: w, y :: t, ?_, isChain_cons.2 ⟨fun c hc => ?_, h2⟩, pairwise_cons.2
        ⟨fun x hx => ?_, pairwise_cons.2 ⟨fun x hx => hyz.trans (h5 x hx), h6⟩⟩, Forall₂.cons hy h4⟩
      · have := length_pos_of_mem (mem_of_mem_head? hbw)
        simp only [length_cons]
        omega
      · rwa [Option.mem_unique hc hbw]
      · rcases mem_cons.1 hx with rfl | hx
        exacts [hy'.1, hy'.1.trans (hyz.trans (h5 x hx))]
    · refine ⟨a :: b :: w, y :: z :: t, ?_, isChain_cons_cons.2 ⟨hab, isChain_cons.2
        ⟨fun c hc => ?_, h2⟩⟩, pairwise_cons.2 ⟨fun x hx => ?_, pairwise_cons.2
        ⟨fun x hx => ?_, h3⟩⟩, Forall₂.cons hy (Forall₂.cons hz h4)⟩
      · simp only [length_cons]
        omega
      · rintro rfl
        exact hbw hc
      · rcases mem_cons.1 hx with rfl | hx
        · exact hy'.1
        · rcases mem_cons.1 hx with rfl | hx
          exacts [hy'.1.trans hyz, hy'.1.trans (hyz.trans (h5 x hx))]
      · rcases mem_cons.1 hx with rfl | hx
        exacts [hyz, hyz.trans (h5 x hx)]

/-- **Vertices and pieces of the lower envelope of segments.** If any two of `n ≥ 1` segments have
at most one common point, then at most `σ(n) - 1 + 2 n` points of the lower envelope belong to at
least two segments. -/
theorem ncard_segmentVertices_add_one_le [Fintype ι] [Nonempty ι] (hS : ∀ i j, i ≠ j →
    {x ∈ (S i).dom ∩ (S j).dom | (S i).eval x = (S j).eval x}.Subsingleton) :
    (segmentVertices S).ncard + 1 ≤ maxSegmentPieces (Fintype.card ι) + 2 * Fintype.card ι := by
  set E : Set ℝ := Set.range (fun i => (S i).left) ∪ Set.range fun i => (S i).right with hE
  have hEc : E.ncard ≤ 2 * Fintype.card ι := by
    refine (Set.ncard_union_le _ _).trans ?_
    have h : ∀ g : ι → ℝ, (Set.range g).ncard ≤ Fintype.card ι := fun g => by
      rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_image_le Set.finite_univ
    have h1 := h fun i => (S i).left
    have h2 := h fun i => (S i).right
    omega
  have hEf : E.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hfin : (segmentVertices S \ E).Finite := (finite_segmentVertices hS).sdiff
  have key : (segmentVertices S \ E).ncard + 1 ≤ maxSegmentPieces (Fintype.card ι) := by
    rcases Set.eq_empty_or_nonempty (segmentVertices S \ E) with h0 | h0
    · rw [h0, Set.ncard_empty]
      exact (Nat.succ_le_of_lt Fintype.card_pos).trans (le_maxSegmentPieces _)
    · obtain ⟨c, hc⟩ := hfin.bddBelow
      obtain ⟨w, t, h1, h2, h3, h4⟩ := exists_word_segments hS (hfin.toFinset.sort (· ≤ ·))
        (c - 1) (pairwise_cons.2 ⟨fun u hu => (sub_one_lt c).trans_le (hc (by simpa using hu)),
          (Finset.sortedLT_sort _).pairwise⟩) fun x hx => by
        replace hx : x ∈ segmentVertices S \ E := by simpa using hx
        exact ⟨hx.1, fun i => ⟨fun h => hx.2 (Or.inl ⟨i, h.symm⟩),
          fun h => hx.2 (Or.inr ⟨i, h.symm⟩)⟩⟩
      have h5 : IsSegmentEnvelopeWord S w :=
        ⟨h2, hasWitnesses_iff_exists_forall₂.2 ⟨t, (pairwise_cons.1 h3).2, h4⟩⟩
      have h6 := h5.length_le_maxSegmentPieces le_rfl
      have h7 := (Set.ncard_pos hfin).2 h0
      rw [Finset.length_sort, ← Set.ncard_eq_toFinset_card _ hfin] at h1
      omega
  have h1 : (segmentVertices S).ncard ≤ (segmentVertices S \ E).ncard + E.ncard :=
    Set.ncard_le_ncard_sdiff_add_ncard _ _ hEf
  omega

/-- If any two of `n` segments have at most one common point, then at most `3 σ(n)` points of the
lower envelope belong to at least two segments. -/
theorem ncard_segmentVertices_le [Fintype ι] (hS : ∀ i j, i ≠ j →
    {x ∈ (S i).dom ∩ (S j).dom | (S i).eval x = (S j).eval x}.Subsingleton) :
    (segmentVertices S).ncard ≤ 3 * maxSegmentPieces (Fintype.card ι) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : segmentVertices S = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨i, _⟩ => h.elim i
    rw [this, Set.ncard_empty]
    exact Nat.zero_le _
  | inr h =>
    have h1 := ncard_segmentVertices_add_one_le hS
    have h2 := le_maxSegmentPieces (Fintype.card ι)
    omega

end TopComb.LowerEnvelopes
