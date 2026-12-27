module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import TopComb.LowerEnvelopes.Segments
public import TopComb.Probability.ConfigurationCounts

/-!
# Crossings of segments with small level

Let `i ↦ a i * t + b i` be affine functions on the intervals `[l i, r i]`, for `n` indices `i`. The
intervals may be empty or consist of one point, and the segments may overlap. A crossing is a point
of the plane in which two of the segments with different slopes meet, not in an end of one of these
two segments. Its level is the number of segments that pass strictly below it.

The number of crossings on the lower envelope is smaller than the largest number `σ(n)` of pieces of
the lower envelope of `n` segments. By random samples the number of crossings of level at most `k`
is of order `(k + 1) ^ 2 σ(⌊n / (k + 1)⌋)`.

## Main definitions

* `TopComb.LowerEnvelopes.SegmentFamily ι`: the numbers `a i`, `b i`, `l i`, `r i`.
* `TopComb.LowerEnvelopes.SegmentFamily.lowest`: the indices of the lowest segments above a point.
* `TopComb.LowerEnvelopes.SegmentFamily.crossings k`: the crossings of level at most `k`.
* `TopComb.LowerEnvelopes.SegmentFamily.changes`: the points of the line at which the set of the
  lowest segments is not locally constant.

## Main results

* `TopComb.LowerEnvelopes.SegmentFamily.ncard_lowCrossings_add_one_le`: at most `σ(n) - 1` points of
  the line lie below crossings on the lower envelope.
* `TopComb.LowerEnvelopes.SegmentFamily.ncard_crossings_le`: at most
  `12 (k + 1) ^ 2 σ(⌊n / (k + 1)⌋)` crossings of level at most `k`, for `k < n`.
* `TopComb.LowerEnvelopes.SegmentFamily.ncard_changes_le`: the set of the lowest segments changes at
  most `3 σ(n)` times.

## References

* K. L. Clarkson, P. W. Shor, *Applications of random sampling in computational geometry, II*,
  Discrete Comput. Geom. 4 (1989), 387–421.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open List Filter Topology TopComb.DavenportSchinzel

namespace TopComb.LowerEnvelopes

/-- **A family of segments** in the plane: the graphs of the functions `t ↦ a i * t + b i` on the
intervals `[l i, r i]`, which may be empty. -/
structure SegmentFamily (ι : Type*) where
  /-- The slopes. -/
  a : ι → ℝ
  /-- The values at `0`. -/
  b : ι → ℝ
  /-- The left ends of the intervals. -/
  l : ι → ℝ
  /-- The right ends of the intervals. -/
  r : ι → ℝ

namespace SegmentFamily

variable {ι κ : Type*} (F : SegmentFamily ι)

/-- The value of the `i`-th function at `t`. -/
def val (i : ι) (t : ℝ) : ℝ := F.a i * t + F.b i

/-- The interval of the `i`-th function. -/
def dom (i : ι) : Set ℝ := Set.Icc (F.l i) (F.r i)

/-- The indices of the lowest segments above `t`. -/
def lowest (t : ℝ) : Set ι := {i | t ∈ F.dom i ∧ ∀ j, t ∈ F.dom j → F.val i t ≤ F.val j t}

/-- The points `t` of the line above which two segments with different slopes meet on the lower
envelope, not in an end of one of these two segments. -/
def lowCrossings : Set ℝ :=
  {t | ∃ i j, F.a i ≠ F.a j ∧ t ∈ Set.Ioo (F.l i) (F.r i) ∧ t ∈ Set.Ioo (F.l j) (F.r j) ∧
    F.val i t = F.val j t ∧ i ∈ F.lowest t}

/-- **The crossings of level at most `k`**: the points of the plane in which two segments with
different slopes meet, not in an end of one of them, and such that at most `k` segments pass
strictly below the point. -/
def crossings (k : ℕ) : Set (ℝ × ℝ) :=
  {v | (∃ i j, F.a i ≠ F.a j ∧ v.1 ∈ Set.Ioo (F.l i) (F.r i) ∧ v.1 ∈ Set.Ioo (F.l j) (F.r j) ∧
    F.val i v.1 = v.2 ∧ F.val j v.1 = v.2) ∧
    {m | v.1 ∈ F.dom m ∧ F.val m v.1 < v.2}.ncard ≤ k}

/-- The points of the line at which the set of the lowest segments is not locally constant. -/
def changes : Set ℝ := {t | ¬ ∀ᶠ s in 𝓝 t, F.lowest s = F.lowest t}

/-- The subfamily for the indices `e j`. -/
def comap (e : κ → ι) : SegmentFamily κ := ⟨F.a ∘ e, F.b ∘ e, F.l ∘ e, F.r ∘ e⟩

theorem continuous_val (i : ι) : Continuous (F.val i) :=
  (continuous_const.mul continuous_id).add continuous_const

/-! ### The lowest segments near a point -/

private theorem eventually_sign_left (α β t : ℝ) : (∀ᶠ y in 𝓝[<] t, 0 < α * y + β) ∨
    (∀ᶠ y in 𝓝[<] t, α * y + β = 0) ∨ ∀ᶠ y in 𝓝[<] t, α * y + β < 0 := by
  have hc : Continuous fun y : ℝ => α * y + β :=
    (continuous_const.mul continuous_id).add continuous_const
  rcases lt_trichotomy (α * t + β) 0 with h | h | h
  · exact Or.inr (Or.inr ((hc.continuousAt.eventually_lt continuousAt_const h).filter_mono
      nhdsWithin_le_nhds))
  · rcases lt_trichotomy α 0 with h1 | h1 | h1
    · refine Or.inl (eventually_nhdsWithin_of_forall fun y (hy : y < t) => ?_)
      nlinarith
    · refine Or.inr (Or.inl (Eventually.of_forall fun y => ?_))
      subst h1
      linarith
    · refine Or.inr (Or.inr (eventually_nhdsWithin_of_forall fun y (hy : y < t) => ?_))
      nlinarith
  · exact Or.inl ((continuousAt_const.eventually_lt hc.continuousAt h).filter_mono
      nhdsWithin_le_nhds)

private theorem eventually_sign_right (α β t : ℝ) : (∀ᶠ y in 𝓝[>] t, 0 < α * y + β) ∨
    (∀ᶠ y in 𝓝[>] t, α * y + β = 0) ∨ ∀ᶠ y in 𝓝[>] t, α * y + β < 0 := by
  have hc : Continuous fun y : ℝ => α * y + β :=
    (continuous_const.mul continuous_id).add continuous_const
  rcases lt_trichotomy (α * t + β) 0 with h | h | h
  · exact Or.inr (Or.inr ((hc.continuousAt.eventually_lt continuousAt_const h).filter_mono
      nhdsWithin_le_nhds))
  · rcases lt_trichotomy α 0 with h1 | h1 | h1
    · refine Or.inr (Or.inr (eventually_nhdsWithin_of_forall fun y (hy : t < y) => ?_))
      nlinarith
    · refine Or.inr (Or.inl (Eventually.of_forall fun y => ?_))
      subst h1
      linarith
    · refine Or.inl (eventually_nhdsWithin_of_forall fun y (hy : t < y) => ?_)
      nlinarith
  · exact Or.inl ((continuousAt_const.eventually_lt hc.continuousAt h).filter_mono
      nhdsWithin_le_nhds)

/-- The segment `i` is the lowest one above `y`; for segments with the same value the one with the
smaller number `ν i` is preferred. The interval of `i` has more than one point. -/
private def First (ν : ι → ℝ) (i : ι) (y : ℝ) : Prop :=
  (y ∈ F.dom i ∧ F.l i < F.r i) ∧
    ∀ j, j ≠ i → y ∈ F.dom j → F.val i y < F.val j y ∨ F.val i y = F.val j y ∧ ν i < ν j

private theorem exists_eventually_first [Finite ι] {ν : ι → ℝ} (hν : Function.Injective ν)
    {G : Filter ℝ} [G.NeBot] (hne : ∀ y, ∀ᶠ z in G, z ≠ y)
    (hG : ∀ α β : ℝ, (∀ᶠ y in G, 0 < α * y + β) ∨ (∀ᶠ y in G, α * y + β = 0) ∨
      ∀ᶠ y in G, α * y + β < 0) {i₀ : ι} (hi₀ : ∀ᶠ y in G, y ∈ F.dom i₀) :
    ∃ i, ∀ᶠ y in G, F.First ν i y := by
  have hdom : ∀ i, (∀ᶠ y in G, y ∈ F.dom i) ∨ ∀ᶠ y in G, y ∉ F.dom i := by
    intro i
    have h1 : (∀ᶠ y in G, F.l i ≤ y) ∨ ∀ᶠ y in G, ¬ F.l i ≤ y := by
      rcases hG 1 (-F.l i) with h | h | h
      · exact Or.inl (h.mono fun y hy => by linarith)
      · exact Or.inl (h.mono fun y hy => by linarith)
      · exact Or.inr (h.mono fun y hy => by linarith)
    have h2 : (∀ᶠ y in G, y ≤ F.r i) ∨ ∀ᶠ y in G, ¬ y ≤ F.r i := by
      rcases hG 1 (-F.r i) with h | h | h
      · exact Or.inr (h.mono fun y hy => by linarith)
      · exact Or.inl (h.mono fun y hy => by linarith)
      · exact Or.inl (h.mono fun y hy => by linarith)
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact Or.inl (h1.and h2)
      · exact Or.inr (h2.mono fun y hy h => hy h.2)
    · exact Or.inr (h1.mono fun y hy h => hy h.1)
  let r : ι → ι → ℝ → Prop := fun i j y =>
    F.val i y < F.val j y ∨ F.val i y = F.val j y ∧ ν i < ν j
  have hr : ∀ i j, (∀ᶠ y in G, r i j y) ∨ ∀ᶠ y in G, ¬ r i j y := by
    intro i j
    simp only [r, val]
    rcases hG (F.a j - F.a i) (F.b j - F.b i) with h | h | h
    · exact Or.inl (h.mono fun y hy => Or.inl (by linarith))
    · by_cases hij : ν i < ν j
      · exact Or.inl (h.mono fun y hy => Or.inr ⟨by linarith, hij⟩)
      · exact Or.inr (h.mono fun y hy h' => h'.elim (fun h' => by linarith) fun h' => hij h'.2)
    · exact Or.inr (h.mono fun y hy h' => h'.elim (fun h' => by linarith) fun h' => by linarith)
  -- a point at which every property has its final truth value
  have h1 : ∀ᶠ y in G, ∀ i, y ∈ F.dom i → ∀ᶠ z in G, z ∈ F.dom i := by
    refine eventually_all.2 fun i => ?_
    rcases hdom i with h | h
    · exact Eventually.of_forall fun _ _ => h
    · exact h.mono fun y hy h' => absurd h' hy
  have h2 : ∀ᶠ y in G, ∀ i j, r i j y → ∀ᶠ z in G, r i j z := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    rcases hr i j with h | h
    · exact Eventually.of_forall fun _ _ => h
    · exact h.mono fun y hy h' => absurd h' hy
  have h3 : ∀ᶠ y in G, ∀ i, (∀ᶠ z in G, z ∈ F.dom i) → y ∈ F.dom i := by
    refine eventually_all.2 fun i => ?_
    by_cases h : ∀ᶠ z in G, z ∈ F.dom i
    · exact h.mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h' => absurd h' h
  obtain ⟨y, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  have : Nonempty {i // y ∈ F.dom i} := ⟨⟨i₀, h3 i₀ hi₀⟩⟩
  obtain ⟨⟨i, hi⟩, hmin⟩ := Finite.exists_min fun i : {i // y ∈ F.dom i} =>
    toLex (F.val i.1 y, ν i.1)
  refine ⟨i, ?_⟩
  have h4 : ∀ᶠ z in G, ∀ j, j ≠ i → z ∈ F.dom j → r i j z := by
    refine eventually_all.2 fun j => ?_
    by_cases hji : j = i
    · exact Eventually.of_forall fun z h => absurd hji h
    rcases hdom j with h | h
    · refine (h2 i j ?_).mono fun z hz _ _ => hz
      rcases Prod.Lex.le_iff.1 (hmin ⟨j, h3 j h⟩) with h5 | h5
      · exact Or.inl h5
      · exact Or.inr ⟨h5.1, h5.2.lt_of_ne fun h6 => hji (hν h6).symm⟩
    · exact h.mono fun z hz _ hz' => absurd hz' hz
  have h5 : F.l i < F.r i := by
    obtain ⟨z, hz, hz'⟩ := ((h1 i hi).and (hne y)).exists
    rcases lt_or_gt_of_ne hz' with h | h
    · exact hz.1.trans_lt (h.trans_le hi.2)
    · exact hi.1.trans_lt (h.trans_le hz.2)
  exact ((h1 i hi).and h4).mono fun z hz => ⟨⟨hz.1, h5⟩, hz.2⟩

/-- Different segments are lowest immediately before and after a crossing on the lower envelope. -/
private theorem exists_first_ne [Finite ι] {ν : ι → ℝ} (hν : Function.Injective ν) {t : ℝ}
    (ht : t ∈ F.lowCrossings) :
    ∃ p q, p ≠ q ∧ (∀ᶠ y in 𝓝[<] t, F.First ν p y) ∧ ∀ᶠ y in 𝓝[>] t, F.First ν q y := by
  obtain ⟨i, j, hij, hi, hj, hval, hlow⟩ := ht
  have hi' : ∀ᶠ y in 𝓝 t, y ∈ F.dom i := Icc_mem_nhds hi.1 hi.2
  have hj' : ∀ᶠ y in 𝓝 t, y ∈ F.dom j := Icc_mem_nhds hj.1 hj.2
  obtain ⟨p, hp⟩ := F.exists_eventually_first hν (G := 𝓝[<] t)
    (fun y => by
      by_cases h : y = t
      · exact h ▸ eventually_nhdsWithin_of_forall fun z hz => ne_of_lt hz
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm h)))
    (fun α β => eventually_sign_left α β t) (hi'.filter_mono nhdsWithin_le_nhds)
  obtain ⟨q, hq⟩ := F.exists_eventually_first hν (G := 𝓝[>] t)
    (fun y => by
      by_cases h : y = t
      · exact h ▸ eventually_nhdsWithin_of_forall fun z hz => ne_of_gt hz
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm h)))
    (fun α β => eventually_sign_right α β t) (hi'.filter_mono nhdsWithin_le_nhds)
  refine ⟨p, q, ?_, hp, hq⟩
  rintro rfl
  have hle : ∀ {y m}, F.First ν p y → y ∈ F.dom m → F.val p y ≤ F.val m y := by
    intro y m h hm
    by_cases hmp : m = p
    · rw [hmp]
    · exact (h.2 m hmp hm).elim le_of_lt fun h => h.1.le
  -- the slope of `p` agrees with the slope of `i` and `j`
  have key : ∀ m, t ∈ Set.Ioo (F.l m) (F.r m) → m ∈ F.lowest t → F.a m = F.a p := by
    intro m hm hml
    have hm' : ∀ᶠ y in 𝓝 t, y ∈ F.dom m := Icc_mem_nhds hm.1 hm.2
    obtain ⟨y, ⟨hy, hym⟩, hyt⟩ := ((hp.and (hm'.filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin (s := Set.Iio t))).exists
    obtain ⟨z, ⟨hz, hzm⟩, hzt⟩ := ((hq.and (hm'.filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin (s := Set.Ioi t))).exists
    have h1 := hle hy hym
    have h2 := hle hz hzm
    replace hyt : y < t := hyt
    replace hzt : t < z := hzt
    have h3 := hml.2 p ⟨hy.1.1.1.trans hyt.le, hzt.le.trans hz.1.1.2⟩
    simp only [val] at h1 h2 h3
    rcases lt_trichotomy (F.a m) (F.a p) with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  exact hij ((key i hi hlow).trans (key j hj ⟨⟨hj.1.le, hj.2.le⟩, fun m hm =>
    hval ▸ hlow.2 m hm⟩).symm)

/-! ### Words from the changes of the lowest segment -/

private theorem exists_word {Q : ι → ℝ → Prop} (l : List ℝ) :
    ∀ p : ℝ, (p :: l).Pairwise (· < ·) →
      (∀ x ∈ l, ∃ a b, a ≠ b ∧ (∀ᶠ y in 𝓝[<] x, Q a y) ∧ ∀ᶠ y in 𝓝[>] x, Q b y) →
      ∃ (w : List ι) (t : List ℝ), l.length + min 1 l.length ≤ w.length ∧ w.IsChain (· ≠ ·) ∧
        (p :: t).Pairwise (· < ·) ∧ Forall₂ Q w t := by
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
    obtain ⟨a, b, hab, ha, hb⟩ := hV v mem_cons_self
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

/-- Finitely many witness points with the lowest segments according to `First` are witness points
for nearby segments, whose lowest one is unique. -/
private theorem exists_isSegmentEnvelopeWord [Finite ι] {ν : ι → ℝ} {w : List ι} {t : List ℝ}
    (hw : w.IsChain (· ≠ ·)) (ht : t.Pairwise (· < ·)) (h : Forall₂ (F.First ν) w t) :
    ∃ S : ι → PlaneSegment, IsSegmentEnvelopeWord S w := by
  obtain ⟨R, hR⟩ := t.finite_toSet.bddAbove
  replace hR : ∀ y ∈ t, y ≤ R := fun y hy => hR hy
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ {y | y ∈ t}, ∀ i j, F.First ν i y → j ≠ i →
      y ∈ F.dom j → F.val i y + δ * ν i < F.val j y + δ * ν j := by
    refine (eventually_all_finite t.finite_toSet).2 fun y _ => eventually_all.2 fun i =>
      eventually_all.2 fun j => ?_
    by_cases h2 : F.First ν i y ∧ j ≠ i ∧ y ∈ F.dom j
    swap
    · exact Eventually.of_forall fun δ h3 h4 h5 => absurd ⟨h3, h4, h5⟩ h2
    rcases h2.1.2 j h2.2.1 h2.2.2 with h3 | ⟨h3, h4⟩
    · have hc : ∀ c d : ℝ, Tendsto (fun δ : ℝ => c + δ * d) (𝓝[>] 0) (𝓝 c) := by
        intro c d
        have : Tendsto (fun δ : ℝ => c + δ * d) (𝓝 0) (𝓝 (c + 0 * d)) :=
          (continuous_const.add (continuous_id.mul continuous_const)).tendsto _
        rw [zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact ((hc _ _).eventually_lt (hc _ _) h3).mono fun δ hδ _ _ _ => hδ
    · refine eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) _ _ _ => ?_
      have := mul_lt_mul_of_pos_left h4 hδ
      linarith
  obtain ⟨δ, hδ⟩ := h1.exists
  refine ⟨fun i => open scoped Classical in if h : F.l i < F.r i then
      ⟨F.l i, F.r i, F.a i, F.b i + δ * ν i, h⟩ else ⟨R + 1, R + 2, 0, 0, by linarith⟩, hw,
    hasWitnesses_iff_exists_forall₂.2 ⟨t, ht, ?_⟩⟩
  refine forall₂_iff_get.2 ⟨h.length_eq, fun k hk hk' => ?_⟩
  have h2 := (forall₂_iff_get.1 h).2 k hk hk'
  have h3 : t.get ⟨k, hk'⟩ ∈ t := get_mem t _
  set i := w.get ⟨k, hk⟩
  set y := t.get ⟨k, hk'⟩
  constructor
  · simp only [dite_eq_left h2.1.2]
    exact h2.1.1
  · intro j hj hyj
    by_cases h4 : F.l j < F.r j
    · simp only [dite_eq_left h4] at hyj
      have h5 := hδ y h3 i j h2 hj hyj
      simp only [dite_eq_left h2.1.2, dite_eq_left h4, PlaneSegment.eval]
      simp only [val] at h5
      linarith
    · simp only [dite_eq_right h4] at hyj
      have h5 : R + 1 ≤ y := hyj.1
      linarith [hR y h3]

/-! ### Crossings on the lower envelope -/

theorem finite_lowCrossings [Finite ι] : F.lowCrossings.Finite := by
  refine (Set.finite_iUnion fun p : {p : ι × ι // F.a p.1 ≠ F.a p.2} => Set.Subsingleton.finite
    (s := {t | F.val p.1.1 t = F.val p.1.2 t}) ?_).subset ?_
  · intro s (hs : _ = _) t (ht : _ = _)
    simp only [val] at hs ht
    have h : (F.a p.1.1 - F.a p.1.2) * (s - t) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 p.2))
  · rintro t ⟨i, j, hij, -, -, h, -⟩
    exact Set.mem_iUnion.2 ⟨⟨(i, j), hij⟩, h⟩

/-- **Crossings on the lower envelope.** For `n ≥ 1` segments, which may overlap, at most
`σ(n) - 1` points of the line lie below crossings on the lower envelope. -/
theorem ncard_lowCrossings_add_one_le [Fintype ι] [Nonempty ι] :
    F.lowCrossings.ncard + 1 ≤ maxSegmentPieces (Fintype.card ι) := by
  have hfin := F.finite_lowCrossings
  rcases Set.eq_empty_or_nonempty F.lowCrossings with h0 | h0
  · rw [h0, Set.ncard_empty]
    exact (Nat.succ_le_of_lt Fintype.card_pos).trans (le_maxSegmentPieces _)
  let ν : ι → ℝ := fun i => ((Fintype.equivFin ι i : ℕ) : ℝ)
  have hν : Function.Injective ν := fun i j h =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective h))
  obtain ⟨c, hc⟩ := hfin.bddBelow
  obtain ⟨w, t, h1, h2, h3, h4⟩ := exists_word (Q := F.First ν) (hfin.toFinset.sort (· ≤ ·))
    (c - 1) (pairwise_cons.2 ⟨fun u hu => (sub_one_lt c).trans_le (hc (by simpa using hu)),
      (Finset.sortedLT_sort _).pairwise⟩) fun x hx => F.exists_first_ne hν (by simpa using hx)
  obtain ⟨S, h5⟩ := F.exists_isSegmentEnvelopeWord h2 (pairwise_cons.1 h3).2 h4
  have h6 := h5.length_le_maxSegmentPieces le_rfl
  have h7 := (Set.ncard_pos hfin).2 h0
  rw [Finset.length_sort, ← Set.ncard_eq_toFinset_card _ hfin] at h1
  omega

/-! ### Crossings of small level -/

theorem finite_crossings [Finite ι] (k : ℕ) : (F.crossings k).Finite := by
  refine (Set.finite_iUnion fun p : {p : ι × ι // F.a p.1 ≠ F.a p.2} => Set.Subsingleton.finite
    (s := {v : ℝ × ℝ | F.val p.1.1 v.1 = v.2 ∧ F.val p.1.2 v.1 = v.2}) ?_).subset ?_
  · rintro ⟨s, y⟩ ⟨hs, hs'⟩ ⟨t, z⟩ ⟨ht, ht'⟩
    simp only [val] at hs hs' ht ht'
    have h : (F.a p.1.1 - F.a p.1.2) * (s - t) = 0 := by linarith
    obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 p.2))
    exact Prod.ext rfl (hs.symm.trans ht)
  · rintro v ⟨⟨i, j, hij, -, -, h, h'⟩, -⟩
    exact Set.mem_iUnion.2 ⟨⟨(i, j), hij⟩, h, h'⟩

/-- There are at most `C(n, 2)` crossings. -/
theorem ncard_crossings_le_choose [Fintype ι] (k : ℕ) :
    (F.crossings k).ncard ≤ (Fintype.card ι).choose 2 := by
  classical
  have h : ∀ v ∈ F.crossings k, ∃ p : Finset ι, p.card = 2 ∧ ∃ i j, p = {i, j} ∧
      F.a i ≠ F.a j ∧ F.val i v.1 = v.2 ∧ F.val j v.1 = v.2 := by
    rintro v ⟨⟨i, j, hij, -, -, h, h'⟩, -⟩
    exact ⟨{i, j}, Finset.card_pair (fun h => hij (h ▸ rfl)), i, j, rfl, hij, h, h'⟩
  choose! p hp hp' using h
  have h1 : (F.crossings k).ncard ≤
      ((Finset.univ : Finset ι).powersetCard 2 : Set (Finset ι)).ncard := by
    refine Set.ncard_le_ncard_of_injOn p (fun v hv => ?_) ?_ (Finset.finite_toSet _)
    · simpa using hp v hv
    · rintro ⟨s, y⟩ hv ⟨t, z⟩ hv' h
      obtain ⟨i, j, h1, h2, h3, h4⟩ := hp' _ hv
      obtain ⟨i', j', h1', h2', h3', h4'⟩ := hp' _ hv'
      have h5 : ∀ m ∈ p (s, y), F.val m t = z := by
        intro m hm
        rw [h, h1'] at hm
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact h3'
        · exact Finset.mem_singleton.1 hm ▸ h4'
      have h6 := h5 i (by simp [h1])
      have h7 := h5 j (by simp [h1])
      simp only [val] at h3 h4 h6 h7
      have h8 : (F.a i - F.a j) * (s - t) = 0 := by linarith
      obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left (sub_ne_zero.2 h2))
      exact Prod.ext rfl (h3.symm.trans h6)
  rwa [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ] at h1

/-- **Crossings of small level** (Matoušek, Exercise 7.5.2): for `n` segments and `k < n` there are
at most `12 (k + 1) ^ 2 σ(⌊n / (k + 1)⌋)` crossings of level at most `k`. -/
theorem ncard_crossings_le [Fintype ι] {k : ℕ} (hk : k < Fintype.card ι) :
    (F.crossings k).ncard ≤
      12 * (k + 1) ^ 2 * maxSegmentPieces (Fintype.card ι / (k + 1)) := by
  classical
  set n := Fintype.card ι with hn
  set r := n / (k + 1) with hr
  have hr1 : 1 ≤ r := (Nat.one_le_div_iff (Nat.succ_pos k)).2 hk
  rcases lt_or_ge r 4 with hr4 | hr4
  · have h1 := F.ncard_crossings_le_choose k
    have h2 : n < 4 * (k + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).1 hr4
    have h3 : n.choose 2 ≤ 8 * (k + 1) ^ 2 := by
      rw [Nat.choose_two_right]
      refine Nat.div_le_of_le_mul ?_
      calc n * (n - 1) ≤ (4 * (k + 1)) * (4 * (k + 1)) := Nat.mul_le_mul h2.le (by omega)
        _ = 2 * (8 * (k + 1) ^ 2) := by ring
    have h4 : 1 ≤ maxSegmentPieces r := hr1.trans (le_maxSegmentPieces r)
    calc (F.crossings k).ncard ≤ 8 * (k + 1) ^ 2 := h1.trans h3
      _ ≤ 12 * (k + 1) ^ 2 * 1 := by nlinarith [Nat.zero_le ((k + 1) ^ 2)]
      _ ≤ _ := Nat.mul_le_mul_left _ h4
  have hfin := F.finite_crossings k
  have h : ∀ v ∈ F.crossings k, ∃ p : Finset ι, p.card = 2 ∧ (∀ m ∈ p, F.val m v.1 = v.2) ∧
      ∃ i ∈ p, ∃ j ∈ p, F.a i ≠ F.a j ∧ v.1 ∈ Set.Ioo (F.l i) (F.r i) ∧
        v.1 ∈ Set.Ioo (F.l j) (F.r j) := by
    rintro v ⟨⟨i, j, hij, hi, hj, h, h'⟩, -⟩
    refine ⟨{i, j}, Finset.card_pair (fun h => hij (h ▸ rfl)), fun m hm => ?_, i, by simp, j,
      by simp, hij, hi, hj⟩
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact h
    · exact Finset.mem_singleton.1 hm ▸ h'
  choose! B hB1 hB2 hB3 using h
  let L : ℝ × ℝ → Finset ι := fun v => Finset.univ.filter fun m => v.1 ∈ F.dom m ∧ F.val m v.1 < v.2
  have key := FiniteSample.card_mul_choose_le (V := (Finset.univ : Finset ι)) (I := hfin.toFinset)
    (B := B) (L := L) (b := 2) (k := k) (r := r) (M := maxSegmentPieces r)
    (fun _ _ => Finset.subset_univ _) (fun _ _ => Finset.subset_univ _)
    (fun v hv => Finset.disjoint_left.2 fun m hm hm' =>
      (Finset.mem_filter.1 hm').2.2.ne (hB2 v (hfin.mem_toFinset.1 hv) m hm))
    (fun v hv => hB1 v (hfin.mem_toFinset.1 hv))
    (fun v hv => by
      have h1 := (hfin.mem_toFinset.1 hv).2
      rwa [← Set.ncard_coe_finset, Finset.coe_filter_univ]) (by omega) fun S _ hS => by
      -- the active crossings lie on the lower envelope of the sample
      have : Nonempty S := (Finset.card_pos.1 (by omega)).to_subtype
      have h1 := (F.comap (Subtype.val : S → ι)).ncard_lowCrossings_add_one_le
      rw [Fintype.card_coe, hS] at h1
      refine le_trans ?_ (Nat.le_of_succ_le h1)
      rw [← Set.ncard_coe_finset]
      have hlow : ∀ v ∈ hfin.toFinset.filter fun v => B v ⊆ S ∧ Disjoint (L v) S,
          v ∈ F.crossings k ∧ B v ⊆ S ∧ ∀ m ∈ S, v.1 ∈ F.dom m → v.2 ≤ F.val m v.1 := by
        intro v hv
        obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.1 hv
        refine ⟨hfin.mem_toFinset.1 h2, h3, fun m hm hvm => not_lt.1 fun h5 => ?_⟩
        exact Finset.disjoint_left.1 h4 (Finset.mem_filter.2 ⟨Finset.mem_univ m, hvm, h5⟩) hm
      refine Set.ncard_le_ncard_of_injOn Prod.fst (fun v hv => ?_) (fun v hv v' hv' hvv => ?_)
        (finite_lowCrossings _)
      · obtain ⟨h2, h3, h4⟩ := hlow v hv
        obtain ⟨i, hi, j, hj, h5, h6, h7⟩ := hB3 v h2
        exact ⟨⟨i, h3 hi⟩, ⟨j, h3 hj⟩, h5, h6, h7, (hB2 v h2 i hi).trans (hB2 v h2 j hj).symm,
          ⟨h6.1.le, h6.2.le⟩, fun m hm => (hB2 v h2 i hi).trans_le (h4 m.1 m.2 hm)⟩
      · obtain ⟨h2, h3, h4⟩ := hlow v hv
        obtain ⟨h2', h3', h4'⟩ := hlow v' hv'
        obtain ⟨i, hi, -, -, -, h6, -⟩ := hB3 v h2
        obtain ⟨i', hi', -, -, -, h6', -⟩ := hB3 v' h2'
        refine Prod.ext hvv (le_antisymm ?_ ?_)
        · have h8 := h4 i' (h3' hi') (hvv ▸ ⟨h6'.1.le, h6'.2.le⟩)
          rwa [hvv, hB2 v' h2' i' hi'] at h8
        · have h8 := h4' i (h3 hi) (hvv ▸ ⟨h6.1.le, h6.2.le⟩)
          rwa [← hvv, hB2 v h2 i hi] at h8
  rw [Finset.card_univ, ← Set.ncard_eq_toFinset_card _ hfin, ← hn] at key
  -- the probability that a crossing is active
  have h1 := FiniteSample.le_choose_div_choose (n := n) (d := 2) (k := k) two_pos hr (by omega)
  have h2 : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  have h3 : Real.exp (-1) * (n.choose r : ℝ) ≤
      (2 * ((k : ℝ) + 1)) ^ 2 * (n - 2 - k).choose (r - 2) := by
    have h4 : (0 : ℝ) < (2 * ((k : ℝ) + 1)) ^ 2 := by positivity
    rw [le_div_iff₀ h2] at h1
    calc _ = (2 * ((k : ℝ) + 1)) ^ 2 * (Real.exp (-1) * ((2 * ((k : ℝ) + 1)) ^ 2)⁻¹ *
          n.choose r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h4.le
  have h5 : ((F.crossings k).ncard : ℝ) * (n - 2 - k).choose (r - 2) ≤
      maxSegmentPieces r * n.choose r := by exact_mod_cast key
  have h6 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))
  have h7 : ((F.crossings k).ncard : ℝ) ≤ 12 * ((k : ℝ) + 1) ^ 2 * maxSegmentPieces r := by
    refine le_of_mul_le_mul_right ?_ h2
    have h8 : (n.choose r : ℝ) ≤ 12 * ((k : ℝ) + 1) ^ 2 * (n - 2 - k).choose (r - 2) := by
      nlinarith
    calc ((F.crossings k).ncard : ℝ) * n.choose r
        ≤ (F.crossings k).ncard * (12 * ((k : ℝ) + 1) ^ 2 * (n - 2 - k).choose (r - 2)) := by
          gcongr
      _ = 12 * ((k : ℝ) + 1) ^ 2 * ((F.crossings k).ncard * (n - 2 - k).choose (r - 2)) := by
          ring
      _ ≤ 12 * ((k : ℝ) + 1) ^ 2 * (maxSegmentPieces r * n.choose r) := by gcongr
      _ = _ := by ring
  exact_mod_cast h7

/-! ### Changes of the set of the lowest segments -/

/-- A change of the set of the lowest segments is an end of a segment or lies below a crossing on
the lower envelope. -/
theorem changes_subset [Finite ι] :
    F.changes ⊆ F.lowCrossings ∪ (Set.range F.l ∪ Set.range F.r) := by
  intro t ht
  by_contra h
  simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ht ?_
  have hdom : ∀ᶠ s in 𝓝 t, ∀ i, s ∈ F.dom i ↔ t ∈ F.dom i := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : t ∈ F.dom i
    · filter_upwards [Icc_mem_nhds (hi.1.lt_of_ne (h2 i)) (hi.2.lt_of_ne (Ne.symm (h3 i)))]
        with s hs using iff_of_true hs hi
    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hi] with s hs using iff_of_false hs hi
  have hval : ∀ᶠ s in 𝓝 t, ∀ i j, t ∈ F.dom i → t ∈ F.dom j → i ∈ F.lowest t →
      (F.val i s ≤ F.val j s ∧ (j ∉ F.lowest t → F.val i s < F.val j s) ∧
        (j ∈ F.lowest t → F.val i s = F.val j s)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h0 : t ∈ F.dom i ∧ t ∈ F.dom j ∧ i ∈ F.lowest t
    swap
    · exact Eventually.of_forall fun s h4 h5 h6 => absurd ⟨h4, h5, h6⟩ h0
    obtain ⟨hi, hj, hil⟩ := h0
    by_cases hjl : j ∈ F.lowest t
    · have h4 : F.val i t = F.val j t := le_antisymm (hil.2 j hj) (hjl.2 i hi)
      have h5 : F.a i = F.a j := by
        by_contra h5
        exact h1 ⟨i, j, h5, ⟨hi.1.lt_of_ne (h2 i), hi.2.lt_of_ne (Ne.symm (h3 i))⟩,
          ⟨hj.1.lt_of_ne (h2 j), hj.2.lt_of_ne (Ne.symm (h3 j))⟩, h4, hil⟩
      have h6 : ∀ s, F.val i s = F.val j s := by
        intro s
        simp only [val] at h4 ⊢
        rw [h5] at h4 ⊢
        linarith
      exact Eventually.of_forall fun s _ _ _ =>
        ⟨(h6 s).le, fun h => absurd hjl h, fun _ => h6 s⟩
    · have h4 : F.val i t < F.val j t := by
        refine (hil.2 j hj).lt_of_ne fun h4 => hjl ⟨hj, fun m hm => h4 ▸ hil.2 m hm⟩
      exact ((F.continuous_val i).continuousAt.eventually_lt (F.continuous_val j).continuousAt
        h4).mono fun s hs _ _ _ => ⟨hs.le, fun _ => hs, fun h => absurd h hjl⟩
  filter_upwards [hdom, hval] with s hs hs'
  ext i
  constructor
  · rintro ⟨h4, h5⟩
    have hi := (hs i).1 h4
    obtain ⟨m, hm, hmin⟩ : ∃ m, t ∈ F.dom m ∧ ∀ j, t ∈ F.dom j → F.val m t ≤ F.val j t := by
      have : Nonempty {j // t ∈ F.dom j} := ⟨⟨i, hi⟩⟩
      obtain ⟨m, hm⟩ := Finite.exists_min fun j : {j // t ∈ F.dom j} => F.val j.1 t
      exact ⟨m.1, m.2, fun j hj => hm ⟨j, hj⟩⟩
    by_contra h6
    exact ((hs' m i hm hi ⟨hm, hmin⟩).2.1 h6).not_ge (h5 m ((hs m).2 hm))
  · intro hi
    exact ⟨(hs i).2 hi.1, fun j hj => (hs' i j hi.1 ((hs j).1 hj) hi).1⟩

theorem finite_changes [Finite ι] : F.changes.Finite :=
  (F.finite_lowCrossings.union ((Set.finite_range _).union (Set.finite_range _))).subset
    F.changes_subset

/-- **Changes of the lowest segments**: for `n` segments the set of the lowest segments changes in
at most `3 σ(n)` points of the line. -/
theorem ncard_changes_le [Fintype ι] :
    F.changes.ncard ≤ 3 * maxSegmentPieces (Fintype.card ι) := by
  have hr : ∀ g : ι → ℝ, (Set.range g).ncard ≤ Fintype.card ι := fun g => by
    rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_image_le Set.finite_univ
  have h1 := Set.ncard_le_ncard F.changes_subset
    (F.finite_lowCrossings.union ((Set.finite_range _).union (Set.finite_range _)))
  have h2 := Set.ncard_union_le F.lowCrossings (Set.range F.l ∪ Set.range F.r)
  have h3 := Set.ncard_union_le (Set.range F.l) (Set.range F.r)
  have h4 : F.lowCrossings.ncard ≤ maxSegmentPieces (Fintype.card ι) := by
    cases isEmpty_or_nonempty ι with
    | inl h =>
      have : F.lowCrossings = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨i, _⟩ => h.elim i
      rw [this, Set.ncard_empty]
      exact Nat.zero_le _
    | inr h => exact Nat.le_of_succ_le F.ncard_lowCrossings_add_one_le
  have h5 := le_maxSegmentPieces (Fintype.card ι)
  have h6 := hr F.l
  have h7 := hr F.r
  omega

end SegmentFamily

end TopComb.LowerEnvelopes
