module

public import TopComb.Cuttings.InscribedChains

@[expose] public section

/-!
# Simplified levels of lines

Let `n` lines in general position be given. The simplification of the level `k` is a polygonal line
inscribed in the level with nodes in the interiors of edges, such that there are at most `q` turns
between two consecutive nodes. Each segment of the simplification meets at most `q + 1` lines, and
the simplification stays between the levels `k - ⌈q / 2⌉` and `k + ⌈q / 2⌉`. It follows that the
simplifications of levels with a distance of at least `q ≥ 2` do not meet.

## Main results

* `card_touching_level_segment_le`, `card_touching_segment_le`: **the part of the level between two
  consecutive nodes and the segment between them meet at most `q + 1` lines**.
* `card_touching_level_le_of_isEdgePoints`, `card_segment_le_of_isEdgePoints`: the same for the
  points in any two edges `i ≤ j`, with the bound `j - i + 1`.
* `card_touching_inscribed_le`: the same for each part of the simplification without nodes.
* `card_below_inscribed_le`, `lt_card_inscribed`: **the simplification stays within `⌈q / 2⌉`
  levels**, in terms of numbers of lines; `inscribed_le_lineLevel`, `lineLevel_le_inscribed` are the
  forms with levels.
* `inscribed_lt_inscribed`: **simplifications of distant levels are disjoint**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 4.7.1.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

variable {ι : Type*} [Fintype ι] {l : ι → ℝ × ℝ} {k j : ℕ} {N N' : Finset ℝ} {a b x : ℝ} {q : ℕ}

/-- The strict form of `lineHeight_le_of_mem_Icc`. -/
theorem lineHeight_lt_of_mem_Icc {ℓ ℓ' : ℝ × ℝ} (hx : x ∈ Icc a b)
    (ha : lineHeight ℓ a < lineHeight ℓ' a) (hb : lineHeight ℓ b < lineHeight ℓ' b) :
    lineHeight ℓ x < lineHeight ℓ' x := by
  have h1 : lineHeight ℓ x = lineHeight ℓ' x → False := fun h => by
    simp only [lineHeight] at *
    rcases hx.1.eq_or_lt with rfl | h1
    · exact ha.ne h
    · have h2 := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 hx.2)
      have h3 := mul_lt_mul_of_pos_left hb (sub_pos.2 h1)
      have h4 : (ℓ.1 * x + ℓ.2) * (b - a) = (ℓ'.1 * x + ℓ'.2) * (b - a) := by rw [h]
      linarith
  exact (lineHeight_le_of_mem_Icc hx ha.le hb.le).lt_of_ne h1

/-- **The part of a level between two consecutive nodes** meets at most `q + 1` lines (J. Matoušek,
*Lectures on Discrete Geometry*, Lemma 4.7.1(i)). -/
theorem card_touching_level_segment_le (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι)
    (hN : IsNodeSet (turns l k) N q) (hab : IsConsecutive N a b) :
    {i | ∃ x ∈ Icc a b, lineHeight (l i) x = lineLevel l k x}.ncard ≤ q + 1 := by
  have h1 : ∀ x ∈ Icc a b, x ∈ turns l k → a < x ∧ x < b := fun x hx hxt =>
    ⟨hx.1.lt_of_ne fun h => hN.notMem a hab.left_mem (h ▸ hxt),
      hx.2.lt_of_ne fun h => hN.notMem b hab.right_mem (h ▸ hxt)⟩
  refine (card_touching_le hl hk ordConnected_Icc fun x hx hxt =>
    Icc_mem_nhds (h1 x hx hxt).1 (h1 x hx hxt).2).trans (Nat.succ_le_succ ?_)
  refine le_trans ?_ (hN.card_le a b hab)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun x hx => ?_) (Finset.finite_toSet _)
  exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hx.1, h1 x hx.2 hx.1⟩)

/-- A line that meets the segment between two points of a continuous curve meets the curve between
these points. -/
theorem exists_eq_of_segment {φ : ℝ → ℝ} (hφ : Continuous φ) {ℓ ℓ' : ℝ × ℝ} (hx : x ∈ Icc a b)
    (ha : lineHeight ℓ a = φ a) (hb : lineHeight ℓ b = φ b) (h : lineHeight ℓ' x = lineHeight ℓ x) :
    ∃ y ∈ Icc a b, lineHeight ℓ' y = φ y := by
  have hab := hx.1.trans hx.2
  have hf := (continuous_lineHeight ℓ').continuousOn (s := Icc a b)
  have hg := hφ.continuousOn (s := Icc a b)
  rcases le_total (lineHeight ℓ' a) (φ a) with h1 | h1
  · rcases le_total (φ b) (lineHeight ℓ' b) with h2 | h2
    · exact isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hf hg
        h1 h2
    · rcases h1.eq_or_lt with h1 | h1
      · exact ⟨a, left_mem_Icc.2 hab, h1⟩
      rcases h2.eq_or_lt with h2 | h2
      · exact ⟨b, right_mem_Icc.2 hab, h2⟩
      exact absurd h (lineHeight_lt_of_mem_Icc hx (ha ▸ h1) (hb ▸ h2)).ne
  · rcases le_total (φ b) (lineHeight ℓ' b) with h2 | h2
    · rcases h1.eq_or_lt with h1 | h1
      · exact ⟨a, left_mem_Icc.2 hab, h1.symm⟩
      rcases h2.eq_or_lt with h2 | h2
      · exact ⟨b, right_mem_Icc.2 hab, h2.symm⟩
      exact absurd h (lineHeight_lt_of_mem_Icc hx (ha ▸ h1) (hb ▸ h2)).ne'
    · exact isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.2 hab) (left_mem_Icc.2 hab) hf hg
        h2 h1

/-- **The segment between two consecutive nodes** meets at most `q + 1` lines (J. Matoušek,
*Lectures on Discrete Geometry*, Lemma 4.7.1(ii)). -/
theorem card_touching_segment_le (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι)
    (hN : IsNodeSet (turns l k) N q) (hab : IsConsecutive N a b) :
    {i | ∃ x ∈ Icc a b, lineHeight (l i) x = inscribed (lineLevel l k) N x}.ncard ≤ q + 1 := by
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
    (card_touching_level_segment_le hl hk hN hab)
  rintro i ⟨x, hx, h⟩
  obtain ⟨ℓ, h1, h2, h3⟩ := hab.exists_inscribed_eq (lineLevel l k)
  exact exists_eq_of_segment (continuous_lineLevel hk) hx h1 h2 (h.trans (h3 x hx))

/-- **The part of a level between two points in edges** (J. Matoušek, *Lectures on Discrete
Geometry*, Lemma 4.7.1(i)): if the points `c i` and `c j` lie in the interiors of the edges `i ≤ j`,
then the part of the level between them meets at most `j - i + 1` lines. -/
theorem card_touching_level_le_of_isEdgePoints (hl : LinesInGeneralPosition l)
    (hk : k < Fintype.card ι) {c : ℕ → ℝ} (hc : IsEdgePoints (turns l k) c) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ (turns l k).card) :
    {m | ∃ x ∈ Icc (c i) (c j), lineHeight (l m) x = lineLevel l k x}.ncard ≤ j - i + 1 := by
  have h1 : ∀ x ∈ Icc (c i) (c j), x ∈ turns l k → c i < x ∧ x < c j := fun x hx hxt =>
    ⟨hx.1.lt_of_ne fun h => (hc i (hij.trans hj)).1 (h ▸ hxt),
      hx.2.lt_of_ne fun h => (hc j hj).1 (h ▸ hxt)⟩
  refine (card_touching_le hl hk ordConnected_Icc fun x hx hxt =>
    Icc_mem_nhds (h1 x hx hxt).1 (h1 x hx hxt).2).trans (Nat.succ_le_succ ?_)
  rw [← hc.card_filter hij hj, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun x hx => ?_) (Finset.finite_toSet _)
  exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hx.1, h1 x hx.2 hx.1⟩)

/-- **The segment between two points in edges** (J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 4.7.1(ii)): the segment between points of the level in the interiors of the edges `i ≤ j`
meets at most `j - i + 1` lines. -/
theorem card_segment_le_of_isEdgePoints (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι)
    {c : ℕ → ℝ} (hc : IsEdgePoints (turns l k) c) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ (turns l k).card) :
    {m | ∃ p ∈ segment ℝ (c i, lineLevel l k (c i)) (c j, lineLevel l k (c j)),
      lineHeight (l m) p.1 = p.2}.ncard ≤ j - i + 1 := by
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
    (card_touching_level_le_of_isEdgePoints hl hk hc hij hj)
  rintro m ⟨p, ⟨s, t, hs, ht, hst, rfl⟩, h1⟩
  rcases hij.eq_or_lt with rfl | hij
  · refine ⟨c i, ⟨le_rfl, le_rfl⟩, ?_⟩
    rw [← add_smul, hst, one_smul] at h1
    exact h1
  have hlt := hc.lt hij hj
  obtain ⟨ℓ, h2, h3⟩ := exists_lineHeight_eq hlt.ne (lineLevel l k (c i)) (lineLevel l k (c j))
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1
  refine exists_eq_of_segment (continuous_lineLevel hk) (x := s * c i + t * c j) (ℓ := ℓ) ?_ h2 h3
    (by rw [h1, lineHeight_combo ℓ hst, h2, h3])
  constructor
  · calc c i = s * c i + t * c i := by rw [← add_mul, hst, one_mul]
      _ ≤ _ := by gcongr
  · calc s * c i + t * c j ≤ s * c j + t * c j := by gcongr
      _ = c j := by rw [← add_mul, hst, one_mul]

/-- **A part of the simplification without nodes** meets at most `q + 1` lines. -/
theorem card_touching_inscribed_le (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι)
    (hN : IsNodeSet (turns l k) N q) {J : Set ℝ} (hJ : J.OrdConnected) (hd : ∀ x ∈ J, x ∉ N) :
    {i | ∃ x ∈ J, lineHeight (l i) x = inscribed (lineLevel l k) N x}.ncard ≤ q + 1 := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp
  -- outside of the nodes there is one line
  have key : (∀ x ∈ J, x ∉ turns l k) → (∀ x ∈ J, inscribed (lineLevel l k) N x = lineLevel l k x) →
      {i | ∃ x ∈ J, lineHeight (l i) x = inscribed (lineLevel l k) N x}.ncard ≤ q + 1 := by
    intro h1 h2
    have h3 : {i | ∃ x ∈ J, lineHeight (l i) x = inscribed (lineLevel l k) N x} =
        {i | ∃ x ∈ J, lineHeight (l i) x = lineLevel l k x} := by
      ext i
      exact exists_congr fun x => and_congr_right fun hx => by rw [h2 x hx]
    rw [h3]
    refine (card_touching_le hl hk hJ fun x hx hxt => absurd hxt (h1 x hx)).trans ?_
    have h4 : {x ∈ (turns l k : Set ℝ) | x ∈ J} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => h1 x hx.2 hx.1
    rw [h4, Set.ncard_empty]
    omega
  rcases trichotomy_of_disjoint hJ hne hd with h | h | ⟨a, b, h, h'⟩
  · refine key (fun x hx hxt => ?_) fun x hx => inscribed_of_forall_le fun c hc => (h x hx c hc).le
    obtain ⟨a, ha, h1⟩ := hN.exists_lt x hxt
    exact lt_asymm h1 (h x hx a ha)
  · refine key (fun x hx hxt => ?_) fun x hx => inscribed_of_forall_ge fun c hc => (h x hx c hc).le
    obtain ⟨a, ha, h1⟩ := hN.exists_gt x hxt
    exact lt_asymm h1 (h x hx a ha)
  · refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (card_touching_segment_le hl hk hN h)
    rintro i ⟨x, hx, h1⟩
    exact ⟨x, Ioo_subset_Icc_self (h' hx), h1⟩

/-- The lines that meet a segment on the left and on the right of an interior point: the two sets
are disjoint, so `2 s ≤ q + 1` if both have at least `s` elements. -/
private theorem two_mul_le (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι)
    (hN : IsNodeSet (turns l k) N q) (hab : IsConsecutive N a b) {A B : Finset ι} {s : ℕ}
    (hA : ∀ i ∈ A, ∃ y ∈ Icc a b, lineHeight (l i) y = inscribed (lineLevel l k) N y)
    (hB : ∀ i ∈ B, ∃ y ∈ Icc a b, lineHeight (l i) y = inscribed (lineLevel l k) N y)
    (hd : Disjoint A B) (hsA : s ≤ A.card) (hsB : s ≤ B.card) : 2 * s ≤ q + 1 := by
  classical
  have h1 := card_touching_segment_le hl hk hN hab
  have h2 : (A ∪ B).card ≤ q + 1 := by
    refine le_trans ?_ h1
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun i hi => ?_) (Set.toFinite _)
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hi) with hi | hi
    exacts [hA i hi, hB i hi]
  rw [Finset.card_union_of_disjoint hd] at h2
  omega

/-- **The simplification stays within `⌈q / 2⌉` levels**, upper bound (J. Matoušek, *Lectures on
Discrete Geometry*, Lemma 4.7.1(iii)): at most `k + ⌈q / 2⌉` lines lie strictly below a point of the
simplification of the level `k`. -/
theorem card_below_inscribed_le (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι)
    (hN : IsNodeSet (turns l k) N q) (x : ℝ) :
    (Finset.univ.filter fun i => lineHeight (l i) x < inscribed (lineLevel l k) N x).card ≤
      k + (q + 1) / 2 := by
  classical
  have h0 : inscribed (lineLevel l k) N x = lineLevel l k x →
      (Finset.univ.filter fun i => lineHeight (l i) x < inscribed (lineLevel l k) N x).card ≤
        k + (q + 1) / 2 := fun h => by
    rw [h]
    exact (lineLevel_spec hk x).1.trans (Nat.le_add_right _ _)
  by_cases hx : x ∈ N
  · exact h0 (inscribed_of_mem hx)
  rcases trichotomy_of_notMem hx with h | h | ⟨a, b, h, hxab⟩
  · exact h0 (inscribed_of_forall_le fun c hc => (h c hc).le)
  · exact h0 (inscribed_of_forall_ge fun c hc => (h c hc).le)
  have hx : x ∈ Icc a b := Ioo_subset_Icc_self hxab
  obtain ⟨ℓ, h1, h2, h3⟩ := h.exists_inscribed_eq (lineLevel l k)
  rw [h3 x hx]
  by_contra! h4
  -- the lines below at `x` that are not below at the end `c`
  let A : ℝ → Finset ι := fun c => (Finset.univ.filter fun i => lineHeight (l i) x <
    lineHeight ℓ x) \ Finset.univ.filter fun i => lineHeight (l i) c < lineHeight ℓ c
  have hA : ∀ c i, i ∈ A c ↔ lineHeight (l i) x < lineHeight ℓ x ∧
      lineHeight ℓ c ≤ lineHeight (l i) c := fun c i => by simp [A]
  have hcard : ∀ c, lineHeight ℓ c = lineLevel l k c → (q + 1) / 2 + 1 ≤ (A c).card := by
    intro c hc
    have h5 := (lineLevel_spec (l := l) hk c).1
    rw [← hc] at h5
    have h6 := Finset.le_card_sdiff
      (Finset.univ.filter fun i => lineHeight (l i) c < lineHeight ℓ c)
      (Finset.univ.filter fun i => lineHeight (l i) x < lineHeight ℓ x)
    change _ ≤ (A c).card at h6
    omega
  have hcont : ∀ i, ContinuousOn (lineHeight (l i)) (Icc a b) := fun i =>
    (continuous_lineHeight _).continuousOn
  have hcont' : ContinuousOn (lineHeight ℓ) (Icc a b) := (continuous_lineHeight _).continuousOn
  have htouch : ∀ c ∈ Icc a b, ∀ i ∈ A c,
      ∃ y ∈ Icc a b, lineHeight (l i) y = inscribed (lineLevel l k) N y := by
    intro c hc i hi
    obtain ⟨h5, h6⟩ := (hA c i).1 hi
    obtain ⟨y, hy, h7⟩ := isPreconnected_Icc.intermediate_value₂ hx hc (hcont i) hcont' h5.le h6
    exact ⟨y, hy, h7.trans (h3 y hy).symm⟩
  have h5 := two_mul_le hl hk hN h (htouch a (left_mem_Icc.2 h.lt.le))
    (htouch b (right_mem_Icc.2 h.lt.le)) ?_ (hcard a h1) (hcard b h2)
  · omega
  · rw [Finset.disjoint_left]
    intro i hi hi'
    exact absurd ((hA a i).1 hi).1 (not_lt.2
      (lineHeight_le_of_mem_Icc hx ((hA a i).1 hi).2 ((hA b i).1 hi').2))

/-- **The simplification stays within `⌈q / 2⌉` levels**, lower bound (J. Matoušek, *Lectures on
Discrete Geometry*, Lemma 4.7.1(iii)): more than `k - ⌈q / 2⌉` lines lie below a point of the
simplification of the level `k` or pass through it. -/
theorem lt_card_inscribed (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι)
    (hN : IsNodeSet (turns l k) N q) (x : ℝ) : k <
      (Finset.univ.filter fun i => lineHeight (l i) x ≤ inscribed (lineLevel l k) N x).card +
        (q + 1) / 2 := by
  classical
  have h0 : inscribed (lineLevel l k) N x = lineLevel l k x → k <
      (Finset.univ.filter fun i => lineHeight (l i) x ≤ inscribed (lineLevel l k) N x).card +
        (q + 1) / 2 := fun h => by
    rw [h]
    exact (lineLevel_spec hk x).2.trans_le (Nat.le_add_right _ _)
  by_cases hx : x ∈ N
  · exact h0 (inscribed_of_mem hx)
  rcases trichotomy_of_notMem hx with h | h | ⟨a, b, h, hxab⟩
  · exact h0 (inscribed_of_forall_le fun c hc => (h c hc).le)
  · exact h0 (inscribed_of_forall_ge fun c hc => (h c hc).le)
  have hx : x ∈ Icc a b := Ioo_subset_Icc_self hxab
  obtain ⟨ℓ, h1, h2, h3⟩ := h.exists_inscribed_eq (lineLevel l k)
  rw [h3 x hx]
  by_contra! h4
  let A : ℝ → Finset ι := fun c => (Finset.univ.filter fun i => lineHeight (l i) c ≤
    lineHeight ℓ c) \ Finset.univ.filter fun i => lineHeight (l i) x ≤ lineHeight ℓ x
  have hA : ∀ c i, i ∈ A c ↔ lineHeight (l i) c ≤ lineHeight ℓ c ∧
      lineHeight ℓ x < lineHeight (l i) x := fun c i => by simp [A]
  have hcard : ∀ c, lineHeight ℓ c = lineLevel l k c → (q + 1) / 2 + 1 ≤ (A c).card := by
    intro c hc
    have h5 := (lineLevel_spec (l := l) hk c).2
    rw [← hc] at h5
    have h6 := Finset.le_card_sdiff
      (Finset.univ.filter fun i => lineHeight (l i) x ≤ lineHeight ℓ x)
      (Finset.univ.filter fun i => lineHeight (l i) c ≤ lineHeight ℓ c)
    change _ ≤ (A c).card at h6
    omega
  have hcont : ∀ i, ContinuousOn (lineHeight (l i)) (Icc a b) := fun i =>
    (continuous_lineHeight _).continuousOn
  have hcont' : ContinuousOn (lineHeight ℓ) (Icc a b) := (continuous_lineHeight _).continuousOn
  have htouch : ∀ c ∈ Icc a b, ∀ i ∈ A c,
      ∃ y ∈ Icc a b, lineHeight (l i) y = inscribed (lineLevel l k) N y := by
    intro c hc i hi
    obtain ⟨h5, h6⟩ := (hA c i).1 hi
    obtain ⟨y, hy, h7⟩ := isPreconnected_Icc.intermediate_value₂ hc hx (hcont i) hcont' h5 h6.le
    exact ⟨y, hy, h7.trans (h3 y hy).symm⟩
  have h5 := two_mul_le hl hk hN h (htouch a (left_mem_Icc.2 h.lt.le))
    (htouch b (right_mem_Icc.2 h.lt.le)) ?_ (hcard a h1) (hcard b h2)
  · omega
  · rw [Finset.disjoint_left]
    intro i hi hi'
    exact absurd ((hA a i).1 hi).2 (not_lt.2
      (lineHeight_le_of_mem_Icc hx ((hA a i).1 hi).1 ((hA b i).1 hi').1))

/-- The simplification of the level `k` lies on or below the level `k + ⌈q / 2⌉`. -/
theorem inscribed_le_lineLevel (hl : LinesInGeneralPosition l)
    (hN : IsNodeSet (turns l k) N q) (hj : k + (q + 1) / 2 < Fintype.card ι) (x : ℝ) :
    inscribed (lineLevel l k) N x ≤ lineLevel l (k + (q + 1) / 2) x :=
  (le_lineLevel_iff hj).2 (card_below_inscribed_le hl (by omega) hN x)

/-- The simplification of the level `k` lies on or above the level `k - ⌈q / 2⌉`. -/
theorem lineLevel_le_inscribed (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι)
    (hN : IsNodeSet (turns l k) N q) (hj : (q + 1) / 2 ≤ k) (x : ℝ) :
    lineLevel l (k - (q + 1) / 2) x ≤ inscribed (lineLevel l k) N x := by
  have h1 := lt_card_inscribed hl hk hN x
  exact (lineLevel_le_iff (by omega)).2 (by omega)

/-! ### Simplifications of distant levels -/

/-- In general position at most two lines pass through a point. -/
theorem card_le_card_lt_add_two (hl : LinesInGeneralPosition l) (x t : ℝ) :
    (Finset.univ.filter fun i => lineHeight (l i) x ≤ t).card ≤
      (Finset.univ.filter fun i => lineHeight (l i) x < t).card + 2 := by
  classical
  have h1 : (Finset.univ.filter fun i => lineHeight (l i) x = t).card ≤ 2 := by
    by_contra! h
    obtain ⟨i, j, m, hi, hj, hm, hij, him, hjm⟩ := Finset.two_lt_card_iff.1 h
    rw [Finset.mem_filter_univ] at hi hj hm
    exact hl.2 i j m hij him hjm x (hi.trans hj.symm) (hi.trans hm.symm)
  refine le_trans (Finset.card_le_card fun i hi => ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left h1 _))
  rw [Finset.mem_filter_univ] at hi
  rw [Finset.mem_union, Finset.mem_filter_univ, Finset.mem_filter_univ]
  exact hi.lt_or_eq

/-- Outside of the turns exactly one line passes through a point of a level. -/
theorem card_le_lineLevel_of_notMem_turns (hl : LinesInGeneralPosition l) (hk : k < Fintype.card ι)
    (hx : x ∉ turns l k) :
    (Finset.univ.filter fun i => lineHeight (l i) x ≤ lineLevel l k x).card = k + 1 ∧
      (Finset.univ.filter fun i => lineHeight (l i) x < lineLevel l k x).card = k := by
  classical
  obtain ⟨h2, h3⟩ := lineLevel_spec (l := l) hk x
  have h1 : (Finset.univ.filter fun i => lineHeight (l i) x = lineLevel l k x).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    rw [Finset.mem_filter_univ] at hi hj
    exact hl.1 (congrArg Prod.fst (eq_of_lineHeight_eventuallyEq
      ((eventuallyEq_of_lineHeight_eq hl hk hx hi).symm.trans
        (eventuallyEq_of_lineHeight_eq hl hk hx hj))))
  have h4 : (Finset.univ.filter fun i => lineHeight (l i) x ≤ lineLevel l k x).card ≤
      (Finset.univ.filter fun i => lineHeight (l i) x < lineLevel l k x).card + 1 := by
    refine le_trans (Finset.card_le_card fun i hi => ?_)
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left h1 _))
    rw [Finset.mem_filter_univ] at hi
    rw [Finset.mem_union, Finset.mem_filter_univ, Finset.mem_filter_univ]
    exact hi.lt_or_eq
  omega

/-- The simplification of a level is continuous. -/
theorem continuous_inscribed_lineLevel (hk : k < Fintype.card ι) (N : Finset ℝ) :
    Continuous (inscribed (lineLevel l k) N) :=
  continuous_inscribed (continuous_lineLevel hk) N

/-- The simplification of a level is affine outside of the nodes. -/
theorem exists_eventuallyEq_inscribed_lineLevel (hN : IsNodeSet (turns l k) N q) (hx : x ∉ N) :
    ∃ ℓ, inscribed (lineLevel l k) N =ᶠ[𝓝 x] lineHeight ℓ := by
  refine exists_eventuallyEq_inscribed hx fun h => ?_
  by_contra hℓ
  have h1 : x ∈ turns l k := mem_turns.2 hℓ
  rcases h with h | h
  · obtain ⟨a, ha, h2⟩ := hN.exists_lt x h1
    exact lt_asymm h2 (h a ha)
  · obtain ⟨a, ha, h2⟩ := hN.exists_gt x h1
    exact lt_asymm h2 (h a ha)

/-- A continuous function that is locally affine between `a` and `b` is affine on `[a, b]`. -/
theorem exists_line_Icc {φ : ℝ → ℝ} (hφ : Continuous φ) (hab : a < b)
    (h : ∀ x ∈ Ioo a b, ∃ ℓ, φ =ᶠ[𝓝 x] lineHeight ℓ) :
    ∃ ℓ, ∀ x ∈ Icc a b, φ x = lineHeight ℓ x := by
  obtain ⟨ℓ, hℓ⟩ := exists_line_of_forall_eventuallyEq isPreconnected_Ioo h
  refine ⟨ℓ, fun x hx => ?_⟩
  have h1 : EqOn φ (lineHeight ℓ) (closure (Ioo a b)) :=
    EqOn.closure (fun z hz => (hℓ z hz).self_of_nhds) hφ (continuous_lineHeight ℓ)
  rw [closure_Ioo hab.ne] at h1
  exact h1 hx

/-- **The simplifications of two levels** `k` and `j` with `j - k ≥ q ≥ 2` are disjoint (J.
Matoušek, *Lectures on Discrete Geometry*, p. 75). -/
theorem inscribed_lt_inscribed (hl : LinesInGeneralPosition l) (hq : 2 ≤ q) (hkj : k + q ≤ j)
    (hj : j < Fintype.card ι) (hN : IsNodeSet (turns l k) N q) (hN' : IsNodeSet (turns l j) N' q)
    (x : ℝ) : inscribed (lineLevel l k) N x < inscribed (lineLevel l j) N' x := by
  classical
  have hk : k < Fintype.card ι := by omega
  have hmono : ∀ {x s t : ℝ}, s ≤ t →
      (Finset.univ.filter fun i => lineHeight (l i) x ≤ s).card ≤
        (Finset.univ.filter fun i => lineHeight (l i) x ≤ t).card ∧
      (Finset.univ.filter fun i => lineHeight (l i) x < s).card ≤
        (Finset.univ.filter fun i => lineHeight (l i) x < t).card := fun {x s t} h =>
    ⟨Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => le_trans hi h),
      Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => lt_of_lt_of_le hi h)⟩
  -- the nodes of the lower chain
  have h1 : ∀ c ∈ N, inscribed (lineLevel l k) N c < inscribed (lineLevel l j) N' c := by
    intro c hc
    rw [inscribed_of_mem hc]
    by_contra! h
    have h2 := lt_card_inscribed hl hj hN' c
    have h3 := (hmono h (x := c)).1
    have h4 := (card_le_lineLevel_of_notMem_turns hl hk (hN.notMem c hc)).1
    omega
  -- the nodes of the upper chain
  have h2 : ∀ c ∈ N', inscribed (lineLevel l k) N c < inscribed (lineLevel l j) N' c := by
    intro c hc
    rw [inscribed_of_mem hc]
    by_contra! h
    have h2 := card_below_inscribed_le hl hk hN c
    have h3 := (hmono h (x := c)).2
    have h4 := (card_le_lineLevel_of_notMem_turns hl hj (hN'.notMem c hc)).2
    omega
  -- the points outside of all nodes
  have h3 : lineLevel l k x < lineLevel l j x := by
    refine (lineLevel_mono (by omega) hj x).lt_of_ne fun h => ?_
    have h4 := card_le_card_lt_add_two hl x (lineLevel l k x)
    have h5 := (lineLevel_spec (l := l) hk x).1
    have h6 := (lineLevel_spec (l := l) hj x).2
    rw [← h] at h6
    omega
  by_cases hx : x ∈ N ∪ N'
  · rcases Finset.mem_union.1 hx with hx | hx
    exacts [h1 x hx, h2 x hx]
  rcases trichotomy_of_notMem hx with h | h | ⟨a, b, h, hxab⟩
  · rw [inscribed_of_forall_le fun c hc => (h c (Finset.mem_union_left _ hc)).le,
      inscribed_of_forall_le fun c hc => (h c (Finset.mem_union_right _ hc)).le]
    exact h3
  · rw [inscribed_of_forall_ge fun c hc => (h c (Finset.mem_union_left _ hc)).le,
      inscribed_of_forall_ge fun c hc => (h c (Finset.mem_union_right _ hc)).le]
    exact h3
  · have h4 : ∀ z ∈ Ioo a b, z ∉ N ∪ N' := fun z hz hz' =>
      absurd (h.notMem z hz' hz.1) (not_le.2 hz.2)
    obtain ⟨ℓ, hℓ⟩ := exists_line_Icc (continuous_inscribed_lineLevel hk N) h.lt fun z hz =>
      exists_eventuallyEq_inscribed_lineLevel hN fun h5 => h4 z hz (Finset.mem_union_left _ h5)
    obtain ⟨ℓ', hℓ'⟩ := exists_line_Icc (continuous_inscribed_lineLevel hj N') h.lt fun z hz =>
      exists_eventuallyEq_inscribed_lineLevel hN' fun h5 => h4 z hz (Finset.mem_union_right _ h5)
    have hend : ∀ c ∈ N ∪ N', c ∈ Icc a b → lineHeight ℓ c < lineHeight ℓ' c := fun c hc hc' => by
      rw [← hℓ c hc', ← hℓ' c hc']
      rcases Finset.mem_union.1 hc with hc | hc
      exacts [h1 c hc, h2 c hc]
    have hx := Ioo_subset_Icc_self hxab
    rw [hℓ x hx, hℓ' x hx]
    exact lineHeight_lt_of_mem_Icc hx (hend a h.left_mem (left_mem_Icc.2 h.lt.le))
      (hend b h.right_mem (right_mem_Icc.2 h.lt.le))

end TopComb.Cuttings
