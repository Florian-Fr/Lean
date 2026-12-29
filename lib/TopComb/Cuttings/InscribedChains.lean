module

public import TopComb.Cuttings.LinesTouchingLevels

@[expose] public section

/-!
# Polygonal lines inscribed in a function

Let `φ` be a function of one real variable and `N` a finite set of nodes. The inscribed polygonal
line agrees with `φ` on the left of the first node and on the right of the last node, and between
two consecutive nodes `a < b` it is the segment from `(a, φ a)` to `(b, φ b)`.

For the simplification of a level of an arrangement of lines the nodes are chosen in the interiors
of edges, such that there are at most `q` turns between two consecutive nodes and none outside of
the nodes. In the book the edges are numbered from left to right by `0, …, t`, and the nodes are the
points in the edges with the numbers `0, q, 2 q, …` and `t`.

## Main definitions

* `inscribed φ N`: the polygonal line with the nodes `N`.
* `IsNodeSet T N q`: conditions for the nodes `N` with respect to the set `T` of turns.
* `IsEdgePoints T c`: the points `c 0, …, c t` lie in the interiors of the edges `0, …, t`.
* `simplificationNodes c t q`: the nodes `c 0, c q, c (2 q), …, c t`.

## Main results

* `continuous_inscribed`, `exists_eventuallyEq_inscribed`: the inscribed polygonal line is
  continuous and affine outside of the nodes.
* `IsEdgePoints.isNodeSet`, `card_simplificationNodes_le`: **the nodes of the `q`-simplification**,
  at most `⌈t / q⌉ + 1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  p. 74.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

variable {φ : ℝ → ℝ} {N T : Finset ℝ} {a b c x : ℝ} {q : ℕ}

/-! ### Intervals between nodes -/

/-- Two numbers `a < b` in `N` are consecutive. -/
structure IsConsecutive (N : Finset ℝ) (a b : ℝ) : Prop where
  /-- The left number. -/
  left_mem : a ∈ N
  /-- The right number. -/
  right_mem : b ∈ N
  /-- The order of the numbers. -/
  lt : a < b
  /-- There is no element of `N` between them. -/
  notMem : ∀ c ∈ N, a < c → b ≤ c

/-- **An interval without nodes** lies on the left of all nodes, on the right of all nodes, or
between two consecutive nodes. -/
theorem trichotomy_of_disjoint {J : Set ℝ} (hJ : J.OrdConnected) (hne : J.Nonempty)
    (hd : ∀ x ∈ J, x ∉ N) : (∀ x ∈ J, ∀ c ∈ N, x < c) ∨ (∀ x ∈ J, ∀ c ∈ N, c < x) ∨
      ∃ a b, IsConsecutive N a b ∧ J ⊆ Ioo a b := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have key : ∀ x ∈ J, ∀ c ∈ N, (c < x₀ → c < x) ∧ (x₀ < c → x < c) := fun x hx c hc => by
    constructor <;> intro h <;> by_contra! h1
    · exact hd c (hJ.out hx hx₀ ⟨h1, h.le⟩) hc
    · exact hd c (hJ.out hx₀ hx ⟨h.le, h1⟩) hc
  have hx0 : ∀ c ∈ N, c < x₀ ∨ x₀ < c := fun c hc => lt_or_gt_of_ne (ne_of_mem_of_not_mem hc
    (hd x₀ hx₀))
  by_cases hl : (N.filter (· < x₀)).Nonempty
  swap
  · refine .inl fun x hx c hc => (key x hx c hc).2 ((hx0 c hc).resolve_left fun h => ?_)
    exact hl ⟨c, Finset.mem_filter.2 ⟨hc, h⟩⟩
  by_cases hr : (N.filter (x₀ < ·)).Nonempty
  swap
  · refine .inr (.inl fun x hx c hc => (key x hx c hc).1 ((hx0 c hc).resolve_right fun h => ?_))
    exact hr ⟨c, Finset.mem_filter.2 ⟨hc, h⟩⟩
  obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hl)
  obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hr)
  refine .inr (.inr ⟨_, _, ⟨ha, hb, ha'.trans hb', fun c hc h => ?_⟩, fun x hx =>
    ⟨(key x hx _ ha).1 ha', (key x hx _ hb).2 hb'⟩⟩)
  rcases hx0 c hc with h1 | h1
  · exact absurd (Finset.le_max' _ c (Finset.mem_filter.2 ⟨hc, h1⟩)) (not_le.2 h)
  · exact Finset.min'_le _ c (Finset.mem_filter.2 ⟨hc, h1⟩)

/-- The case of one point. -/
theorem trichotomy_of_notMem (hx : x ∉ N) : (∀ c ∈ N, x < c) ∨ (∀ c ∈ N, c < x) ∨
    ∃ a b, IsConsecutive N a b ∧ x ∈ Ioo a b := by
  rcases trichotomy_of_disjoint (N := N) (ordConnected_singleton (a := x)) (singleton_nonempty x)
    (by simpa using hx) with h | h | ⟨a, b, h, h'⟩
  · exact .inl (h x rfl)
  · exact .inr (.inl (h x rfl))
  · exact .inr (.inr ⟨a, b, h, h' rfl⟩)

/-! ### The inscribed polygonal line -/

/-- **The polygonal line inscribed in `φ` with the nodes `N`**: between two consecutive nodes it is
a segment, and outside of the nodes it agrees with `φ`. -/
def inscribed (φ : ℝ → ℝ) (N : Finset ℝ) (x : ℝ) : ℝ :=
  if h : (N.filter (· ≤ x)).Nonempty ∧ (N.filter (x ≤ ·)).Nonempty then
    φ ((N.filter (· ≤ x)).max' h.1) + (x - (N.filter (· ≤ x)).max' h.1) /
      ((N.filter (x ≤ ·)).min' h.2 - (N.filter (· ≤ x)).max' h.1) *
        (φ ((N.filter (x ≤ ·)).min' h.2) - φ ((N.filter (· ≤ x)).max' h.1))
  else φ x

theorem inscribed_of_mem (hc : c ∈ N) : inscribed φ N c = φ c := by
  have h1 : (N.filter (· ≤ c)).Nonempty := ⟨c, Finset.mem_filter.2 ⟨hc, le_rfl⟩⟩
  have h2 : (N.filter (c ≤ ·)).Nonempty := ⟨c, Finset.mem_filter.2 ⟨hc, le_rfl⟩⟩
  have h3 : (N.filter (· ≤ c)).max' h1 = c := le_antisymm
    (Finset.mem_filter.1 (Finset.max'_mem _ h1)).2
    (Finset.le_max' (N.filter (· ≤ c)) c (Finset.mem_filter.2 ⟨hc, le_rfl⟩))
  rw [inscribed, dite_eq_left ⟨h1, h2⟩]
  simp only [h3, sub_self, zero_div, zero_mul, add_zero]

theorem inscribed_of_forall_le (h : ∀ c ∈ N, x ≤ c) : inscribed φ N x = φ x := by
  by_cases hx : x ∈ N
  · exact inscribed_of_mem hx
  · rw [inscribed, dite_eq_right]
    rintro ⟨⟨c, hc⟩, -⟩
    obtain ⟨hc, hc'⟩ := Finset.mem_filter.1 hc
    exact hx ((le_antisymm (h c hc) hc') ▸ hc)

theorem inscribed_of_forall_ge (h : ∀ c ∈ N, c ≤ x) : inscribed φ N x = φ x := by
  by_cases hx : x ∈ N
  · exact inscribed_of_mem hx
  · rw [inscribed, dite_eq_right]
    rintro ⟨-, ⟨c, hc⟩⟩
    obtain ⟨hc, hc'⟩ := Finset.mem_filter.1 hc
    exact hx ((le_antisymm (h c hc) hc') ▸ hc)

/-- **Between two consecutive nodes** the inscribed polygonal line is a segment. -/
theorem IsConsecutive.exists_inscribed_eq (h : IsConsecutive N a b) (φ : ℝ → ℝ) :
    ∃ ℓ, lineHeight ℓ a = φ a ∧ lineHeight ℓ b = φ b ∧
      ∀ x ∈ Icc a b, inscribed φ N x = lineHeight ℓ x := by
  obtain ⟨ℓ, h1, h2⟩ := exists_lineHeight_eq h.lt.ne (φ a) (φ b)
  refine ⟨ℓ, h1, h2, fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with rfl | hax
  · rw [inscribed_of_mem h.left_mem, h1]
  rcases hx.2.eq_or_lt with rfl | hxb
  · rw [inscribed_of_mem h.right_mem, h2]
  have h3 : (N.filter (· ≤ x)).Nonempty := ⟨a, Finset.mem_filter.2 ⟨h.left_mem, hx.1⟩⟩
  have h4 : (N.filter (x ≤ ·)).Nonempty := ⟨b, Finset.mem_filter.2 ⟨h.right_mem, hx.2⟩⟩
  have h5 : (N.filter (· ≤ x)).max' h3 = a := by
    refine le_antisymm ?_ (Finset.le_max' _ a (Finset.mem_filter.2 ⟨h.left_mem, hx.1⟩))
    obtain ⟨h6, h7⟩ := Finset.mem_filter.1 (Finset.max'_mem _ h3)
    exact not_lt.1 fun h8 => absurd ((h.notMem _ h6 h8).trans h7) (not_le.2 hxb)
  have h6 : (N.filter (x ≤ ·)).min' h4 = b := by
    refine le_antisymm (Finset.min'_le _ b (Finset.mem_filter.2 ⟨h.right_mem, hx.2⟩)) ?_
    obtain ⟨h6, h7⟩ := Finset.mem_filter.1 (Finset.min'_mem _ h4)
    exact h.notMem _ h6 (hax.trans_le h7)
  have h7 : b - a ≠ 0 := (sub_pos.2 h.lt).ne'
  rw [inscribed, dite_eq_left ⟨h3, h4⟩]
  simp only [h5, h6, ← h1, ← h2]
  field_simp
  simp only [lineHeight]
  ring

/-- **The inscribed polygonal line is continuous.** -/
theorem continuous_inscribed (hφ : Continuous φ) (N : Finset ℝ) : Continuous (inscribed φ N) := by
  classical
  -- one-sided limits
  have hr : ∀ x, ∃ f : ℝ → ℝ, Continuous f ∧ inscribed φ N x = f x ∧
      inscribed φ N =ᶠ[𝓝[>] x] f := by
    intro x
    by_cases h : (N.filter (x < ·)).Nonempty
    · obtain ⟨hb, hxb⟩ := Finset.mem_filter.1 (Finset.min'_mem _ h)
      by_cases h' : (N.filter (· ≤ x)).Nonempty
      · obtain ⟨ha, hax⟩ := Finset.mem_filter.1 (Finset.max'_mem _ h')
        have hab : IsConsecutive N ((N.filter (· ≤ x)).max' h') ((N.filter (x < ·)).min' h) := by
          refine ⟨ha, hb, hax.trans_lt hxb, fun c hc h1 => ?_⟩
          refine Finset.min'_le _ c (Finset.mem_filter.2 ⟨hc, not_le.1 fun h2 => ?_⟩)
          exact absurd (Finset.le_max' _ c (Finset.mem_filter.2 ⟨hc, h2⟩)) (not_le.2 h1)
        obtain ⟨ℓ, -, -, hℓ⟩ := hab.exists_inscribed_eq φ
        refine ⟨_, continuous_lineHeight ℓ, hℓ x ⟨hax, hxb.le⟩, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hxb] with z hz using hℓ z ⟨hax.trans hz.1.le, hz.2.le⟩
      · have h1 : ∀ c ∈ N, x < c := fun c hc => not_le.1 fun h2 =>
          h' ⟨c, Finset.mem_filter.2 ⟨hc, h2⟩⟩
        refine ⟨φ, hφ, inscribed_of_forall_le fun c hc => (h1 c hc).le, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hxb] with z hz
        refine inscribed_of_forall_le fun c hc => hz.2.le.trans ?_
        exact Finset.min'_le _ c (Finset.mem_filter.2 ⟨hc, h1 c hc⟩)
    · have h1 : ∀ c ∈ N, c ≤ x := fun c hc => not_lt.1 fun h2 =>
        h ⟨c, Finset.mem_filter.2 ⟨hc, h2⟩⟩
      refine ⟨φ, hφ, inscribed_of_forall_ge h1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact inscribed_of_forall_ge fun c hc => (h1 c hc).trans (le_of_lt hz)
  have hl : ∀ x, ∃ f : ℝ → ℝ, Continuous f ∧ inscribed φ N x = f x ∧
      inscribed φ N =ᶠ[𝓝[<] x] f := by
    intro x
    by_cases h : (N.filter (· < x)).Nonempty
    · obtain ⟨ha, hax⟩ := Finset.mem_filter.1 (Finset.max'_mem _ h)
      by_cases h' : (N.filter (x ≤ ·)).Nonempty
      · obtain ⟨hb, hxb⟩ := Finset.mem_filter.1 (Finset.min'_mem _ h')
        have hab : IsConsecutive N ((N.filter (· < x)).max' h) ((N.filter (x ≤ ·)).min' h') := by
          refine ⟨ha, hb, hax.trans_le hxb, fun c hc h1 => ?_⟩
          refine Finset.min'_le _ c (Finset.mem_filter.2 ⟨hc, not_lt.1 fun h2 => ?_⟩)
          exact absurd (Finset.le_max' _ c (Finset.mem_filter.2 ⟨hc, h2⟩)) (not_le.2 h1)
        obtain ⟨ℓ, -, -, hℓ⟩ := hab.exists_inscribed_eq φ
        refine ⟨_, continuous_lineHeight ℓ, hℓ x ⟨hax.le, hxb⟩, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hax] with z hz using hℓ z ⟨hz.1.le, hz.2.le.trans hxb⟩
      · have h1 : ∀ c ∈ N, c < x := fun c hc => not_le.1 fun h2 =>
          h' ⟨c, Finset.mem_filter.2 ⟨hc, h2⟩⟩
        refine ⟨φ, hφ, inscribed_of_forall_ge fun c hc => (h1 c hc).le, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hax] with z hz
        refine inscribed_of_forall_ge fun c hc => le_trans ?_ hz.1.le
        exact Finset.le_max' _ c (Finset.mem_filter.2 ⟨hc, h1 c hc⟩)
    · have h1 : ∀ c ∈ N, x ≤ c := fun c hc => not_lt.1 fun h2 =>
        h ⟨c, Finset.mem_filter.2 ⟨hc, h2⟩⟩
      refine ⟨φ, hφ, inscribed_of_forall_le h1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact inscribed_of_forall_le fun c hc => (le_of_lt hz).trans (h1 c hc)
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · obtain ⟨f, hf, h1, h2⟩ := hl x
    exact (hf.continuousWithinAt.congr_of_eventuallyEq h2 h1)
  · obtain ⟨f, hf, h1, h2⟩ := hr x
    exact (hf.continuousWithinAt.congr_of_eventuallyEq h2 h1)

/-- The inscribed polygonal line is affine outside of the nodes, if `φ` is affine outside of the
interval that is spanned by the nodes. -/
theorem exists_eventuallyEq_inscribed (hx : x ∉ N)
    (hφ : (∀ c ∈ N, x < c) ∨ (∀ c ∈ N, c < x) → ∃ ℓ, φ =ᶠ[𝓝 x] lineHeight ℓ) :
    ∃ ℓ, inscribed φ N =ᶠ[𝓝 x] lineHeight ℓ := by
  rcases trichotomy_of_notMem hx with h | h | ⟨a, b, h, h'⟩
  · obtain ⟨ℓ, hℓ⟩ := hφ (.inl h)
    refine ⟨ℓ, ?_⟩
    have h1 : ∀ᶠ z in 𝓝 x, ∀ c ∈ N, z < c := (Finset.eventually_all _).2 fun c hc =>
      Iio_mem_nhds (h c hc)
    filter_upwards [h1, hℓ] with z hz hz'
    rw [inscribed_of_forall_le fun c hc => (hz c hc).le, hz']
  · obtain ⟨ℓ, hℓ⟩ := hφ (.inr h)
    refine ⟨ℓ, ?_⟩
    have h1 : ∀ᶠ z in 𝓝 x, ∀ c ∈ N, c < z := (Finset.eventually_all _).2 fun c hc =>
      Ioi_mem_nhds (h c hc)
    filter_upwards [h1, hℓ] with z hz hz'
    rw [inscribed_of_forall_ge fun c hc => (hz c hc).le, hz']
  · obtain ⟨ℓ, -, -, hℓ⟩ := h.exists_inscribed_eq φ
    refine ⟨ℓ, ?_⟩
    filter_upwards [Ioo_mem_nhds h'.1 h'.2] with z hz using hℓ z ⟨hz.1.le, hz.2.le⟩

/-! ### Nodes in the edges of a level -/

/-- **Conditions for the nodes** `N` with respect to the turns `T`: a node is not a turn, every turn
lies between two nodes, and there are at most `q` turns between two consecutive nodes. -/
structure IsNodeSet (T N : Finset ℝ) (q : ℕ) : Prop where
  /-- There is a node. -/
  nonempty : N.Nonempty
  /-- The nodes are not turns. -/
  notMem : ∀ c ∈ N, c ∉ T
  /-- Every turn has a node on its left. -/
  exists_lt : ∀ t ∈ T, ∃ a ∈ N, a < t
  /-- Every turn has a node on its right. -/
  exists_gt : ∀ t ∈ T, ∃ b ∈ N, t < b
  /-- There are at most `q` turns between two consecutive nodes. -/
  card_le : ∀ a b, IsConsecutive N a b → (T.filter fun t => a < t ∧ t < b).card ≤ q

/-- **Points in the edges** (J. Matoušek, *Lectures on Discrete Geometry*, p. 74): a level with the
turns `T` has the edges `0, …, t`, `t = |T|`, from left to right, and `c j` is the abscissa of a
point in the interior of the edge `j`: it is not a turn, and there are `j` turns on its left. -/
def IsEdgePoints (T : Finset ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ j ≤ T.card, c j ∉ T ∧ (T.filter (· < c j)).card = j

/-- **The nodes of the `q`-simplification**: the points `c j` in the edges `0, q, 2 q, …` and in the
last edge `t`. -/
def simplificationNodes (c : ℕ → ℝ) (t q : ℕ) : Finset ℝ :=
  ((Finset.range (t + 1)).filter fun j => q ∣ j ∨ j = t).image c

theorem mem_simplificationNodes {c : ℕ → ℝ} {t : ℕ} : x ∈ simplificationNodes c t q ↔
    ∃ j ≤ t, (q ∣ j ∨ j = t) ∧ c j = x := by
  simp [simplificationNodes, and_assoc]

/-- There are points in the edges. -/
theorem exists_isEdgePoints (T : Finset ℝ) : ∃ c, IsEdgePoints T c := by
  suffices h : ∀ M, (∀ t ∈ T, t < M) → ∀ j ≤ T.card,
      ∃ x < M, x ∉ T ∧ (T.filter (· < x)).card = j by
    obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ T, t < M := by
      obtain ⟨M, hM⟩ := T.finite_toSet.bddAbove
      exact ⟨M + 1, fun t ht => (hM ht).trans_lt (lt_add_one M)⟩
    choose! c hc hc' using h M hM
    exact ⟨c, hc'⟩
  induction T using Finset.induction_on_max with
  | empty =>
    exact fun M _ j hj => ⟨M - 1, by linarith, by simp, by simpa using (Nat.le_zero.1 hj).symm⟩
  | insert m T hm ih =>
    intro M hM j hj
    have hmT : m ∉ T := fun h => lt_irrefl _ (hm m h)
    rw [Finset.card_insert_of_notMem hmT] at hj
    have hmM := hM m (Finset.mem_insert_self _ _)
    rcases hj.eq_or_lt with rfl | hj
    · refine ⟨(m + M) / 2, by linarith, ?_, ?_⟩
      · rw [Finset.mem_insert, not_or]
        exact ⟨by linarith, fun h => by linarith [hm _ h]⟩
      · rw [Finset.filter_true_of_mem, Finset.card_insert_of_notMem hmT]
        intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        · linarith
        · linarith [hm t ht]
    · obtain ⟨x, h1, h2, h3⟩ := ih m hm j (Nat.lt_succ_iff.1 hj)
      refine ⟨x, h1.trans hmM, ?_, ?_⟩
      · rw [Finset.mem_insert, not_or]
        exact ⟨h1.ne, h2⟩
      · rwa [Finset.filter_insert, ite_eq_right h1.not_gt]

theorem IsEdgePoints.lt {c : ℕ → ℝ} (hc : IsEdgePoints T c) {i j : ℕ} (hij : i < j)
    (hj : j ≤ T.card) : c i < c j := by
  by_contra! h
  have h1 := Finset.card_le_card (Finset.monotone_filter_right T
    fun t (_ : t ∈ T) (ht : t < c j) => ht.trans_le h)
  rw [(hc j hj).2, (hc i (hij.le.trans hj)).2] at h1
  omega

/-- There are `j - i` turns between the points in the edges `i` and `j`. -/
theorem IsEdgePoints.card_filter {c : ℕ → ℝ} (hc : IsEdgePoints T c) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ T.card) : (T.filter fun t => c i < t ∧ t < c j).card = j - i := by
  have hle : c i ≤ c j := by
    rcases hij.eq_or_lt with rfl | h
    exacts [le_rfl, (hc.lt h hj).le]
  have h1 : (T.filter fun t => c i < t ∧ t < c j) =
      T.filter (· < c j) \ T.filter (· < c i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_lt]
    constructor
    · exact fun h => ⟨⟨h.1, h.2.2⟩, fun _ => h.2.1.le⟩
    · exact fun h => ⟨h.1.1, (h.2 h.1.1).lt_of_ne fun h2 =>
        (hc i (hij.trans hj)).1 (h2 ▸ h.1.1), h.1.2⟩
  rw [h1, Finset.card_sdiff_of_subset, (hc j hj).2, (hc i (hij.trans hj)).2]
  exact Finset.monotone_filter_right T fun t _ (ht : t < c i) => ht.trans_le hle

/-- **The nodes of the `q`-simplification** have at most `q` turns between them. -/
theorem IsEdgePoints.isNodeSet {c : ℕ → ℝ} (hc : IsEdgePoints T c) (hq : 0 < q) :
    IsNodeSet T (simplificationNodes c T.card q) q := by
  have h0 : c 0 ∈ simplificationNodes c T.card q :=
    mem_simplificationNodes.2 ⟨0, Nat.zero_le _, .inl (dvd_zero q), rfl⟩
  have ht : c T.card ∈ simplificationNodes c T.card q :=
    mem_simplificationNodes.2 ⟨_, le_rfl, .inr rfl, rfl⟩
  refine ⟨⟨_, h0⟩, fun x hx => ?_, fun t htT => ⟨_, h0, ?_⟩, fun t htT => ⟨_, ht, ?_⟩,
    fun a b hab => ?_⟩
  · obtain ⟨j, hj, -, rfl⟩ := mem_simplificationNodes.1 hx
    exact (hc j hj).1
  · have h1 := (hc 0 (Nat.zero_le _)).2
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
    exact (not_lt.1 (h1 htT)).lt_of_ne fun h2 => (hc 0 (Nat.zero_le _)).1 (h2 ▸ htT)
  · have h1 := (hc T.card le_rfl).2
    exact (Finset.filter_card_eq h1) t htT
  · obtain ⟨i, hi, hiq, rfl⟩ := mem_simplificationNodes.1 hab.left_mem
    obtain ⟨j, hj, -, rfl⟩ := mem_simplificationNodes.1 hab.right_mem
    have hij : i < j := by
      by_contra! h
      rcases h.eq_or_lt with rfl | h
      · exact lt_irrefl _ hab.lt
      · exact lt_asymm hab.lt (hc.lt h hi)
    rw [hc.card_filter hij.le hj]
    by_contra! h
    have hiq : q ∣ i := hiq.resolve_right (by omega)
    have h1 := hab.notMem (c (i + q)) (mem_simplificationNodes.2
      ⟨i + q, by omega, .inl (dvd_add hiq dvd_rfl), rfl⟩) (hc.lt (by omega) (by omega))
    exact absurd (hc.lt (i := i + q) (j := j) (by omega) hj) (not_lt.2 h1)

/-- **The `q`-simplification has at most `⌈t / q⌉ + 1` nodes**, so at most `⌈t / q⌉ + 2` edges. -/
theorem card_simplificationNodes_le (c : ℕ → ℝ) (t : ℕ) (hq : 0 < q) :
    (simplificationNodes c t q).card ≤ (t + q - 1) / q + 1 := by
  have h1 : simplificationNodes c t q ⊆
      (Finset.range ((t + q - 1) / q + 1)).image fun i => c (min (i * q) t) := by
    intro x hx
    obtain ⟨j, hj, h, rfl⟩ := mem_simplificationNodes.1 hx
    rcases h with ⟨i, rfl⟩ | rfl
    · refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le ?_), ?_⟩
      · rw [Nat.le_div_iff_mul_le hq, mul_comm]
        omega
      · rw [mul_comm i q, min_eq_left hj]
    · refine Finset.mem_image.2 ⟨(j + q - 1) / q, Finset.mem_range.2 (Nat.lt_succ_self _), ?_⟩
      congr 1
      refine min_eq_right ?_
      have h2 := Nat.lt_div_mul_add (a := j + q - 1) hq
      omega
  exact (Finset.card_le_card h1).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

end TopComb.Cuttings
