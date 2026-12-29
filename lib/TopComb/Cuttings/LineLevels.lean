module

public import TopComb.Arrangement.Levels.LevelSurface
public import TopComb.Cuttings.VerticalDecompositions

@[expose] public section

/-!
# The levels of an arrangement of lines as functions

Let `l i`, `i ∈ ι`, be `n` lines `y = a x + b`. The level `k`, `k < n`, is the graph of the function
that assigns to `x` the `(k + 1)`-st smallest of the numbers `l i x`. This function is continuous,
and close to each point `x`, apart from finitely many abscissas, the turns, it agrees with one of
the lines. If the lines are different, then all levels together have at most `n (n - 1)` turns.
A level with `t` turns has `t + 1` edges, so all levels together have at most `n ^ 2` edges.

## Main definitions

* `lineLevel l k`: **the level `k` as a function**.
* `turns l k`: the abscissas at which the level `k` turns.

## Main results

* `le_lineLevel_iff`, `lineLevel_le_iff`: the levels and the numbers of lines below a point.
* `level_eq_card`, `mem_levelSurface_iff`: comparison with the levels of arrangements of
  hyperplanes.
* `continuous_lineLevel`, `exists_sides`: a level is continuous and agrees with lines on both sides
  of each point.
* `sum_card_turns_le`: **all levels together have at most `n (n - 1)` turns**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.7.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets TopComb.AffineArrangement

namespace TopComb.Cuttings

variable {ι : Type*} [Fintype ι] {l : ι → ℝ × ℝ} {k : ℕ} {x t : ℝ}

/-! ### Levels and numbers of lines -/

/-- **The level `k` of the lines `l i`** as a function: the `(k + 1)`-st smallest of the heights of
the lines over `x`, for `k < n`. (For `k ≥ n` the value is `0`.) -/
def lineLevel (l : ι → ℝ × ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if h : k < Fintype.card ι then
    (existsUnique_orderStatistic (fun i => lineHeight (l i) x) h).choose else 0

theorem lineLevel_spec (hk : k < Fintype.card ι) (x : ℝ) :
    (Finset.univ.filter fun i => lineHeight (l i) x < lineLevel l k x).card ≤ k ∧
      k < (Finset.univ.filter fun i => lineHeight (l i) x ≤ lineLevel l k x).card := by
  rw [lineLevel, dite_eq_left hk]
  exact (existsUnique_orderStatistic (fun i => lineHeight (l i) x) hk).choose_spec.1

/-- The point `(x, t)` lies on or below the level `k` if and only if at most `k` lines lie strictly
below it. -/
theorem le_lineLevel_iff (hk : k < Fintype.card ι) : t ≤ lineLevel l k x ↔
    (Finset.univ.filter fun i => lineHeight (l i) x < t).card ≤ k := by
  obtain ⟨h1, h2⟩ := lineLevel_spec (l := l) hk x
  refine ⟨fun h => (Finset.card_le_card ?_).trans h1, fun h => ?_⟩
  · exact Finset.monotone_filter_right _ fun i _ hi => lt_of_lt_of_le hi h
  · by_contra! h3
    refine absurd (h2.trans_le ((Finset.card_le_card ?_).trans h)) (lt_irrefl k)
    exact Finset.monotone_filter_right _ fun i _ hi => lt_of_le_of_lt hi h3

/-- The point `(x, t)` lies on or above the level `k` if and only if more than `k` lines lie below
it or pass through it. -/
theorem lineLevel_le_iff (hk : k < Fintype.card ι) : lineLevel l k x ≤ t ↔
    k < (Finset.univ.filter fun i => lineHeight (l i) x ≤ t).card := by
  obtain ⟨h1, h2⟩ := lineLevel_spec (l := l) hk x
  refine ⟨fun h => h2.trans_le (Finset.card_le_card ?_), fun h => ?_⟩
  · exact Finset.monotone_filter_right _ fun i _ hi => le_trans hi h
  · by_contra! h3
    refine absurd (h.trans_le ((Finset.card_le_card ?_).trans h1)) (lt_irrefl k)
    exact Finset.monotone_filter_right _ fun i _ hi => lt_of_le_of_lt hi h3

theorem lineLevel_eq_iff (hk : k < Fintype.card ι) : lineLevel l k x = t ↔
    (Finset.univ.filter fun i => lineHeight (l i) x < t).card ≤ k ∧
      k < (Finset.univ.filter fun i => lineHeight (l i) x ≤ t).card := by
  rw [← le_lineLevel_iff hk, ← lineLevel_le_iff hk, and_comm, le_antisymm_iff]

/-- The levels are ordered. -/
theorem lineLevel_mono {j : ℕ} (hkj : k ≤ j) (hj : j < Fintype.card ι) (x : ℝ) :
    lineLevel l k x ≤ lineLevel l j x :=
  (le_lineLevel_iff hj).2 ((lineLevel_spec (hkj.trans_lt hj) x).1.trans hkj)

theorem exists_lineHeight_eq_lineLevel (hk : k < Fintype.card ι) (x : ℝ) :
    ∃ i, lineHeight (l i) x = lineLevel l k x := by
  obtain ⟨h1, h2⟩ := lineLevel_spec (l := l) hk x
  by_contra! h
  refine absurd (h2.trans_le ((Finset.card_le_card ?_).trans h1)) (lt_irrefl k)
  exact Finset.monotone_filter_right _ fun i _ hi => lt_of_le_of_ne hi (h i)

/-- Every point of a line lies on a level. -/
theorem exists_lineLevel_eq (l : ι → ℝ × ℝ) (i : ι) (x : ℝ) :
    ∃ k < Fintype.card ι, lineLevel l k x = lineHeight (l i) x := by
  have h1 : (Finset.univ.filter fun j => lineHeight (l j) x < lineHeight (l i) x).card <
      (Finset.univ.filter fun j => lineHeight (l j) x ≤ lineHeight (l i) x).card := by
    refine Finset.card_lt_card ⟨Finset.monotone_filter_right _ fun j _ hj => le_of_lt hj,
      fun h => ?_⟩
    have h2 := h (Finset.mem_filter.2 ⟨Finset.mem_univ i, le_rfl⟩)
    exact lt_irrefl _ (Finset.mem_filter.1 h2).2
  have h2 := h1.trans_le (Finset.card_le_univ _)
  exact ⟨_, h2, (lineLevel_eq_iff h2).2 ⟨le_rfl, h1⟩⟩

/-- The affine form `y - (a x + b)` whose zero set is the line `y = a x + b`. -/
def lineForm (ℓ : ℝ × ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ := planeForm (-ℓ.1) 1 (-ℓ.2)

@[simp] theorem lineForm_apply (ℓ p : ℝ × ℝ) : lineForm ℓ p = p.2 - lineHeight ℓ p.1 := by
  simp only [lineForm, planeForm_apply, lineHeight]
  ring

theorem lineForm_linear (ℓ : ℝ × ℝ) : (lineForm ℓ).linear (0, 1) = 1 := by
  have h1 := AffineMap.linear_apply_vsub (lineForm ℓ) (0, 1) 0
  simp only [vsub_eq_sub, sub_zero, lineForm_apply, lineHeight] at h1
  rw [h1]
  simp

/-- The level of a point in the sense of arrangements of hyperplanes is the number of the lines
strictly below the point. -/
theorem level_eq_card (l : ι → ℝ × ℝ) (p : ℝ × ℝ) :
    AffineArrangement.level (fun i => lineForm (l i)) (0, 1) p =
      (Finset.univ.filter fun i => lineHeight (l i) p.1 < p.2).card := by
  unfold AffineArrangement.level AffineArrangement.below
  congr 1
  ext i
  simp [lineForm_linear]

/-- The surface of level `k` in the sense of arrangements of hyperplanes is the graph of the
function `lineLevel l k`. -/
theorem mem_levelSurface_iff (hk : k < Fintype.card ι) (p : ℝ × ℝ) :
    p ∈ AffineArrangement.levelSurface (fun i => lineForm (l i)) (0, 1) k ↔
      lineLevel l k p.1 = p.2 := by
  classical
  rw [AffineArrangement.mem_levelSurface, level_eq_card, lineLevel_eq_iff hk]
  have h1 : (Finset.univ.filter fun i => lineHeight (l i) p.1 ≤ p.2).card =
      (Finset.univ.filter fun i => lineHeight (l i) p.1 < p.2).card +
        (AffineArrangement.zeroIndices (fun i => lineForm (l i)) p).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter_univ, Finset.mem_union, AffineArrangement.mem_zeroIndices,
        lineForm_apply, le_iff_lt_or_eq]
      rw [sub_eq_zero, eq_comm (a := p.2)]
    · rw [Finset.disjoint_left]
      intro i hi hi'
      rw [Finset.mem_filter_univ] at hi
      rw [AffineArrangement.mem_zeroIndices, lineForm_apply, sub_eq_zero] at hi'
      exact hi.ne' hi'
  rw [h1]

/-- **The levels are continuous.** -/
theorem continuous_lineLevel (hk : k < Fintype.card ι) : Continuous (lineLevel l k) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : ∀ᶠ z in 𝓝 x, ∀ i, lineLevel l k x ≤ lineHeight (l i) x → a < lineHeight (l i) z :=
      eventually_all.2 fun i => by
        by_cases hi : lineLevel l k x ≤ lineHeight (l i) x
        · filter_upwards [(continuous_lineHeight (l i)).continuousAt.eventually_const_lt
            (ha.trans_le hi)] with z hz _ using hz
        · exact .of_forall fun _ h => absurd h hi
    filter_upwards [h1] with z hz
    rw [← not_le, lineLevel_le_iff hk, not_lt]
    refine (Finset.card_le_card fun i hi => ?_).trans (lineLevel_spec (l := l) hk x).1
    rw [Finset.mem_filter_univ] at hi ⊢
    by_contra! h
    exact absurd (hz i h) (not_lt.2 hi)
  · have h1 : ∀ᶠ z in 𝓝 x, ∀ i, lineHeight (l i) x ≤ lineLevel l k x → lineHeight (l i) z < a :=
      eventually_all.2 fun i => by
        by_cases hi : lineHeight (l i) x ≤ lineLevel l k x
        · filter_upwards [(continuous_lineHeight (l i)).continuousAt.eventually_lt_const
            (hi.trans_lt ha)] with z hz _ using hz
        · exact .of_forall fun _ h => absurd h hi
    filter_upwards [h1] with z hz
    rw [← not_le, le_lineLevel_iff hk, not_le]
    refine (lineLevel_spec (l := l) hk x).2.trans_le (Finset.card_le_card fun i hi => ?_)
    rw [Finset.mem_filter_univ] at hi ⊢
    exact hz i hi

/-! ### The lines next to a point of a level -/

/-- Two lines through a common point have different slopes or are equal. -/
theorem fst_ne_of_lineHeight_eq {ℓ ℓ' : ℝ × ℝ} (hne : ℓ ≠ ℓ')
    (h : lineHeight ℓ x = lineHeight ℓ' x) : ℓ.1 ≠ ℓ'.1 := fun h1 => hne (Prod.ext h1 (by
  simp only [lineHeight, h1] at h
  linarith))

/-- Two different lines have at most one common point. -/
theorem eq_of_lineHeight_eq {ℓ ℓ' : ℝ × ℝ} (hne : ℓ ≠ ℓ') {x y : ℝ}
    (h : lineHeight ℓ x = lineHeight ℓ' x) (h' : lineHeight ℓ y = lineHeight ℓ' y) : x = y := by
  have h1 := fst_ne_of_lineHeight_eq hne h
  rw [(lineHeight_eq_iff h1).1 h, (lineHeight_eq_iff h1).1 h']

/-- On the right side of a point the order of two lines does not change. -/
theorem lineHeight_trichotomy_right (ℓ ℓ' : ℝ × ℝ) (x : ℝ) :
    (∀ᶠ z in 𝓝[>] x, lineHeight ℓ z < lineHeight ℓ' z) ∨
      (∀ᶠ z in 𝓝[>] x, lineHeight ℓ' z < lineHeight ℓ z) ∨ ℓ = ℓ' := by
  have key : ∀ ℓ ℓ' : ℝ × ℝ, lineHeight ℓ x < lineHeight ℓ' x →
      ∀ᶠ z in 𝓝[>] x, lineHeight ℓ z < lineHeight ℓ' z := fun ℓ ℓ' h =>
    nhdsWithin_le_nhds ((continuous_lineHeight ℓ).continuousAt.eventually_lt
      (continuous_lineHeight ℓ').continuousAt h)
  have key2 : ∀ ℓ ℓ' : ℝ × ℝ, lineHeight ℓ x = lineHeight ℓ' x → ℓ.1 < ℓ'.1 →
      ∀ᶠ z in 𝓝[>] x, lineHeight ℓ z < lineHeight ℓ' z := fun ℓ ℓ' h h1 => by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz : x < z := hz
    simp only [lineHeight] at h ⊢
    nlinarith
  rcases lt_trichotomy (lineHeight ℓ x) (lineHeight ℓ' x) with h | h | h
  · exact .inl (key _ _ h)
  · by_cases hne : ℓ = ℓ'
    · exact .inr (.inr hne)
    · rcases lt_or_gt_of_ne (fst_ne_of_lineHeight_eq hne h) with h1 | h1
      · exact .inl (key2 _ _ h h1)
      · exact .inr (.inl (key2 _ _ h.symm h1))
  · exact .inr (.inl (key _ _ h))

/-- On the left side of a point the order of two lines does not change. -/
theorem lineHeight_trichotomy_left (ℓ ℓ' : ℝ × ℝ) (x : ℝ) :
    (∀ᶠ z in 𝓝[<] x, lineHeight ℓ z < lineHeight ℓ' z) ∨
      (∀ᶠ z in 𝓝[<] x, lineHeight ℓ' z < lineHeight ℓ z) ∨ ℓ = ℓ' := by
  have key : ∀ ℓ ℓ' : ℝ × ℝ, lineHeight ℓ x < lineHeight ℓ' x →
      ∀ᶠ z in 𝓝[<] x, lineHeight ℓ z < lineHeight ℓ' z := fun ℓ ℓ' h =>
    nhdsWithin_le_nhds ((continuous_lineHeight ℓ).continuousAt.eventually_lt
      (continuous_lineHeight ℓ').continuousAt h)
  have key2 : ∀ ℓ ℓ' : ℝ × ℝ, lineHeight ℓ x = lineHeight ℓ' x → ℓ'.1 < ℓ.1 →
      ∀ᶠ z in 𝓝[<] x, lineHeight ℓ z < lineHeight ℓ' z := fun ℓ ℓ' h h1 => by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz : z < x := hz
    simp only [lineHeight] at h ⊢
    nlinarith
  rcases lt_trichotomy (lineHeight ℓ x) (lineHeight ℓ' x) with h | h | h
  · exact .inl (key _ _ h)
  · by_cases hne : ℓ = ℓ'
    · exact .inr (.inr hne)
    · rcases lt_or_gt_of_ne (fst_ne_of_lineHeight_eq hne h) with h1 | h1
      · exact .inr (.inl (key2 _ _ h.symm h1))
      · exact .inl (key2 _ _ h h1)
  · exact .inr (.inl (key _ _ h))

/-- If the order of the lines does not change along a filter, then the level agrees with one of the
lines. -/
private theorem exists_eventuallyEq_of_trichotomy (hk : k < Fintype.card ι) {F : Filter ℝ} [F.NeBot]
    (h : ∀ i j, (∀ᶠ z in F, lineHeight (l i) z < lineHeight (l j) z) ∨
      (∀ᶠ z in F, lineHeight (l j) z < lineHeight (l i) z) ∨ l i = l j) :
    ∃ i, lineLevel l k =ᶠ[F] lineHeight (l i) := by
  classical
  have h1 : ∃ P : ι → ι → Prop, ∀ᶠ z in F, ∀ i j,
      lineHeight (l i) z < lineHeight (l j) z ↔ P i j := by
    refine ⟨fun i j => ∀ᶠ z in F, lineHeight (l i) z < lineHeight (l j) z,
      eventually_all.2 fun i => eventually_all.2 fun j => ?_⟩
    rcases h i j with h1 | h1 | h1
    · filter_upwards [h1] with z hz using ⟨fun _ => h1, fun _ => hz⟩
    · filter_upwards [h1] with z hz
      refine ⟨fun h2 => absurd h2 hz.not_gt, fun h2 => ?_⟩
      obtain ⟨y, hy, hy'⟩ := (h1.and h2).exists
      exact absurd hy hy'.not_gt
    · refine .of_forall fun z => ⟨fun h2 => absurd h2 (by rw [h1]; exact lt_irrefl _), fun h2 => ?_⟩
      obtain ⟨y, hy⟩ := h2.exists
      exact absurd hy (by rw [h1]; exact lt_irrefl _)
  obtain ⟨P, hP⟩ := h1
  obtain ⟨z₀, hz₀⟩ := hP.exists
  obtain ⟨i, hi⟩ := exists_lineHeight_eq_lineLevel (l := l) hk z₀
  refine ⟨i, ?_⟩
  have h2 := (lineLevel_eq_iff hk).1 hi.symm
  simp only [← not_lt, hz₀] at h2
  filter_upwards [hP] with z hz
  rw [lineLevel_eq_iff hk]
  simp only [← not_lt, hz]
  exact h2

/-- **The abscissas of the turns of the level `k`** as a set: the level does not agree with a line
close to the point. -/
def turnSet (l : ι → ℝ × ℝ) (k : ℕ) : Set ℝ :=
  {x | ¬∃ ℓ, lineLevel l k =ᶠ[𝓝 x] lineHeight ℓ}

/-- **The two sides of a point of a level**: on the left the level agrees with a line `l i`, on the
right with a line `l j`. Both contain the point, and the point is a turn if and only if the lines
are different. -/
theorem exists_sides (l : ι → ℝ × ℝ) (hk : k < Fintype.card ι) (x : ℝ) :
    ∃ i j, lineLevel l k =ᶠ[𝓝[<] x] lineHeight (l i) ∧ lineLevel l k =ᶠ[𝓝[>] x] lineHeight (l j) ∧
      lineHeight (l i) x = lineLevel l k x ∧ lineHeight (l j) x = lineLevel l k x ∧
      (x ∈ turnSet l k ↔ l i ≠ l j) := by
  obtain ⟨i, hi⟩ := exists_eventuallyEq_of_trichotomy (l := l) hk (F := 𝓝[<] x)
    fun i j => lineHeight_trichotomy_left _ _ x
  obtain ⟨j, hj⟩ := exists_eventuallyEq_of_trichotomy (l := l) hk (F := 𝓝[>] x)
    fun i j => lineHeight_trichotomy_right _ _ x
  have h1 : ∀ {F : Filter ℝ} [F.NeBot] {ℓ : ℝ × ℝ}, F ≤ 𝓝 x → lineLevel l k =ᶠ[F] lineHeight ℓ →
      lineHeight ℓ x = lineLevel l k x := fun hF h =>
    tendsto_nhds_unique (((continuous_lineHeight _).tendsto x).mono_left hF)
      ((((continuous_lineLevel hk).tendsto x).mono_left hF).congr' h)
  have hi0 := h1 nhdsWithin_le_nhds hi
  have hj0 := h1 nhdsWithin_le_nhds hj
  refine ⟨i, j, hi, hj, hi0, hj0, ⟨fun h h2 => h ⟨l i, ?_⟩, fun h => ?_⟩⟩
  · rw [← h2] at hj
    have h3 : ∀ᶠ z in 𝓝[<] x ⊔ 𝓝[>] x, lineLevel l k z = lineHeight (l i) z :=
      eventually_sup.2 ⟨hi, hj⟩
    rw [← nhdsWithin_union, Iio_union_Ioi] at h3
    refine (eventually_nhdsWithin_iff.1 h3).mono fun z hz => ?_
    by_cases h4 : z = x
    · rw [h4, hi0]
    · exact hz h4
  · rintro ⟨ℓ, hℓ⟩
    have h2 : ∀ {F : Filter ℝ} [F.NeBot] {ℓ' : ℝ × ℝ}, F ≤ 𝓝 x → (∀ᶠ z in F, z ≠ x) →
        lineLevel l k =ᶠ[F] lineHeight ℓ' → ℓ' = ℓ := fun {F _ ℓ'} hF hx h => by
      by_contra hne
      have h3 := h1 hF h
      have h4 := h1 le_rfl hℓ
      obtain ⟨z, h5, h6, h7⟩ := (h.and ((hℓ.filter_mono hF).and hx)).exists
      exact h7 (eq_of_lineHeight_eq hne (h5.symm.trans h6) (h3.trans h4.symm))
    refine h ((h2 nhdsWithin_le_nhds ?_ hi).trans (h2 nhdsWithin_le_nhds ?_ hj).symm)
    · filter_upwards [self_mem_nhdsWithin] with z hz using ne_of_lt hz
    · filter_upwards [self_mem_nhdsWithin] with z hz using ne_of_gt hz

theorem finite_turnSet (l : ι → ℝ × ℝ) (k : ℕ) : (turnSet l k).Finite := by
  by_cases hk : k < Fintype.card ι
  · refine (Set.finite_range fun p : ι × ι => crossingAbscissa (l p.1) (l p.2)).subset
      fun x hx => ?_
    obtain ⟨i, j, -, -, h1, h2, h3⟩ := exists_sides l hk x
    exact ⟨(i, j), ((lineHeight_eq_iff (fst_ne_of_lineHeight_eq (h3.1 hx) (h1.trans h2.symm))).1
      (h1.trans h2.symm)).symm⟩
  · convert Set.finite_empty
    refine Set.eq_empty_of_forall_notMem fun x hx => hx ⟨0, .of_forall fun z => ?_⟩
    simp [lineLevel, hk, lineHeight]

/-- **The abscissas of the turns of the level `k`.** A level with `t` turns has `t + 1` edges. -/
def turns (l : ι → ℝ × ℝ) (k : ℕ) : Finset ℝ := (finite_turnSet l k).toFinset

theorem mem_turns : x ∈ turns l k ↔ ¬∃ ℓ, lineLevel l k =ᶠ[𝓝 x] lineHeight ℓ := by
  rw [turns, Set.Finite.mem_toFinset]
  rfl

theorem mem_turns_iff_mem_turnSet : x ∈ turns l k ↔ x ∈ turnSet l k := by
  rw [turns, Set.Finite.mem_toFinset]

/-- Outside of the turns a level agrees with one of the lines. -/
theorem exists_eventuallyEq_of_notMem_turns (hk : k < Fintype.card ι) (hx : x ∉ turns l k) :
    ∃ i, lineLevel l k =ᶠ[𝓝 x] lineHeight (l i) := by
  rw [mem_turns, not_not] at hx
  obtain ⟨ℓ, hℓ⟩ := hx
  obtain ⟨i, j, h1, -, h2, -, -⟩ := exists_sides l hk x
  refine ⟨i, ?_⟩
  suffices h : l i = ℓ by rwa [h]
  by_contra hne
  obtain ⟨z, h3, h4, h5⟩ := (h1.and ((hℓ.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Iio x)))).exists
  exact (ne_of_lt h5) (eq_of_lineHeight_eq hne (h3.symm.trans h4) (h2.trans hℓ.self_of_nhds))

/-- **All levels together have at most `n (n - 1)` turns**, for `n` different lines: a turn is
determined by the line on its left and the line on its right. -/
theorem sum_card_turns_le (hl : Function.Injective l) :
    ∑ k ∈ Finset.range (Fintype.card ι), (turns l k).card ≤
      Fintype.card ι * (Fintype.card ι - 1) := by
  classical
  rw [← Finset.card_sigma]
  rcases isEmpty_or_nonempty ι with h0 | h0
  · simp [Fintype.card_eq_zero]
  choose! a b h1 h2 h3 h4 h5 using fun (k : ℕ) (x : ℝ) (hk : k < Fintype.card ι) =>
    exists_sides l hk x
  have h6 : (Finset.univ : Finset ι).offDiag.card = Fintype.card ι * (Fintype.card ι - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  rw [← h6]
  refine Finset.card_le_card_of_injOn (fun p => (a p.1 p.2, b p.1 p.2)) ?_ ?_
  · rintro ⟨k, x⟩ hp
    obtain ⟨hk, hx⟩ := Finset.mem_sigma.1 hp
    have hk := Finset.mem_range.1 hk
    simp only [Finset.coe_offDiag, Finset.coe_univ, Set.mem_offDiag, Set.mem_univ, true_and]
    exact fun h => (h5 k x hk).1 (mem_turns_iff_mem_turnSet.1 hx) (congrArg l h)
  · rintro ⟨k, x⟩ hp ⟨k', x'⟩ hp' h
    obtain ⟨hk0, hx⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hk0', hx'⟩ := Finset.mem_sigma.1 hp'
    have hk : k < Fintype.card ι := Finset.mem_range.1 hk0
    have hk' : k' < Fintype.card ι := Finset.mem_range.1 hk0'
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
    simp only at ha hb hx hx'
    have hne := (h5 k x hk).1 (mem_turns_iff_mem_turnSet.1 hx)
    obtain rfl : x = x' := eq_of_lineHeight_eq hne ((h3 k x hk).trans (h4 k x hk).symm) (by
      rw [ha, hb]
      exact (h3 k' x' hk').trans (h4 k' x' hk').symm)
    -- on the left side of `x` the lines have different heights
    have h7 : ∀ᶠ z in 𝓝[<] x, ∀ i, i ≠ a k x → lineHeight (l i) z ≠ lineHeight (l (a k x)) z := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : i = a k x
      · exact .of_forall fun _ h => absurd hi h
      rcases lineHeight_trichotomy_left (l i) (l (a k x)) x with h | h | h
      · filter_upwards [h] with z hz _ using hz.ne
      · filter_upwards [h] with z hz _ using hz.ne'
      · exact absurd (hl h) hi
    obtain ⟨z, h8, h9, h10⟩ := (h7.and ((h1 k x hk).and (h1 k' x hk'))).exists
    rw [← ha] at h10
    obtain ⟨h11, h12⟩ := (lineLevel_eq_iff hk).1 h9
    obtain ⟨h13, h14⟩ := (lineLevel_eq_iff hk').1 h10
    have h15 : (Finset.univ.filter fun i => lineHeight (l i) z ≤ lineHeight (l (a k x)) z).card ≤
        (Finset.univ.filter fun i => lineHeight (l i) z < lineHeight (l (a k x)) z).card + 1 := by
      refine (Finset.card_le_card (t := insert (a k x) _) fun i hi => ?_).trans
        (Finset.card_insert_le _ _)
      rw [Finset.mem_filter_univ] at hi
      rw [Finset.mem_insert, Finset.mem_filter_univ]
      by_cases h16 : i = a k x
      · exact .inl h16
      · exact .inr (hi.lt_of_ne (h8 i h16))
    obtain rfl : k = k' := by omega
    rfl

end TopComb.Cuttings
