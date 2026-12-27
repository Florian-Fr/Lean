module

public import TopComb.Piercing.RectangleCrossings
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Loads of weighted rectangles

A *layered family* (`TopComb.Piercing.Rectangles.LayeredFamily`) is a finite family of closed
rectangles with the labels and the scales of removal of `TopComb.Piercing.RectangleLabels` and
`TopComb.Piercing.RectangleRemoval`; only the properties that are used for the weights are recorded.

At every scale each rectangle `S` carries three weights, or *portions*, indexed by `Option Bool`: a
base portion `none` of positive sign, and two portions `some true` and `some false` of the two
signs. For a rectangle `T` and a direction `d` the *load* of `T` is the total weight of the portions
on the rectangles that span `T` in the direction `d` such that the label of `T` lies on the side
given by the sign of the portion, at distance at most half of the scale. The *band* is the part for
which this distance is between one eighth and three eighths of the scale. Base portions are omitted
if `d` is the vertical direction and the marked point of `S` lies at the height of `T`.

* `TopComb.Piercing.Rectangles.exists_layeredFamily`: existence of the labels and scales.
* `TopComb.Piercing.Rectangles.LayeredFamily.sum_band_le`: the bands at scale `8 * w` of the
  rectangles that cross `T` with a label close to that of `T` are bounded by the load of `T` at
  scale `8 * w`.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles

open scoped Classical in
/-- A finite family of closed rectangles with labels less than `2 ^ m` that increase along vertical
crossings, with exponents `scale i ≤ m` of the scales of removal, and with a point `y i` in the
vertical projection of each rectangle `i`. -/
structure LayeredFamily (ι : Type*) [Fintype ι] extends BoxFamily ι where
  /-- The exponent of the largest scale. -/
  m : ℕ
  /-- The labels. -/
  label : ι → ℕ
  /-- The exponents of the scales of removal. -/
  scale : ι → ℕ
  /-- The heights of the marked points. -/
  y : ι → ℝ
  label_lt : ∀ i, label i < 2 ^ m
  lt_of_crosses : ∀ {H T}, toBoxFamily.Crosses true H T → label H < label T
  scale_le : ∀ i, scale i ≤ m
  y_mem : ∀ i, toBoxFamily.InProj true (y i) i
  card_le : ∀ w ≤ m, ∀ (p : Bool → ℝ) (A : Finset ι),
    (∀ i ∈ A, scale i ≤ w ∧ toBoxFamily.Mem p i) →
    (∀ i ∈ A, ∀ j ∈ A, label i ≤ label j + 2 ^ w) → #A ≤ 64 * 2 ^ w
  card_crosses_le : ∀ w ≤ m, w ≠ 0 → ∀ T, #{H | scale H = w ∧ toBoxFamily.Crosses true H T ∧
    2 * label T ≤ 2 * label H + 2 ^ w ∧ ¬ toBoxFamily.InProj true (y H) T} ≤ 256 * 2 ^ w

/-- Labels and scales of removal exist for every family of closed rectangles of depth at
most `2 ^ m`. -/
theorem exists_layeredFamily {ι : Type*} [Fintype ι] (B : BoxFamily ι)
    [∀ p, DecidablePred (B.Mem p)] {m : ℕ} (hB : ∀ p, #{i | B.Mem p i} ≤ 2 ^ m) :
    ∃ L : LayeredFamily ι, L.toBoxFamily = B ∧ L.m = m := by
  obtain ⟨label, wit, hL⟩ := B.exists_isLabeling hB
  obtain ⟨scale, P, hR⟩ := B.exists_isRemoval label hB
  exact ⟨{
    toBoxFamily := B
    m := m
    label := label
    scale := scale
    y := fun i => P i true
    label_lt := hL.label_lt
    lt_of_crosses := hL.lt_of_crosses
    scale_le := hR.scale_le
    y_mem := fun i => hR.mem i true
    card_le := hR.card_le
    card_crosses_le := fun w hw h0 T => hR.card_crosses_le hL h0 hw }, rfl, rfl⟩

namespace LayeredFamily

variable {ι : Type*} [Fintype ι] (L : LayeredFamily ι)

/-- The signed difference of the labels of `T` and `S`. -/
def gap (e : Bool) (S T : ι) : ℤ :=
  if e then (L.label T : ℤ) - L.label S else (L.label S : ℤ) - L.label T

/-- The sign of a portion: the base portion `none` has positive sign. -/
def sign (k : Option Bool) : Bool := k.getD true

/-- `S` spans `T` in the direction `d`, and the portion `k` on `S` is not omitted: base portions are
omitted if `d` is the vertical direction and the marked point of `S` lies at the height of `T`. -/
def Counted (d : Bool) (S T : ι) (k : Option Bool) : Prop :=
  L.Spans d S T ∧ ¬ (k = none ∧ d = true ∧ L.InProj true (L.y S) T)

/-- The condition for the load at the scale `2 ^ w`. -/
def LoadCond (w : ℕ) (d : Bool) (S T : ι) (k : Option Bool) : Prop :=
  L.Counted d S T k ∧ 0 < L.gap (sign k) S T ∧ 2 * L.gap (sign k) S T ≤ 2 ^ w

/-- The condition for the band at the scale `2 ^ w`. -/
def BandCond (w : ℕ) (d : Bool) (S T : ι) (k : Option Bool) : Prop :=
  L.Counted d S T k ∧ 2 ^ w ≤ 8 * L.gap (sign k) S T ∧ 8 * L.gap (sign k) S T ≤ 3 * 2 ^ w

open scoped Classical in
/-- The *load* of `T` in the direction `d` at the scale `2 ^ w`, for the weights `a` of the portions
at this scale. -/
def load (w : ℕ) (d : Bool) (a : ι → Option Bool → ℝ) (T : ι) : ℝ :=
  ∑ S, ∑ k, if L.LoadCond w d S T k then a S k else 0

open scoped Classical in
/-- The *band* of `T` in the direction `d` at the scale `2 ^ w`, for the weights `a` of the portions
at this scale. -/
def band (w : ℕ) (d : Bool) (a : ι → Option Bool → ℝ) (T : ι) : ℝ :=
  ∑ S, ∑ k, if L.BandCond w d S T k then a S k else 0

variable {L}

theorem BandCond.loadCond {w : ℕ} {d : Bool} {S T : ι} {k : Option Bool}
    (h : L.BandCond w d S T k) : L.LoadCond w d S T k := by
  have h0 : (0 : ℤ) < 2 ^ w := by positivity
  exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩

theorem band_nonneg {w : ℕ} {d : Bool} {a : ι → Option Bool → ℝ} (ha : ∀ S k, 0 ≤ a S k) (T : ι) :
    0 ≤ L.band w d a T :=
  sum_nonneg fun S _ => sum_nonneg fun k _ => by split_ifs <;> simp [ha]

theorem band_le_load {w : ℕ} {d : Bool} {a : ι → Option Bool → ℝ} (ha : ∀ S k, 0 ≤ a S k) (T : ι) :
    L.band w d a T ≤ L.load w d a T := by
  refine sum_le_sum fun S _ => sum_le_sum fun k _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd h1.loadCond h2
  · exact ha _ _
  · exact le_rfl

theorem gap_eq_neg {d e : Bool} (h : e ≠ d) (S T : ι) : L.gap e S T = -L.gap d S T := by
  cases d <;> cases e <;> simp_all [gap]

/-- The labels increase or decrease along crossings, according to the direction. -/
theorem gap_pos_of_crosses {d : Bool} {S T : ι} (h : L.Crosses d S T) : 0 < L.gap d S T := by
  cases d
  · have := L.lt_of_crosses (H := T) (T := S) ⟨h.2, h.1⟩
    simp only [gap, Bool.false_eq_true, ite_false]
    omega
  · have := L.lt_of_crosses h
    simp only [gap, ite_true]
    omega

theorem abs_gap (e : Bool) (S T : ι) : |L.gap e S T| = |(L.label S : ℤ) - L.label T| := by
  cases e
  · simp [gap]
  · simp [gap, abs_sub_comm]

/-- The number of rectangles through `p` that are present at the scale `2 ^ w` and have a label at
distance at most half of the scale from a given label. -/
theorem card_near_le {w : ℕ} (hw : w ≤ L.m) (p : Bool → ℝ) (c : ℕ) (A : Finset ι)
    (hA : ∀ i ∈ A, L.scale i ≤ w ∧ L.Mem p i ∧ 2 * |(L.label i : ℤ) - c| ≤ 2 ^ w) :
    (#A : ℝ) ≤ 64 * 2 ^ w := by
  have := L.card_le w hw p A (fun i hi => ⟨(hA i hi).1, (hA i hi).2.1⟩) fun i hi j hj => by
    have h1 := (hA i hi).2.2
    have h2 := (hA j hj).2.2
    zify
    have h3 := le_abs_self ((L.label i : ℤ) - c)
    have h4 := neg_abs_le ((L.label j : ℤ) - c)
    linarith
  exact_mod_cast this

open scoped Classical in
/-- **Propagation of loads.** For nonnegative weights at the scale `8 * 2 ^ w`, the bands of the
rectangles `R` that cross `T` in the direction `d` with a label at distance at most `2 ^ w / 2` have
total weight at most `128 * 2 ^ w` times the load of `T`: for fixed `S`, two points meet all
rectangles `R` that are spanned by `S` and cross `T`. -/
theorem sum_band_le {w : ℕ} (hw : w ≤ L.m) (d : Bool) (T : ι) {a : ι → Option Bool → ℝ}
    (ha : ∀ S k, 0 ≤ a S k) :
    ∑ R with L.scale R ≤ w ∧ L.Crosses d R T ∧ 2 * L.gap d R T ≤ 2 ^ w, L.band (w + 3) d a R ≤
      2 * (64 * 2 ^ w) * L.load (w + 3) d a T := by
  simp only [band, load, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun S _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  set A := {R ∈ ({R | L.scale R ≤ w ∧ L.Crosses d R T ∧ 2 * L.gap d R T ≤ 2 ^ w} : Finset ι) |
    L.BandCond (w + 3) d S R k} with hAdef
  have hA {R : ι} (hR : R ∈ A) : L.scale R ≤ w ∧ L.Crosses d R T ∧ 2 * L.gap d R T ≤ 2 ^ w ∧
      L.BandCond (w + 3) d S R k := by
    simpa [hAdef, and_assoc] using hR
  have hgap {R : ι} (hR : R ∈ A) : 2 * |(L.label R : ℤ) - L.label T| ≤ 2 ^ w := by
    obtain ⟨-, h2, h3, -⟩ := hA hR
    rwa [← abs_gap d, abs_of_pos (gap_pos_of_crosses h2)]
  rcases A.eq_empty_or_nonempty with h0 | ⟨R, hR⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]
    refine mul_nonneg (by positivity) ?_
    split_ifs
    exacts [ha _ _, le_rfl]
  -- the portion is counted in the load of `T`
  have hload : L.LoadCond (w + 3) d S T k := by
    obtain ⟨-, h2, h3, ⟨h4, h5⟩, h6, h7⟩ := hA hR
    have h8 := hgap hR
    have hT : L.SProj d T S := h2.1.trans h4.1
    refine ⟨⟨⟨hT, h2.2.1.trans h4.2.2 |> fun h => ⟨h4.2.1.trans h2.2.2.1, h⟩⟩, fun h => h5 ?_⟩, ?_⟩
    · obtain ⟨h9, rfl, h10⟩ := h
      exact ⟨h9, rfl, h2.1.inProj h10⟩
    · have h9 : |L.gap (sign k) S T - L.gap (sign k) S R| = |(L.label R : ℤ) - L.label T| := by
        rw [← abs_gap (sign k) R T]
        congr 1
        cases sign k <;> simp [gap]
      have h10 := abs_le.1 (le_refl |L.gap (sign k) S T - L.gap (sign k) S R|)
      rw [h9] at h10
      have h11 : (2 : ℤ) ^ (w + 3) = 8 * 2 ^ w := by ring
      have h12 : (0 : ℤ) < 2 ^ w := by positivity
      rw [h11] at h6 h7 ⊢
      constructor <;> linarith [h10.1, h10.2]
  rw [ite_eq_left hload]
  refine mul_le_mul_of_nonneg_right ?_ (ha _ _)
  -- two points meet all rectangles of `A`
  have hpt (x : ℝ) : (#{R ∈ A | L.InProj (!d) x R} : ℝ) ≤ 64 * 2 ^ w := by
    refine card_near_le hw (BoxFamily.pt d (L.lo d T) x) (L.label T) _ fun R hR => ?_
    rw [mem_filter] at hR
    obtain ⟨h1, h2, -, -⟩ := hA hR.1
    exact ⟨h1, BoxFamily.mem_pt.2 ⟨h2.1.inProj (BoxFamily.inProj_lo _ _), hR.2⟩, hgap hR.1⟩
  have hsub : A ⊆ {R ∈ A | L.InProj (!d) (L.lo (!d) S) R} ∪
      {R ∈ A | L.InProj (!d) (L.hi (!d) S) R} := fun R hR => by
    have := (hA hR).2.2.2.1.1.inProj_lo_or_hi
    simpa [hR] using this
  have h1 : (#A : ℝ) ≤ #{R ∈ A | L.InProj (!d) (L.lo (!d) S) R} +
      #{R ∈ A | L.InProj (!d) (L.hi (!d) S) R} := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith [hpt (L.lo (!d) S), hpt (L.hi (!d) S)]

open scoped Classical in
/-- **Bound for the loads.** Suppose that the weights `a` at the scale `2 ^ w` are nonnegative, that
every rectangle has total weight at most `1`, that only rectangles that are present carry weights
and only rectangles that are removed at this scale carry a base portion. If the portions of sign `d`
on the rectangles that cross `T` in the direction `d` with a label at distance at most `2 ^ w / 2`
have total weight at most `64 * 2 ^ w`, then the load of `T` is at most `448 * 2 ^ w`. -/
theorem load_le {w : ℕ} (hw : w ≤ L.m) (d : Bool) (T : ι) {a : ι → Option Bool → ℝ}
    (ha : ∀ S k, 0 ≤ a S k) (ha1 : ∀ S, ∑ k, a S k ≤ 1) (ha0 : ∀ S k, w < L.scale S → a S k = 0)
    (hbase : ∀ S, L.scale S ≠ w → a S none = 0)
    (hC : ∑ R with L.scale R ≤ w ∧ L.Crosses d R T ∧ 2 * L.gap d R T ≤ 2 ^ w, a R (some d) ≤
      64 * 2 ^ w) :
    L.load w d a T ≤ 448 * 2 ^ w := by
  have hle1 (S : ι) (k : Option Bool) : a S k ≤ 1 :=
    (single_le_sum (fun k _ => ha S k) (mem_univ k)).trans (ha1 S)
  -- the label difference is a positive integer
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · have : L.load 0 d a T = 0 := by
      refine sum_eq_zero fun S _ => sum_eq_zero fun k _ => ite_eq_right fun h => ?_
      have h1 := h.2.1
      have h2 := h.2.2
      rw [pow_zero] at h2
      omega
    rw [this]
    positivity
  let N : Finset ι := {R | L.scale R ≤ w ∧ (L.Spans d R T ∧ ¬ L.Crosses d R T) ∧
    2 * |(L.label R : ℤ) - L.label T| ≤ 2 ^ w}
  let Z : Finset ι := {H | L.scale H = w ∧ L.Crosses true H T ∧
    2 * L.label T ≤ 2 * L.label H + 2 ^ w ∧ ¬ L.InProj true (L.y H) T}
  have hN : (#N : ℝ) ≤ 2 * (64 * 2 ^ w) := by
    have hpt (x : ℝ) : (#{R ∈ N | L.InProj (!d) x R} : ℝ) ≤ 64 * 2 ^ w := by
      refine card_near_le hw (BoxFamily.pt d (L.lo d T) x) (L.label T) _ fun R hR => ?_
      simp only [N, mem_filter, mem_univ, true_and] at hR
      obtain ⟨⟨h1, ⟨h2, -⟩, h3⟩, h4⟩ := hR
      exact ⟨h1, BoxFamily.mem_pt.2 ⟨h2.1.inProj (BoxFamily.inProj_lo _ _), h4⟩, h3⟩
    have hsub : N ⊆ {R ∈ N | L.InProj (!d) (L.lo (!d) T) R} ∪
        {R ∈ N | L.InProj (!d) (L.hi (!d) T) R} := fun R hR => by
      have h1 := (mem_filter.1 hR).2.2.1
      have := h1.1.inProj_lo_or_hi_of_not_crosses h1.2
      simpa [hR] using this
    have h1 : (#N : ℝ) ≤ #{R ∈ N | L.InProj (!d) (L.lo (!d) T) R} +
        #{R ∈ N | L.InProj (!d) (L.hi (!d) T) R} := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith [hpt (L.lo (!d) T), hpt (L.hi (!d) T)]
  have hZ : (#Z : ℝ) ≤ 256 * 2 ^ w := by
    exact_mod_cast L.card_crosses_le w hw hw0.ne' T
  have key (R : ι) : (∑ k, if L.LoadCond w d R T k then a R k else 0) ≤
      (if R ∈ N then 1 else 0) + (if R ∈ Z then 1 else 0) +
        if L.scale R ≤ w ∧ L.Crosses d R T ∧ 2 * L.gap d R T ≤ 2 ^ w then a R (some d) else 0 := by
    have h01 (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by split_ifs <;> simp
    have h0C : (0 : ℝ) ≤ if L.scale R ≤ w ∧ L.Crosses d R T ∧ 2 * L.gap d R T ≤ 2 ^ w then
        a R (some d) else 0 := by
      split_ifs
      exacts [ha _ _, le_rfl]
    by_cases hs : L.scale R ≤ w
    swap
    · rw [sum_eq_zero fun k _ => by rw [ha0 R k (not_le.1 hs), ite_self]]
      exact add_nonneg (add_nonneg (h01 _) (h01 _)) h0C
    by_cases hc : L.Crosses d R T
    · have hsign {k : Option Bool} (hk : L.LoadCond w d R T k) : sign k = d := by
        by_contra h
        have h1 := gap_pos_of_crosses hc
        have h2 := hk.2.1
        rw [gap_eq_neg h] at h2
        omega
      have h1 : (if L.LoadCond w d R T none then a R none else 0) ≤ if R ∈ Z then 1 else 0 := by
        by_cases hk : L.LoadCond w d R T none
        · rw [ite_eq_left hk]
          by_cases hsw : L.scale R = w
          · have hd : true = d := hsign hk
            subst hd
            rw [ite_eq_left]
            · exact hle1 _ _
            · have h3 := hk.2.2
              simp only [gap, sign, Option.getD_none, ite_true] at h3
              refine mem_filter.2 ⟨mem_univ _, hsw, hc, ?_, fun h => hk.1.2 ⟨rfl, rfl, h⟩⟩
              zify
              linarith
          · rw [hbase R hsw]
            exact h01 _
        · rw [ite_eq_right hk]
          exact h01 _
      have h2 : ∑ e, (if L.LoadCond w d R T (some e) then a R (some e) else 0) ≤
          if L.scale R ≤ w ∧ L.Crosses d R T ∧ 2 * L.gap d R T ≤ 2 ^ w then
            a R (some d) else 0 := by
        rw [sum_eq_single d (fun e _ he => ite_eq_right fun h => he (hsign (k := some e) h))
          fun h => absurd (mem_univ _) h]
        by_cases hk : L.LoadCond w d R T (some d)
        · rw [ite_eq_left hk, ite_eq_left ⟨hs, hc, hk.2.2⟩]
        · rw [ite_eq_right hk]
          exact h0C
      rw [Fintype.sum_option]
      linarith [h01 (R ∈ N)]
    · by_cases hN : R ∈ N
      · rw [ite_eq_left hN]
        have : (∑ k, if L.LoadCond w d R T k then a R k else 0) ≤ ∑ k, a R k :=
          sum_le_sum fun k _ => by split_ifs <;> simp [ha]
        linarith [ha1 R, h01 (R ∈ Z)]
      · rw [sum_eq_zero fun k _ => ite_eq_right fun hk => hN ?_]
        · exact add_nonneg (add_nonneg (h01 _) (h01 _)) h0C
        · refine mem_filter.2 ⟨mem_univ _, hs, ⟨hk.1.1, hc⟩, ?_⟩
          rw [← abs_gap (sign k), abs_of_pos hk.2.1]
          exact hk.2.2
  refine (sum_le_sum fun R _ => key R).trans ?_
  rw [sum_filter] at hC
  rw [sum_add_distrib, sum_add_distrib]
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  linarith

end LayeredFamily

end TopComb.Piercing.Rectangles
