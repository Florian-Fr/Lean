module

public import TopComb.Piercing.RectangleWeights
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# A random sample of weighted rectangles

Let `L` be a layered family of rectangles with the weights of `TopComb.Piercing.RectangleWeights`. A
*choice* consists of a sign, a residue modulo `3` and an integer `t`, the same for all rectangles. A
portion of `S` at the scale `W = 2 ^ w` is *eligible* if its sign and the residue of `w` agree with
the choice and the distance of `t` from `8 * label S` in the direction of the sign lies in
`[2 * W, 3 * W)`. An eligible portion of weight `a` is selected with probability `a / W`.
Expectations over the choices are written as finite sums.

* `TopComb.Piercing.Rectangles.LayeredFamily.IsWeighting.sum_sum_selection`: every rectangle is
  selected with probability `1 / (96 * 2 ^ m)`; here the sum over all rectangles is given.
* `TopComb.Piercing.Rectangles.LayeredFamily.pair_cases`: the types of the pairs of eligible
  portions on intersecting rectangles.

In the text `t` is a real number; here it is replaced by one eighth of an integer.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles.LayeredFamily

variable {ι : Type*} [Fintype ι] (L : LayeredFamily ι)

/-- The choices of a sign, a residue and an integer. -/
def choices : Finset ((Bool × Fin 3) × ℤ) :=
  univ ×ˢ Ico (-(4 * 2 ^ L.m)) (12 * 2 ^ L.m)

/-- The scales and kinds of the portions of a rectangle. -/
def kinds : Finset (ℕ × Option Bool) := range (L.m + 1) ×ˢ univ

/-- The signed distance of `t` from `8 * label S`. -/
def dist (e : Bool) (t : ℤ) (S : ι) : ℤ :=
  if e then t - 8 * L.label S else 8 * L.label S - t

/-- The portion `k` of `S` at the scale `2 ^ w` is *eligible* for the choice `ω`. -/
def Eligible (ω : (Bool × Fin 3) × ℤ) (S : ι) (q : ℕ × Option Bool) : Prop :=
  ω.1.1 = sign q.2 ∧ (ω.1.2 : ℕ) = q.1 % 3 ∧
    2 * 2 ^ q.1 ≤ L.dist (sign q.2) ω.2 S ∧ L.dist (sign q.2) ω.2 S < 3 * 2 ^ q.1

open scoped Classical in
/-- The probability to select the rectangle `S`, for a given choice `ω`. -/
def selection (wt : ℕ → ι → Option Bool → ℝ) (ω : (Bool × Fin 3) × ℤ) (S : ι) : ℝ :=
  ∑ q ∈ L.kinds, if L.Eligible ω S q then wt q.1 S q.2 / 2 ^ q.1 else 0

theorem card_choices : (#L.choices : ℝ) = 96 * 2 ^ L.m := by
  have h : ((12 * 2 ^ L.m - -(4 * 2 ^ L.m) : ℤ)).toNat = 16 * 2 ^ L.m := by
    have : (12 * 2 ^ L.m - -(4 * 2 ^ L.m) : ℤ) = ((16 * 2 ^ L.m : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  rw [choices, card_product, Int.card_Ico, h]
  simp only [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  push_cast
  ring

open scoped Classical in
/-- Every portion at the scale `2 ^ w` is eligible for `2 ^ w` choices. -/
theorem card_eligible (S : ι) {q : ℕ × Option Bool} (hq : q ∈ L.kinds) :
    #{ω ∈ L.choices | L.Eligible ω S q} = 2 ^ q.1 := by
  have hqm : q.1 ≤ L.m := by
    have := (mem_product.1 hq).1
    rw [mem_range] at this
    omega
  have h1 : (2 : ℤ) ^ q.1 ≤ 2 ^ L.m := pow_le_pow_right₀ (by norm_num) hqm
  have h2 : (L.label S : ℤ) + 1 ≤ 2 ^ L.m := by exact_mod_cast L.label_lt S
  have h0 : (0 : ℤ) < 2 ^ q.1 := by positivity
  have h3 : (0 : ℤ) ≤ L.label S := by positivity
  let c : Bool × Fin 3 := (sign q.2, ⟨q.1 % 3, Nat.mod_lt _ (by norm_num)⟩)
  let I : Finset ℤ := if sign q.2 then
      Ico (8 * (L.label S : ℤ) + 2 * 2 ^ q.1) (8 * L.label S + 3 * 2 ^ q.1)
    else Ioc (8 * (L.label S : ℤ) - 3 * 2 ^ q.1) (8 * L.label S - 2 * 2 ^ q.1)
  have hI : #I = 2 ^ q.1 := by
    simp only [I]
    split_ifs
    · rw [Int.card_Ico, show 8 * (L.label S : ℤ) + 3 * 2 ^ q.1 - (8 * L.label S + 2 * 2 ^ q.1) =
        ((2 ^ q.1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    · rw [Int.card_Ioc, show 8 * (L.label S : ℤ) - 2 * 2 ^ q.1 - (8 * L.label S - 3 * 2 ^ q.1) =
        ((2 ^ q.1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  rw [← hI, ← one_mul #I, ← card_singleton c, ← card_product]
  congr 1
  ext ⟨⟨e, j⟩, t⟩
  rw [mem_filter, choices, mem_product, mem_product, mem_Ico]
  simp only [mem_univ, true_and, Eligible, mem_singleton, Prod.mk.injEq, c, I, Fin.ext_iff, dist,
    and_assoc]
  constructor
  · rintro ⟨h4, h5, h6, h7, h8, h9⟩
    refine ⟨h6, h7, ?_⟩
    split_ifs at h8 h9 ⊢
    · rw [mem_Ico]
      constructor <;> linarith
    · rw [mem_Ioc]
      constructor <;> linarith
  · rintro ⟨h6, h7, h8⟩
    split_ifs at h8 ⊢
    · rw [mem_Ico] at h8
      exact ⟨by linarith, by linarith, h6, h7, by linarith, by linarith⟩
    · rw [mem_Ioc] at h8
      exact ⟨by linarith, by linarith, h6, h7, by linarith, by linarith⟩

variable {L} {wt : ℕ → ι → Option Bool → ℝ}

theorem IsWeighting.nonneg' (h : L.IsWeighting wt) {q : ℕ × Option Bool} (hq : q ∈ L.kinds)
    (S : ι) : 0 ≤ wt q.1 S q.2 := by
  have := (mem_product.1 hq).1
  rw [mem_range] at this
  exact h.nonneg _ (by omega) _ _

theorem IsWeighting.sum_kinds (h : L.IsWeighting wt) (S : ι) :
    ∑ q ∈ L.kinds, wt q.1 S q.2 = 1 := by
  rw [kinds, sum_product]
  exact h.sum_eq_one S

theorem IsWeighting.selection_nonneg (h : L.IsWeighting wt) (ω : (Bool × Fin 3) × ℤ) (S : ι) :
    0 ≤ L.selection wt ω S := by
  refine sum_nonneg fun q hq => ?_
  split_ifs
  · exact div_nonneg (h.nonneg' hq S) (by positivity)
  · exact le_rfl

theorem IsWeighting.selection_le_one (h : L.IsWeighting wt) (ω : (Bool × Fin 3) × ℤ) (S : ι) :
    L.selection wt ω S ≤ 1 := by
  rw [← h.sum_kinds S]
  refine sum_le_sum fun q hq => ?_
  split_ifs
  · exact div_le_self (h.nonneg' hq S) (one_le_pow₀ one_le_two)
  · exact h.nonneg' hq S

/-- The expected number of selected rectangles, multiplied by the number of choices. -/
theorem IsWeighting.sum_sum_selection (h : L.IsWeighting wt) :
    ∑ ω ∈ L.choices, ∑ S, L.selection wt ω S = Fintype.card ι := by
  classical
  rw [sum_comm]
  have (S : ι) : ∑ ω ∈ L.choices, L.selection wt ω S = 1 := by
    simp only [selection]
    rw [sum_comm, ← h.sum_kinds S]
    refine sum_congr rfl fun q hq => ?_
    rw [← sum_filter, sum_const, L.card_eligible S hq, nsmul_eq_mul]
    push_cast
    field_simp
  rw [sum_congr rfl fun S _ => this S]
  simp

/-! ### Pairs of eligible portions -/

variable (L) in
/-- `T` contains a corner of `S` or one of the two marked points of `S`. -/
def Touches (S T : ι) : Prop :=
  (L.InProj true (L.lo true S) T ∨ L.InProj true (L.hi true S) T ∨ L.InProj true (L.y S) T) ∧
    (L.InProj false (L.lo false S) T ∨ L.InProj false (L.hi false S) T)

theorem touches_of_corner {S T : ι} (h : L.Corner S T) : L.Touches S T :=
  ⟨(h true).imp_right Or.inl, h false⟩

/-- If `T` contains no corner and no marked point of `S`, then no portion on `S` is omitted. -/
theorem counted_of_not_touches {d : Bool} {S T : ι} (h : L.Spans d S T) (ht : ¬ L.Touches S T)
    (k : Option Bool) : L.Counted d S T k := by
  refine ⟨h, ?_⟩
  rintro ⟨-, rfl, hy⟩
  exact ht ⟨Or.inr (Or.inr hy), h.inProj_lo_or_hi⟩

/-- If `S` spans `T` without crossing it, then `S` contains a corner of `T`. -/
theorem corner_of_not_crosses {d : Bool} {S T : ι} (h : L.Spans d S T) (hc : ¬ L.Crosses d S T) :
    L.Corner T S := by
  intro e
  rcases Bool.eq_or_eq_not e d with rfl | rfl
  · exact Or.inl (h.1.inProj (BoxFamily.inProj_lo _ _))
  · exact h.inProj_lo_or_hi_of_not_crosses hc

variable (L) in
/-- The pairs of a portion `q` of `S` and a portion `q'` of `T` at a scale that is not larger such
that the second rectangle contains a corner or a marked point of the first one. -/
def PairTouch (S : ι) (q : ℕ × Option Bool) (T : ι) (q' : ℕ × Option Bool) : Prop :=
  q'.1 ≤ q.1 ∧ L.Touches S T ∧ 8 * |(L.label T : ℤ) - L.label S| ≤ 3 * 2 ^ q.1

variable (L) in
/-- The pairs of portions at the same scale that are counted in a load. -/
def PairLoad (S : ι) (q : ℕ × Option Bool) (T : ι) (q' : ℕ × Option Bool) : Prop :=
  q'.1 = q.1 ∧ L.LoadCond q.1 (sign q'.2) S T q.2

variable (L) in
/-- The pairs of portions at different scales that are counted in a band. -/
def PairBand (d : Bool) (S : ι) (q : ℕ × Option Bool) (T : ι) (q' : ℕ × Option Bool) : Prop :=
  q'.1 + 3 ≤ q.1 ∧ L.BandCond q.1 d S T q.2

theorem gap_eq_dist (e : Bool) (t : ℤ) (S T : ι) :
    8 * L.gap e S T = L.dist e t S - L.dist e t T := by
  cases e
  · simp only [gap, dist, Bool.false_eq_true, ite_false]
    ring
  · simp only [gap, dist, ite_true]
    ring

/-- A pair of eligible portions on intersecting rectangles is of one of the three types above. -/
theorem pair_cases {S T : ι} {q q' : ℕ × Option Bool} {ω : (Bool × Fin 3) × ℤ}
    (hST : ∀ d, L.MeetProj d S T) (hq : L.Eligible ω S q) (hq' : L.Eligible ω T q')
    (hle : q'.1 ≤ q.1) :
    L.PairTouch S q T q' ∨ (∃ d, L.PairBand d S q T q') ∨ L.PairLoad S q T q' ∨
      q.1 = q'.1 ∧ (L.PairTouch T q' S q ∨ L.PairLoad T q' S q) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  obtain ⟨h1', h2', h3', h4'⟩ := hq'
  have hs : sign q'.2 = sign q.2 := h1'.symm.trans h1
  rw [hs] at h3' h4'
  have hg := gap_eq_dist (L := L) (sign q.2) ω.2 S T
  have habs : 8 * |(L.label T : ℤ) - L.label S| = |8 * L.gap (sign q.2) S T| := by
    rw [abs_mul, abs_gap, abs_sub_comm]
    norm_num
  have h0 : (0 : ℤ) < 2 ^ q'.1 := by positivity
  have hlt : (2 : ℤ) ^ q'.1 ≤ 2 ^ q.1 := pow_le_pow_right₀ (by norm_num) hle
  by_cases ht : L.Touches S T
  · refine Or.inl ⟨hle, ht, ?_⟩
    rw [habs, abs_le]
    constructor <;> linarith
  have hspan : ∃ d, L.Spans d S T :=
    (BoxFamily.corner_or_spans hST).resolve_left fun h => ht (touches_of_corner h)
  obtain ⟨d, hd⟩ := hspan
  rcases hle.eq_or_lt with heq | hlt'
  · -- equal scales
    rw [heq] at h3' h4'
    have h8 : |8 * L.gap (sign q.2) S T| ≤ 2 ^ q.1 := by
      rw [abs_le]
      constructor <;> linarith
    by_cases ht' : L.Touches T S
    · refine Or.inr (Or.inr (Or.inr ⟨heq.symm, Or.inl ⟨heq.ge, ht', ?_⟩⟩))
      rw [abs_sub_comm, habs, heq]
      linarith
    have hc : L.Crosses d S T := by
      by_contra hc
      exact ht' (touches_of_corner (corner_of_not_crosses hd hc))
    by_cases hde : d = sign q.2
    · refine Or.inr (Or.inr (Or.inl ⟨heq, ?_⟩))
      rw [hs]
      refine ⟨counted_of_not_touches (hde ▸ hd) ht _, gap_pos_of_crosses (hde ▸ hc), ?_⟩
      linarith [le_abs_self (8 * L.gap (sign q.2) S T), gap_pos_of_crosses (hde ▸ hc)]
    · refine Or.inr (Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨heq.symm, ?_⟩⟩))
      have hde' : (!d) = sign q.2 := by
        cases d <;> cases h : sign q.2 <;> simp_all
      have hc' : L.Crosses (sign q.2) T S := by
        rw [← hde']
        exact ⟨hc.2, by rw [Bool.not_not]; exact hc.1⟩
      have h9 : L.gap (sign q.2) T S = -L.gap (sign q.2) S T := by
        cases sign q.2 <;> simp [gap]
      refine ⟨counted_of_not_touches hc'.spans ht' _, ?_, ?_⟩
      · rw [hs]
        exact gap_pos_of_crosses hc'
      · rw [hs, heq]
        have := gap_pos_of_crosses hc'
        linarith [neg_abs_le (8 * L.gap (sign q.2) S T)]
  · -- different scales
    have h5 : q'.1 + 3 ≤ q.1 := by
      have := h2.symm.trans h2'
      omega
    have h6 : (8 : ℤ) * 2 ^ q'.1 ≤ 2 ^ q.1 := by
      have : (2 : ℤ) ^ (q'.1 + 3) ≤ 2 ^ q.1 := pow_le_pow_right₀ (by norm_num) h5
      rwa [pow_add, mul_comm, show (2 : ℤ) ^ 3 = 8 by norm_num] at this
    exact Or.inr (Or.inl ⟨d, h5, counted_of_not_touches hd ht _, by linarith, by linarith⟩)

end TopComb.Piercing.Rectangles.LayeredFamily
