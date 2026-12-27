module

public import TopComb.Piercing.RectangleSample
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# The expected number of intersecting pairs

Let `L` be a layered family of rectangles with the weights of `TopComb.Piercing.RectangleWeights`
and the sample of `TopComb.Piercing.RectangleSample`. The pairs of eligible portions on intersecting
rectangles are of three types: the rectangle of the smaller scale contains a corner or a marked
point of the other one, the two scales agree and the pair is counted in a load, or the scales differ
and the pair is counted in a band.

* `TopComb.Piercing.Rectangles.LayeredFamily.IsWeighting.sum_pairs_le`: the expected number of
  intersecting pairs is at most `1728` times the expected number of selected rectangles.
* `TopComb.Piercing.Rectangles.LayeredFamily.exists_probabilities`: probabilities for the rectangles
  such that the expected number of rectangles minus the expected number of intersecting pairs, for
  independent choices, is at least `n / (663552 * 2 ^ m)`.

In the text the corresponding constant for the number of pairs is `38400`. The cases of equal and of
different scales in the first type are treated together here.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles.LayeredFamily

variable {ι : Type*} [Fintype ι] {L : LayeredFamily ι} {wt : ℕ → ι → Option Bool → ℝ}

open scoped Classical in
variable (L wt) in
/-- The bound for a pair of portions: the product of the weights divided by the scale of the first
portion, once for every type of the pair. -/
def pairBound (S : ι) (q : ℕ × Option Bool) (T : ι) (q' : ℕ × Option Bool) : ℝ :=
  (if L.PairTouch S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) +
    (∑ d, if L.PairBand d S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) +
    if L.PairLoad S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0

theorem sum_kinds_swap (F : ι → ℕ × Option Bool → ι → ℕ × Option Bool → ℝ) :
    ∑ S, ∑ q ∈ L.kinds, ∑ T, ∑ q' ∈ L.kinds, F S q T q' =
      ∑ T, ∑ q' ∈ L.kinds, ∑ S, ∑ q ∈ L.kinds, F S q T q' :=
  calc _ = ∑ S, ∑ T, ∑ q ∈ L.kinds, ∑ q' ∈ L.kinds, F S q T q' :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ T, ∑ S, ∑ q ∈ L.kinds, ∑ q' ∈ L.kinds, F S q T q' := sum_comm
    _ = ∑ T, ∑ S, ∑ q' ∈ L.kinds, ∑ q ∈ L.kinds, F S q T q' :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- The weight on `T` at the scales with a given property is at most `1`. -/
theorem IsWeighting.sum_kinds_filter_le_one (h : L.IsWeighting wt) (T : ι) (p : ℕ → Prop)
    [DecidablePred p] : ∑ q ∈ L.kinds with p q.1, wt q.1 T q.2 ≤ 1 := by
  rw [← h.sum_kinds T]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => h.nonneg' hq T

open scoped Classical in
/-- The pairs of the first type. For a portion of `S` there are six points such that the second
rectangle contains one of them. -/
theorem IsWeighting.sum_pairTouch_le (h : L.IsWeighting wt) :
    ∑ S, ∑ q ∈ L.kinds, ∑ T, ∑ q' ∈ L.kinds,
      (if L.PairTouch S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) ≤
        384 * Fintype.card ι := by
  have key (S : ι) (q) (hq : q ∈ L.kinds) : ∑ T, ∑ q' ∈ L.kinds,
      (if L.PairTouch S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) ≤
        384 * wt q.1 S q.2 := by
    have hqm : q.1 ≤ L.m := by
      have := (mem_product.1 hq).1
      rw [mem_range] at this
      omega
    have ha := h.nonneg' hq S
    let A : Finset ι := {T | L.scale T ≤ q.1 ∧ L.Touches S T ∧
      8 * |(L.label T : ℤ) - L.label S| ≤ 3 * 2 ^ q.1}
    have h1 (T : ι) : ∑ q' ∈ L.kinds,
        (if L.PairTouch S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) ≤
          wt q.1 S q.2 / 2 ^ q.1 * if T ∈ A then 1 else 0 := by
      by_cases hT : T ∈ A
      · rw [ite_eq_left hT]
        have h2 := h.sum_kinds_filter_le_one T fun w => w ≤ q.1
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
        rw [mul_sum, sum_filter]
        refine sum_le_sum fun q' hq' => ?_
        have h3 := h.nonneg' hq' T
        by_cases hp : L.PairTouch S q T q'
        · rw [ite_eq_left hp, ite_eq_left hp.1]
        · rw [ite_eq_right hp]
          split_ifs <;> positivity
      · rw [ite_eq_right hT, mul_zero]
        refine sum_nonpos fun q' _ => ?_
        by_cases hp : L.PairTouch S q T q'
        · have h3 : q'.1 < L.scale T := lt_of_not_ge fun h4 =>
            hT (mem_filter.2 ⟨mem_univ _, h4.trans hp.1, hp.2⟩)
          rw [h.eq_zero _ _ _ h3, mul_zero, ite_self]
        · rw [ite_eq_right hp]
    refine (sum_le_sum fun T _ => h1 T).trans ?_
    rw [← mul_sum]
    simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    -- six points
    let P : Fin 3 × Bool → Bool → ℝ := fun c => BoxFamily.pt true
      (![L.lo true S, L.hi true S, L.y S] c.1) (if c.2 then L.lo false S else L.hi false S)
    have h4 (c : Fin 3 × Bool) : (#{T ∈ A | L.Mem (P c) T} : ℝ) ≤ 64 * 2 ^ q.1 := by
      refine card_near_le hqm (P c) (L.label S) _ fun T hT => ?_
      simp only [A, mem_filter, mem_univ, true_and] at hT
      refine ⟨hT.1.1, hT.2, ?_⟩
      have := hT.1.2.2
      have h0 : (0 : ℤ) < 2 ^ q.1 := by positivity
      linarith
    have h5 : A ⊆ (univ : Finset (Fin 3 × Bool)).biUnion fun c => {T ∈ A | L.Mem (P c) T} := by
      intro T hT
      obtain ⟨-, -, ⟨hy, hx⟩, -⟩ := mem_filter.1 hT
      have hy' : ∃ i : Fin 3, L.InProj true (![L.lo true S, L.hi true S, L.y S] i) T := by
        rcases hy with hy | hy | hy
        exacts [⟨0, hy⟩, ⟨1, hy⟩, ⟨2, hy⟩]
      have hx' : ∃ b : Bool, L.InProj false (if b then L.lo false S else L.hi false S) T := by
        rcases hx with hx | hx
        exacts [⟨true, by simpa using hx⟩, ⟨false, by simpa using hx⟩]
      obtain ⟨i, hi⟩ := hy'
      obtain ⟨b, hb⟩ := hx'
      exact mem_biUnion.2 ⟨(i, b), mem_univ _, mem_filter.2 ⟨hT, BoxFamily.mem_pt.2 ⟨hi, hb⟩⟩⟩
    have h6 : (#A : ℝ) ≤ 384 * 2 ^ q.1 := by
      have h7 : (#A : ℝ) ≤ ∑ c : Fin 3 × Bool, (#{T ∈ A | L.Mem (P c) T} : ℝ) := by
        exact_mod_cast (card_le_card h5).trans card_biUnion_le
      refine (h7.trans (sum_le_sum fun c _ => h4 c)).trans ?_
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
    field_simp
  refine (sum_le_sum fun S _ => sum_le_sum fun q hq => key S q hq).trans ?_
  simp only [← mul_sum, h.sum_kinds]
  simp

open scoped Classical in
/-- The pairs of portions at equal scales that are counted in a load. -/
theorem IsWeighting.sum_pairLoad_le (h : L.IsWeighting wt) :
    ∑ S, ∑ q ∈ L.kinds, ∑ T, ∑ q' ∈ L.kinds,
      (if L.PairLoad S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) ≤
        448 * Fintype.card ι := by
  rw [sum_kinds_swap]
  have key (T : ι) (q') (hq' : q' ∈ L.kinds) : ∑ S, ∑ q ∈ L.kinds,
      (if L.PairLoad S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) ≤
        448 * wt q'.1 T q'.2 := by
    have hm := (mem_product.1 hq').1
    have ha := h.nonneg' hq' T
    have h1 : ∑ S, ∑ q ∈ L.kinds,
        (if L.PairLoad S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) =
          L.load q'.1 (sign q'.2) (wt q'.1) T * (wt q'.1 T q'.2 / 2 ^ q'.1) := by
      rw [load, sum_mul]
      refine sum_congr rfl fun S _ => ?_
      rw [kinds, sum_product, sum_eq_single_of_mem q'.1 hm, sum_mul]
      · refine sum_congr rfl fun k _ => ?_
        simp only [PairLoad, true_and, ite_mul, zero_mul]
        congr 1
        ring
      · exact fun w _ hw => sum_eq_zero fun k _ => ite_eq_right fun hp => hw hp.1.symm
    rw [h1]
    rw [mem_range] at hm
    refine (mul_le_mul_of_nonneg_right (h.load_le _ (by omega) _ T) (by positivity)).trans
      (le_of_eq ?_)
    field_simp
  refine (sum_le_sum fun T _ => sum_le_sum fun q' hq' => key T q' hq').trans ?_
  simp only [← mul_sum, h.sum_kinds]
  simp

open scoped Classical in
/-- The pairs of portions at different scales that are counted in a band. -/
theorem IsWeighting.sum_pairBand_le (h : L.IsWeighting wt) :
    ∑ S, ∑ q ∈ L.kinds, ∑ T, ∑ q' ∈ L.kinds, ∑ d,
      (if L.PairBand d S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) ≤
        896 * Fintype.card ι := by
  rw [sum_kinds_swap]
  have h1 (T : ι) (q' : ℕ × Option Bool) : ∑ S, ∑ q ∈ L.kinds, ∑ d,
      (if L.PairBand d S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) =
        ∑ d, ∑ w ∈ range (L.m + 1), (if q'.1 + 3 ≤ w then wt q'.1 T q'.2 else 0) *
          (L.band w d (wt w) T / 2 ^ w) := by
    rw [sum_congr rfl fun S _ => sum_comm, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    simp only [kinds, sum_product]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : q'.1 + 3 ≤ w
    · rw [ite_eq_left hw, band, sum_div, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [PairBand, hw, true_and]
      split_ifs <;> ring
    · rw [ite_eq_right hw, zero_mul]
      exact sum_eq_zero fun S _ => sum_eq_zero fun k _ => ite_eq_right fun hp => hw hp.1
  have h2 (T : ι) (d : Bool) (w : ℕ) (hw : w ∈ range (L.m + 1)) :
      (∑ q' ∈ L.kinds, if q'.1 + 3 ≤ w then wt q'.1 T q'.2 else 0) *
        (L.band w d (wt w) T / 2 ^ w) ≤
          896 * if 3 ≤ w then wt (w - 3) T (some d) else 0 := by
    rw [mem_range] at hw
    by_cases h3 : 3 ≤ w
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' h3
      rw [ite_eq_left h3, Nat.add_sub_cancel]
      have h4 : ∑ q' ∈ L.kinds, (if q'.1 + 3 ≤ v + 3 then wt q'.1 T q'.2 else 0) =
          ∑ u ∈ range (v + 1), ∑ k, wt u T k := by
        rw [kinds, sum_product]
        refine ((sum_subset (s₁ := range (v + 1)) (fun u hu => ?_) (fun u _ hu => ?_)).symm).trans
          (sum_congr rfl fun u hu => sum_congr rfl fun k _ => ?_)
        · rw [mem_range] at hu ⊢
          omega
        · rw [mem_range] at hu
          exact sum_eq_zero fun k _ => ite_eq_right (by dsimp only; omega)
        · rw [mem_range] at hu
          exact ite_eq_left (by dsimp only; omega)
      rw [h4]
      by_cases h5 : L.scale T ≤ v
      · have h6 := h.transfer v (by omega) T h5 d
        rw [← mul_div_assoc, h6]
        exact le_of_eq (by field_simp)
      · rw [sum_eq_zero fun u hu => sum_eq_zero fun k _ => h.eq_zero u T k ?_, zero_mul]
        · exact mul_nonneg (by norm_num) (h.nonneg v (by omega) _ _)
        · rw [mem_range] at hu
          omega
    · rw [sum_eq_zero fun q' _ => ite_eq_right fun h => h3 (by omega), zero_mul, ite_eq_right h3,
        mul_zero]
  have key (T : ι) : ∑ q' ∈ L.kinds, ∑ S, ∑ q ∈ L.kinds, ∑ d,
      (if L.PairBand d S q T q' then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0) ≤ 896 := by
    rw [sum_congr rfl fun q' _ => h1 T q', sum_comm]
    have h3 (d : Bool) : ∑ q' ∈ L.kinds, ∑ w ∈ range (L.m + 1),
        (if q'.1 + 3 ≤ w then wt q'.1 T q'.2 else 0) * (L.band w d (wt w) T / 2 ^ w) ≤
          896 * ∑ w ∈ range (L.m + 1), wt w T (some d) := by
      rw [sum_comm, mul_sum]
      simp only [← sum_mul]
      refine (sum_le_sum fun w hw => h2 T d w hw).trans ?_
      rw [← mul_sum, ← mul_sum, ← sum_filter]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← sum_image (s := {w ∈ range (L.m + 1) | 3 ≤ w}) (g := fun w => w - 3)
        (f := fun w => wt w T (some d))]
      · refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u hu _ => ?_
        · obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
          rw [mem_filter, mem_range] at hw
          exact mem_range.2 (by omega)
        · rw [mem_range] at hu
          exact h.nonneg u (by omega) _ _
      · intro u hu v hv huv
        have h4 := (mem_filter.1 hu).2
        have h5 := (mem_filter.1 hv).2
        simp only at huv
        omega
    refine (sum_le_sum fun d _ => h3 d).trans ?_
    rw [← mul_sum, sum_comm]
    have h4 : ∑ w ∈ range (L.m + 1), ∑ d, wt w T (some d) ≤ 1 := by
      rw [← h.sum_eq_one T]
      refine sum_le_sum fun w hw => ?_
      rw [mem_range] at hw
      rw [Fintype.sum_option]
      exact le_add_of_nonneg_left (h.nonneg w (by omega) _ _)
    linarith
  refine (sum_le_sum fun T _ => key T).trans ?_
  simp [mul_comm]

open scoped Classical in
/-- The bound for the expected number of times that two given portions are both selected, multiplied
by the number of choices, if the scale of the second one is not larger. -/
theorem IsWeighting.sum_eligible_mul_le (h : L.IsWeighting wt) {S T : ι}
    (hST : ∀ d, L.MeetProj d S T) {q q' : ℕ × Option Bool} (hq : q ∈ L.kinds) (hq' : q' ∈ L.kinds)
    (hle : q'.1 ≤ q.1) :
    ∑ ω ∈ L.choices, (if L.Eligible ω S q then wt q.1 S q.2 / 2 ^ q.1 else 0) *
      (if L.Eligible ω T q' then wt q'.1 T q'.2 / 2 ^ q'.1 else 0) ≤
        pairBound L wt S q T q' + pairBound L wt T q' S q := by
  have ha := h.nonneg' hq S
  have ha' := h.nonneg' hq' T
  have hite (p : Prop) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ if p then x else 0 := by
    split_ifs
    exacts [hx, le_rfl]
  have h0 : 0 ≤ wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 := by positivity
  have h0' : 0 ≤ wt q'.1 T q'.2 / 2 ^ q'.1 * wt q.1 S q.2 := by positivity
  have h1 := hite (L.PairTouch S q T q') h0
  have h2 (d : Bool) := hite (L.PairBand d S q T q') h0
  have h3 := hite (L.PairLoad S q T q') h0
  have h1' := hite (L.PairTouch T q' S q) h0'
  have h2' (d : Bool) := hite (L.PairBand d T q' S q) h0'
  have h3' := hite (L.PairLoad T q' S q) h0'
  have h4 := sum_nonneg fun d (_ : d ∈ univ) => h2 d
  have h4' := sum_nonneg fun d (_ : d ∈ univ) => h2' d
  by_cases hex : ∃ ω ∈ L.choices, L.Eligible ω S q ∧ L.Eligible ω T q'
  swap
  · rw [sum_eq_zero fun ω hω => ?_, pairBound, pairBound]
    · linarith
    · by_cases h5 : L.Eligible ω S q
      · rw [ite_eq_right fun h6 => hex ⟨ω, hω, h5, h6⟩, mul_zero]
      · rw [ite_eq_right h5, zero_mul]
  obtain ⟨ω₀, -, hω, hω'⟩ := hex
  -- the number of common choices is at most the smaller scale
  have hcount : ∑ ω ∈ L.choices, (if L.Eligible ω S q then wt q.1 S q.2 / 2 ^ q.1 else 0) *
      (if L.Eligible ω T q' then wt q'.1 T q'.2 / 2 ^ q'.1 else 0) ≤
        wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 := by
    calc _ ≤ ∑ ω ∈ L.choices, if L.Eligible ω T q' then
          wt q.1 S q.2 / 2 ^ q.1 * (wt q'.1 T q'.2 / 2 ^ q'.1) else 0 := by
          refine sum_le_sum fun ω _ => ?_
          split_ifs
          · exact le_rfl
          · simp
          · rw [zero_mul]
            positivity
          · simp
      _ = _ := by
          rw [← sum_filter, sum_const, L.card_eligible T hq', nsmul_eq_mul]
          push_cast
          field_simp
  refine hcount.trans ?_
  rcases pair_cases hST hω hω' hle with h5 | ⟨d, h5⟩ | h5 | ⟨h5, h6⟩
  · rw [ite_eq_left h5] at h1
    rw [pairBound, pairBound, ite_eq_left h5]
    linarith
  · have h7 := single_le_sum (fun d _ => h2 d) (mem_univ d)
    rw [ite_eq_left h5] at h7
    rw [pairBound, pairBound]
    linarith
  · rw [pairBound, pairBound, ite_eq_left h5]
    linarith
  · have h7 : wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 =
        wt q'.1 T q'.2 / 2 ^ q'.1 * wt q.1 S q.2 := by
      rw [← h5]
      ring
    rw [h7, pairBound, pairBound]
    rcases h6 with h6 | h6
    · rw [ite_eq_left h6]
      linarith
    · rw [ite_eq_left h6]
      linarith

open scoped Classical in
/-- **The expected number of intersecting pairs**, multiplied by the number of choices. The sum is
over ordered pairs. -/
theorem IsWeighting.sum_pairs_le (h : L.IsWeighting wt) :
    ∑ ω ∈ L.choices, ∑ S, ∑ T, (if S ≠ T ∧ ∀ d, L.MeetProj d S T then
      L.selection wt ω S * L.selection wt ω T else 0) ≤ 2 * (1728 * Fintype.card ι) := by
  have hnn (S : ι) (q) (hq : q ∈ L.kinds) (T : ι) (q') (hq' : q' ∈ L.kinds) :
      0 ≤ pairBound L wt S q T q' := by
    have ha := h.nonneg' hq S
    have ha' := h.nonneg' hq' T
    have hite (p : Prop) : 0 ≤ if p then wt q.1 S q.2 / 2 ^ q.1 * wt q'.1 T q'.2 else 0 := by
      split_ifs
      exacts [by positivity, le_rfl]
    exact add_nonneg (add_nonneg (hite _) (sum_nonneg fun d _ => hite _)) (hite _)
  have h1 (S T : ι) : ∑ ω ∈ L.choices, (if S ≠ T ∧ ∀ d, L.MeetProj d S T then
      L.selection wt ω S * L.selection wt ω T else 0) ≤
        ∑ q ∈ L.kinds, ∑ q' ∈ L.kinds, (pairBound L wt S q T q' + pairBound L wt T q' S q) := by
    by_cases hST : S ≠ T ∧ ∀ d, L.MeetProj d S T
    swap
    · rw [sum_eq_zero fun ω _ => ite_eq_right hST]
      exact sum_nonneg fun q hq => sum_nonneg fun q' hq' =>
        add_nonneg (hnn S q hq T q' hq') (hnn T q' hq' S q hq)
    simp only [ite_eq_left hST, selection, sum_mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun q hq => ?_
    rw [sum_comm]
    refine sum_le_sum fun q' hq' => ?_
    rcases le_total q'.1 q.1 with hle | hle
    · exact h.sum_eligible_mul_le hST.2 hq hq' hle
    · rw [add_comm]
      refine le_trans (le_of_eq (sum_congr rfl fun ω _ => mul_comm _ _))
        (h.sum_eligible_mul_le (fun d => (hST.2 d).symm) hq' hq hle)
  have h2 : ∑ S, ∑ q ∈ L.kinds, ∑ T, ∑ q' ∈ L.kinds, pairBound L wt S q T q' ≤
      1728 * Fintype.card ι := by
    simp only [pairBound, sum_add_distrib]
    linarith [h.sum_pairTouch_le, h.sum_pairBand_le, h.sum_pairLoad_le]
  calc _ = ∑ S, ∑ T, ∑ ω ∈ L.choices, (if S ≠ T ∧ ∀ d, L.MeetProj d S T then
        L.selection wt ω S * L.selection wt ω T else 0) := by
          rw [sum_comm]
          exact sum_congr rfl fun S _ => sum_comm
    _ ≤ ∑ S, ∑ T, ∑ q ∈ L.kinds, ∑ q' ∈ L.kinds,
          (pairBound L wt S q T q' + pairBound L wt T q' S q) :=
        sum_le_sum fun S _ => sum_le_sum fun T _ => h1 S T
    _ = ∑ S, ∑ q ∈ L.kinds, ∑ T, ∑ q' ∈ L.kinds,
          (pairBound L wt S q T q' + pairBound L wt T q' S q) :=
        sum_congr rfl fun S _ => sum_comm
    _ = ∑ S, ∑ q ∈ L.kinds, ∑ T, ∑ q' ∈ L.kinds, pairBound L wt S q T q' +
          ∑ S, ∑ q ∈ L.kinds, ∑ T, ∑ q' ∈ L.kinds, pairBound L wt T q' S q := by
        simp only [sum_add_distrib]
    _ ≤ 2 * (1728 * Fintype.card ι) := by
        rw [sum_kinds_swap fun S q T q' => pairBound L wt T q' S q]
        linarith

open scoped Classical in
variable (L) in
/-- There are probabilities for the rectangles of a layered family such that the expected number of
rectangles minus the expected number of intersecting pairs, for independent choices with these
probabilities, is at least `n / (663552 * 2 ^ m)`. -/
theorem exists_probabilities : ∃ x : ι → ℝ, (∀ S, 0 ≤ x S) ∧ (∀ S, x S ≤ 1) ∧
    (Fintype.card ι : ℝ) ≤ 663552 * 2 ^ L.m *
      (∑ S, x S - 1 / 2 * ∑ S, ∑ T, if S ≠ T ∧ ∀ d, L.MeetProj d S T then x S * x T else 0) := by
  obtain ⟨wt, h⟩ := L.exists_isWeighting
  let f : (Bool × Fin 3) × ℤ → ℝ := fun ω => 1 / 3456 * ∑ S, L.selection wt ω S -
    1 / 2 * (1 / 3456) ^ 2 * ∑ S, ∑ T, if S ≠ T ∧ ∀ d, L.MeetProj d S T then
      L.selection wt ω S * L.selection wt ω T else 0
  have h1 : (Fintype.card ι : ℝ) / 6912 ≤ ∑ ω ∈ L.choices, f ω := by
    simp only [f, sum_sub_distrib, ← mul_sum, h.sum_sum_selection]
    linarith [h.sum_pairs_le]
  have hne : L.choices.Nonempty := by
    rw [← card_pos]
    have := L.card_choices
    have h2 : (0 : ℝ) < 96 * 2 ^ L.m := by positivity
    rw [← this] at h2
    exact_mod_cast h2
  obtain ⟨ω, -, hω⟩ := exists_max_image L.choices f hne
  have h2 : ∑ ω ∈ L.choices, f ω ≤ 96 * 2 ^ L.m * f ω := by
    rw [← L.card_choices, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ hω
  refine ⟨fun S => 1 / 3456 * L.selection wt ω S, fun S => ?_, fun S => ?_, ?_⟩
  · have := h.selection_nonneg ω S
    positivity
  · linarith [h.selection_le_one ω S]
  · have h3 : ∑ S, 1 / 3456 * L.selection wt ω S - 1 / 2 * ∑ S, ∑ T,
        (if S ≠ T ∧ ∀ d, L.MeetProj d S T then
          1 / 3456 * L.selection wt ω S * (1 / 3456 * L.selection wt ω T) else 0) = f ω := by
      simp only [f, mul_sum]
      congr 1
      refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
      split_ifs <;> ring
    rw [h3]
    linarith

end TopComb.Piercing.Rectangles.LayeredFamily
