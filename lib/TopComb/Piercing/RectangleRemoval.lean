module

public import TopComb.Piercing.RectangleLabels

@[expose] public section

/-!
# Removing rectangles scale by scale

Let `B` be a finite family of closed rectangles of depth at most `2 ^ m` with integer labels. For
the scales `W = 2 ^ m, 2 ^ (m - 1), …, 2`, in this order, all rectangles `H` are removed that
contain a point `P H` such that, among the remaining rectangles that contain `P H` and have a label
in the same cell of width `W` as `H`, at least `8 * W` meet the top side of `H` and at least `8 * W`
meet its bottom side. The rectangles that remain at the end are removed at scale `1`.

* `TopComb.Piercing.Rectangles.BoxFamily.IsRemoval`: the properties of the scales of removal. Among
  the rectangles that are removed at scale at most `W` and have labels in an interval of length `W`,
  at most `64 * W` have a common point.
* `TopComb.Piercing.Rectangles.BoxFamily.exists_isRemoval`: existence.

The text uses the thresholds `10 * W` in the removal rule and `128 * W` for the depth.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles

open scoped Classical in
/-- In a finite set `G` at most `k` elements `i` have less than `k` elements `j` of `G` with
`f i ≤ f j`. -/
theorem card_filter_card_lt_le {ι : Type*} (G : Finset ι) (f : ι → ℝ) (k : ℕ) :
    #{i ∈ G | #{j ∈ G | f i ≤ f j} < k} ≤ k := by
  rcases Finset.eq_empty_or_nonempty {i ∈ G | #{j ∈ G | f i ≤ f j} < k} with h | h
  · simp [h]
  · obtain ⟨i, hi, hmin⟩ := exists_min_image _ f h
    refine (card_le_card fun j hj => ?_).trans (mem_filter.1 hi).2.le
    exact mem_filter.2 ⟨(mem_filter.1 hj).1, hmin j hj⟩

namespace BoxFamily

variable {ι : Type*} (B : BoxFamily ι)

open scoped Classical in
/-- The rule for the removal of `H` from the set `A` of rectangles at the scale `2 ^ w`, with the
point `p`. -/
def Removable (label : ι → ℕ) (A : Finset ι) (w : ℕ) (H : ι) (p : Bool → ℝ) : Prop :=
  B.Mem p H ∧
    8 * 2 ^ w ≤ #{U ∈ A | B.Mem p U ∧ label U / 2 ^ w = label H / 2 ^ w ∧
      B.hi true H ≤ B.hi true U} ∧
    8 * 2 ^ w ≤ #{U ∈ A | B.Mem p U ∧ label U / 2 ^ w = label H / 2 ^ w ∧
      B.lo true U ≤ B.lo true H}

open scoped Classical in
/-- The set of rectangles that remain after `j` steps of the removal, which starts at the scale
`2 ^ m`. -/
def remaining [Fintype ι] (label : ι → ℕ) (m : ℕ) : ℕ → Finset ι
  | 0 => univ
  | j + 1 => {H ∈ remaining label m j | ¬ ∃ p, B.Removable label (remaining label m j) (m - j) H p}

open scoped Classical in
/-- The rectangle `i` is removed at the scale `2 ^ scale i`, with the point `P i`. -/
structure IsRemoval [Fintype ι] (m : ℕ) (label scale : ι → ℕ) (P : ι → Bool → ℝ) : Prop where
  scale_le : ∀ i, scale i ≤ m
  mem : ∀ i, B.Mem (P i) i
  card_le : ∀ w ≤ m, ∀ (p : Bool → ℝ) (A : Finset ι), (∀ i ∈ A, scale i ≤ w ∧ B.Mem p i) →
    (∀ i ∈ A, ∀ j ∈ A, label i ≤ label j + 2 ^ w) → #A ≤ 64 * 2 ^ w
  removable : ∀ i, scale i ≠ 0 → B.Removable label {U | scale U ≤ scale i} (scale i) i (P i)

variable {B}

open scoped Classical in
/-- If no rectangle of `G` can be removed from `A`, where `G` consists of rectangles of `A` through
`p` with labels in one cell, then `G` is small. -/
theorem card_le_of_not_removable {label : ι → ℕ} {A G : Finset ι} {w c : ℕ} {p : Bool → ℝ}
    (hGA : G ⊆ A) (hG : ∀ i ∈ G, B.Mem p i ∧ label i / 2 ^ w = c)
    (h : ∀ i ∈ G, ¬ B.Removable label A w i p) : #G ≤ 16 * 2 ^ w := by
  by_contra! hlt
  have h1 := card_filter_card_lt_le G (B.hi true) (8 * 2 ^ w)
  have h2 := card_filter_card_lt_le G (fun i => -B.lo true i) (8 * 2 ^ w)
  have h3 := card_union_le {i ∈ G | #{j ∈ G | B.hi true i ≤ B.hi true j} < 8 * 2 ^ w}
    {i ∈ G | #{j ∈ G | -B.lo true i ≤ -B.lo true j} < 8 * 2 ^ w}
  obtain ⟨H, hH, hH'⟩ := exists_mem_notMem_of_card_lt_card (h3.trans_lt (by omega) : _ < #G)
  simp only [mem_union, mem_filter, hH, true_and, not_or, not_lt, neg_le_neg_iff] at hH'
  refine h H hH ⟨(hG H hH).1, hH'.1.trans (card_le_card fun U hU => ?_),
    hH'.2.trans (card_le_card fun U hU => ?_)⟩ <;>
  · rw [mem_filter] at hU ⊢
    exact ⟨hGA hU.1, (hG U hU.1).1, (hG U hU.1).2.trans (hG H hH).2.symm, hU.2⟩

variable (B)

/-- **Removal.** The scales of removal exist and leave a small depth at every scale. -/
theorem exists_isRemoval [Fintype ι] [∀ p, DecidablePred (B.Mem p)] {m : ℕ} (label : ι → ℕ)
    (hB : ∀ p, #{i | B.Mem p i} ≤ 2 ^ m) :
    ∃ scale P, B.IsRemoval m label scale P := by
  classical
  -- the set of rectangles that are present at the beginning of the scale `2 ^ w`
  set F : ℕ → Finset ι := fun w => B.remaining label m (m - w) with hF
  have hFm : F m = univ := by simp [hF, remaining]
  have hFsucc {w : ℕ} (hw : w < m) :
      F w = {H ∈ F (w + 1) | ¬ ∃ p, B.Removable label (F (w + 1)) (w + 1) H p} := by
    have h1 : m - w = m - (w + 1) + 1 := by omega
    have h2 : m - (m - (w + 1)) = w + 1 := by omega
    simp only [hF]
    rw [h1, remaining, h2]
  have hmono : ∀ {v w : ℕ}, v ≤ w → w ≤ m → F v ⊆ F w := by
    intro v w hvw hw
    induction w, hvw using Nat.le_induction with
    | base => exact subset_rfl
    | succ w hvw ih =>
      refine (ih (by omega)).trans ?_
      rw [hFsucc (by omega : w < m)]
      exact filter_subset _ _
  have hex (i : ι) : ∃ w, i ∈ F w := ⟨m, by simp [hFm]⟩
  let scale : ι → ℕ := fun i => Nat.find (hex i)
  have hsm (i : ι) : scale i ≤ m := Nat.find_min' (hex i) (by simp [hFm])
  have hs {i : ι} {w : ℕ} (hw : w ≤ m) : scale i ≤ w ↔ i ∈ F w :=
    ⟨fun h => hmono h hw (Nat.find_spec (hex i)), fun h => Nat.find_min' (hex i) h⟩
  have hFs {w : ℕ} (hw : w ≤ m) : ({U | scale U ≤ w} : Finset ι) = F w := by
    ext i
    simp [hs hw]
  have hP (i : ι) : ∃ p, B.Mem p i ∧
      (scale i ≠ 0 → B.Removable label {U | scale U ≤ scale i} (scale i) i p) := by
    by_cases h0 : scale i = 0
    · exact ⟨fun d => B.lo d i, fun d => inProj_lo d i, fun h => absurd h0 h⟩
    · obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hwm : w < m := by have := hsm i; omega
      have h1 : i ∈ F (w + 1) := (hs hwm).1 hw.le
      have h2 : i ∉ F w := fun h => by have := (hs hwm.le).2 h; omega
      rw [hFsucc hwm] at h2
      simp only [mem_filter, h1, true_and, not_not] at h2
      obtain ⟨p, hp⟩ := h2
      refine ⟨p, hp.1, fun _ => ?_⟩
      rw [hw, hFs hwm]
      exact hp
  choose P hPm hPr using hP
  refine ⟨scale, P, hsm, hPm, fun w hw p A hA hl => ?_, hPr⟩
  rcases hw.eq_or_lt with rfl | hw'
  · refine (card_le_card fun i hi => ?_).trans ((hB p).trans (by omega))
    exact mem_filter.2 ⟨mem_univ _, (hA i hi).2⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image A label hne
  have hcell (c : ℕ) : #{i ∈ A | label i / 2 ^ (w + 1) = c} ≤ 16 * 2 ^ (w + 1) := by
    refine card_le_of_not_removable (B := B) (label := label) (A := F (w + 1)) (c := c) (p := p)
      (fun i hi => ?_) (fun i hi => ?_) fun i hi hr => ?_
    · exact hmono w.le_succ hw' ((hs hw).1 (hA i (mem_filter.1 hi).1).1)
    · exact ⟨(hA i (mem_filter.1 hi).1).2, (mem_filter.1 hi).2⟩
    · have h1 := (hs hw).1 (hA i (mem_filter.1 hi).1).1
      rw [hFsucc hw'] at h1
      exact (mem_filter.1 h1).2 ⟨p, hr⟩
  have hsub : A ⊆ {i ∈ A | label i / 2 ^ (w + 1) = label i₀ / 2 ^ (w + 1)} ∪
      {i ∈ A | label i / 2 ^ (w + 1) = label i₀ / 2 ^ (w + 1) + 1} := by
    intro i hi
    have h1 : label i₀ / 2 ^ (w + 1) ≤ label i / 2 ^ (w + 1) := Nat.div_le_div_right (hmin i hi)
    have h2 : label i / 2 ^ (w + 1) ≤ label i₀ / 2 ^ (w + 1) + 1 := by
      rw [← Nat.add_div_right _ (by positivity)]
      refine Nat.div_le_div_right ((hl i hi i₀ hi₀).trans ?_)
      rw [pow_succ]
      omega
    simp only [mem_union, mem_filter, hi, true_and]
    omega
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := hcell (label i₀ / 2 ^ (w + 1))
  have h3 := hcell (label i₀ / 2 ^ (w + 1) + 1)
  have h4 : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
  omega

end BoxFamily

end TopComb.Piercing.Rectangles
