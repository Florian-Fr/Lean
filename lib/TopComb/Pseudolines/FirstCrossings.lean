module

public import Mathlib.Data.Fintype.Sets
public import TopComb.Pseudolines.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Reconstruction of an arrangement of pseudolines by a sweep

Let `X i j` be the abscissas of the crossings of an arrangement of pseudolines, numbered from bottom
to top on the left. Sweep the arrangement from left to right and record on each pseudoline `i` only
the following: whether some pseudoline with a larger number passes through the next crossing on
`i`, and whether one with a smaller number does. This information determines the order of the
crossings on every pseudoline.

For the proof two arrangements with the same information are swept together. The pseudolines through
the leftmost crossing of the first arrangement that has not been passed are neighbours at this
moment. If `x < y` are two consecutive ones, the next crossing on `x` is with a larger number and
the next crossing on `y` is with a smaller number. In the second arrangement the pseudolines that
have been passed are the same, hence the next crossings on `x` and on `y` are there the crossing of
`x` with `y`. So all these pseudolines have the same next crossing in the second arrangement, and
the information on the smallest and on the largest of them shows that no other pseudoline passes
through it. The proof uses only the condition for triples `TopComb.Pseudolines.IsCrossingPattern`.

## Main definitions

* `TopComb.Pseudolines.IsFirstCrossing X i R k`: among the crossings of `i` with the pseudolines of
  the set `R` the one with `k` is the first.

## Main results

* `TopComb.Pseudolines.IsCrossingPattern.le_iff_le_of_firstCrossings`: **the reconstruction**.

## References

* S. Felsner, *On the number of arrangements of pseudolines*, Discrete Comput. Geom. 18 (1997),
  257–267.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

open Finset

namespace TopComb.Pseudolines

variable {ι : Type*} {X Y : ι → ι → ℝ}

/-- Among the crossings of `i` with the pseudolines of `R` the crossing with `k` is the first, or
one of the first if several pseudolines pass through the same point. -/
def IsFirstCrossing (X : ι → ι → ℝ) (i : ι) (R : Finset ι) (k : ι) : Prop :=
  k ∈ R ∧ ∀ l ∈ R, X i k ≤ X i l

theorem IsFirstCrossing.eq {i : ι} {R : Finset ι} {k l : ι} (hk : IsFirstCrossing X i R k)
    (hl : IsFirstCrossing X i R l) : X i k = X i l :=
  le_antisymm (hk.2 l hl.1) (hl.2 k hk.1)

theorem exists_isFirstCrossing (X : ι → ι → ℝ) (i : ι) {R : Finset ι} (hR : R.Nonempty) :
    ∃ k, IsFirstCrossing X i R k :=
  let ⟨k, hk, h⟩ := exists_min_image R (X i) hR
  ⟨k, hk, h⟩

section LinearOrder

variable [LinearOrder ι]

/-- `b` is strictly between `a` and `c`. -/
private def Between (a b c : ι) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

private theorem Between.symm {a b c : ι} (h : Between a b c) : Between c b a := Or.symm h

/-- The condition for triples without reference to the direction of the order. -/
private theorem IsCrossingPattern.between (hX : IsCrossingPattern X) (hs : ∀ i j, X i j = X j i)
    {i j k : ι} (h : Between i j k) : (X i j < X i k ∧ X i k < X j k) ∨
      (X i j = X i k ∧ X i k = X j k) ∨ (X i k < X i j ∧ X j k < X i k) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hX i j k h1 h2
  · have h3 := hX k j i h1 h2
    rw [hs k j, hs k i, hs j i] at h3
    rcases h3 with h3 | h3 | h3
    · exact .inr (.inr ⟨h3.2, h3.1⟩)
    · exact .inr (.inl ⟨h3.2.symm, h3.1.symm⟩)
    · exact .inl ⟨h3.2, h3.1⟩

private theorem between_cases {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Between a b c ∨ Between b c a ∨ Between c a b := by
  unfold Between
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hac.lt_or_gt with h2 | h2 <;>
    rcases hbc.lt_or_gt with h3 | h3 <;> simp [h1, h2, h3]

/-- Two equal crossings of a triple coincide with the third one. -/
private theorem IsCrossingPattern.eq_of_eq (hX : IsCrossingPattern X) (hs : ∀ i j, X i j = X j i)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h : X i j = X i k) :
    X j k = X i j := by
  rcases between_cases hij hik hjk with h1 | h1 | h1
  · rcases hX.between hs h1 with h2 | h2 | h2
    · exact absurd h h2.1.ne
    · exact h2.2.symm.trans h.symm
    · exact absurd h h2.1.ne'
  · have h2 := hX.between hs h1
    rw [hs j i, hs k i, h] at h2
    rw [h]
    rcases h2 with h2 | h2 | h2
    · exact absurd h2.2 (lt_irrefl _)
    · exact h2.1
    · exact absurd h2.2 (lt_irrefl _)
  · have h2 := hX.between hs h1
    rw [hs k i, hs k j, h] at h2
    rw [h]
    rcases h2 with h2 | h2 | h2
    · exact absurd (h2.1.trans h2.2) (lt_irrefl _)
    · exact h2.1.symm
    · exact absurd (h2.2.trans h2.1) (lt_irrefl _)

/-- The state of a sweep of two arrangements: `R i` contains the pseudolines whose crossings with
`i` have not been passed. They are the same in both arrangements. -/
private structure IsState (X Y : ι → ι → ℝ) (R : ι → Finset ι) : Prop where
  symm : ∀ i k, k ∈ R i → i ∈ R k
  ne : ∀ i k, k ∈ R i → k ≠ i
  left : ∀ i, ∀ k ∈ R i, ∀ j ∉ R i, j ≠ i → X i j < X i k
  right : ∀ i, ∀ k ∈ R i, ∀ j ∉ R i, j ≠ i → Y i j < Y i k

/-- The pseudolines `S` through a leftmost remaining crossing of the first arrangement. -/
private structure IsNext (X : ι → ι → ℝ) (R : ι → Finset ι) (S : Finset ι) (s : ℝ) : Prop where
  min : ∀ i, ∀ k ∈ R i, s ≤ X i k
  mem : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → k ∈ R i ∧ X i k = s
  of_eq : ∀ i ∈ S, ∀ k ∈ R i, X i k = s → k ∈ S
  nontrivial : S.Nontrivial

private theorem exists_isNext (hX : IsCrossingPattern X) (hXs : ∀ i j, X i j = X j i)
    [Fintype ι] {R : ι → Finset ι} (hR : IsState X Y R) {i₀ : ι} (h0 : (R i₀).Nonempty) :
    ∃ S s, IsNext X R S s := by
  obtain ⟨k₀, hk₀⟩ := h0
  obtain ⟨⟨i, k⟩, hik, hmin⟩ := exists_min_image
    ((univ : Finset (ι × ι)).filter fun p => p.2 ∈ R p.1) (fun p => X p.1 p.2)
    ⟨(i₀, k₀), by simpa using hk₀⟩
  replace hik : k ∈ R i := by simpa using hik
  have hmin' : ∀ j, ∀ l ∈ R j, X i k ≤ X j l := fun j l hl => hmin (j, l) (by simpa using hl)
  have hS : ∀ l, l ∈ insert i ((R i).filter fun l => X i l = X i k) ↔
      l = i ∨ l ∈ R i ∧ X i l = X i k := fun l => by simp
  refine ⟨insert i ((R i).filter fun l => X i l = X i k), X i k, hmin', ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases (hS x).1 hx with rfl | ⟨hx1, hx2⟩
    · rcases (hS y).1 hy with rfl | hy
      · exact absurd rfl hxy
      · exact hy
    · rcases (hS y).1 hy with rfl | ⟨hy1, hy2⟩
      · exact ⟨hR.symm _ _ hx1, hXs _ _ ▸ hx2⟩
      · have h1 : X x y = X i k := by
          rw [← hx2]
          exact hX.eq_of_eq hXs (hR.ne _ _ hx1).symm (hR.ne _ _ hy1).symm hxy (hx2.trans hy2.symm)
        refine ⟨by_contra fun h2 => ?_, h1⟩
        have h3 := hR.left x i (hR.symm _ _ hx1) y h2 hxy.symm
        rw [h1, hXs x i, hx2] at h3
        exact lt_irrefl _ h3
  · intro x hx z hz h1
    rcases (hS x).1 hx with rfl | ⟨hx1, hx2⟩
    · exact (hS z).2 (.inr ⟨hz, h1⟩)
    · refine (hS z).2 (or_iff_not_imp_left.2 fun hzi => ?_)
      have h2 : X i z = X i k := by
        rw [← h1]
        exact (hX.eq_of_eq hXs (hR.ne _ _ hx1) (hR.ne _ _ hz).symm (Ne.symm hzi)
          (by rw [h1, hXs x i, hx2])).trans (by rw [h1, hXs x i, hx2])
      refine ⟨by_contra fun h3 => ?_, h2⟩
      have h4 := hR.left i x hx1 z h3 hzi
      rw [h2, hx2] at h4
      exact lt_irrefl _ h4
  · exact ⟨i, (hS i).2 (.inl rfl), k, (hS k).2 (.inr ⟨hik, rfl⟩), (hR.ne _ _ hik).symm⟩

/-- Let `x` and `y` be consecutive in `S`, and let `z` be a pseudoline on the same side of `x` as
`y` whose crossing with `x` remains. In the second arrangement a remaining crossing on `y`, with `x`
or with `z`, is then not on the right of the crossing of `x` with `z`. -/
private theorem le_or_le_of_consecutive (hX : IsCrossingPattern X) (hXs : ∀ i j, X i j = X j i)
    (hY : IsCrossingPattern Y) (hYs : ∀ i j, Y i j = Y j i) {R : ι → Finset ι}
    (hR : IsState X Y R) {S : Finset ι} {s : ℝ} (hS : IsNext X R S s) {x y z : ι} (hx : x ∈ S)
    (hy : y ∈ S) (hxy : x ≠ y) (hc : ∀ z ∈ S, ¬Between x z y) (hz : z ∈ R x)
    (h : z = y ∨ Between x y z ∨ Between x z y) :
    Y x y ≤ Y x z ∨ z ∈ R y ∧ Y y z ≤ Y x z := by
  have h1 := hS.mem x hx y hy hxy
  have h2 := hS.mem y hy x hx hxy.symm
  have h3 := hS.min x z hz
  rcases h with rfl | h | h
  · exact .inl le_rfl
  · have hzy : z ≠ y := by
      rcases h with h | h
      · exact h.2.ne'
      · exact h.1.ne
    have hzR : z ∈ R y := by
      by_contra h4
      have h5 := hR.left y x h2.1 z h4 hzy
      rw [h2.2] at h5
      rcases hX.between hXs h with h6 | h6 | h6
      · linarith [h6.2]
      · linarith [h6.1, h6.2, h1.2]
      · linarith [h6.1, h1.2]
    rcases hY.between hYs h with h6 | h6 | h6
    · exact .inl h6.1.le
    · exact .inl h6.1.le
    · exact .inr ⟨hzR, h6.2.le⟩
  · have hzy : z ≠ y := by
      rcases h with h | h
      · exact h.2.ne
      · exact h.1.ne'
    have h4 : X x z ≠ s := fun h4 => hc z (hS.of_eq x hx z hz h4) h
    have h5 : X z y < s := by
      rcases hX.between hXs h with h6 | h6 | h6
      · exact absurd (h6.1.trans_eq h1.2) h3.not_gt
      · exact absurd (h6.1.trans h1.2) h4
      · exact h6.2.trans_eq h1.2
    have h6 : z ∉ R y := fun h6 => (hS.min y z h6).not_gt (hXs y z ▸ h5)
    have h7 := hR.right y x h2.1 z h6 hzy
    rw [hYs y z, hYs y x] at h7
    rcases hY.between hYs h with h8 | h8 | h8
    · exact absurd (h8.2.trans h7) (lt_irrefl _)
    · exact .inl h8.1.ge
    · exact .inl h8.1.le

/-- The information on the next crossing on each pseudoline agrees for the two arrangements. -/
private structure SameSides (X Y : ι → ι → ℝ) (R : ι → Finset ι) : Prop where
  up : ∀ i, (∃ k, IsFirstCrossing X i (R i) k ∧ i < k) ↔ ∃ k, IsFirstCrossing Y i (R i) k ∧ i < k
  down : ∀ i, (∃ k, IsFirstCrossing X i (R i) k ∧ k < i) ↔
    ∃ k, IsFirstCrossing Y i (R i) k ∧ k < i

omit [LinearOrder ι] in
private theorem isFirstCrossing_left_iff {R : ι → Finset ι} (hR : IsState X Y R) {S : Finset ι}
    {s : ℝ} (hS : IsNext X R S s) {x k : ι} (hx : x ∈ S) :
    IsFirstCrossing X x (R x) k ↔ k ∈ S ∧ k ≠ x := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := hS.nontrivial.exists_ne x
    have h1 := hS.mem x hx y hy hyx.symm
    exact ⟨hS.of_eq x hx k h.1 (le_antisymm ((h.2 y h1.1).trans_eq h1.2) (hS.min x k h.1)),
      hR.ne _ _ h.1⟩
  · rintro ⟨hk, hkx⟩
    have h1 := hS.mem x hx k hk hkx.symm
    exact ⟨h1.1, fun l hl => h1.2.trans_le (hS.min x l hl)⟩

/-- In the second arrangement the pseudolines of `S` have the same next crossing. -/
private theorem isFirstCrossing_right (hX : IsCrossingPattern X) (hXs : ∀ i j, X i j = X j i)
    (hY : IsCrossingPattern Y) (hYs : ∀ i j, Y i j = Y j i) {R : ι → Finset ι}
    (hR : IsState X Y R) (hB : SameSides X Y R) {S : Finset ι} {s : ℝ} (hS : IsNext X R S s)
    (m : ℕ) : ∀ x ∈ S, ∀ y ∈ S, x < y → #(S.filter fun z => x < z ∧ z < y) ≤ m →
      IsFirstCrossing Y x (R x) y ∧ IsFirstCrossing Y y (R y) x := by
  induction m with
  | zero =>
    intro x hx y hy hxy hm
    have h1 := (hS.mem x hx y hy hxy.ne).1
    have h2 := (hS.mem y hy x hx hxy.ne').1
    have hc : ∀ z ∈ S, ¬Between x z y := by
      rintro z hz (h | h)
      · have h3 := filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 hm)) hz
        exact h3 h
      · exact (hxy.trans h.1).asymm h.2
    obtain ⟨z, hz, hxz⟩ := (hB.up x).1
      ⟨y, (isFirstCrossing_left_iff hR hS hx).2 ⟨hy, hxy.ne'⟩, hxy⟩
    obtain ⟨u, hu, huy⟩ := (hB.down y).1
      ⟨x, (isFirstCrossing_left_iff hR hS hy).2 ⟨hx, hxy.ne⟩, hxy⟩
    have h3 := le_or_le_of_consecutive hX hXs hY hYs hR hS hx hy hxy.ne hc hz.1 (by
      rcases lt_trichotomy z y with h | h | h
      · exact .inr (.inr (.inl ⟨hxz, h⟩))
      · exact .inl h
      · exact .inr (.inl (.inl ⟨hxy, h⟩)))
    have h4 := le_or_le_of_consecutive hX hXs hY hYs hR hS hy hx hxy.ne'
      (fun z hz h => hc z hz h.symm) hu.1 (by
      rcases lt_trichotomy u x with h | h | h
      · exact .inr (.inl (.inr ⟨h, hxy⟩))
      · exact .inl h
      · exact .inr (.inr (.inr ⟨h, huy⟩)))
    have h5 := hz.2 y h1
    have h6 := hu.2 x h2
    have key : Y x y = Y x z ∧ Y y x = Y y u := by
      rcases h3 with h3 | ⟨h3, h3'⟩
      · rcases h4 with h4 | ⟨h4, h4'⟩
        · exact ⟨le_antisymm h3 h5, le_antisymm h4 h6⟩
        · have h7 := hz.2 u h4
          have h8 := hYs x y
          exact ⟨le_antisymm h3 h5, le_antisymm (by linarith) h6⟩
      · have h7 := hu.2 z h3
        rcases h4 with h4 | ⟨h4, h4'⟩
        · have h8 := hYs x y
          exact ⟨le_antisymm (by linarith) h5, le_antisymm h4 h6⟩
        · have h8 := hz.2 u h4
          rcases eq_or_ne z y with rfl | hzy
          · exact absurd rfl (hR.ne _ _ h3)
          have h9 : Y z x = Y z y := by
            rw [hYs z x, hYs z y]
            linarith
          have h10 := hY.eq_of_eq hYs hxz.ne' hzy hxy.ne h9
          rw [hYs z x] at h10
          refine ⟨h10, ?_⟩
          rw [hYs y x, h10]
          linarith
    exact ⟨⟨h1, fun l hl => key.1.trans_le (hz.2 l hl)⟩,
      ⟨h2, fun l hl => key.2.trans_le (hu.2 l hl)⟩⟩
  | succ m ih =>
    intro x hx y hy hxy hm
    rcases (S.filter fun z => x < z ∧ z < y).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · exact ih x hx y hy hxy (by rw [h, card_empty]; exact Nat.zero_le _)
    obtain ⟨hzS, hxz, hzy⟩ := mem_filter.1 hz
    have h1 := ih x hx z hzS hxz (Nat.le_of_lt_succ ((card_lt_card
      ((ssubset_iff_of_subset (monotone_filter_right S
        fun w _ hw => ⟨hw.1, hw.2.trans hzy⟩)).2 ⟨z, hz, by simp⟩)).trans_le hm))
    have h2 := ih z hzS y hy hzy (Nat.le_of_lt_succ ((card_lt_card
      ((ssubset_iff_of_subset (monotone_filter_right S
        fun w _ hw => ⟨hxz.trans hw.1, hw.2⟩)).2 ⟨z, hz, by simp⟩)).trans_le hm))
    have h3 : Y z x = Y z y := h1.2.eq h2.1
    have h4 := hY.eq_of_eq hYs hxz.ne' hzy.ne hxy.ne h3
    refine ⟨⟨(hS.mem x hx y hy hxy.ne).1, fun l hl => ?_⟩,
      ⟨(hS.mem y hy x hx hxy.ne').1, fun l hl => ?_⟩⟩
    · rw [h4, hYs z x]
      exact h1.1.2 l hl
    · rw [hYs y x, h4, h3, hYs z y]
      exact h2.2.2 l hl

private theorem isFirstCrossing_right_iff (hX : IsCrossingPattern X) (hXs : ∀ i j, X i j = X j i)
    (hY : IsCrossingPattern Y) (hYs : ∀ i j, Y i j = Y j i) {R : ι → Finset ι}
    (hR : IsState X Y R) (hB : SameSides X Y R) {S : Finset ι} {s : ℝ} (hS : IsNext X R S s)
    {x k : ι} (hx : x ∈ S) : IsFirstCrossing Y x (R x) k ↔ k ∈ S ∧ k ≠ x := by
  have key : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsFirstCrossing Y x (R x) y := by
    intro x hx y hy hxy
    rcases hxy.lt_or_gt with h | h
    · exact (isFirstCrossing_right hX hXs hY hYs hR hB hS _ x hx y hy h le_rfl).1
    · exact (isFirstCrossing_right hX hXs hY hYs hR hB hS _ y hy x hx h le_rfl).2
  refine ⟨fun hk => ⟨by_contra fun hkS => ?_, hR.ne _ _ hk.1⟩, fun hk => key x hx k hk.1 hk.2.symm⟩
  have hkx := hR.ne _ _ hk.1
  -- the pseudoline `k` passes through the common crossing of `S`
  have h1 : ∀ a ∈ S, IsFirstCrossing Y a (R a) k := by
    intro a ha
    rcases eq_or_ne a x with rfl | hax
    · exact hk
    have hka : k ≠ a := fun h => hkS (h ▸ ha)
    have h2 := key a ha x hx hax
    have h3 : Y a k = Y a x := by
      have h4 := hk.eq (key x hx a ha hax.symm)
      rw [hYs a k, hY.eq_of_eq hYs hkx.symm hax.symm hka h4, h4, hYs a x]
    refine ⟨by_contra fun h4 => ?_, fun l hl => h3.trans_le (h2.2 l hl)⟩
    exact (hR.right a x h2.1 k h4 hka).ne h3
  have hne := hS.nontrivial.nonempty
  have ha := S.min'_mem hne
  have hc := S.max'_mem hne
  have h2 : ∀ a ∈ S, a ≠ k := fun a ha h => hkS (h ▸ ha)
  rcases (h2 _ ha).lt_or_gt with h3 | h3
  · rcases (h2 _ hc).lt_or_gt with h4 | h4
    · obtain ⟨l, hl, h5⟩ := (hB.up _).2 ⟨k, h1 _ hc, h4⟩
      exact (S.le_max' l ((isFirstCrossing_left_iff hR hS hc).1 hl).1).not_gt h5
    · have h5 := hS.min _ k (h1 _ ha).1
      have h6 := hS.min _ k (h1 _ hc).1
      have h7 := (hS.mem _ ha _ hc (h3.trans h4).ne).2
      rw [hXs _ k] at h6
      refine hkS (hS.of_eq _ ha k (h1 _ ha).1 ?_)
      rcases hX _ _ _ h3 h4 with h8 | h8 | h8
      · linarith [h8.1]
      · exact h8.1.trans h7
      · linarith [h8.2]
  · obtain ⟨l, hl, h5⟩ := (hB.down _).2 ⟨k, h1 _ ha, h3⟩
    exact (S.min'_le l ((isFirstCrossing_left_iff hR hS ha).1 hl).1).not_gt h5

/-- **Reconstruction of an arrangement of pseudolines.** Let `X` and `Y` be the abscissas of the
crossings of two arrangements. Suppose that during a sweep the first of the remaining crossings on
each pseudoline `i` is in both arrangements of the same kind: a larger number occurs in it for `X`
if and only if for `Y`, and similarly a smaller number. Then the orders of the crossings on the
pseudolines agree. The hypothesis is expressed by a relation `P i R` that holds for the set of all
other pseudolines, that implies the agreement for the first crossings of `i` with the pseudolines of
`R`, and that is preserved if the pseudolines with these first crossings, being the same for `X` and
for `Y`, are removed from `R`. -/
theorem IsCrossingPattern.le_iff_le_of_firstCrossings [Fintype ι] (hX : IsCrossingPattern X)
    (hXs : ∀ i j, X i j = X j i) (hY : IsCrossingPattern Y) (hYs : ∀ i j, Y i j = Y j i)
    (P : ι → Finset ι → Prop) (h0 : ∀ i, P i (univ.erase i))
    (hup : ∀ i R, P i R →
      ((∃ k, IsFirstCrossing X i R k ∧ i < k) ↔ ∃ k, IsFirstCrossing Y i R k ∧ i < k))
    (hdown : ∀ i R, P i R →
      ((∃ k, IsFirstCrossing X i R k ∧ k < i) ↔ ∃ k, IsFirstCrossing Y i R k ∧ k < i))
    (hstep : ∀ i R R', P i R → R.Nonempty →
      (∀ k, IsFirstCrossing X i R k ↔ IsFirstCrossing Y i R k) →
      (∀ k, k ∈ R' ↔ k ∈ R ∧ ¬IsFirstCrossing X i R k) → P i R')
    {i j k : ι} (hj : j ≠ i) (hk : k ≠ i) : X i j ≤ X i k ↔ Y i j ≤ Y i k := by
  suffices H : ∀ (n : ℕ) (R : ι → Finset ι), IsState X Y R → (∀ i, P i (R i)) →
      ∑ i, #(R i) ≤ n → ∀ i, ∀ j ∈ R i, ∀ k ∈ R i, (X i j ≤ X i k ↔ Y i j ≤ Y i k) from
    H _ (fun i => univ.erase i) ⟨by simp [eq_comm], by simp, by simp, by simp⟩ h0 le_rfl i j
      (by simpa using hj) k (by simpa using hk)
  intro n
  induction n with
  | zero =>
    intro R _ _ hn i j hj
    have h1 := (sum_eq_zero_iff.1 (Nat.le_zero.1 hn)) i (mem_univ i)
    rw [card_eq_zero.1 h1] at hj
    exact absurd hj (notMem_empty _)
  | succ n ih =>
    intro R hR hP hn i j hj k hk
    obtain ⟨S, s, hS⟩ := exists_isNext hX hXs hR ⟨j, hj⟩
    have hB : SameSides X Y R := ⟨fun i => hup i _ (hP i), fun i => hdown i _ (hP i)⟩
    have hl : ∀ x ∈ S, ∀ k, IsFirstCrossing X x (R x) k ↔ k ∈ S ∧ k ≠ x :=
      fun x hx k => isFirstCrossing_left_iff hR hS hx
    have hr : ∀ x ∈ S, ∀ k, IsFirstCrossing Y x (R x) k ↔ k ∈ S ∧ k ≠ x :=
      fun x hx k => isFirstCrossing_right_iff hX hXs hY hYs hR hB hS hx
    let R' : ι → Finset ι := fun x => (R x).filter fun y => ¬(x ∈ S ∧ y ∈ S)
    have hR' : ∀ x y, y ∈ R' x ↔ y ∈ R x ∧ ¬(x ∈ S ∧ y ∈ S) := fun x y => mem_filter
    have hlt : ∀ Z : ι → ι → ℝ, (∀ x ∈ S, ∀ k, IsFirstCrossing Z x (R x) k ↔ k ∈ S ∧ k ≠ x) →
        (∀ i, ∀ k ∈ R i, ∀ j ∉ R i, j ≠ i → Z i j < Z i k) →
        ∀ i, ∀ k ∈ R' i, ∀ j ∉ R' i, j ≠ i → Z i j < Z i k := by
      intro Z hZ hZR x k hk j hj hjx
      obtain ⟨hk1, hk2⟩ := (hR' x k).1 hk
      by_cases h : j ∈ R x
      · have h1 : x ∈ S ∧ j ∈ S := by_contra fun h1 => hj ((hR' x j).2 ⟨h, h1⟩)
        have h2 := (hZ x h1.1 j).2 ⟨h1.2, hjx⟩
        refine (h2.2 k hk1).lt_of_ne fun h3 => hk2 ⟨h1.1, ?_⟩
        exact ((hZ x h1.1 k).1 ⟨hk1, fun l hl => h3 ▸ h2.2 l hl⟩).1
      · exact hZR x k hk1 j h hjx
    have hstate : IsState X Y R' := by
      refine ⟨fun x y hy => ?_, fun x y hy => hR.ne _ _ ((hR' x y).1 hy).1, hlt X hl hR.left,
        hlt Y hr hR.right⟩
      obtain ⟨h1, h2⟩ := (hR' x y).1 hy
      exact (hR' y x).2 ⟨hR.symm _ _ h1, fun h => h2 h.symm⟩
    have hP' : ∀ x, P x (R' x) := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨y, hy, hyx⟩ := hS.nontrivial.exists_ne x
        refine hstep x (R x) _ (hP x) ⟨y, (hS.mem x hx y hy hyx.symm).1⟩
          (fun k => (hl x hx k).trans (hr x hx k).symm) fun k => ?_
        rw [hR', hl x hx]
        exact and_congr_right fun h => not_congr
          ⟨fun h1 => ⟨h1.2, hR.ne _ _ h⟩, fun h1 => ⟨hx, h1.1⟩⟩
      · have h1 : R' x = R x := filter_true_of_mem fun y _ h => hx h.1
        exact h1 ▸ hP x
    have hcard : ∑ i, #(R' i) ≤ n := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hS.nontrivial
      have h1 : ∑ i, #(R' i) < ∑ i, #(R i) := sum_lt_sum (fun i _ => card_filter_le _ _)
        ⟨x, mem_univ x, card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2
          ⟨y, (hS.mem x hx y hy hxy).1, fun h => ((hR' x y).1 h).2 ⟨hx, hy⟩⟩)⟩
      exact Nat.le_of_lt_succ (h1.trans_le hn)
    have hrec := ih R' hstate hP' hcard i
    by_cases hi : i ∈ S
    · by_cases hjS : j ∈ S
      · have h1 : ∀ Z : ι → ι → ℝ, IsFirstCrossing Z i (R i) j → Z i j ≤ Z i k :=
          fun Z h => h.2 k hk
        have h2 := hR.ne _ _ hj
        exact iff_of_true (h1 X ((hl i hi j).2 ⟨hjS, h2⟩)) (h1 Y ((hr i hi j).2 ⟨hjS, h2⟩))
      · have h2 := (hR' i j).2 ⟨hj, fun h => hjS h.2⟩
        by_cases hkS : k ∈ S
        · have h3 : k ∉ R' i := fun h => ((hR' i k).1 h).2 ⟨hi, hkS⟩
          have h4 := hR.ne _ _ hk
          exact iff_of_false (hstate.left i j h2 k h3 h4).not_ge
            (hstate.right i j h2 k h3 h4).not_ge
        · exact hrec j h2 k ((hR' i k).2 ⟨hk, fun h => hkS h.2⟩)
    · exact hrec j ((hR' i j).2 ⟨hj, fun h => hi h.1⟩) k ((hR' i k).2 ⟨hk, fun h => hi h.1⟩)

end LinearOrder

end TopComb.Pseudolines
