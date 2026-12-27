module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.LocalExtr

/-!
# Arrangements of pseudolines

A pseudoline that meets every vertical line of the plane in one point is the graph of a continuous
function `ℝ → ℝ`. An arrangement of pseudolines is a family of continuous functions `f i` such that
the graphs of any two of them meet in exactly one point and cross there. The pseudolines are
numbered from bottom to top as they appear on the left. So for `i < j` there is an `x` with
`f i < f j` on the left of `x` and `f j < f i` on the right of `x`; the number `x` is
`crossing f i j`. This numbering is no restriction, see
`TopComb.Pseudolines.existsUnique_perm_isPseudolineArrangement`.

Two arrangements are affinely isomorphic if each pseudoline meets the others in the same order from
left to right as the corresponding pseudoline of the other arrangement. These orders are linear
preorders, as several pseudolines may pass through one point. They are recorded in
`crossingOrder f`, and an isomorphism is the equality `crossingOrder f = crossingOrder g`. The
isomorphism classes are thus the values of `crossingOrder`.

For `i < j < k` the crossing of `i` and `k` lies between those of `i, j` and of `j, k`, or the
three crossings coincide. So the signs of the triples determine the isomorphism class.

## Main definitions

* `Pseudolines.IsPseudolineArrangement f`: **an arrangement of pseudolines**.
* `Pseudolines.crossing f i j`: the abscissa of the common point of the pseudolines `i` and `j`.
* `Pseudolines.IsSimple f`: no three pseudolines have a common point.
* `Pseudolines.crossingOrder f`, `Pseudolines.AffinelyIsomorphic f g`: the orders of the crossings
  on the pseudolines and **affine isomorphism**.
* `Pseudolines.IsStretchable f`: `f` is affinely isomorphic to an arrangement of lines.

## Main results

* `Pseudolines.existsUnique_perm_isPseudolineArrangement`: the numbering from bottom to top.
* `Pseudolines.IsPseudolineArrangement.isCrossingPattern`: the crossings of three pseudolines.
* `Pseudolines.affinelyIsomorphic_iff_tripleSign`: isomorphism in terms of the signs of triples.
* `Pseudolines.isPseudolineArrangement_line_iff`: lines with decreasing slopes.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

noncomputable section

open Set Function

namespace TopComb.Pseudolines

variable {ι : Type*} {f g : ι → ℝ → ℝ} {i j k : ι} {x : ℝ}

/-! ### Definitions -/

/-- **An arrangement of pseudolines**, given as the graphs of the continuous functions `f i`. Any
two of the graphs meet in exactly one point and cross there. The pseudolines are numbered from
bottom to top as they appear on the left. -/
structure IsPseudolineArrangement [LT ι] (f : ι → ℝ → ℝ) : Prop where
  /-- The pseudolines are graphs of continuous functions. -/
  continuous : ∀ i, Continuous (f i)
  /-- For `i < j` the pseudoline `i` is below `j` on the left of the crossing and above `j` on the
  right of it. -/
  exists_crossing : ∀ i j, i < j →
    ∃ x, f i x = f j x ∧ (∀ y < x, f i y < f j y) ∧ ∀ y, x < y → f j y < f i y

/-- The abscissa of the common point of the pseudolines `i` and `j`. -/
def crossing (f : ι → ℝ → ℝ) (i j : ι) : ℝ := sInf {x | f i x = f j x}

/-- An arrangement of pseudolines is **simple** if no three of them have a common point. -/
def IsSimple [LT ι] (f : ι → ℝ → ℝ) : Prop :=
  ∀ i j k, i < j → j < k → ∀ x, ¬(f i x = f j x ∧ f j x = f k x)

/-- **The orders of the crossings**: `crossingOrder f i j k` means that `j` and `k` are different
from `i` and that the pseudoline `i`, from left to right, does not meet `k` before `j`. -/
def crossingOrder (f : ι → ℝ → ℝ) (i j k : ι) : Prop :=
  j ≠ i ∧ k ≠ i ∧ crossing f i j ≤ crossing f i k

/-- **Affine isomorphism** of arrangements of pseudolines: every pseudoline meets the others in the
same order as the corresponding pseudoline of the other arrangement. -/
def AffinelyIsomorphic (f g : ι → ℝ → ℝ) : Prop := crossingOrder f = crossingOrder g

/-- The functions `x ↦ a i * x + b i`, whose graphs are lines. -/
def line (a b : ι → ℝ) (i : ι) (x : ℝ) : ℝ := a i * x + b i

/-- An arrangement of pseudolines is **stretchable** if it is affinely isomorphic to an arrangement
of lines. -/
def IsStretchable [LT ι] (f : ι → ℝ → ℝ) : Prop :=
  ∃ a b : ι → ℝ, IsPseudolineArrangement (line a b) ∧ AffinelyIsomorphic f (line a b)

/-- The sign of a triple `i, j, k`: whether the pseudoline `i` meets `j` before `k`, in the same
point, or after `k`. -/
def tripleSign (f : ι → ℝ → ℝ) (i j k : ι) : SignType :=
  SignType.sign (crossing f i k - crossing f i j)

/-- For `i < j < k` the number `X i k` is strictly between `X i j` and `X j k`, or the three numbers
are equal. The abscissas of the crossings of an arrangement of pseudolines have this property. -/
def IsCrossingPattern [LT ι] (X : ι → ι → ℝ) : Prop :=
  ∀ i j k, i < j → j < k → (X i j < X i k ∧ X i k < X j k) ∨ (X i j = X i k ∧ X i k = X j k) ∨
    (X i k < X i j ∧ X j k < X i k)

theorem crossing_comm (f : ι → ℝ → ℝ) (i j : ι) : crossing f i j = crossing f j i := by
  simp only [crossing, eq_comm]

theorem affinelyIsomorphic_iff : AffinelyIsomorphic f g ↔ ∀ i j k, j ≠ i → k ≠ i →
    (crossing f i j ≤ crossing f i k ↔ crossing g i j ≤ crossing g i k) := by
  simp only [AffinelyIsomorphic, funext_iff, crossingOrder, eq_iff_iff]
  exact ⟨fun h i j k hj hk => by simpa [hj, hk] using h i j k,
    fun h i j k => and_congr_right fun hj => and_congr_right fun hk => h i j k hj hk⟩

namespace AffinelyIsomorphic

theorem refl (f : ι → ℝ → ℝ) : AffinelyIsomorphic f f := rfl

theorem symm (h : AffinelyIsomorphic f g) : AffinelyIsomorphic g f := Eq.symm h

theorem trans {l : ι → ℝ → ℝ} (h : AffinelyIsomorphic f g) (h' : AffinelyIsomorphic g l) :
    AffinelyIsomorphic f l := Eq.trans h h'

end AffinelyIsomorphic

/-! ### The crossing of two pseudolines -/

/-- Two functions with one crossing: the abscissa of the crossing. -/
theorem crossing_eq (h : f i x = f j x) (h1 : ∀ y < x, f i y < f j y)
    (h2 : ∀ y, x < y → f j y < f i y) : crossing f i j = x := by
  have h3 : {y | f i y = f j y} = {x} := by
    ext y
    refine ⟨fun hy => ?_, fun hy => hy ▸ h⟩
    rcases lt_trichotomy y x with h4 | h4 | h4
    · exact absurd hy (h1 y h4).ne
    · exact h4
    · exact absurd hy (h2 y h4).ne'
  rw [crossing, h3, csInf_singleton]

namespace IsPseudolineArrangement

section LT

variable [LT ι]

theorem apply_crossing (hf : IsPseudolineArrangement f) (hij : i < j) :
    f i (crossing f i j) = f j (crossing f i j) := by
  obtain ⟨x, h, h1, h2⟩ := hf.exists_crossing i j hij
  rwa [crossing_eq h h1 h2]

theorem lt_of_lt (hf : IsPseudolineArrangement f) (hij : i < j) (hx : x < crossing f i j) :
    f i x < f j x := by
  obtain ⟨y, h, h1, h2⟩ := hf.exists_crossing i j hij
  exact h1 x (crossing_eq h h1 h2 ▸ hx)

theorem lt_of_gt (hf : IsPseudolineArrangement f) (hij : i < j) (hx : crossing f i j < x) :
    f j x < f i x := by
  obtain ⟨y, h, h1, h2⟩ := hf.exists_crossing i j hij
  exact h2 x (crossing_eq h h1 h2 ▸ hx)

theorem lt_iff (hf : IsPseudolineArrangement f) (hij : i < j) :
    f i x < f j x ↔ x < crossing f i j := by
  refine ⟨fun h => ?_, hf.lt_of_lt hij⟩
  rcases lt_trichotomy x (crossing f i j) with h1 | h1 | h1
  · exact h1
  · exact absurd (h1 ▸ hf.apply_crossing hij) h.ne
  · exact absurd (hf.lt_of_gt hij h1) h.asymm

theorem gt_iff (hf : IsPseudolineArrangement f) (hij : i < j) :
    f j x < f i x ↔ crossing f i j < x := by
  refine ⟨fun h => ?_, hf.lt_of_gt hij⟩
  rcases lt_trichotomy x (crossing f i j) with h1 | h1 | h1
  · exact absurd (hf.lt_of_lt hij h1) h.asymm
  · exact absurd (h1 ▸ hf.apply_crossing hij) h.ne'
  · exact h1

theorem eq_iff_of_lt (hf : IsPseudolineArrangement f) (hij : i < j) :
    f i x = f j x ↔ x = crossing f i j := by
  refine ⟨fun h => ?_, fun h => h ▸ hf.apply_crossing hij⟩
  rcases lt_trichotomy x (crossing f i j) with h1 | h1 | h1
  · exact absurd h (hf.lt_of_lt hij h1).ne
  · exact h1
  · exact absurd h (hf.lt_of_gt hij h1).ne'

/-- Subfamilies in the same order are again arrangements of pseudolines. -/
theorem comp {κ : Type*} [LT κ] (hf : IsPseudolineArrangement f) {e : κ → ι}
    (he : ∀ i j, i < j → e i < e j) : IsPseudolineArrangement fun i => f (e i) :=
  ⟨fun i => hf.continuous (e i), fun i j hij => hf.exists_crossing _ _ (he i j hij)⟩

end LT

section LinearOrder

variable [LinearOrder ι]

theorem eq_iff (hf : IsPseudolineArrangement f) (hij : i ≠ j) :
    f i x = f j x ↔ x = crossing f i j := by
  rcases hij.lt_or_gt with h | h
  · exact hf.eq_iff_of_lt h
  · rw [eq_comm, hf.eq_iff_of_lt h, crossing_comm]

/-- **The crossings of three pseudolines**: for `i < j < k` the crossing of `i` and `k` lies
strictly between the two others, or the three crossings coincide. -/
theorem isCrossingPattern (hf : IsPseudolineArrangement f) : IsCrossingPattern (crossing f) := by
  intro i j k hij hjk
  have h0 := hf.apply_crossing (hij.trans hjk)
  rcases lt_trichotomy (crossing f i j) (crossing f i k) with h | h | h
  · refine .inl ⟨h, (hf.lt_iff hjk).1 ?_⟩
    rw [← h0]
    exact hf.lt_of_gt hij h
  · refine .inr (.inl ⟨h, (hf.eq_iff_of_lt hjk).1 ?_⟩)
    rw [← h0, ← h]
    exact (hf.apply_crossing hij).symm
  · refine .inr (.inr ⟨h, (hf.gt_iff hjk).1 ?_⟩)
    rw [← h0]
    exact hf.lt_of_lt hij h

theorem isSimple_iff (hf : IsPseudolineArrangement f) :
    IsSimple f ↔ ∀ i j k, i < j → j < k → crossing f i j ≠ crossing f i k := by
  refine forall₃_congr fun i j k => forall₂_congr fun hij hjk => ⟨fun h h1 => ?_, ?_⟩
  · refine h (crossing f i j) ⟨hf.apply_crossing hij, ?_⟩
    rw [← hf.apply_crossing hij, h1]
    exact hf.apply_crossing (hij.trans hjk)
  · rintro h x ⟨h1, h2⟩
    exact h (((hf.eq_iff_of_lt hij).1 h1).symm.trans
      ((hf.eq_iff_of_lt (hij.trans hjk)).1 (h1.trans h2)))

/-- In a simple arrangement every pseudoline meets the others in different points. -/
theorem _root_.TopComb.Pseudolines.IsSimple.crossing_ne (h : IsSimple f)
    (hf : IsPseudolineArrangement f) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    crossing f i j ≠ crossing f i k := by
  have key : ∀ a b c, a < b → b < c → crossing f a b ≠ crossing f a c ∧
      crossing f a b ≠ crossing f b c ∧ crossing f a c ≠ crossing f b c := fun a b c hab hbc => by
    have h1 := hf.isSimple_iff.1 h a b c hab hbc
    rcases hf.isCrossingPattern a b c hab hbc with h2 | h2 | h2
    · exact ⟨h2.1.ne, (h2.1.trans h2.2).ne, h2.2.ne⟩
    · exact absurd h2.1 h1
    · exact ⟨h2.1.ne', (h2.2.trans h2.1).ne', h2.2.ne'⟩
  rcases hij.lt_or_gt with h1 | h1 <;> rcases hik.lt_or_gt with h2 | h2 <;>
    rcases hjk.lt_or_gt with h3 | h3
  · exact (key i j k h1 h3).1
  · exact (key i k j h2 h3).1.symm
  · exact absurd (h1.trans (h3.trans h2)) (lt_irrefl _)
  · exact crossing_comm f k i ▸ (key k i j h2 h1).2.1.symm
  · exact crossing_comm f j i ▸ (key j i k h1 h2).2.1
  · exact absurd (h2.trans (h3.trans h1)) (lt_irrefl _)
  · rw [crossing_comm f i j, crossing_comm f i k]
    exact (key j k i h3 h2).2.2
  · rw [crossing_comm f i j, crossing_comm f i k]
    exact (key k j i h3 h1).2.2.symm

private theorem compare_of_sign {u v w u' v' w' : ℝ}
    (h : (u < v ∧ v < w) ∨ (u = v ∧ v = w) ∨ (v < u ∧ w < v))
    (h' : (u' < v' ∧ v' < w') ∨ (u' = v' ∧ v' = w') ∨ (v' < u' ∧ w' < v'))
    (hs : SignType.sign (v - u) = SignType.sign (v' - u')) :
    ((u ≤ v ↔ u' ≤ v') ∧ (v ≤ u ↔ v' ≤ u')) ∧ ((u ≤ w ↔ u' ≤ w') ∧ (w ≤ u ↔ w' ≤ u')) ∧
      ((v ≤ w ↔ v' ≤ w') ∧ (w ≤ v ↔ w' ≤ v')) := by
  have h1 : u < v ↔ u' < v' := by
    rw [← sub_pos, ← sign_eq_one_iff, hs, sign_eq_one_iff, sub_pos]
  have h2 : v < u ↔ v' < u' := by
    rw [← sub_neg, ← sign_eq_neg_one_iff, hs, sign_eq_neg_one_iff, sub_neg]
  rcases h with h | h | h <;> rcases h' with h' | h' | h' <;>
    first
    | exact absurd (h1.1 h.1) (by linarith)
    | exact absurd (h1.2 h'.1) (by linarith)
    | exact absurd (h2.1 h.1) (by linarith)
    | exact absurd (h2.2 h'.1) (by linarith)
    | (refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> constructor <;> intro _ <;> linarith)

/-- **Isomorphism in terms of triples**: two arrangements of pseudolines are affinely isomorphic if
and only if the triples `i < j < k` have the same signs. -/
theorem _root_.TopComb.Pseudolines.affinelyIsomorphic_iff_tripleSign
    (hf : IsPseudolineArrangement f) (hg : IsPseudolineArrangement g) :
    AffinelyIsomorphic f g ↔ ∀ i j k, i < j → j < k → tripleSign f i j k = tripleSign g i j k := by
  rw [affinelyIsomorphic_iff]
  constructor
  · intro h i j k hij hjk
    have h1 := h i j k hij.ne' (hij.trans hjk).ne'
    have h2 := h i k j (hij.trans hjk).ne' hij.ne'
    rw [tripleSign, tripleSign]
    rcases lt_trichotomy (crossing f i j) (crossing f i k) with h3 | h3 | h3
    · rw [sign_pos (sub_pos.2 h3), sign_pos (sub_pos.2 (not_le.1 fun h4 => h3.not_ge (h2.2 h4)))]
    · rw [sub_eq_zero.2 h3.symm, sub_eq_zero.2 (le_antisymm (h2.1 h3.ge) (h1.1 h3.le))]
    · rw [sign_neg (sub_neg.2 h3), sign_neg (sub_neg.2 (not_le.1 fun h4 => h3.not_ge (h1.2 h4)))]
  · intro h
    have key : ∀ a b c, a < b → b < c → _ := fun a b c hab hbc =>
      compare_of_sign (hf.isCrossingPattern a b c hab hbc) (hg.isCrossingPattern a b c hab hbc)
        (h a b c hab hbc)
    intro i j k hj hk
    rcases eq_or_ne j k with rfl | hjk
    · exact iff_of_true le_rfl le_rfl
    rcases hj.lt_or_gt with h1 | h1 <;> rcases hk.lt_or_gt with h2 | h2 <;>
      rcases hjk.lt_or_gt with h3 | h3
    · rw [crossing_comm f i j, crossing_comm f i k, crossing_comm g i j, crossing_comm g i k]
      exact (key j k i h3 h2).2.2.1
    · rw [crossing_comm f i j, crossing_comm f i k, crossing_comm g i j, crossing_comm g i k]
      exact (key k j i h3 h1).2.2.2
    · rw [crossing_comm f i j, crossing_comm g i j]
      exact (key j i k h1 h2).2.1.1
    · exact absurd (h1.trans (h2.trans h3)) (lt_irrefl _)
    · exact absurd (h2.trans (h1.trans h3)) (lt_irrefl _)
    · rw [crossing_comm f i k, crossing_comm g i k]
      exact (key k i j h2 h1).2.1.2
    · exact (key i j k h1 h3).1.1
    · exact (key i k j h2 h3).1.2

/-- An arrangement that is isomorphic to a simple arrangement is simple. -/
theorem _root_.TopComb.Pseudolines.AffinelyIsomorphic.isSimple (h : AffinelyIsomorphic f g)
    (hf : IsPseudolineArrangement f) (hg : IsPseudolineArrangement g) (hs : IsSimple f) :
    IsSimple g := by
  refine hg.isSimple_iff.2 fun i j k hij hjk h1 => hf.isSimple_iff.1 hs i j k hij hjk ?_
  have h2 := (affinelyIsomorphic_iff_tripleSign hf hg).1 h i j k hij hjk
  rw [tripleSign, tripleSign, h1, sub_self, sign_zero, sign_eq_zero_iff, sub_eq_zero] at h2
  exact h2.symm

/-- Far on the left the pseudolines appear in their order from bottom to top. -/
theorem exists_forall_le_strictMono [Finite ι] (hf : IsPseudolineArrangement f) :
    ∃ y, ∀ x ≤ y, StrictMono fun i => f i x := by
  obtain ⟨y, hy⟩ := (Set.finite_range fun p : ι × ι => crossing f p.1 p.2).bddBelow
  refine ⟨y - 1, fun x hx i j hij => hf.lt_of_lt hij ?_⟩
  have := hy ⟨(i, j), rfl⟩
  dsimp only at this
  linarith

end LinearOrder

end IsPseudolineArrangement

/-! ### Unordered families -/

/-- A continuous function without zeros on a preconnected set has the same sign everywhere. -/
private theorem pos_of_pos {s : Set ℝ} (hs : IsPreconnected s) {d : ℝ → ℝ} (hd : Continuous d)
    (h0 : ∀ y ∈ s, d y ≠ 0) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h : 0 < d a) : 0 < d b := by
  by_contra h1
  obtain ⟨y, hy, hy0⟩ := hs.intermediate_value hb ha hd.continuousOn ⟨not_lt.1 h1, h.le⟩
  exact h0 y hy hy0

/-- Two continuous functions that agree only at `x` and whose difference is neither locally minimal
nor locally maximal at `x` change their order at `x`. -/
theorem lt_or_lt_of_crossing {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ y, a y = b y ↔ y = x) (h1 : ¬IsLocalMin (fun y => a y - b y) x)
    (h2 : ¬IsLocalMax (fun y => a y - b y) x) :
    ((∀ y < x, a y < b y) ∧ ∀ y, x < y → b y < a y) ∨
      ((∀ y < x, b y < a y) ∧ ∀ y, x < y → a y < b y) := by
  have hc := ha.sub hb
  have hx : a x - b x = 0 := sub_eq_zero.2 ((h x).2 rfl)
  have key : ∀ s : Set ℝ, IsPreconnected s → s.Nonempty → x ∉ s →
      (∀ y ∈ s, 0 < a y - b y) ∨ ∀ y ∈ s, a y - b y < 0 := by
    intro s hs ⟨z, hz⟩ hxs
    have h0 : ∀ y ∈ s, a y - b y ≠ 0 := fun y hy h3 => hxs ((h y).1 (sub_eq_zero.1 h3) ▸ hy)
    rcases (h0 z hz).lt_or_gt with h3 | h3
    · refine .inr fun y hy => ?_
      have h4 := pos_of_pos hs hc.neg (fun y hy h5 => h0 y hy (neg_eq_zero.1 h5)) hz hy
        (by simpa using h3)
      simpa using h4
    · exact .inl fun y hy => pos_of_pos hs hc h0 hz hy h3
  rcases key (Iio x) isPreconnected_Iio nonempty_Iio self_notMem_Iio with h3 | h3 <;>
    rcases key (Ioi x) isPreconnected_Ioi nonempty_Ioi self_notMem_Ioi with h4 | h4
  · refine absurd (Filter.Eventually.of_forall fun y => ?_) h1
    rcases lt_trichotomy y x with h5 | rfl | h5
    · exact hx.trans_le (h3 y h5).le
    · exact le_rfl
    · exact hx.trans_le (h4 y h5).le
  · exact .inr ⟨fun y hy => sub_pos.1 (h3 y hy), fun y hy => sub_neg.1 (h4 y hy)⟩
  · exact .inl ⟨fun y hy => sub_neg.1 (h3 y hy), fun y hy => sub_pos.1 (h4 y hy)⟩
  · refine absurd (Filter.Eventually.of_forall fun y => ?_) h2
    rcases lt_trichotomy y x with h5 | rfl | h5
    · exact (h3 y h5).le.trans_eq hx.symm
    · exact le_rfl
    · exact (h4 y h5).le.trans_eq hx.symm

/-- **The numbering from bottom to top.** Let `f 0, …, f (n - 1)` be continuous functions such that
the graphs of any two of them have exactly one common point and cross there, that is, the
difference of the two functions has neither a local minimum nor a local maximum at this point. Then
there is exactly one permutation after which they form an arrangement of pseudolines in the sense
of `IsPseudolineArrangement`. -/
theorem existsUnique_perm_isPseudolineArrangement {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hc : ∀ i, Continuous (f i))
    (h : ∀ i j, i ≠ j → ∃ x, (∀ y, f i y = f j y ↔ y = x) ∧
      ¬IsLocalMin (fun y => f i y - f j y) x ∧ ¬IsLocalMax (fun y => f i y - f j y) x) :
    ∃! σ : Equiv.Perm (Fin n), IsPseudolineArrangement (f ∘ σ) := by
  obtain ⟨y, hy⟩ := (Set.finite_range fun p : Fin n × Fin n => crossing f p.1 p.2).bddBelow
  have hinj : Injective fun i => f i (y - 1) := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx, -⟩ := h i j hne
    have h1 : crossing f i j = x := by simp [crossing, hx]
    have h2 := hy ⟨(i, j), rfl⟩
    have h3 := (hx _).1 hij
    dsimp only at h2
    linarith
  set σ := Tuple.sort fun i => f i (y - 1) with hσ
  have hmono : StrictMono ((fun i => f i (y - 1)) ∘ σ) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp σ.injective)
  refine ⟨σ, ⟨fun i => hc _, fun i j hij => ?_⟩, fun τ hτ => ?_⟩
  · obtain ⟨x, hx, h1, h2⟩ := h (σ i) (σ j) (σ.injective.ne hij.ne)
    have h3 : y - 1 < x := by
      have h4 : crossing f (σ i) (σ j) = x := by simp [crossing, hx]
      have h5 := hy ⟨(σ i, σ j), rfl⟩
      dsimp only at h5
      linarith
    rcases lt_or_lt_of_crossing (hc _) (hc _) hx h1 h2 with h4 | h4
    · exact ⟨x, (hx x).2 rfl, h4⟩
    · exact absurd (h4.1 _ h3) (hmono hij).asymm
  · obtain ⟨z, hz⟩ := hτ.exists_forall_le_strictMono
    -- between `z` and `y - 1` no two of the functions change their order
    have h1 : StrictMono ((fun i => f i (y - 1)) ∘ τ) := by
      intro i j hij
      by_contra h2
      obtain ⟨x, hx, h3, h4⟩ := h (τ i) (τ j) (τ.injective.ne hij.ne)
      have h5 : crossing f (τ i) (τ j) = x := by simp [crossing, hx]
      have h6 := hy ⟨(τ i, τ j), rfl⟩
      dsimp only at h6
      have h7 := hτ.lt_iff (x := y - 1) hij
      refine h2 (h7.2 ?_)
      have h8 : crossing (f ∘ τ) i j = crossing f (τ i) (τ j) := rfl
      rw [h8]
      linarith
    have h2 := (h1.range_inj_of_wellFoundedLT hmono).1 (by
      rw [τ.surjective.range_comp, σ.surjective.range_comp])
    exact Equiv.ext fun i => hinj (congrFun h2 i)

/-! ### Lines -/

/-- The crossing of two lines whose slopes are in decreasing order. -/
theorem crossing_line {a b : ι → ℝ} (h : a j < a i) :
    crossing (line a b) i j = (b j - b i) / (a i - a j) := by
  have h0 : a i - a j ≠ 0 := (sub_pos.2 h).ne'
  have h1 : {x | line a b i x = line a b j x} = {(b j - b i) / (a i - a j)} := by
    ext x
    rw [mem_ofPred_eq, mem_singleton_iff, eq_div_iff h0, line, line]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [crossing, h1, csInf_singleton]

/-- **Lines** `y = a i * x + b i` form an arrangement of pseudolines, numbered from bottom to top on
the left, if and only if the slopes are decreasing. -/
theorem isPseudolineArrangement_line_iff [Preorder ι] {a b : ι → ℝ} :
    IsPseudolineArrangement (line a b) ↔ StrictAnti a := by
  constructor
  · intro h i j hij
    obtain ⟨x, h1, h2, h3⟩ := h.exists_crossing i j hij
    have h4 := h2 (x - 1) (by linarith)
    simp only [line] at h1 h4
    linarith
  · intro h
    refine ⟨fun i => (continuous_const.mul continuous_id).add continuous_const, fun i j hij => ?_⟩
    have h0 : 0 < a i - a j := sub_pos.2 (h hij)
    have h1 : (a i - a j) * ((b j - b i) / (a i - a j)) = b j - b i := mul_div_cancel₀ _ h0.ne'
    refine ⟨(b j - b i) / (a i - a j), ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> simp only [line]
    · linarith
    · have := mul_lt_mul_of_pos_left hy h0
      linarith
    · have := mul_lt_mul_of_pos_left hy h0
      linarith

end TopComb.Pseudolines
