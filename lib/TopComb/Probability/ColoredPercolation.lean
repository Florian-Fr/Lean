module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Colored percolation on a finite set

Theorem 1 of N. Gladkov and I. Pak, *Positive dependence for colored percolation*,
Phys. Rev. E **109** (2024), L022101.

A coloring of a finite edge set `s` by `a, b, c, d` is a pair of subsets `X, Y` of `s`.
The four colors correspond to membership in both, just the first, just the second,
or neither. The sets of edges of colors `ab`, `ac`, `bc`, `ad` are thus `X`, `Y`,
`X ∆ Y`, `s \ (X ∆ Y)`. The assertions hold for arbitrary finite ground sets.

* `pairwise_independent` gives pairwise independence for either choice of the third
  color pair, without assumptions on the events.
* `upward` and `downward` give the two directions of dependence for intersections of
  three events. The proof splits the sum over colorings at a single edge.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff Classical

namespace TopComb.ColoredPercolation

variable {ι : Type*}

/-- The sum over the subsets of the edge set. -/
def total (s : Finset ι) (f : Finset ι → ℝ) : ℝ := ∑ X ∈ s.powerset, f X

/-- The indicator of an event. -/
def value {α : Type*} (U : Set α) (X : α) : ℝ := if X ∈ U then 1 else 0

/-- The probability of an event for uniform random subsets of `s`. -/
def halfProb (s : Finset ι) (U : Set (Finset ι)) : ℝ :=
  total s (value U) / 2 ^ s.card

/-- An event in the space of four-colorings. -/
abbrev ColorEvent (ι : Type*) := Set (Finset ι × Finset ι)

/-- The probability of an event for uniform random four-colorings of `s`. -/
def colorProb (s : Finset ι) (A : ColorEvent ι) : ℝ :=
  (∑ X ∈ s.powerset, ∑ Y ∈ s.powerset, value A (X, Y)) / (2 ^ s.card) ^ 2

/-- Pairwise independence of three events in the space of four-colorings. -/
def PairwiseIndependent (s : Finset ι) (A B C : ColorEvent ι) : Prop :=
  colorProb s (A ∩ B) = colorProb s A * colorProb s B ∧
  colorProb s (A ∩ C) = colorProb s A * colorProb s C ∧
  colorProb s (B ∩ C) = colorProb s B * colorProb s C

/-- The event that the set of edges colored `a` or `b` belongs to `U`. -/
def ab (U : Set (Finset ι)) : ColorEvent ι := {p | p.1 ∈ U}

/-- The event that the set of edges colored `a` or `c` belongs to `V`. -/
def ac (V : Set (Finset ι)) : ColorEvent ι := {p | p.2 ∈ V}

private theorem value_inter {α : Type*} (U V : Set α) (X : α) :
    value (U ∩ V) X = value U X * value V X := by
  by_cases hx : X ∈ U <;> simp [value, hx]

variable [DecidableEq ι]

/-- The event that the set of edges colored `b` or `c` belongs to `W`. -/
def bc (W : Set (Finset ι)) : ColorEvent ι := {p | p.1 ∆ p.2 ∈ W}

/-- The event that the set of edges colored `a` or `d` belongs to `W`. -/
def ad (s : Finset ι) (W : Set (Finset ι)) : ColorEvent ι :=
  {p | s \ (p.1 ∆ p.2) ∈ W}

/-- The sum over four-colorings of the product of observables on `ab`, `ac` and `bc`. -/
def tripleSum (s : Finset ι) (f g h : Finset ι → ℝ) : ℝ :=
  ∑ X ∈ s.powerset, ∑ Y ∈ s.powerset, f X * g Y * h (X ∆ Y)

private def put (i : ι) (f : Finset ι → ℝ) (X : Finset ι) : ℝ := f (insert i X)

private theorem symmDiff_put {X Y : Finset ι} {i : ι} (hX : i ∉ X) (hY : i ∉ Y) :
    X ∆ insert i Y = insert i (X ∆ Y) ∧
    insert i X ∆ Y = insert i (X ∆ Y) ∧
    insert i X ∆ insert i Y = X ∆ Y := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> by_cases hj : j = i
  all_goals simp [mem_symmDiff, hj, hX, hY]

/-- Conditioning on the color of a distinguished edge gives four terms. -/
private theorem split_triple {i : ι} {s : Finset ι} (hi : i ∉ s) (f g h : Finset ι → ℝ) :
    tripleSum (insert i s) f g h =
      (tripleSum s f g h + tripleSum s f (put i g) (put i h)) +
      (tripleSum s (put i f) g (put i h) + tripleSum s (put i f) (put i g) h) := by
  unfold tripleSum put
  rw [sum_powerset_insert hi]
  simp_rw [sum_powerset_insert hi, sum_add_distrib]
  have step {X Y : Finset ι} (hX : X ∈ s.powerset) (hY : Y ∈ s.powerset) :=
    symmDiff_put (notMem_mono (mem_powerset.mp hX) hi) (notMem_mono (mem_powerset.mp hY) hi)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) (congrArg₂ (· + ·) ?_ ?_)
  · refine sum_congr rfl fun X hX => sum_congr rfl fun Y hY => ?_
    rw [(step hX hY).1]
  · refine sum_congr rfl fun X hX => sum_congr rfl fun Y hY => ?_
    rw [(step hX hY).2.1]
  · refine sum_congr rfl fun X hX => sum_congr rfl fun Y hY => ?_
    rw [(step hX hY).2.2]

private theorem split_total {i : ι} {s : Finset ι} (hi : i ∉ s) (f : Finset ι → ℝ) :
    total (insert i s) f = total s f + total s (put i f) :=
  sum_powerset_insert hi f

private theorem put_mono (i : ι) {f : Finset ι → ℝ} (hf : Monotone f) :
    Monotone (put i f) :=
  fun _ _ h => hf (insert_subset_insert i h)

private theorem put_nonneg (s : Finset ι) (i : ι) {f : Finset ι → ℝ} (hf : Monotone f) :
    0 ≤ total s (put i f) - total s f :=
  sub_nonneg.mpr (sum_le_sum fun X _ => hf (subset_insert i X))

/-- The product of three increasing real observables on `ab`, `ac`, `bc` has mean
at most the product of their means. Written here with the denominators cleared. -/
theorem tripleSum_le (s : Finset ι) {f g h : Finset ι → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hh : Monotone h) :
    tripleSum s f g h * 2 ^ s.card ≤ total s f * total s g * total s h := by
  induction s using Finset.induction_on generalizing f g h with
  | empty => simp [tripleSum, total]
  | @insert i s hi ih =>
    have h₀ := ih hf hg hh
    have h₁ := ih hf (put_mono i hg) (put_mono i hh)
    have h₂ := ih (put_mono i hf) hg (put_mono i hh)
    have h₃ := ih (put_mono i hf) (put_mono i hg) hh
    have hd := mul_nonneg (mul_nonneg (put_nonneg s i hf) (put_nonneg s i hg))
      (put_nonneg s i hh)
    rw [split_triple hi, card_insert_of_notMem hi, pow_succ,
      split_total hi, split_total hi, split_total hi]
    linarith only [h₀, h₁, h₂, h₃, hd]

section Marginals

private theorem sum_shift (s : Finset ι) {X : Finset ι} (hX : X ∈ s.powerset)
    (f : Finset ι → ℝ) : (∑ Y ∈ s.powerset, f (X ∆ Y)) = ∑ Y ∈ s.powerset, f Y := by
  have hm (Y : Finset ι) (hY : Y ∈ s.powerset) : X ∆ Y ∈ s.powerset :=
    mem_powerset.mpr (symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp hX) (mem_powerset.mp hY)))
  exact sum_nbij' (X ∆ ·) (X ∆ ·) hm hm (fun _ _ => symmDiff_symmDiff_cancel_left ..)
    (fun _ _ => symmDiff_symmDiff_cancel_left ..) (fun _ _ => rfl)

omit [DecidableEq ι] in
theorem ab_ac (s : Finset ι) (U V : Set (Finset ι)) :
    colorProb s (ab U ∩ ac V) = halfProb s U * halfProb s V := by
  simp only [colorProb, value_inter, halfProb, total, div_mul_div_comm, sq]
  change (∑ X ∈ s.powerset, ∑ Y ∈ s.powerset, value U X * value V Y) / _ = _
  simp_rw [← mul_sum, ← sum_mul]

theorem ab_bc (s : Finset ι) (U W : Set (Finset ι)) :
    colorProb s (ab U ∩ bc W) = halfProb s U * halfProb s W := by
  simp only [colorProb, value_inter, halfProb, total, div_mul_div_comm, sq]
  change (∑ X ∈ s.powerset, ∑ Y ∈ s.powerset, value U X * value W (X ∆ Y)) / _ = _
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun X hX => ?_
  rw [← mul_sum, sum_shift s hX]

theorem ac_bc (s : Finset ι) (V W : Set (Finset ι)) :
    colorProb s (ac V ∩ bc W) = halfProb s V * halfProb s W := by
  simp only [colorProb, value_inter, halfProb, total, div_mul_div_comm, sq]
  change (∑ X ∈ s.powerset, ∑ Y ∈ s.powerset, value V Y * value W (X ∆ Y)) / _ = _
  congr 1
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun Y hY => ?_
  simp_rw [symmDiff_comm _ Y]
  rw [← mul_sum, sum_shift s hY]

omit [DecidableEq ι] in
@[simp] theorem halfProb_univ (s : Finset ι) : halfProb s Set.univ = 1 := by
  simp [halfProb, total, value]

omit [DecidableEq ι] in
@[simp] theorem prob_ab (s : Finset ι) (U : Set (Finset ι)) :
    colorProb s (ab U) = halfProb s U := by
  have h := ab_ac s U Set.univ
  rw [show ac (Set.univ : Set (Finset ι)) = Set.univ from rfl, Set.inter_univ,
    halfProb_univ, mul_one] at h
  exact h

omit [DecidableEq ι] in
@[simp] theorem prob_ac (s : Finset ι) (V : Set (Finset ι)) :
    colorProb s (ac V) = halfProb s V := by
  have h := ab_ac s Set.univ V
  rw [show ab (Set.univ : Set (Finset ι)) = Set.univ from rfl, Set.univ_inter,
    halfProb_univ, one_mul] at h
  exact h

@[simp] theorem prob_bc (s : Finset ι) (W : Set (Finset ι)) :
    colorProb s (bc W) = halfProb s W := by
  have h := ab_bc s Set.univ W
  rw [show ab (Set.univ : Set (Finset ι)) = Set.univ from rfl, Set.univ_inter,
    halfProb_univ, one_mul] at h
  exact h

@[simp] theorem prob_ad (s : Finset ι) (W : Set (Finset ι)) :
    colorProb s (ad s W) = halfProb s W := by
  change colorProb s (bc ((s \ ·) ⁻¹' W)) = _
  rw [prob_bc]
  unfold halfProb total
  congr 1
  have hm (X : Finset ι) (_ : X ∈ s.powerset) : s \ X ∈ s.powerset :=
    mem_powerset.mpr sdiff_subset
  have hi (X : Finset ι) (hx : X ∈ s.powerset) := Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx)
  exact sum_nbij' (s \ ·) (s \ ·) hm hm hi hi (fun _ _ => rfl)

/-- The pairwise independence assertions of Gladkov and Pak's Theorem 1. -/
theorem pairwise_independent (s : Finset ι) (U V W : Set (Finset ι)) :
    PairwiseIndependent s (ab U) (ac V) (bc W) ∧
    PairwiseIndependent s (ab U) (ac V) (ad s W) := by
  have h (A : Set (Finset ι)) : PairwiseIndependent s (ab U) (ac V) (bc A) := by
    simp only [PairwiseIndependent, prob_ab, prob_ac, prob_bc, ab_ac, ab_bc, ac_bc,
      and_self]
  exact ⟨h W, h ((s \ ·) ⁻¹' W)⟩

end Marginals

private theorem mean_triple_le (s : Finset ι) {f g h : Finset ι → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hh : Monotone h) :
    tripleSum s f g h / (2 ^ s.card) ^ 2 ≤
      total s f / 2 ^ s.card * (total s g / 2 ^ s.card) * (total s h / 2 ^ s.card) := by
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = tripleSum s f g h * 2 ^ s.card * (2 ^ s.card) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (tripleSum_le s hf hg hh) (by positivity)

omit [DecidableEq ι] in
private theorem value_le {α : Type*} {U : Set α} {X Y : α} (h : X ∈ U → Y ∈ U) :
    value U X ≤ value U Y := by
  by_cases hX : X ∈ U
  · simp [value, hX, h hX]
  · by_cases hY : Y ∈ U <;> simp [value, hX, hY]

omit [DecidableEq ι] in
private theorem value_mono {U : Set (Finset ι)} (hu : IsUpperSet U) : Monotone (value U) :=
  fun _ _ h => value_le (hu h)

omit [DecidableEq ι] in
private theorem neg_value_mono {U : Set (Finset ι)} (hu : IsLowerSet U) :
    Monotone (fun X => -value U X) :=
  fun _ _ h => neg_le_neg (value_le (hu h))

private theorem triple_probability (s : Finset ι) (U V W : Set (Finset ι)) :
    colorProb s (ab U ∩ ac V ∩ bc W) =
      tripleSum s (value U) (value V) (value W) / (2 ^ s.card) ^ 2 := by
  simp only [colorProb, value_inter]
  rfl

/-- Gladkov and Pak, Theorem 1, inequalities (3) and (4) for increasing events. -/
theorem upward (s : Finset ι) {U V W : Set (Finset ι)}
    (hu : IsUpperSet U) (hv : IsUpperSet V) (hw : IsUpperSet W) :
    colorProb s (ab U ∩ ac V ∩ bc W) ≤
      colorProb s (ab U) * colorProb s (ac V) * colorProb s (bc W) ∧
    colorProb s (ab U) * colorProb s (ac V) * colorProb s (ad s W) ≤
      colorProb s (ab U ∩ ac V ∩ ad s W) := by
  constructor
  · rw [triple_probability, prob_ab, prob_ac, prob_bc]
    exact mean_triple_le s (value_mono hu) (value_mono hv) (value_mono hw)
  · let W' := (s \ ·) ⁻¹' W
    have hw' : IsLowerSet W' := fun _ _ h => hw (sdiff_le_sdiff_left h)
    rw [show ad s W = bc W' from rfl, triple_probability, prob_ab, prob_ac, prob_bc]
    simpa only [halfProb, tripleSum, total, mul_neg, sum_neg_distrib, neg_div, neg_le_neg_iff]
      using mean_triple_le s (value_mono hu) (value_mono hv) (neg_value_mono hw')

/-- Gladkov and Pak, Theorem 1, reversed inequalities for decreasing events. -/
theorem downward (s : Finset ι) {U V W : Set (Finset ι)}
    (hu : IsLowerSet U) (hv : IsLowerSet V) (hw : IsLowerSet W) :
    colorProb s (ab U) * colorProb s (ac V) * colorProb s (bc W) ≤
      colorProb s (ab U ∩ ac V ∩ bc W) ∧
    colorProb s (ab U ∩ ac V ∩ ad s W) ≤
      colorProb s (ab U) * colorProb s (ac V) * colorProb s (ad s W) := by
  constructor
  · rw [triple_probability, prob_ab, prob_ac, prob_bc]
    simpa only [halfProb, tripleSum, total, neg_mul, mul_neg, neg_neg, sum_neg_distrib, neg_div,
      neg_le_neg_iff] using
      mean_triple_le s (neg_value_mono hu) (neg_value_mono hv) (neg_value_mono hw)
  · let W' := (s \ ·) ⁻¹' W
    have hw' : IsUpperSet W' := fun _ _ h => hw (sdiff_le_sdiff_left h)
    rw [show ad s W = bc W' from rfl, triple_probability, prob_ab, prob_ac, prob_bc]
    simpa only [halfProb, tripleSum, total, sum_neg_distrib, neg_div, neg_mul_neg] using
      mean_triple_le s (neg_value_mono hu) (neg_value_mono hv) (value_mono hw')

end TopComb.ColoredPercolation
