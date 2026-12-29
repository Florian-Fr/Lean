module

public import TopComb.QuantitativeDBS.Strict
import Mathlib.Tactic.Linarith

/-! # Boundedness and lattice points of the signed-support polytope -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

open AlgebraicHelly
variable {n k h : ℕ} {I : Type}

/-- The signed-support polytope. -/
def body (n : ℕ) := {x | ∀ a : Label n, test a x ≤ 0}

theorem witness_body (a : Label n) : witness a ∈ body n := by
  intro b
  by_cases h : b = a
  · rw [h,test_tight]
  exact (test_strict a b h).le

private def pos (x : Fin n → ℝ) := univ.filter fun i => 0 < x i

private theorem sum_bound {x : Fin n → ℝ} (hx : x ∈ body n) (b : Bool)
    (hs : (pos (orient b x)).Nonempty) :
    (n+1 : ℝ) * ∑ i ∈ pos (orient b x), (orient b x i - 1) ≤
      ∑ i ∈ (pos (orient b x))ᶜ, orient b x i := by
  have h := hx (b,⟨_,hs⟩)
  rw [test_apply] at h
  exact sub_nonpos.mp h

private theorem off_pos (x : Fin n → ℝ) (i) (hi : i ∈ (pos x)ᶜ) : x i ≤ 0 :=
  le_of_not_gt fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem body_bound {x : Fin n → ℝ} (hx : x ∈ body n) (b : Bool) (i : Fin n) :
    orient b x i ≤ n := by
  by_cases h : 0 < orient b x i
  · let s := pos (orient b x)
    have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _,h⟩
    have hle := (sum_bound hx b ⟨i,hi⟩).trans (sum_nonpos (off_pos _))
    have ha : (∑ j ∈ s, (orient b x j - 1)) ≤ 0 :=
      nonpos_of_mul_nonpos_right hle (by positivity)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at ha
    exact (single_le_sum (f := orient b x) (fun j hj => (mem_filter.mp hj).2.le) hi).trans
      ((sub_nonpos.mp ha).trans (by exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin n)))
  exact (le_of_not_gt h).trans (by positivity)

theorem body_bounded (n : ℕ) : Bornology.IsBounded (body n) := by
  apply (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := (n : ℝ))).subset
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨neg_le.mp (body_bound hx false i),body_bound hx true i⟩

private theorem signed_flag {x : Fin n → ℝ} (hx : x ∈ points (body n)) (b : Bool)
    (hs : (pos (orient b x)).Nonempty) : orient b x = flag (pos (orient b x)) := by
  let y := orient b x
  have hi (i) (h : i ∈ pos y) : 0 ≤ y i - 1 := by
    have h' : 0 < y i := (mem_filter.mp h).2
    have hy : y ∈ lattice n := signed_mem hx.1 b
    obtain ⟨z,hz⟩ := hy
    rw [← hz] at h' ⊢
    simp only [grid] at h' ⊢
    rw [sub_nonneg]
    norm_cast at h' ⊢
  have he := sum_bound hx.2 b hs
  have ha := sum_nonneg hi
  have hb := sum_nonpos (off_pos y)
  have hz := mul_nonneg (show 0 ≤ (n+1 : ℝ) by positivity) ha
  have h₁ := le_antisymm (he.trans hb) hz
  have h₂ := le_antisymm hb (hz.trans he)
  ext i
  change y i = flag (pos y) i
  by_cases h : i ∈ pos y
  · have h₃ := (sum_eq_zero_iff_of_nonneg hi).mp
      ((mul_eq_zero.mp h₁).resolve_left (by positivity))
    simpa [flag,h] using sub_eq_zero.mp (h₃ i h)
  simpa [flag,h] using (sum_eq_zero_iff_of_nonpos (off_pos y)).mp h₂ i (mem_compl.mpr h)

theorem body_points {x : Fin n → ℝ} (hx : x ∈ points (body n)) :
    x = 0 ∨ ∃ a : Label n, x = witness a := by
  by_cases h : x = 0
  · exact Or.inl h
  have he : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨i,hi⟩ := he
  have hb : ∃ b, 0 < orient b x i := by
    rcases hi.lt_or_gt with h|h
    · exact ⟨false,neg_pos.mpr h⟩
    exact ⟨true,h⟩
  obtain ⟨b,hb⟩ := hb
  have hs : (pos (orient b x)).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  right
  refine ⟨(b,⟨_,hs⟩),?_⟩
  change x = orient b (flag (pos (orient b x)))
  rw [← signed_flag hx b hs,orient_self]

end TopComb.QuantitativeDBS
