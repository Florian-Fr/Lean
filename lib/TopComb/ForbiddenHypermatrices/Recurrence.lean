module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TopComb.ForbiddenHypermatrices.Thin
public import TopComb.ForbiddenHypermatrices.Blocks

@[expose] public section

/-!
# Counting wide blocks

Mark a wide block by its block column and a complete projected occurrence
in relative coordinates. Too many equal marks force the full pattern.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

variable {S : Finset ι} {M : Finset (ι → ℕ)} {R : Pattern ι P}
  {s m d C t L : ℕ} {i : ι}

/-- The number of wide blocks along one axis. -/
lemma count_wide (dim : #S = d + 2) (hi : i ∈ S)
    (hs : 0 < s) (sub : M ⊆ cube S (m * s)) (avoid : ¬Contains R S M) :
    #{b ∈ coarse s M | Wide R S s M i b} ≤
      Fintype.card P * (m ^ (d + 1) * (s ^ (d + 1)) ^ Fintype.card P) := by
  let W := (coarse s M).filter (Wide R S s M i)
  let T := S.erase i
  have h (b) (u : b ∈ W) : Contains R T ((part s M b).image (keep T)) :=
    (mem_filter.mp u).2
  choose! f mem inc using h
  let mark (b) := (keep T b, f b)
  let D := cube T m ×ˢ Fintype.piFinset (fun _ : P => cube T s)
  have marked : W.image mark ⊆ D := by
    intro z hz
    obtain ⟨b, u, rfl⟩ := mem_image.mp hz
    refine mem_product.mpr ⟨keep_cube (erase_subset _ _) (coarse_cube hs sub
      (mem_filter.mp u).1), Fintype.mem_piFinset.mpr fun x => ?_⟩
    obtain ⟨a, ha, e⟩ := mem_image.mp (mem b u x)
    rw [← show keep T a = (mark b).2 x from e]
    exact keep_cube (erase_subset _ _) (part_cube hs sub _ ha)
  have sz : #D = m ^ (d + 1) * (s ^ (d + 1)) ^ Fintype.card P := by
    simp [D, card_product, card_cube, T, card_erase_of_mem hi, dim,
      Fintype.card_piFinset]
  refine (card_le_mul_card_image (f := mark) W (Fintype.card P) ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_card marked).trans_eq sz))
  rintro z hz
  obtain ⟨b, u, rfl⟩ := mem_image.mp hz
  let B := W.filter fun a => mark a = mark b
  have e (a) (v : a ∈ B) : keep T a = keep T b := congrArg Prod.fst (mem_filter.mp v).2
  refine wide_column (i := i) (s := s) avoid B ?_
    (fun a ma c mc => (e a ma).trans (e c mc).symm) (f b) ?_ (inc b u)
  · refine (coord_inj (coarse_cube hs sub) i (keep T b)).mono ?_
    exact fun a ma => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ma).1).1, e a ma⟩
  · intro a ma x
    rw [← show f a = f b from congrArg Prod.snd (mem_filter.mp ma).2]
    exact mem a (mem_filter.mp ma).1 x

/-- A constant covering the wide-block contribution, including multiplicity. -/
def expense (d s k : ℕ) := (d + 2) * (k * (s ^ (d + 1)) ^ k * (2 * s ^ (d + 2)))

/-- The block recurrence in dimension `d + 2`. -/
lemma recurrence (dim : #S = d + 2) (len : L = 2 * (d + 2) * C + 2)
    (width : t = C * L ^ (d + 1) + 1) (size : s = L * t)
    (sub : M ⊆ cube S (m * s)) (avoid : ¬Contains R S M)
    (lower : ∀ T : Finset ι, #T = d + 1 → ∀ N, N ⊆ cube T s →
      ¬Contains R T N → #N ≤ C * s ^ d) :
    2 * #M ≤ #(coarse s M) * s ^ (d + 1) + expense d s (Fintype.card P) * m ^ (d + 1) := by
  have hs : 0 < s := by rw [size, width, len]; positivity
  let cost (b) (i) := if Wide R S s M i b then 2 * s ^ (d + 2) else 0
  have per (b) : 2 * #(part s M b) ≤ s ^ (d + 1) + ∑ i ∈ S, cost b i := by
    by_cases u : ∃ i ∈ S, Wide R S s M i b
    · obtain ⟨i, hi, w⟩ := u
      have val : cost b i = 2 * s ^ (d + 2) := ite_eq_left w
      have le : #(part s M b) ≤ s ^ (d + 2) :=
        (card_le_card (part_cube hs sub b)).trans_eq (by rw [card_cube, dim])
      exact (Nat.mul_le_mul_left _ le).trans (val.symm.le.trans
        ((single_le_sum (f := cost b) (fun _ _ => Nat.zero_le _) hi).trans (Nat.le_add_left _ _)))
    refine (thin_bound dim len width size (part_cube hs sub b) ?_).trans (Nat.le_add_right _ _)
    intro i hi
    apply lower (S.erase i) (by rw [card_erase_of_mem hi, dim]; omega) _
    · intro y m
      obtain ⟨x, a, rfl⟩ := mem_image.mp m
      exact keep_cube (erase_subset _ _) (part_cube hs sub b a)
    · exact fun w => u ⟨i, hi, w⟩
  rw [card_blocks s M, mul_sum]
  refine (sum_le_sum (s := coarse s M) (fun b _ => per b)).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_comm]
  refine Nat.add_le_add_left ?_ _
  let k := Fintype.card P
  let W := k * (m ^ (d + 1) * (s ^ (d + 1)) ^ k)
  calc
    _ ≤ ∑ _ ∈ S, W * (2 * s ^ (d + 2)) := by
      refine sum_le_sum fun i hi => ?_
      simp only [cost, ← sum_filter, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (count_wide dim hi hs sub avoid)
    _ = _ := by
      rw [sum_const, smul_eq_mul, dim]
      unfold W k expense
      ring

end TopComb.ForbiddenHypermatrices
