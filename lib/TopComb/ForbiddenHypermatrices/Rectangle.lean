module

public import TopComb.ForbiddenHypermatrices.KlazarMarcus
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# From a cubical bound to a rectangular one

Delete a smallest slice along a side longer than the shortest side.
The density does not decrease. Coordinate lengths are indexed by their
largest value, so the number of positions on side i is l(i) + 1.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

/-- A constant for the cubical avoidance estimate. -/
def CubeBound (R : Pattern ι P) (K : ℝ) :=
  ∀ n : ℕ, ∀ M, M ⊆ cube univ n → ¬Contains R univ M →
    (#M : ℝ) ≤ K * (n : ℝ) ^ (Fintype.card ι - 1)

/-- All side lengths except one, multiplied together. -/
def area (l : ι → ℕ) (j : ι) := ∏ i ∈ univ.erase j, (l i + 1)

/-- Close the gap after deleting one slice. -/
def closeGap (i : ι) (k : ℕ) (x : ι → ℕ) (j : ι) :=
  if j = i ∧ k < x j then x j - 1 else x j

variable {M : Finset (ι → ℕ)} {R : Pattern ι P} {l : ι → ℕ} {i j : ι} {K : ℝ}

lemma CubeBound.nonneg (bound : CubeBound R K) (avoid : ¬Contains R univ M) : 0 ≤ K := by
  simpa using bound 1 ∅ (empty_subset _) (fun h => avoid (h.mono (empty_subset _)))

/-- One deletion preserving avoidance and at least the proportional number of entries. -/
lemma cut (pos : 0 < l i) (sub : ∀ x ∈ M, x ≤ l) (avoid : ¬Contains R univ M) :
    ∃ N : Finset (ι → ℕ), (∀ y ∈ N, y ≤ Function.update l i (l i - 1)) ∧
      ¬Contains R univ N ∧ #M * l i ≤ #N * (l i + 1) := by
  have h : #M < #(range (l i + 1)) * (#M / (l i + 1) + 1) := by
    rw [card_range, mul_add, mul_one, mul_comm]
    exact Nat.lt_div_mul_add (by omega)
  obtain ⟨k, mk, small⟩ :=
    exists_card_fiber_lt_of_card_lt_mul (f := fun x : ι → ℕ => x i) h
  let A := M.filter fun x => x i ≠ k
  have inj : Set.InjOn (closeGap i k) A := by
    intro x hx y hy e
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    ext j
    have c : closeGap i k x j = closeGap i k y j := congrFun e j
    by_cases u : j = i
    · subst j
      simp only [closeGap, true_and] at c
      split_ifs at c <;> omega
    · simpa [closeGap, u] using c
  refine ⟨A.image (closeGap i k), ?_, ?_, ?_⟩
  · intro y hy j
    obtain ⟨x, m, rfl⟩ := mem_image.mp hy
    have a : x j ≤ l j := sub x (mem_filter.mp m).1 j
    by_cases u : j = i
    · subst j
      have z := (mem_filter.mp m).2
      have v := mem_range.mp mk
      simp only [Function.update_self, closeGap, true_and]
      split <;> omega
    · simpa [closeGap, u] using a
  · rintro ⟨f, m, ord⟩
    choose g mg eg using fun x => mem_image.mp (m x)
    refine avoid ⟨g, fun x => (mem_filter.mp (mg x)).1, fun j u x y lt => ?_⟩
    have cmp := ord j u x y lt
    rw [← eg x, ← eg y] at cmp
    by_cases same : j = i
    · simp only [closeGap, same, true_and] at cmp
      subst j
      by_cases a : k < g x i <;> by_cases b : k < g y i <;> simp [a, b] at cmp <;> omega
    · simpa [closeGap, same] using cmp
  · rw [card_image_of_injOn inj]
    have e : #({x ∈ M | x i = k}) + #A = #M := card_filter_add_card_filter_not _
    have le := (Nat.mul_le_mul_left (l i + 1) (Nat.le_of_lt_succ small)).trans
      (Nat.mul_div_le _ _)
    nlinarith [congrArg (· * (l i + 1)) e]

lemma area_update (ne : i ≠ j) (pos : 0 < l i) :
    area (Function.update l i (l i - 1)) j * (l i + 1) = area l j * l i := by
  have m : i ∈ univ.erase j := mem_erase.mpr ⟨ne, mem_univ _⟩
  unfold area
  rw [← mul_prod_erase _ _ m, ← mul_prod_erase (univ.erase j) (fun a => l a + 1) m,
    Function.update_self, Nat.sub_add_cancel pos]
  have eq : (∏ a ∈ (univ.erase j).erase i, (Function.update l i (l i - 1) a + 1)) =
      ∏ a ∈ (univ.erase j).erase i, (l a + 1) :=
    prod_congr rfl fun a h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  rw [eq]
  ring

/-- Corollary 1.13 for a specified shortest side. -/
lemma CubeBound.rectangle (bound : CubeBound R K) (least : ∀ i, l j ≤ l i)
    (sub : ∀ x ∈ M, x ≤ l) (avoid : ¬Contains R univ M) : (#M : ℝ) ≤ K * area l j := by
  induction h : ∑ i, l i using Nat.strong_induction_on generalizing M l with
  | _ n ih =>
  by_cases eq : ∀ i, l i = l j
  · have cubeSub : M ⊆ cube univ (l j + 1) := fun x m =>
      mem_cube.mpr ⟨fun a _ => Nat.lt_succ_of_le ((sub x m a).trans_eq (eq a)),
        by simp⟩
    have ar : area l j = (l j + 1) ^ (Fintype.card ι - 1) := by
      unfold area
      rw [prod_congr rfl (g := fun _ => l j + 1) (fun i _ => by rw [eq i])]
      rw [prod_const, card_erase_of_mem (mem_univ _), card_univ]
    rw [ar, Nat.cast_pow]
    exact bound _ _ cubeSub avoid
  push Not at eq
  obtain ⟨i, ne⟩ := eq
  have u : l j < l i := lt_of_le_of_ne (least i) (Ne.symm ne)
  have pos : 0 < l i := Nat.zero_lt_of_lt u
  have a : i ≠ j := fun e => ne (congrArg l e)
  obtain ⟨N, s, av, le⟩ := cut pos sub avoid
  let l' := Function.update l i (l i - 1)
  have less : ∑ k, l' k < n := by
    rw [← h]
    refine sum_lt_sum (fun k _ => ?_) ⟨i, mem_univ _, by simp [l']; omega⟩
    by_cases e : k = i <;> simp [l', e]
  have lj : ∀ k, l' j ≤ l' k := by
    intro k
    by_cases e : k = i
    · simp [l', a.symm, e]; omega
    · simpa [l', a.symm, e] using least k
  have val := ih _ less lj s av rfl
  apply le_of_mul_le_mul_right _ (by exact_mod_cast pos : (0 : ℝ) < l i)
  calc
    _ ≤ (#N : ℝ) * ↑(l i + 1 : ℕ) := by exact_mod_cast le
    _ ≤ K * area l' j * ↑(l i + 1 : ℕ) := by gcongr
    _ = _ := by rw [mul_assoc, ← Nat.cast_mul, area_update a pos, Nat.cast_mul, mul_assoc]

end TopComb.ForbiddenHypermatrices
