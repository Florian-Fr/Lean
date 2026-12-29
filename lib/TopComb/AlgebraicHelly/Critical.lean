module

public import TopComb.AlgebraicHelly.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Moving the thresholds of a finite family of strict inequalities -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {X I : Type} [Fintype I] {k : ℕ}

/-- Points satisfying the strict inequalities. -/
def good (T : Finset X) (a : I → X → ℝ) (b : I → ℝ) : Finset X :=
  T.filter fun x => ∀ i, a i x < b i

/-- Solutions when one inequality is dropped. -/
def dropOne (T : Finset X) (a : I → X → ℝ) (i : I) : Finset X :=
  T.filter fun x => ∀ j, j ≠ i → a j x < 0

theorem mem_drop {T : Finset X} {a : I → X → ℝ} {i : I} {x : X} :
    x ∈ dropOne T a i ↔ x ∈ T ∧ ∀ j, j ≠ i → a j x < 0 := mem_filter

/-- If dropping each inequality leaves at least `k` solutions, increasing the
thresholds can give a point of equality at each inequality while keeping the
number of strict solutions below `k`. -/
theorem adjust (T : Finset X) (a : I → X → ℝ) (h : #(good T a 0) < k)
    (hd : ∀ i, k ≤ #(dropOne T a i)) :
    ∃ (b : I → ℝ) (p : I → X), #(good T a b) < k ∧
      (∀ i, p i ∈ T ∧ a i (p i) = b i ∧ ∀ j, j ≠ i → a j (p i) < b j) := by
  let U (i) := insert (0:ℝ) (T.image (a i))
  let A := (Fintype.piFinset U).filter fun b => (∀ i, 0 ≤ b i) ∧ #(good T a b) < k
  have h0 : (0 : I → ℝ) ∈ A := mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i => mem_insert_self ..,fun _ => le_rfl,h⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image A (fun b => ∑ i, b i) ⟨_,h0⟩
  obtain ⟨hub,hb₀,hb'⟩ := mem_filter.mp hb
  have point (i : I) : ∃ p ∈ T, a i p = b i ∧ ∀ j, j ≠ i → a j p < b j := by
    let S := T.filter fun x => b i ≤ a i x ∧ ∀ j, j ≠ i → a j x < b j
    have hs : S.Nonempty := by
      by_contra hn
      apply hb'.not_ge
      refine (hd i).trans (card_le_card fun x hx => ?_)
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have he (j) (hj : j ≠ i) := (hx' j hj).trans_le (hb₀ j)
      refine mem_filter.mpr ⟨hx,fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        exact lt_of_not_ge fun hg => hn ⟨x,mem_filter.mpr ⟨hx,hg,he⟩⟩
      exact he j hj
    obtain ⟨p,hp,hmin⟩ := exists_min_image S (a i) hs
    obtain ⟨hpt,hbp,hj⟩ := mem_filter.mp hp
    refine ⟨p,hpt,le_antisymm (le_of_not_gt fun hlt => ?_) hbp,hj⟩
    let c := Function.update b i (a i p)
    have hle (j) : b j ≤ c j := by
      by_cases h : j = i <;> simp [c,h,hbp]
    have hm : good T a c ⊆ good T a b := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have ht (j) (hji : j ≠ i) : a j x < b j := by simpa [c,hji] using hx' j
      refine mem_filter.mpr ⟨hx,fun j => ?_⟩
      by_cases hji : j = i
      · subst j
        exact lt_of_not_ge fun hge => (hmin x (mem_filter.mpr ⟨hx,hge,ht⟩)).not_gt
          (by simpa [c] using hx' i)
      exact ht j hji
    have hca : c ∈ A := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_),
        fun j => (hb₀ j).trans (hle j),(card_le_card hm).trans_lt hb'⟩
      by_cases hji : j = i
      · subst j
        rw [show c i = a i p from Function.update_self ..]
        exact mem_insert_of_mem (mem_image_of_mem (a i) hpt)
      simpa [c,hji] using Fintype.mem_piFinset.mp hub j
    exact (hmax c hca).not_gt
      (sum_lt_sum (fun j _ => hle j) ⟨i,mem_univ _,by simpa [c] using hlt⟩)
  choose p hp using point
  exact ⟨b,p,hb',hp⟩

end TopComb.AlgebraicHelly
