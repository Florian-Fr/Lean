module

public import TopComb.AlmostCovers.Jets
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Products of normalized hyperplane equations

A binary vertex is represented by the subset of coordinates equal to one.
Every affine hyperplane avoiding zero has a normalized equation with right side one.
The list representation allows repetitions.
-/

noncomputable section

namespace TopComb.AlmostCovers

open Finset

variable {α : Type*}

/-- Whether the vertex with support `S` lies on the plane with normal `a`. -/
def hits (S : Finset α) (a : α → ℝ) : Bool := decide (∑ i ∈ S, a i = 1)

/-- An almost `k`-cover of the binary cube. -/
structure Cover (k : ℕ) (L : List (α → ℝ)) : Prop where
  valid : ∀ a ∈ L, a ≠ 0
  many : ∀ S : Finset α, S.Nonempty → k ≤ L.countP (hits S)

variable [DecidableEq α]

/-- Expansion of the product at binary tail coordinates and three free coordinates. -/
def expansion (x y z : α) : List (α → ℝ) → Jet α
  | [] => mono ∅ 0 0 0
  | w :: L => step w (w x) (w y) (w z) (expansion x y z L)

lemma expansion_low [Fintype α] (x y z : α) (L : List (α → ℝ)) :
    Low L.length (expansion x y z L) := by
  induction L with
  | nil => exact .mon _ _ _ _ (by simp)
  | cons w L h => exact h.step _ _ _ _

/-- Evaluation of a normal on a tail subset with three extra coordinates. -/
def value (x y z : α) (S : Finset α) (p : Probe) (w : α → ℝ) : ℝ :=
  (∑ i ∈ S, w i) + w x * p.x + w y * p.y + w z * p.z

lemma expansion_zero (x y z : α) (S : Finset α) (L : List (α → ℝ)) (p : Probe)
    (h : p.i + p.j + p.k < L.countP (fun w => decide (value x y z S p w = 1))) :
    expansion x y z L S p = 0 := by
  induction L generalizing p with
  | nil => simp at h
  | cons w L ih =>
    rw [List.countP_cons] at h
    have hx : (if p.i = 0 then 0 else expansion x y z L S {p with i := p.i - 1}) = 0 := by
      split
      · rfl
      · apply ih
        change p.i - 1 + p.j + p.k < L.countP (fun w => decide (value x y z S p w = 1))
        split at h <;> omega
    have hy : (if p.j = 0 then 0 else expansion x y z L S {p with j := p.j - 1}) = 0 := by
      split
      · rfl
      · apply ih
        change p.i + (p.j - 1) + p.k < L.countP (fun w => decide (value x y z S p w = 1))
        split at h <;> omega
    have hz : (if p.k = 0 then 0 else expansion x y z L S {p with k := p.k - 1}) = 0 := by
      split
      · rfl
      · apply ih
        change p.i + p.j + (p.k - 1) < L.countP (fun w => decide (value x y z S p w = 1))
        split at h <;> omega
    simp only [expansion, step, hx, hy, hz, add_zero]
    by_cases e : value x y z S p w = 1
    · unfold value at e
      linear_combination -(expansion x y z L S p) * e
    · simp only [decide_eq_true_eq, e, ↓reduceIte, add_zero] at h
      simp [ih p h]

lemma expansion_origin (x y z : α) (L : List (α → ℝ)) (w : ℤ) :
    expansion x y z L ∅ (origin w) = 1 := by
  induction L with
  | nil => simp [expansion, mono, origin, bin]
  | cons a L ih => simpa [expansion, step, origin] using ih

lemma dot_zero (L : List Probe) (f : Probe → ℝ) (h : ∀ p ∈ L, f p = 0) : dot L f = 0 := by
  induction L with
  | nil => simp [dot]
  | cons p L ih =>
    simp only [List.forall_mem_cons] at h
    simpa [dot, h.1] using ih h.2

/-- The alternating coefficient identity forces a lower bound on the product degree. -/
lemma isolated_degree [Fintype α] {K D t : ℕ} (C : Formula K D t) (x y z : α)
    (R : Finset α) (L : List (α → ℝ))
    (hv : ∀ S ⊆ R, ∀ p ∈ C.tail, expansion x y z L S p = 0)
    (ho : ∀ S ⊆ R, S.Nonempty → expansion x y z L S (origin C.w) = 0) :
    R.card + D < L.length := by
  by_contra! he
  have h := (expansion_low x y z L).cancel C R he
  rw [sum_eq_single_of_mem ∅ (by simp)] at h
  · have hh := dot_zero _ _ (hv ∅ (empty_subset _))
    unfold dot at hh h
    simp only [List.map_cons, List.sum_cons, hh, expansion_origin] at h
    simp [C.ne, origin] at h
  · intro S hs ne
    rw [dot_zero, mul_zero]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ho S (mem_powerset.mp hs) (nonempty_of_ne_empty ne)
    · exact hv S (mem_powerset.mp hs) p hp

end TopComb.AlmostCovers
