module

public import TopComb.TowerAlgorithm.Eliminate

/-!
# Operation counts for ordered elimination

Each earlier pivot costs one multiplication and subtraction per row.
A pivot search also pays for each row inspected, and normalization
pays for one inversion and one multiplication per row.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open scoped Classical

universe u

namespace TopComb.TowerAlgorithm

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

namespace Elimination

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

/-- Number of pivots and work in one call. -/
theorem step_count (f : V →ₗ[k] W) (x : V) (r : State ι V W) :
    (update B r f x).pivots.length ≤ r.pivots.length + 1 ∧
    (update B r f x).work ≤
      r.work + 2 * Nat.card ι * r.pivots.length + 2 * Nat.card ι + 2 := by
  have h := (probes B (action B r.pivots (f x)) (rows ι)).trans_eq rows_length
  unfold update
  dsimp only
  split <;> simp only [List.length_cons] <;> omega

theorem count (l : List (ι × W)) (f : V →ₗ[k] W) (L : List V) :
    let r := run B l f L
    r.pivots.length ≤ l.length + L.length ∧
    r.work ≤ L.length * (2 * Nat.card ι * (l.length + L.length) + 2 * Nat.card ι + 2) := by
  induction L with
  | nil => simp [run]
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := step_count B f x (run B l f xs)
    simp only [run,List.length_cons]
    have hm := Nat.mul_le_mul_left (2 * Nat.card ι) ih.1
    refine ⟨h₁.trans (by rw [← add_assoc]; exact Nat.add_le_add_right ih.1 _),?_⟩
    have h := ih.2
    nlinarith only [h₂,h,hm,Nat.zero_le (Nat.card ι),Nat.zero_le (Nat.card ι * xs.length)]

/-- A common bound for the old columns and the new ones.
The second call starts from the already computed pivot list. -/
theorem two_calls (f : V →ₗ[k] W) (L K : List V) {m : ℕ} (hm : 1 ≤ m)
    (hr : Nat.card ι ≤ m) (hc : L.length + K.length ≤ m) :
    let r := run B [] f L
    let t := run B r.pivots f K
    r.work + t.work ≤ 6*m^3 := by
  intro r t
  obtain ⟨hr₁,hr₂⟩ := count B [] f L
  rw [List.length_nil,zero_add] at hr₁ hr₂
  have ha : (2 * Nat.card ι * m + 2 * Nat.card ι + 2) ≤ 6*m^2 := by
    nlinarith [Nat.mul_le_mul_right m hr]
  have hb (x : ℕ) (h : x ≤ m) : 2 * Nat.card ι * x + 2 * Nat.card ι + 2 ≤ 6*m^2 :=
    (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ h) _) _).trans ha
  have h₁ : r.work ≤ L.length * (6*m^2) :=
    hr₂.trans (Nat.mul_le_mul_left _ (hb _ (by omega)))
  have h₂ : t.work ≤ K.length * (6*m^2) :=
    (count B r.pivots f K).2.trans (Nat.mul_le_mul_left _
      (hb _ ((Nat.add_le_add_right hr₁ _).trans hc)))
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)

end Elimination

end TopComb.TowerAlgorithm
