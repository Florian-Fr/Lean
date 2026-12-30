module

public import TopComb.TowerScatter.EdgeWork

/-!
# Work of the pass reconstructing the active lists

Every grade receives the active lists at its Hasse predecessors once.
The width-dependent bound is linear in n times t for fixed dimension.
The dimension-independent bound uses the number of faces of a simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

open Finset TopComb.TowerEvents

universe v

namespace Events

variable {α : Type v} {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)]
    (T : Tower V) (lab : ∀ s, V s ↪ α)

section Grade

variable [Finite P]

theorem parents_card (y : P) : (parents y).card = TowerSize.incoming y := by
  rw [parents,← Set.ncard_eq_toFinset_card,TowerSize.incoming]
  exact (Nat.card_coe_set_eq {x | x ⋖ y}).symm

theorem per_grade (y : P) :
    let D := encode T lab
    gradeCharge D D.atNode y ≤ factor (width D) * max 1 D.size * (1 + TowerSize.incoming y) := by
  intro D
  have hs : D.S.card ≤ D.size := Nat.le_add_right _ _
  have hh := le_max_right 1 D.size
  have hl := le_max_left 1 D.size
  have hx : 1 + 2 * D.S.card ≤ factor (width D) * max 1 D.size := by
    have hf : 6 ≤ factor (width D) := by unfold factor; omega
    exact (show 1 + 2 * D.S.card ≤ 6 * max 1 D.size by omega).trans
      (Nat.mul_le_mul_right _ hf)
  have h (x : P) (_ : x ∈ parents y) :
      edgeCharge D x y (D.atNode x) ≤ factor (width D) * max 1 D.size :=
    all_degrees T lab _ _
  refine (Nat.add_le_add hx (sum_le_sum h)).trans_eq ?_
  rw [sum_const,smul_eq_mul,parents_card]
  ring

theorem factor_quadratic :
    factor (width (encode T lab)) ≤ 11 * max 1 (encode T lab).size := by
  have h := width_square T lab
  have hw := width_size T lab
  unfold factor
  omega

end Grade

variable [Fintype P] {L : List P}

theorem order_exists (P : Type u) [PartialOrder P] [Fintype P] :
    ∃ L : List P, Order univ L :=
  linearize univ (fun _ _ _ _ => mem_univ _)

/-- Computed simplex labels and total work at fixed width. -/
theorem evaluate (h : Order univ L) :
    let D := encode T lab
    (∀ x, ((run D L).1 x : Set (Finset α)) = faces T lab x) ∧
      (run D L).2 ≤ factor (width D) * max 1 D.size * size P := by
  intro D
  obtain ⟨he,hc⟩ := run_spec T lab h
  refine ⟨fun x => ?_,?_⟩
  · rw [he x (mem_univ x)]
    exact reconstruct T lab x
  rw [hc,← sum_headers P,mul_sum]
  exact sum_le_sum fun y _ => per_grade T lab y

theorem fixed_dimension (h : Order univ L) {d : ℕ}
    (hd : ∀ s (σ : Finset (V s)), σ ∈ T.K s → σ.card ≤ d+1) :
    let D := encode T lab
    (run D L).2 ≤ factor (d+1) * max 1 D.size * size P := by
  intro D
  have hw : width D ≤ d+1 := width_le T lab hd
  refine (evaluate T lab h).2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.pow_le_pow_left hw 2) _)
    (Nat.mul_le_mul_left _ hw)

theorem all_dimensions (h : Order univ L) :
    let D := encode T lab
    (run D L).2 ≤ 11 * (max 1 D.size)^2 * size P := by
  intro D
  refine (evaluate T lab h).2.trans (Nat.mul_le_mul_right _ ?_)
  exact (Nat.mul_le_mul_right _ (factor_quadratic T lab)).trans_eq (by unfold D; ring)

end Events

end TopComb.TowerScatter
