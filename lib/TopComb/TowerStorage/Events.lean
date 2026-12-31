module

public import TopComb.TowerStorage.Face

/-!
# Dictionary and address charges over all grades and edges

One key slot is budgeted per incoming record, including collapsed
records, and per record of the fresh and resident lists. Each slot
allows sorting and packing, probing and insertion. Edge dictionary
charges use the probes of the actual batch.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerEvents
open scoped Classical

universe u v w

namespace TopComb.TowerStorage

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

open Finset

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Fintype P] (T : Tower V) (lab : ∀ x, V x ↪ α)

/-- One address computation, up to five probes and four writes. -/
def slot (w : ℕ) := Cells.keyCost w + 4

/-- Charge keys at insertion and again at materialization of the active table.
A single table covers every dimension since a nonzero digit encodes a vertex. -/
def gradeWork (y : P) :=
  let D := encode T lab
  let q := slot (width D)
  q * (D.atGrade y).card + q * (D.atNode y).card +
    ∑ x ∈ Events.parents y, (q * (D.atNode x).card + Dictionary.extra T lab x y)

theorem grade_bound (y : P) :
    let D := encode T lab
    gradeWork T lab y ≤
      2 * slot (width D) * max 1 D.size * (1 + TowerSize.incoming y) := by
  intro D
  let q := slot (width D)
  let n := max 1 D.size
  have hs : (D.atGrade y).card ≤ n := by
    refine Finset.card_image_le.trans ((card_filter_le _ _).trans ?_)
    exact (Nat.le_add_right _ _).trans (le_max_right _ _)
  have ha (x : P) : (D.atNode x).card ≤ n :=
    (Events.active_card T lab _).trans (le_max_right _ _)
  have hq : 6 + 5 * width D ≤ q := by
    unfold q slot Cells.keyCost
    have hi := Nat.le_self_pow (by decide : 2 ≠ 0) (width D)
    omega
  have he (x : P) (_ : x ∈ Events.parents y) :
      q * (D.atNode x).card + Dictionary.extra T lab x y ≤ q * n + q * n :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (ha x))
      ((Dictionary.extra_le T lab x y).trans (Nat.mul_le_mul_right _ hq))
  have h := sum_le_sum he
  rw [sum_const,smul_eq_mul,Events.parents_card] at h
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left q hs)
    (Nat.mul_le_mul_left q (ha y))) h).trans_eq (by unfold q n; ring)

/-- Storage overhead of the full decoding pass. -/
def addressWork := ∑ y, gradeWork T lab y

theorem address_le :
    let D := encode T lab
    addressWork T lab ≤ 2 * slot (width D) * max 1 D.size * size P := by
  intro D
  rw [← sum_headers P,mul_sum]
  exact sum_le_sum fun y _ => grade_bound T lab y

theorem address_fixed {d : ℕ}
    (hd : ∀ s (σ : Finset (V s)), σ ∈ T.K s → σ.card ≤ d+1) :
    addressWork T lab ≤ 2 * slot (d+1) * max 1 (encode T lab).size * size P := by
  have hw := width_le T lab hd
  refine (address_le T lab).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 ?_)))
  have hp := Nat.pow_le_pow_left hw 2
  unfold slot Cells.keyCost
  omega

theorem address_bound :
    addressWork T lab ≤ 30 * (max 1 (encode T lab).size)^2 * size P := by
  have hi : slot (width (encode T lab)) ≤ 15 * max 1 (encode T lab).size := by
    have hx := width_size T lab
    have hy := width_square T lab
    unfold slot Cells.keyCost
    omega
  exact (address_le T lab).trans (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)).trans_eq (by ring)))

end TopComb.TowerStorage
