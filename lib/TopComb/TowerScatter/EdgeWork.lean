module

public import TopComb.TowerScatter.Pass

/-!
# Charges for all dimensions at an edge

For degree j the cost uses the generator count of that degree and
the width j+1. A single pass through the entire active list admits an
analogous estimate using the maximum width of any generator.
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
    [Finite P] (T : Tower V) (lab : ∀ s, V s ↪ α)

omit [PartialOrder P] [Finite P] in
theorem charge_le (D : Code P α) (x y : P) (B : Finset (Finset α))
    {g w : ℕ} (hg : B.card ≤ g) (hw : ∀ σ ∈ B, σ.card ≤ w) :
    edgeCharge D x y B ≤ 1 + 3*D.C.card + g*(2 + (w^2 + 3*w)) := by
  have hc := fill_cost x y D.C.toList
  rw [length_toList] at hc
  refine Nat.add_le_add (Nat.add_le_add_left hc _) ?_
  have he (σ : Finset α) (hσ : σ ∈ B) :
      2 + (update D x y σ).steps ≤ 2 + (w^2 + 3*w) := by
    have h := replace_steps (lookup x y D) σ.toList
    rw [length_toList] at h
    exact Nat.add_le_add_left (h.trans (Nat.add_le_add
      (Nat.pow_le_pow_left (hw _ hσ) 2) (Nat.mul_le_mul_left _ (hw _ hσ)))) _
  refine (sum_le_sum he).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hg

/-- Active label sets of one dimension. -/
def atDegree (D : Code P α) (x : P) (j : ℕ) :=
  (D.atNode x).filter fun σ => σ.card = j+1

theorem active_degree (x : P) (j : ℕ) :
    (atDegree (encode T lab) x j).card ≤ ((encode T lab).stratum j).card := by
  let B := {σ : Finset (V x) | σ ∈ T.K x ∧ σ.card = j+1}
  have hs : (atDegree (encode T lab) x j : Set (Finset α)) ⊆
      Finset.image (lab x) '' B := by
    intro σ hσ
    obtain ⟨ha,hc⟩ := mem_filter.mp hσ
    rw [← mem_coe,reconstruct] at ha
    obtain ⟨τ,hτ,rfl⟩ := ha
    rw [card_image_of_injective _ (lab x).injective] at hc
    exact ⟨τ,⟨hτ,hc⟩,rfl⟩
  let _ := Fintype.ofFinite (V x)
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [Set.ncard_image_of_injective B (image_injective (lab x).injective)]
  exact degree_bound T lab x j

theorem degree_charge (x y : P) (j : ℕ) :
    let D := encode T lab
    edgeCharge D x y (atDegree D x j) ≤
      1 + 3*D.C.card + (D.stratum j).card*(2 + ((j+1)^2 + 3*(j+1))) :=
  charge_le _ _ _ _ (active_degree T lab x j) fun _ h => (mem_filter.mp h).2.le

theorem active_card (x : P) : ((encode T lab).atNode x).card ≤ (encode T lab).size := by
  rw [← Set.ncard_coe_finset,reconstruct,faces,
    Set.ncard_image_of_injective _ (image_injective (lab x).injective)]
  exact (grade_bound T lab x).trans (Nat.le_add_right _ _)

theorem active_width (x : P) {σ : Finset α} (h : σ ∈ (encode T lab).atNode x) :
    σ.card ≤ width (encode T lab) := by
  rw [← mem_coe,reconstruct] at h
  obtain ⟨τ,hτ,rfl⟩ := h
  rw [card_image_of_injective _ (lab x).injective]
  exact card_le_width T lab x hτ

/-- The coefficient in the edge bound at a given width. -/
def factor (w : ℕ) := 6 + w^2 + 3*w

theorem all_degrees (x y : P) :
    let D := encode T lab
    edgeCharge D x y (D.atNode x) ≤ factor (width D) * max 1 D.size := by
  intro D
  refine (charge_le D x y _ (active_card T lab x)
    (fun _ h => active_width T lab x h)).trans ?_
  have h : D.C.card ≤ D.size := Nat.le_add_left _ _
  have hh := le_max_right 1 D.size
  have hl := le_max_left 1 D.size
  have hi := Nat.mul_le_mul_right (2 + (width D^2 + 3*width D)) hh
  unfold factor
  nlinarith only [h,hh,hl,hi]

end Events

end TopComb.TowerScatter
