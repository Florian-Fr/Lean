module

public import TopComb.TowerScatter.System

/-!
# Bounding simplex width from the two input lists

The maximum number of vertices of a simplex is read from the generator
list alone. Its square is at most twice the number of generators, since
all nonempty subsets at the same grade are distinct simplices.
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

variable {α : Type v}

/-- Largest recorded simplex cardinality, zero for an empty list. -/
def width (D : Code P α) : ℕ := D.S.sup (fun g => g.2.card)

theorem square_power (m : ℕ) : m^2 + 2 ≤ 2 * 2^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ 2 m]
    have h : 2*m ≤ m^2 + 1 := by
      cases m with
      | zero => decide
      | succ m => nlinarith
    nlinarith only [ih,h]

variable {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)]
    [Finite P] (T : Tower V) (lab : ∀ s, V s ↪ α)

theorem card_le_width (s : P) {σ : Finset (V s)} (hs : σ ∈ T.K s) :
    σ.card ≤ width (encode T lab) := by
  obtain ⟨g,hg,he,_⟩ := has_origin T lab s hs
  rw [← he]
  exact Finset.le_sup (f := fun g : P × Finset α => g.2.card) hg

theorem width_le {w : ℕ} (hw : ∀ s (σ : Finset (V s)), σ ∈ T.K s → σ.card ≤ w) :
    width (encode T lab) ≤ w := by
  apply Finset.sup_le
  rintro ⟨s,σ⟩ hs
  obtain ⟨τ,ht,rfl⟩ := (mem_generators T lab).mp hs
  rw [card_image_of_injective _ (lab s).injective]
  exact hw s τ ht.1

theorem width_power : 2 ^ width (encode T lab) ≤ (encode T lab).S.card + 1 := by
  by_cases h : (encode T lab).S.Nonempty
  · obtain ⟨⟨s,σ⟩,hs,he⟩ := Finset.exists_mem_eq_sup _ h (fun g => g.2.card)
    obtain ⟨τ,ht,rfl⟩ := (mem_generators T lab).mp hs
    have hsub : ((τ.powerset.erase ∅ : Finset _) : Set _) ⊆ (T.K s).faces := by
      intro ρ hρ
      obtain ⟨hn,hc⟩ := mem_erase.mp hρ
      exact ((T.K s).isRelLowerSet_faces ht.1).2 (mem_powerset.mp hc)
        (nonempty_iff_ne_empty.mpr hn)
    let _ := Fintype.ofFinite (V s)
    have hsize := (Set.ncard_le_ncard hsub).trans (grade_bound T lab s)
    rw [Set.ncard_coe_finset] at hsize
    unfold width
    rw [he,card_image_of_injective _ (lab s).injective,← card_powerset,
      ← card_erase_add_one (empty_mem_powerset τ)]
    exact Nat.add_le_add_right hsize 1
  simp [width,not_nonempty_iff_eq_empty.mp h]

theorem width_square : width (encode T lab) ^ 2 ≤ 2 * (encode T lab).size := by
  have hp := width_power T lab
  have h := square_power (width (encode T lab))
  unfold Code.size
  omega

theorem width_size : width (encode T lab) ≤ (encode T lab).size := by
  have h := width_power T lab
  have hh := Nat.lt_two_pow_self (n := width (encode T lab))
  unfold Code.size
  omega

variable (k) [CharP k 2]

theorem by_width (n : ℕ) :
    Nonempty (Tables (T.segment k n) (right k T n) (middle k T n) (target k T n)
      (width (encode T lab)) (width (encode T lab))) := by
  apply tower_tables
  · intro s c
    exact c.property.symm.le.trans (card_le_width T lab s c.val.property)
  intro s c
  exact c.property.symm.le.trans (card_le_width T lab s c.val.property)

end TopComb.TowerScatter
