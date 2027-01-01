module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max

/-!
# Layers of a uniform family

A segment records a range of layers meeting a fixed face. Bounds apply even if
other facets occur in the same layers. This permits induction inside links
without renumbering the layers.
-/

@[expose] public section

open Finset

namespace TopComb.LayerBounds

variable {ι : Type*}

/-- The face occurs in some facet in layer `i`. -/
def Hit (F : ℕ → Set (Finset ι)) (T : Finset ι) (i : ℕ) : Prop :=
  ∃ A ∈ F i, T ⊆ A

/-- The part of a layered family above `T` between layers `a` and `b`, inclusive. -/
structure Segment (F : ℕ → Set (Finset ι)) (d : ℕ) (T : Finset ι) (a b : ℕ)
    (W : Finset ι) : Prop where
  /-- Nonempty range. -/
  le : a ≤ b
  /-- Every layer meets the fixed face. -/
  hit : ∀ i, a ≤ i → i ≤ b → Hit F T i
  /-- The participating facets are `d`-sets in `W`. -/
  ground : ∀ i, a ≤ i → i ≤ b → ∀ A ∈ F i, T ⊆ A → A ⊆ W ∧ A.card = d
  /-- A facet belongs to just one layer. -/
  unique : ∀ i j A, A ∈ F i → A ∈ F j → i = j
  /-- Occurrences of every strictly larger face form an interval. -/
  mid : ∀ U, T ⊂ U → ∀ i j k, a ≤ i → i ≤ j → j ≤ k → k ≤ b →
    Hit F U i → Hit F U k → Hit F U j

variable {F : ℕ → Set (Finset ι)} {T W U : Finset ι} {a b d i j : ℕ}

/-- Vertices used in a range of layers above a face. -/
noncomputable def used (F : ℕ → Set (Finset ι)) (W T : Finset ι) (a b : ℕ) :
    Finset ι := by
  classical
  exact W.filter fun x => ∃ i, a ≤ i ∧ i ≤ b ∧ ∃ A ∈ F i, T ⊆ A ∧ x ∈ A

theorem used_spec {x : ι} : x ∈ used F W T a b ↔
    x ∈ W ∧ ∃ i, a ≤ i ∧ i ≤ b ∧ ∃ A ∈ F i, T ⊆ A ∧ x ∈ A := by
  classical
  exact mem_filter

theorem used_subset : used F W T a b ⊆ W := fun _ hx => (used_spec.mp hx).1

namespace Segment

theorem sizes (h : Segment F d T a b W) : T ⊆ W ∧ T.card ≤ d ∧ d ≤ W.card := by
  obtain ⟨A, hA, hT⟩ := h.hit a le_rfl h.le
  obtain ⟨hW, rfl⟩ := h.ground a le_rfl h.le A hA hT
  exact ⟨hT.trans hW, card_le_card hT, card_le_card hW⟩

theorem sub (h : Segment F d T a b W) (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b) :
    Segment F d T i j (used F W T i j) where
  le := hij
  hit k h₁ h₂ := h.hit k (hai.trans h₁) (h₂.trans hjb)
  ground k h₁ h₂ A hA hT := by
    obtain ⟨hW, hc⟩ := h.ground k (hai.trans h₁) (h₂.trans hjb) A hA hT
    exact ⟨fun x hx => used_spec.mpr ⟨hW hx, k, h₁, h₂, A, hA, hT, hx⟩, hc⟩
  unique := h.unique
  mid V hV r s t h₁ h₂ h₃ h₄ := h.mid V hV r s t (hai.trans h₁) h₂ h₃ (h₄.trans hjb)

theorem pin (h : Segment F d T a b W) (hT : T ⊂ U) (hai : a ≤ i) (hij : i ≤ j)
    (hjb : j ≤ b) (hi : Hit F U i) (hj : Hit F U j) : Segment F d U i j W where
  le := hij
  hit k h₁ h₂ := h.mid U hT i k j hai h₁ h₂ hjb hi hj
  ground k h₁ h₂ A hA hU := h.ground k (hai.trans h₁) (h₂.trans hjb) A hA (hT.1.trans hU)
  unique := h.unique
  mid V hV r s t h₁ h₂ h₃ h₄ :=
    h.mid V (ssubset_trans hT hV) r s t (hai.trans h₁) h₂ h₃ (h₄.trans hjb)

theorem tight (h : Segment F d T a b W) (hs : W.card ≤ d ∨ d ≤ T.card) : a = b := by
  obtain ⟨A, hA, hTA⟩ := h.hit a le_rfl h.le
  obtain ⟨B, hB, hTB⟩ := h.hit b h.le le_rfl
  obtain ⟨hAW, hAc⟩ := h.ground a le_rfl h.le A hA hTA
  obtain ⟨hBW, hBc⟩ := h.ground b h.le le_rfl B hB hTB
  have he : A = B := by
    rcases hs with hs | hs
    · exact (eq_of_subset_of_card_le hAW (by omega)).trans
        (eq_of_subset_of_card_le hBW (by omega)).symm
    · exact (eq_of_subset_of_card_le hTA (by omega)).symm.trans
        (eq_of_subset_of_card_le hTB (by omega))
  exact h.unique a b B (he ▸ hA) hB

variable [DecidableEq ι]

theorem rank_one (h : Segment F d T a b W) (hr : d = T.card + 1) :
    b - a + 1 ≤ W.card - d + 1 := by
  have hh (i : ℕ) (hi : i ∈ Icc a b) : ∃ x ∈ W \ T, insert x T ∈ F i := by
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    obtain ⟨A, hA, hTA⟩ := h.hit i hi₁ hi₂
    obtain ⟨hW, hc⟩ := h.ground i hi₁ hi₂ A hA hTA
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A \ T).card by
      rw [card_sdiff_of_subset hTA]; omega)
    obtain ⟨hxA, hxT⟩ := mem_sdiff.mp hx
    have he := eq_of_subset_of_card_le (insert_subset hxA hTA)
      (by rw [card_insert_of_notMem hxT]; omega)
    exact ⟨x, mem_sdiff.mpr ⟨hW hxA, hxT⟩, he.symm ▸ hA⟩
  let f : Icc a b → ↥(W \ T) :=
    fun i => ⟨(hh _ i.2).choose, (hh _ i.2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hi : insert (f i).val T ∈ F i := (hh _ i.2).choose_spec.2
    rw [hij] at hi
    exact Subtype.ext (h.unique _ _ _ hi (hh _ j.2).choose_spec.2)
  have hc := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_coe, Fintype.card_coe, Nat.card_Icc, card_sdiff_of_subset h.sizes.1] at hc
  have := h.le
  omega

end Segment

end TopComb.LayerBounds
