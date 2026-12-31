module

public import TopComb.TowerStorage.Candidate

/-!
# Word length for all intermediate simplex keys

The packing pass processes a suffix at a time. The same address word
suffices for every intermediate value and for every final key.
For fixed dimension its length grows logarithmically with the event count.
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

namespace Key

theorem bits {m b : ℕ} :
    (m+1)^b ≤ 2 ^ (((m+1).log2 + 1) * b) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_log2_self.le _

theorem suffix_word {m b : ℕ} (L U : List (Fin m)) (hu : U <:+ L)
    (h : L.length ≤ b) : pack U < 2 ^ (((m+1).log2 + 1) * b) :=
  (pack_bound U).trans_le ((Nat.pow_le_pow_right (Nat.succ_pos _)
    (hu.length_le.trans h)).trans bits)

end Key

namespace Cells

open TauCeti AbstractSimplicialComplex

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Finite P] (T : Tower V) (lab : ∀ x, V x ↪ α) (s : P) (d : ℕ)

theorem address_bits {b : ℕ}
    (hd : ∀ x (σ : Finset (V x)), σ ∈ T.K x → σ.card ≤ b+1) :
    space T lab ≤ 2 ^ ((((encode T lab).size+2).log2 + 1) * (b+1)) :=
  (Nat.pow_le_pow_right (Nat.succ_pos _) (width_le T lab hd)).trans Key.bits

variable {T s d} {t : P} [CharP k 2] {A : Generators (T.chains k d)}
    (R : Representative (simplices k T d) A) (h : Vector ℕ (space T lab))
    (e : s ⋖ t) (i : RealizationCell (T.K s) d)

include e in
/-- A live arrival pays for integer key formation, lookup and a possible insertion. -/
theorem live_charge (hl : (record T lab i t).live = true) :
    ∃ z : Fin (space T lab), (Key.encodeList (imageIds T lab i t)).1 = z.val ∧
      destination lab R h i t = (active lab t R h).get z ∧
      (Key.encodeList (imageIds T lab i t)).2 + (active lab t R h).probes z + 4 ≤
        slot (width (encode T lab)) := by
  rcases (simplices k T d).transition e.le i with hz | ⟨j,he⟩
  · have hn : (record T lab i t).live = false := (Events.update_zero k T lab e i).mpr hz
    simp [hn] at hl
  obtain ⟨ha,hc⟩ := image_id k T lab e i j he
  refine ⟨addr T lab t d j,ha,?_,Nat.add_le_add_right
    (Nat.add_le_add hc (Store.probes_le _ _)) 4⟩
  exact (destination_live lab R h e i j he).trans (active_read lab t R h j).symm

end Cells

end TopComb.TowerStorage
