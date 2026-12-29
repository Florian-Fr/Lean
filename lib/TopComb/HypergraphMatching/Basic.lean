module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic

/-! # Rainbow matchings in finite set families

For arXiv:1107.5544 the colors and the ground set are both finite sets.
An edge of each color is chosen and the chosen edges are pairwise disjoint.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

open Finset

variable {α ι : Type*}

/-- A family of `k`-element subsets of the ground set `V`. -/
def Uniform (V : Finset α) (k : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ e ∈ F, e ⊆ V ∧ #e = k

/-- A rainbow matching covering the colors in `I`. -/
def Rainbow (I : Finset ι) (F : ι → Finset (Finset α)) : Prop :=
  ∃ f : ι → Finset α, (∀ i ∈ I, f i ∈ F i) ∧ (I : Set ι).PairwiseDisjoint f

variable {V : Finset α} {I : Finset ι}
  {F : ι → Finset (Finset α)} {k : ι → ℕ} {f : ι → Finset α}

theorem Rainbow.empty (F : ι → Finset (Finset α)) : Rainbow ∅ F :=
  ⟨fun _ => ∅,by simp,by simp⟩

theorem Uniform.card_le {s : Finset (Finset α)} {r : ℕ} (h : Uniform V r s) :
    #s ≤ (#V).choose r := by
  rw [← card_powersetCard]
  exact card_le_card (fun e he => mem_powersetCard.mpr (h e he))

variable [DecidableEq α]

theorem union_size (hf : ∀ i ∈ I, f i ⊆ V ∧ #(f i) = k i)
    (hd : (I : Set ι).PairwiseDisjoint f) :
    I.biUnion f ⊆ V ∧ #(I.biUnion f) = ∑ i ∈ I, k i := by
  refine ⟨?_,(card_biUnion hd).trans (sum_congr rfl fun i hi => (hf i hi).2)⟩
  intro v hv
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hv
  exact (hf i hi).1 h

variable [DecidableEq ι]

theorem extend {i : ι} {e : Finset α} (_hi : i ∈ I) (he : e ∈ F i)
    (hf : ∀ j ∈ I.erase i, f j ∈ F j)
    (hd : (↑(I.erase i) : Set ι).PairwiseDisjoint f)
    (hd' : Disjoint e ((I.erase i).biUnion f)) : Rainbow I F := by
  refine ⟨fun j => if j = i then e else f j,?_,?_⟩
  · intro j hj
    dsimp
    split
    next h => exact h.symm ▸ he
    next h => exact hf j (mem_erase.mpr ⟨h,hj⟩)
  intro j hj l hl hne
  have h (j : ι) (hj : j ∈ I) (hne : j ≠ i) : Disjoint e (f j) :=
    hd'.mono_right (subset_biUnion_of_mem f (mem_erase.mpr ⟨hne,hj⟩))
  simp only [Function.onFun]
  split <;> split
  · exact (hne (by grind)).elim
  · exact h l hl (by assumption)
  · exact (h j hj (by assumption)).symm
  exact hd (mem_erase.mpr ⟨by assumption,hj⟩) (mem_erase.mpr ⟨by assumption,hl⟩) hne

theorem blocks (I : Finset ι) (V : Finset α) (k : ι → ℕ)
    (hk : ∑ i ∈ I, k i ≤ #V) :
    ∃ f : ι → Finset α, (∀ i ∈ I, f i ⊆ V ∧ #(f i) = k i) ∧
      (I : Set ι).PairwiseDisjoint f := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi] at hk
    obtain ⟨f,hf,hd⟩ := ih (by omega)
    obtain ⟨hs,hc⟩ := union_size hf hd
    obtain ⟨e,he,he'⟩ := exists_subset_card_eq (show k i ≤ #(V \ I.biUnion f) by
      rw [card_sdiff_of_subset hs,hc]
      omega)
    have hr : Rainbow (insert i I) (fun j => V.powersetCard (k j)) := by
      apply extend (f := f) (mem_insert_self i I)
        (mem_powersetCard.mpr ⟨he.trans sdiff_subset,he'⟩)
      · rw [erase_insert hi]
        exact fun j hj => mem_powersetCard.mpr (hf j hj)
      · rwa [erase_insert hi]
      rw [erase_insert hi]
      exact disjoint_sdiff_self_left.mono_left he
    obtain ⟨g,hg,hg'⟩ := hr
    exact ⟨g,fun j hj => mem_powersetCard.mp (hg j hj),hg'⟩

end TopComb.HypergraphMatching
