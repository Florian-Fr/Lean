module

public import TopComb.TowerBases.Leaves

/-!
# Leaf orders and the degree queue

Proposition 56 of Dey–Russold, arXiv:2505.08755. An isolated row
requires no pivot. The queue stores degree-one rows only, so the last
isolated vertex of a tree component is omitted. Removing a column changes
the degrees and queue memberships only at its nonzero rows.
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

universe u

namespace TopComb.TowerBases.Leaf

variable {k : Type} [Field k] {I E V : Type u} [AddCommGroup V] [Module k V]
    (B : Basis I k V) (C : E → V)

/-- A valid order of row and edge pivots on a set of columns. -/
inductive Schedule : Finset E → List (I × E) → Prop
  | nil : Schedule ∅ []
  | step {S : Finset E} {L : List (I × E)} {i : I} {e : E}
      (leaf : incident B C S i = {e}) (tail : Schedule (S.erase e) L) :
      Schedule S ((i,e) :: L)

variable {B C} {i : I} {e : E} {S : Finset E} {L : List (I × E)}

theorem leaf_mem (h : incident B C S i = {e}) : e ∈ S ∧ B.coord i (C e) ≠ 0 :=
  mem_filter.mp (show e ∈ incident B C S i from h.symm ▸ mem_singleton_self e)

theorem Schedule.length (h : Schedule B C S L) : L.length = S.card := by
  induction h with
  | nil => rfl
  | @step S L i e leaf _ ih =>
    have hh := (leaf_mem leaf).1
    have hp : 0 < S.card := card_pos.mpr ⟨_,hh⟩
    rw [List.length_cons,ih,card_erase_of_mem hh]
    omega

theorem Schedule.uses (h : Schedule B C S L) : e ∈ L.map Prod.snd ↔ e ∈ S := by
  induction h with
  | nil => simp
  | step leaf _ ih =>
    have hh := (leaf_mem leaf).1
    simp only [List.map_cons,List.mem_cons,ih,mem_erase]
    grind

theorem Schedule.once (h : Schedule B C S L) : (L.map Prod.snd).Nodup := by
  induction h with
  | nil => simp
  | step leaf tail ih =>
    rw [List.map_cons,List.nodup_cons,tail.uses]
    exact ⟨notMem_erase _ _,ih⟩

variable (B C) [Fintype I]

theorem schedule_exists (hi : LinearIndependent k C) (he : ∀ e, Edge B (C e))
    (S : Finset E) : ∃ L, Schedule B C S L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨_,.nil⟩
    obtain ⟨i,h⟩ := exists_leaf B C hi he S hs
    obtain ⟨e,h⟩ := card_eq_one.mp h
    obtain ⟨L,hL⟩ := ih _ (erase_ssubset (leaf_mem h).1)
    exact ⟨_,.step h hL⟩

/-- The rows available to pop. -/
def queue (S : Finset E) : Finset I :=
  univ.filter fun i => (incident B C S i).card = 1

/-- Only the endpoint rows of the removed edge need to be touched. -/
def refresh (S : Finset E) (e : E) (Q : Finset I) : Finset I :=
  let T := univ.filter fun i => B.coord i (C e) ≠ 0
  (Q \ T) ∪ T.filter (fun i => (incident B C S i).card = 2)

theorem refresh_queue (he : e ∈ S) :
    refresh B C S e (queue B C S) = queue B C (S.erase e) := by
  ext i
  have heq : incident B C (S.erase e) i = (incident B C S i).erase e := by
    ext; simp [incident,and_assoc]
  simp only [refresh,queue,mem_union,mem_sdiff,mem_filter,mem_univ,true_and,heq]
  by_cases hx : B.coord i (C e) = 0
  · have hn : e ∉ incident B C S i := fun hh => (mem_filter.mp hh).2 hx
    rw [erase_eq_of_notMem hn]
    tauto
  have hp : e ∈ incident B C S i := mem_filter.mpr ⟨he,hx⟩
  rw [card_erase_of_mem hp]
  have hcard : (incident B C S i).card - 1 = 1 ↔ (incident B C S i).card = 2 := by omega
  rw [hcard]
  tauto

/-- Queue correctness for every tie-breaking order. -/
theorem pop (h : incident B C S i = {e}) :
    i ∈ queue B C S ∧ refresh B C S e (queue B C S) = queue B C (S.erase e) :=
  ⟨by simp [queue,h],refresh_queue _ _ (leaf_mem h).1⟩

/-- Endpoint incidence visits during elimination. -/
def visits : List (I × E) → ℕ
  | [] => 0
  | (_,e) :: L => weight B (C e) + visits L

theorem visits_le (he : ∀ e, Edge B (C e)) (L : List (I × E)) :
    visits B C L ≤ 2 * L.length := by
  induction L with
  | nil => simp [visits]
  | cons e L ih =>
    have := weight_le B (he e.2)
    rw [visits,List.length_cons]
    omega

end TopComb.TowerBases.Leaf
