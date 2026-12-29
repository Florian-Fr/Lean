module

public import TopComb.RainbowRado.Rank

/-! # Small edge cuts and the column space of the incidence matrix -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset Matrix

variable {V E : Type*} [DecidableEq V] (u v : E → V)

/-- Signed incidence for edges with tail `u e` and head `v e`. -/
def incidence : Matrix V E ℚ :=
  Matrix.of fun w e =>
    (Pi.single (u e) 1 : V → ℚ) w - (Pi.single (v e) 1 : V → ℚ) w

/-- Changing the orientation may switch either endpoint pair independently. -/
def Orients (a b : E → V) : Prop :=
  ∀ e, (a e = u e ∧ b e = v e) ∨ (a e = v e ∧ b e = u e)

variable [Fintype E]

/-- The edges crossing a vertex bipartition. -/
def cut (s : Finset V) : Finset E :=
  {e | ¬ (u e ∈ s ↔ v e ∈ s)}

/-- Every component is 3-edge-connected, in the edge cut formulation.
Empty cuts between unions of components are allowed. -/
def ThreeEdge : Prop :=
  ∀ s : Finset V, (cut u v s).Nonempty → 3 ≤ #(cut u v s)

theorem cut_orient {a b : E → V} (h : Orients u v a b) (s : Finset V) :
    cut u v s = cut a b s := by
  ext e
  rcases h e with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [cut, ha, hb, iff_comm]

/-- Deleting at most two edges never separates the endpoints of a deleted edge. -/
theorem cuts_iff : ThreeEdge u v ↔ ∀ i j : E, ∀ s : Finset V,
    (∀ e, e ≠ i → e ≠ j → (u e ∈ s ↔ v e ∈ s)) → (u i ∈ s ↔ v i ∈ s) := by
  classical
  constructor
  · intro h i j s hs
    by_contra hn
    have he : cut u v s ⊆ {i, j} := by
      intro e he
      by_contra hm
      simp at hm
      exact (mem_filter.mp he).2 (hs e hm.1 hm.2)
    have h₁ := h s ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    have h₂ := (card_le_card he).trans card_le_two
    omega
  · rintro h s ⟨i, hi⟩
    by_contra! hn
    let t := (cut u v s).erase i
    have ht : #t ≤ 1 := by
      rw [show t = _ from rfl, card_erase_of_mem hi]
      omega
    obtain ⟨j, hj⟩ : ∃ j : E, ∀ e ∈ t, e = j := by
      rcases t.eq_empty_or_nonempty with he | ⟨j, hj⟩
      · exact ⟨i, by simp [he]⟩
      · exact ⟨j, fun e he => card_le_one.mp ht e he _ hj⟩
    apply (mem_filter.mp hi).2
    apply h i j s
    intro e hei hej
    by_contra he
    exact hej (hj e (mem_erase.mpr ⟨hei, mem_filter.mpr ⟨mem_univ _, he⟩⟩))

omit [Fintype E] in
theorem sum_incidence (s : Finset V) (e : E) :
    ∑ w ∈ s, (incidence u v).col e w = 0 ↔ (u e ∈ s ↔ v e ∈ s) := by
  simp [incidence, Pi.single_apply, sum_sub_distrib]
  split_ifs <;> simp_all

omit [Fintype E] in
/-- If an edge column is spanned by the remaining columns, every cut missing
the remaining edges misses that edge as well. -/
theorem cut_of_span {i j : E} (h : (incidence u v).col i ∈ rest (incidence u v) i j)
    (s : Finset V) (hs : ∀ e, e ≠ i → e ≠ j → (u e ∈ s ↔ v e ∈ s)) :
    u i ∈ s ↔ v i ∈ s := by
  apply (sum_incidence u v s i).mp
  suffices ∀ z ∈ rest (incidence u v) i j, ∑ w ∈ s, z w = 0 from this _ h
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨e, rfl⟩ := hz
    exact (sum_incidence u v s e.val).mpr (hs _ e.2.1 e.2.2)
  | zero => simp
  | add _ _ _ _ hx hy => simp [sum_add_distrib, hx, hy]
  | smul _ _ _ hx => simp [← mul_sum, hx]

/-- A cut is obtained by testing vertex differences for membership in the span
of the remaining edge columns. -/
theorem incidence_span [Fintype V] :
    ThreeEdge u v ↔ ∀ i j, (incidence u v).col i ∈ rest (incidence u v) i j := by
  classical
  rw [cuts_iff]
  refine ⟨fun h i j => ?_, fun h i j => cut_of_span u v (h i j)⟩
  let M := rest (incidence u v) i j
  let d (w : V) : V → ℚ := Pi.single w 1
  let s := {w : V | d w - d (v i) ∈ M}.toFinset
  have he (w) : w ∈ s ↔ d w - d (v i) ∈ M := by simp [s]
  change d (u i) - d (v i) ∈ M
  apply (he _).mp
  apply (h i j s ?_).mpr ((he _).mpr (by simp))
  intro e hei hej
  rw [he, he]
  have hm : d (u e) - d (v e) ∈ M := mem_rest (incidence u v) i j hei hej
  constructor
  · intro hu
    simpa [sub_sub_sub_cancel_left] using M.sub_mem hu hm
  · intro hv
    simpa using M.add_mem hm hv

end TopComb.RainbowRado
