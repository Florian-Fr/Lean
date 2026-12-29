module

public import TopComb.RayCaratheodory.Pivot

@[expose] public section

/-!
# Finite search along a ray

Test completions of the current transversal first. In the absence of
a local solution, take the first allowed move increasing the reciprocal
ray parameter. There can be at most as many steps as transversals.
The enumeration uses exact decisions on real numbers and convex hulls.
-/

namespace TopComb.RayCaratheodory

/-- Bounded search with prescribed finite enumerations and Boolean tests. -/
def follow {σ α : Type} (states : List σ) (answers : List α)
    (stop : σ → α → Bool) (advance : σ → σ → Bool) (T : σ) : ℕ → Option α
  | 0 => none
  | n + 1 =>
    match answers.find? (stop T) with
    | some f => some f
    | none =>
      match states.find? (advance T) with
      | none => none
      | some U => follow states answers stop advance U n

noncomputable section

open Module Finset
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type} {A : ι → Finset E}

variable [Fintype κ] [Fintype ι] {p : E}

/-- A move strictly earlier on the same ray. -/
def Earlier (p : E) (T U : Face A κ) : Prop :=
  Moves T U ∧ Active U p ∧ height T.B p < height U.B p

/-- All full labelled selections. -/
def selections (A : ι → Finset E) := Fintype.piFinset A

/-- All linearly independent transversals with ordered vertices. -/
def faces (A : ι → Finset E) (κ : Type) [Fintype κ] : Finset (Face A κ) :=
  letI := Fintype.ofFinite (Face A κ)
  univ

lemma mem_faces (T : Face A κ) : T ∈ faces A κ := by
  let _ := Fintype.ofFinite (Face A κ)
  exact mem_univ _

/-- Search using local completions and exchanges. The last argument is the step limit. -/
def search (p : E) (T : Face A κ) : ℕ → Option (ι → E) :=
  follow (faces A κ).toList (selections A).toList
    (fun S f => decide (Lands S f)) (fun S U => decide (Earlier p S U)) T

/-- The remaining transversals at or ahead of the current position. -/
def remaining (p : E) (T : Face A κ) :=
  (faces A κ).filter fun U => height T.B p ≤ height U.B p

lemma earlier_decreases {T U : Face A κ} (h : Earlier p T U) :
    #(remaining p U) < #(remaining p T) := by
  apply card_lt_card
  refine ⟨fun V m => mem_filter.mpr ⟨mem_faces _, h.2.2.le.trans (mem_filter.mp m).2⟩, ?_⟩
  intro sub
  exact h.2.2.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨mem_faces T, le_rfl⟩))).2

/-- Termination and correctness of the search in §3.3. -/
theorem search_correct (ne : ∀ i, (A i).Nonempty)
    (count : Fintype.card ι = Fintype.card κ + 1) (hs : HalfSpace A κ) (reg : Regular A κ p)
    (T : Face A κ) (act : Active T p) (n : ℕ) (fuel : #(remaining p T) ≤ n) :
    ∃ f, search p T n = some f ∧ Covers A f := by
  induction n generalizing T with
  | zero =>
    have m : T ∈ remaining p T := mem_filter.mpr ⟨mem_faces _, le_rfl⟩
    exact (Nat.not_lt_zero _ ((card_pos.mpr ⟨_, m⟩).trans_le fuel)).elim
  | succ n ih =>
    rw [search, follow]
    split
    next f h =>
      have step : Lands T f := by simpa using List.find?_some h
      exact ⟨f, rfl, step.1⟩
    next h =>
      split
      next m =>
        exfalso
        rcases pivot ne count hs reg T act with ⟨f, hit⟩ | ⟨U, u⟩
        · have inside : f ∈ selections A := Fintype.mem_piFinset.mpr hit.1.1
          exact List.find?_eq_none.mp h f (mem_toList.mpr inside) (decide_eq_true hit)
        · exact List.find?_eq_none.mp m U (mem_toList.mpr (mem_faces U))
            (decide_eq_true (show Earlier p T U from u))
      next U m =>
        have earlier : Earlier p T U := by simpa using List.find?_some m
        exact ih U earlier.2.1 (Nat.le_of_lt_succ ((earlier_decreases earlier).trans_le fuel))

/-- Theorem 1.4 under the weaker nondegeneracy condition following the statement. -/
theorem half_space [FiniteDimensional ℝ E] (ne : ∀ i, (A i).Nonempty)
    (count : Fintype.card ι = Fintype.card κ + 1) (T : Face A κ) (hs : HalfSpace A κ) :
    ∃ f, Covers A f := by
  obtain ⟨p, reg, act⟩ := regular_direction T
  obtain ⟨f, _, h⟩ := search_correct ne count hs reg T act #(faces A κ)
    (card_le_card (filter_subset _ _))
  exact ⟨f, h⟩

end

end TopComb.RayCaratheodory
