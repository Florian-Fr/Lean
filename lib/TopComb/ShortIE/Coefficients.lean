module

public import TopComb.ShortIE.Best
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Inclusion-exclusion by successive cancellation

For Theorem 1.1 of arXiv:1207.2591 a subset passes if, at each
stage, its remaining elements are contained in a remaining region
or there are no elements left. In a fixed region, toggling an
element of the first block that hits the region preserves this test.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset

/-- The linear equations for an IE-vector (Lemma 2.1 of arXiv:1207.2591).
The empty coordinate is set to zero. -/
def Valid {ι : Type*} (V : Finset (Finset ι)) (w : Finset ι → ℝ) :=
  w ∅ = 0 ∧ ∀ A ∈ V, ∑ T ∈ A.powerset, w T = 1

variable {n : ℕ} {V : Diagram n} {A T : Finset (Fin n)}

/-- The test at a single stage. -/
def inside (V : Diagram n) (T : Finset (Fin n)) : Bool :=
  decide (T = ∅ ∨ ∃ A ∈ V, T ⊆ A)

/-- Test a candidate intersection against the list of blocks. -/
def keep : Diagram n → List (Finset (Fin n)) → Finset (Fin n) → Bool
  | W, [], S => inside W S
  | W, H :: L, S => inside W S && keep (rest W H) L (S \ H)

theorem keep_empty (V : Diagram n) (L : List (Finset (Fin n))) : keep V L ∅ = true := by
  induction L generalizing V with
  | nil => simp [keep,inside]
  | cons H L ih => simp [keep,inside,ih]

theorem inside_of (ha : A ∈ V) (ht : T ⊆ A) : inside V T = true :=
  decide_eq_true (.inr ⟨A,ha,ht⟩)

theorem size_inside (h : inside V T = true) : #T ≤ V.sup card := by
  simp only [inside,decide_eq_true_eq] at h
  rcases h with rfl|⟨A,ha,ht⟩
  · simp
  exact (card_le_card ht).trans (le_sup ha)

theorem size_keep {L : List (Finset (Fin n))} (h : keep V L T = true) :
    #T ≤ score V L := by
  induction L generalizing V T with
  | nil => exact size_inside h
  | cons H L ih =>
    rw [keep,Bool.and_eq_true] at h
    have hh : #(T ∩ H) ≤ charge V H := by
      have ht := h.1
      simp only [inside,decide_eq_true_eq] at ht
      rcases ht with rfl|⟨A,ha,hsub⟩
      · simp
      exact (card_le_card (inter_subset_inter hsub Subset.rfl)).trans
        (le_sup (f := fun S => #(S ∩ H)) ha)
    rw [score,← card_sdiff_add_card_inter T H,add_comm]
    exact Nat.add_le_add hh (ih h.2)

theorem toggle (L : List (Finset (Fin n))) (ha : A ∈ V) (hn : A.Nonempty) :
    ∃ x ∈ A, ∀ T ⊆ A, keep V L (insert x T) = keep V L T := by
  induction L generalizing V with
  | nil =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,fun T ht => (inside_of ha (insert_subset hx ht)).trans (inside_of ha ht).symm⟩
  | cons H L ih =>
    by_cases hd : Disjoint A H
    · obtain ⟨x,hx,he⟩ := ih (show A ∈ rest V H from mem_filter.mpr ⟨ha,hd⟩)
      refine ⟨x,hx,fun T ht => ?_⟩
      rw [keep,keep,inside_of ha ht,inside_of ha (insert_subset hx ht),
        (hd.mono_left ht).sdiff_eq_left,(hd.mono_left (insert_subset hx ht)).sdiff_eq_left,he T ht]
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hd
    refine ⟨x,hx,fun T ht => ?_⟩
    rw [keep,keep,inside_of ha ht,inside_of ha (insert_subset hx ht),insert_sdiff_of_mem _ hy]

/-- Signed coefficient before removing the empty term. -/
def sign (V : Diagram n) (L : List (Finset (Fin n))) (T : Finset (Fin n)) : ℤ :=
  if keep V L T then (-1)^#T else 0

theorem cancel (L : List (Finset (Fin n))) (ha : A ∈ V) (hn : A.Nonempty) :
    ∑ T ∈ A.powerset, sign V L T = 0 := by
  obtain ⟨x,hx,he⟩ := toggle L ha hn
  rw [← insert_erase hx,sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  apply sum_eq_zero
  intro T ht
  have hs := mem_powerset.mp ht
  have hnx : x ∉ T := fun h => notMem_erase _ _ (hs h)
  simp only [sign,he T (hs.trans (erase_subset _ _)),card_insert_of_notMem hnx,pow_succ]
  split <;> simp

/-- The integer IE-vector computed by the degree-minimizing schedule. -/
def coeff (V : Diagram n) (T : Finset (Fin n)) : ℤ :=
  (if T = ∅ then 1 else 0) - sign V (best V n) T

theorem coeff_empty (V : Diagram n) : coeff V ∅ = 0 := by simp [coeff,sign,keep_empty]

theorem coeff_valid (hn : ∀ A ∈ V, A.Nonempty) :
    Valid V (fun T => (coeff V T : ℝ)) := by
  refine ⟨by simp [coeff_empty],?_⟩
  intro A ha
  have he : ∑ T ∈ A.powerset, coeff V T = 1 := by
    unfold coeff
    rw [sum_sub_distrib,cancel _ ha (hn A ha)]
    simp
  simpa using congrArg (fun z : ℤ => (z : ℝ)) he

end TopComb.ShortIE
