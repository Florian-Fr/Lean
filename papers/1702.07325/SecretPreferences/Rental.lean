module

public import SecretPreferences.Basic
public import SecretPreferences.ClosedCover
public import TopComb.FairDivision.Demand
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

-- The paper uses the set-valued coordinate model of the standard simplex.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

/-!
# Rental preferences and free rooms

Closed, nonempty demand with the miserly boundary condition forces every
free room to be acceptable. A cyclic permutation then converts that boundary
condition into the support condition for the secretive matching theorem.
-/

noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace SecretPreferences

export TopComb.FairDivision (
  exists_finRotate_exit
  exists_pos_coordinate
  exists_pos_rotate_zero
  exists_perm_of_secretive
)

/-- Every free room is acceptable under nonempty closed miserly demand.
The result includes price vectors with several free rooms. The proof is
`TopComb.FairDivision.free_mem_demand` in the shared library. -/
theorem free_mem_demand {m : ℕ}
    (D : (Fin (m + 1) → ℝ) → Set (Fin (m + 1)))
    (hne : ∀ p ∈ stdSimplex ℝ (Fin (m + 1)), (D p).Nonempty)
    (hclosed : ∀ j, IsClosed {p | p ∈ stdSimplex ℝ (Fin (m + 1)) ∧ j ∈ D p})
    (hmiserly : ∀ p ∈ stdSimplex ℝ (Fin (m + 1)), ∀ j, p j = 0 →
      ∀ k ∈ D p, p k = 0)
    {p : Fin (m + 1) → ℝ} (hp : p ∈ stdSimplex ℝ (Fin (m + 1)))
    {j : Fin (m + 1)} (hpj : p j = 0) : j ∈ D p :=
  TopComb.FairDivision.free_mem_demand D hne hclosed hmiserly hp hpj

/-- The secretive-roommate theorem: prices can be chosen before learning the
last roommate's demand, and every room that roommate could choose can be removed. -/
theorem secretive_roommate {m : ℕ}
    (D : Fin m → (Fin (m + 1) → ℝ) → Set (Fin (m + 1)))
    (hne : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) → (D i p).Nonempty)
    (hclosed : ∀ i j,
      IsClosed {p | p ∈ stdSimplex ℝ (Fin (m + 1)) ∧ j ∈ D i p})
    (hmiserly : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) →
      ∀ j, p j = 0 → ∀ k ∈ D i p, p k = 0) :
    ∃ p ∈ stdSimplex ℝ (Fin (m + 1)), ∀ j₀ : Fin (m + 1),
      ∃ σ : Fin m ≃ {j // j ≠ j₀}, ∀ i, (σ i : Fin (m + 1)) ∈ D i p := by
  let C : Fin m → Fin (m + 1) → Set (Fin (m + 1) → ℝ) :=
    fun i j => {p | p ∈ stdSimplex ℝ (Fin (m + 1)) ∧ j ∈ D i p}
  have hadm : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) →
      ∃ j, p ∈ C i j ∧ 0 < p ((finRotate (m + 1)).symm j) := by
    intro i p hp
    by_cases hz : ∃ j, p j = 0
    · obtain ⟨k, hk, hzero⟩ := exists_pos_rotate_zero (by have := i.isLt; omega) hp hz
      refine ⟨finRotate (m + 1) k, ⟨hp, ?_⟩, by simpa using hk⟩
      exact free_mem_demand (D i) (hne i) (hclosed i) (hmiserly i) hp hzero
    · obtain ⟨j, hj⟩ := hne i p hp
      refine ⟨j, ⟨hp, hj⟩, lt_of_le_of_ne (hp.1 _) ?_⟩
      exact fun h => hz ⟨_, h.symm⟩
  obtain ⟨p, hp, hσ⟩ := closed_cover_matching m (finRotate (m + 1)) C hclosed hadm
  refine ⟨p, hp, fun j₀ => ?_⟩
  obtain ⟨σ, hσ⟩ := hσ j₀
  exact ⟨σ, fun i => (hσ i).2⟩

/-- Su's rental harmony conclusion follows by letting the final roommate
choose a demanded room at the prices supplied by the secretive theorem. -/
theorem rental_harmony {m : ℕ}
    (D : Fin (m + 1) → (Fin (m + 1) → ℝ) → Set (Fin (m + 1)))
    (hne : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) → (D i p).Nonempty)
    (hclosed : ∀ i j,
      IsClosed {p | p ∈ stdSimplex ℝ (Fin (m + 1)) ∧ j ∈ D i p})
    (hmiserly : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) →
      ∀ j, p j = 0 → ∀ k ∈ D i p, p k = 0) :
    ∃ p ∈ stdSimplex ℝ (Fin (m + 1)),
      ∃ τ : Equiv.Perm (Fin (m + 1)), ∀ i, τ i ∈ D i p := by
  obtain ⟨p, hp, hsecret⟩ := secretive_roommate (fun i => D i.castSucc)
    (fun i => hne i.castSucc) (fun i => hclosed i.castSucc)
    (fun i => hmiserly i.castSucc)
  exact ⟨p, hp, exists_perm_of_secretive (fun i => D i p) (hne _ p hp) hsecret⟩

/-- Relabelling coordinates preserves the normalized price simplex. -/
theorem mem_stdSimplex_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {p : κ → ℝ} :
    (fun i => p (e i)) ∈ stdSimplex ℝ ι ↔ p ∈ stdSimplex ℝ κ := by
  constructor
  · intro hp
    refine ⟨fun j => ?_, ?_⟩
    · simpa using hp.1 (e.symm j)
    · simpa only [Equiv.sum_comp] using hp.2
  · intro hp
    exact ⟨fun i => hp.1 (e i), (e.sum_comp p).trans hp.2⟩

/-- Su's closed-demand rental theorem for any finite nonempty set of rooms
and roommates, derived from the secretive theorem above by relabelling. -/
theorem exists_prices_perm_mem_demand {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : ι → (ι → ℝ) → Set ι)
    (hne : ∀ i p, p ∈ stdSimplex ℝ ι → (D i p).Nonempty)
    (hclosed : ∀ i j, IsClosed {p | p ∈ stdSimplex ℝ ι ∧ j ∈ D i p})
    (hmiserly : ∀ i p, p ∈ stdSimplex ℝ ι →
      ∀ j, p j = 0 → ∀ k ∈ D i p, p k = 0) :
    ∃ p ∈ stdSimplex ℝ ι, ∃ τ : Equiv.Perm ι, ∀ i, τ i ∈ D i p := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : ι ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  let F : (Fin (m + 1) → ℝ) → ι → ℝ := fun p i => p (e i)
  have hF : Continuous F := by fun_prop
  let D' : Fin (m + 1) → (Fin (m + 1) → ℝ) → Set (Fin (m + 1)) :=
    fun i p => {j | e.symm j ∈ D (e.symm i) (F p)}
  have hne' : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) → (D' i p).Nonempty := by
    intro i p hp
    obtain ⟨j, hj⟩ := hne (e.symm i) (F p) ((mem_stdSimplex_comp_equiv e).mpr hp)
    exact ⟨e j, by simpa [D'] using hj⟩
  have hclosed' : ∀ i j,
      IsClosed {p | p ∈ stdSimplex ℝ (Fin (m + 1)) ∧ j ∈ D' i p} := by
    intro i j
    simpa [D', F, mem_stdSimplex_comp_equiv] using
      (hclosed (e.symm i) (e.symm j)).preimage hF
  have hmiserly' : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) →
      ∀ j, p j = 0 → ∀ k ∈ D' i p, p k = 0 := by
    intro i p hp j hpj k hk
    have hzero : F p (e.symm j) = 0 := by simpa [F] using hpj
    have := hmiserly (e.symm i) (F p) ((mem_stdSimplex_comp_equiv e).mpr hp)
      (e.symm j) hzero (e.symm k) hk
    simpa [F] using this
  obtain ⟨p, hp, τ, hτ⟩ := rental_harmony D' hne' hclosed' hmiserly'
  refine ⟨F p, (mem_stdSimplex_comp_equiv e).mpr hp, e.trans (τ.trans e.symm), ?_⟩
  intro i
  simpa [D'] using hτ (e i)

end SecretPreferences
