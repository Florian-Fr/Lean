module

public import TopComb.RelativePersistence.Filtration

/-!
# Relative cycle and boundary bases from the first U-match

Row labels are in order of entry into the subcomplex, column labels in order of entry into
the ambient complex. A column of the source basis enters the cycle space when it is present
and its boundary lies in the subcomplex. A column of the target basis enters the boundary
space when it lies in the subcomplex or becomes an absolute boundary.
-/

@[expose] public section

noncomputable section

open Finsupp Set Submodule
open scoped Classical

namespace TopComb.RelativePersistence

variable {K ι τ : Type*} [Field K] [LinearOrder τ]

/-- The orders and factors of Equation (5) of arXiv:2602.03163. Indices are cell labels,
so changing the order does not change the represented chains. -/
structure FirstStage (X : Pair K ι τ) where
  /-- The order of cells by entry into the subcomplex. -/
  rows : Enumeration X.G
  /-- The order of cells by entry into the ambient complex. -/
  cols : Enumeration X.F
  /-- The first factorization, of the differential. -/
  U : UMatch rows.pos cols.pos X.D

/-- Lines 4–7 of Algorithm 1 of arXiv:2602.03163. Cells outside the final subcomplex may
be put in ambient filtration order at the end of the row enumeration. -/
theorem exists_firstStage [Finite ι] (X : Pair K ι τ) :
    ∃ R : FirstStage X, ∀ i j, X.G i = ⊤ → X.G j = ⊤ →
      R.rows.pos i ≤ R.rows.pos j → X.F i ≤ X.F j := by
  obtain ⟨rows, hrows⟩ := exists_enumeration X.G X.F
  let cols := enumerate X.F
  obtain ⟨U, _⟩ := exists_umatch X.D rows.inj cols.inj
  exact ⟨⟨rows, cols, U⟩, fun i j hi hj ↦ hrows i j (hi.trans hj.symm)⟩

namespace FirstStage

variable {X : Pair K ι τ} (R : FirstStage X)

/-- The cycle entry time of the source column, Equation (6) of arXiv:2602.03163. -/
def birth (j : ι) : WithTop τ :=
  if h : ∃ i, R.U.pivot i j then max (X.F j) (X.G h.choose) else X.F j

/-- The boundary entry time of the target column, Equation (10) of arXiv:2602.03163. -/
def death (i : ι) : WithTop τ :=
  if h : ∃ j, R.U.pivot i j then min (X.G i) (X.F h.choose) else X.G i

theorem birth_of_pivot {i j : ι} (h : R.U.pivot i j) :
    R.birth j = max (X.F j) (X.G i) := by
  have hex : ∃ a, R.U.pivot a j := ⟨i, h⟩
  rw [birth, dite_eq_left hex, R.U.matching.col hex.choose_spec h]

theorem birth_of_zero {j : ι} (h : ∀ i, ¬R.U.pivot i j) : R.birth j = X.F j := by
  rw [birth, dite_eq_right (not_exists.mpr h)]

theorem death_of_pivot {i j : ι} (h : R.U.pivot i j) :
    R.death i = min (X.G i) (X.F j) := by
  have hex : ∃ a, R.U.pivot i a := ⟨j, h⟩
  rw [death, dite_eq_left hex, R.U.matching.row hex.choose_spec h]

theorem death_of_zero {i : ι} (h : ∀ j, ¬R.U.pivot i j) : R.death i = X.G i := by
  rw [death, dite_eq_right (not_exists.mpr h)]

theorem birth_le_iff (j : ι) (t : WithTop τ) :
    R.birth j ≤ t ↔ X.F j ≤ t ∧ ∀ i, R.U.pivot i j → X.G i ≤ t := by
  by_cases h : ∃ i, R.U.pivot i j
  · obtain ⟨i, hi⟩ := h
    rw [R.birth_of_pivot hi, max_le_iff]
    exact and_congr_right fun _ ↦ ⟨fun hg a ha ↦ (R.U.matching.col hi ha) ▸ hg,
      fun hall ↦ hall i hi⟩
  · rw [R.birth_of_zero (not_exists.mp h)]
    exact ⟨fun hf ↦ ⟨hf, fun i hi ↦ (h ⟨i, hi⟩).elim⟩, And.left⟩

theorem death_le_iff (i : ι) (t : WithTop τ) :
    R.death i ≤ t ↔ X.G i ≤ t ∨ ∃ j, X.F j ≤ t ∧ R.U.pivot i j := by
  by_cases h : ∃ j, R.U.pivot i j
  · obtain ⟨j, hj⟩ := h
    rw [R.death_of_pivot hj, min_le_iff]
    exact or_congr_right ⟨fun hf ↦ ⟨j, hf, hj⟩,
      fun ⟨a, ha, hp⟩ ↦ (R.U.matching.row hp hj) ▸ ha⟩
  · rw [R.death_of_zero (not_exists.mp h)]
    exact ⟨Or.inl, fun hg ↦ hg.elim id fun ⟨j, _, hj⟩ ↦ (h ⟨j, hj⟩).elim⟩

variable [Finite ι]

/-- Theorem 6 of arXiv:2602.03163. The columns of `S` of birth at most `t` form a basis
of the relative cycle space. They form an initial segment in any order by birth. -/
theorem cycles_eq (t : WithTop τ) :
    X.cycles t = columns R.U.S {j | R.birth j ≤ t} := by
  have he : {j | R.birth j ≤ t} =
      {j | X.F j ≤ t} ∩ {j | ∀ i, R.U.pivot i j → i ∈ {i | X.G i ≤ t}} :=
    Set.ext fun j ↦ R.birth_le_iff j t
  rw [Pair.cycles, chains, chains, R.U.preimage (R.rows.initial t), he, columns, columns,
    supported_inter, map_inf _ R.U.S.injective, R.U.source.map_supported (R.cols.initial t)]

/-- Theorem 7 of arXiv:2602.03163. The columns of `T` of death at most `t` form a basis
of the relative boundary space. They form an initial segment in any order by death. -/
theorem boundaries_eq (t : WithTop τ) :
    X.boundaries t = columns R.U.T {i | R.death i ≤ t} := by
  have he : {i | R.death i ≤ t} =
      {i | X.G i ≤ t} ∪ {i | ∃ j ∈ {j | X.F j ≤ t}, R.U.pivot i j} :=
    Set.ext fun i ↦ R.death_le_iff i t
  rw [Pair.boundaries, chains, chains, R.U.image (R.cols.initial t), he, columns, columns,
    supported_union, Submodule.map_sup, R.U.target.map_supported (R.rows.initial t)]

theorem source_mem_cycles (j : ι) (t : WithTop τ) :
    R.U.S (single j 1) ∈ X.cycles t ↔ R.birth j ≤ t := by
  rw [R.cycles_eq, mem_columns]
  rfl

theorem target_mem_boundaries (i : ι) (t : WithTop τ) :
    R.U.T (single i 1) ∈ X.boundaries t ↔ R.death i ≤ t := by
  rw [R.boundaries_eq, mem_columns]
  rfl

/-- Theorem 12 of arXiv:2602.03163. The maximum in Equation (6), or just the ambient
birth for a zero column, is the first time the source column is a relative cycle. -/
theorem birth_isLeast (j : ι) :
    IsLeast {t | R.U.S (single j 1) ∈ X.cycles t} (R.birth j) :=
  ⟨(R.source_mem_cycles _ _).mpr le_rfl, fun t ht ↦ (R.source_mem_cycles j t).mp ht⟩

/-- Theorem 13 of arXiv:2602.03163. The minimum in Equation (10), or just the subcomplex
birth for a zero row, is the first time the target column is a relative boundary. -/
theorem death_isLeast (i : ι) :
    IsLeast {t | R.U.T (single i 1) ∈ X.boundaries t} (R.death i) :=
  ⟨(R.target_mem_boundaries _ _).mpr le_rfl, fun t ht ↦ (R.target_mem_boundaries i t).mp ht⟩

end FirstStage

end TopComb.RelativePersistence
