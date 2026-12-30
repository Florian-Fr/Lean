module

public import TopComb.RelativePersistence.FirstStage

/-!
# Simultaneous bases from the second U-match

The second matrix expresses the cycle basis in the boundary basis. Both bases are ordered
by their entry times. Its matching is a permutation, so the resulting target basis admits
two orders, one compatible with each filtration.
-/

@[expose] public section

noncomputable section

open Finsupp Set

namespace TopComb.RelativePersistence

variable {K ι τ : Type*} [Field K] [LinearOrder τ]

/-- The data computed by lines 4–10 of Algorithm 1 of arXiv:2602.03163. The enumerations
order the columns of `T` and `S` to obtain `A` and `B`. The map of the second factorization
is `A⁻¹ B`, with the columns labelled by cells. -/
structure Reduction (X : Pair K ι τ) where
  /-- The first factorization with its orders on cells. -/
  first : FirstStage X
  /-- The order of target columns by relative boundary time. -/
  beta : Enumeration first.death
  /-- The order of source columns by relative cycle time. -/
  gamma : Enumeration first.birth
  /-- The factorization of the map from cycle to boundary coordinates. -/
  second : UMatch beta.pos gamma.pos (first.U.T.symm.toLinearMap ∘ₗ first.U.S.toLinearMap)

variable [Finite ι]

/-- The two reductions of Algorithm 1 of arXiv:2602.03163 exist for every finite pair.
The order on cells that enter the subcomplex at the extension time follows line 5. -/
theorem exists_reduction (X : Pair K ι τ) :
    ∃ R : Reduction X, ∀ i j, X.G i = ⊤ → X.G j = ⊤ →
      R.first.rows.pos i ≤ R.first.rows.pos j → X.F i ≤ X.F j := by
  obtain ⟨first, hfirst⟩ := exists_firstStage X
  let beta := enumerate first.death
  let gamma := enumerate first.birth
  obtain ⟨second, _⟩ := exists_umatch (first.U.T.symm.toLinearMap ∘ₗ first.U.S.toLinearMap)
    beta.inj gamma.inj
  exact ⟨⟨first, beta, gamma, second⟩, hfirst⟩

namespace Reduction

variable {X : Pair K ι τ} (R : Reduction X)

/-- The permutation of nonzero entries in the second matching matrix. -/
def perm : Equiv.Perm ι :=
  (R.second.exists_perm (R.first.U.T.symm.injective.comp R.first.U.S.injective)).exists.choose

theorem pivot_perm (j : ι) : R.second.pivot (R.perm j) j :=
  (R.second.exists_perm
    (R.first.U.T.symm.injective.comp R.first.U.S.injective)).exists.choose_spec j

theorem pivot_iff (i j : ι) : R.second.pivot i j ↔ R.perm j = i :=
  ⟨fun h ↦ R.second.matching.col (R.pivot_perm j) h, fun h ↦ h ▸ R.pivot_perm j⟩

/-- The product `A T̃`, viewed as a linear equivalence. -/
def joint : (ι →₀ K) ≃ₗ[K] (ι →₀ K) := R.second.T.trans R.first.U.T

/-- The birth of a column of `A T̃`, read from the matched cycle index. -/
def birth (i : ι) : WithTop τ := R.first.birth (R.perm.symm i)

/-- The death of a column of `A T̃`, read from the boundary index. -/
def death (i : ι) : WithTop τ := R.first.death i

/-- Theorem 8 of arXiv:2602.03163. The relative boundary spaces are initial spans
of the columns of `A T̃` ordered by boundary entry. -/
theorem boundaries_eq (t : WithTop τ) :
    X.boundaries t = columns R.joint {i | R.death i ≤ t} := by
  exact (R.first.boundaries_eq t).trans
    (columns_trans R.first.U.T R.second.target (R.beta.initial t)).symm

/-- Theorem 9 of arXiv:2602.03163. The relative cycle spaces are initial spans of the
columns of `A T̃` ordered by the permutation of the second matching. -/
theorem cycles_eq (t : WithTop τ) :
    X.cycles t = columns R.joint {i | R.birth i ≤ t} := by
  have he : {i | ∃ j ∈ {j | R.first.birth j ≤ t}, R.second.pivot i j} =
      {i | R.birth i ≤ t} := by
    ext i
    constructor
    · rintro ⟨j, hj, hp⟩
      rw [← (R.pivot_iff i j).mp hp]
      simpa [birth] using hj
    · intro hi
      exact ⟨R.perm.symm i, hi, (R.pivot_iff _ _).mpr (R.perm.apply_symm_apply _)⟩
  have hc := (UMatch.compatible R.first.U.T R.first.U.S.toLinearMap R.second
    (R.beta.initial t) (R.gamma.initial t)).2
  rw [he] at hc
  exact (R.first.cycles_eq t).trans hc

omit [Finite ι] in
theorem boundaries_initial (t : WithTop τ) :
    IsInitial R.beta.pos {i | R.death i ≤ t} :=
  R.beta.initial t

theorem cycles_initial (t : WithTop τ) :
    IsInitial (R.gamma.pos ∘ R.perm.symm) {i | R.birth i ≤ t} :=
  fun _ hi _ hj ↦ (R.gamma.ordered hj).trans hi

/-- Theorem 10 of arXiv:2602.03163. The target column and the corresponding product
column have identical boundary entry times. -/
theorem boundary_time (i : ι) (t : WithTop τ) :
    R.joint (single i 1) ∈ X.boundaries t ↔ R.first.U.T (single i 1) ∈ X.boundaries t := by
  rw [R.first.target_mem_boundaries, R.boundaries_eq, mem_columns]
  rfl

/-- Theorem 11 of arXiv:2602.03163. The product column at row `π j` and the source
column at `j` have identical cycle entry times. -/
theorem cycle_time (j : ι) (t : WithTop τ) :
    R.joint (single (R.perm j) 1) ∈ X.cycles t ↔ R.first.U.S (single j 1) ∈ X.cycles t := by
  rw [R.first.source_mem_cycles, R.cycles_eq, mem_columns]
  simp [birth]

theorem birth_isLeast (i : ι) :
    IsLeast {t | R.joint (single i 1) ∈ X.cycles t} (R.birth i) := by
  have he : ∀ t, R.joint (single i 1) ∈ X.cycles t ↔ R.birth i ≤ t := by
    intro t
    rw [R.cycles_eq, mem_columns]
    rfl
  exact ⟨(he _).mpr le_rfl, fun t ht ↦ (he t).mp ht⟩

theorem death_isLeast (i : ι) :
    IsLeast {t | R.joint (single i 1) ∈ X.boundaries t} (R.death i) := by
  have he : ∀ t, R.joint (single i 1) ∈ X.boundaries t ↔ R.death i ≤ t := by
    intro t
    rw [R.boundaries_eq, mem_columns]
    rfl
  exact ⟨(he _).mpr le_rfl, fun t ht ↦ (he t).mp ht⟩

theorem birth_le_death (i : ι) : R.birth i ≤ R.death i :=
  (R.birth_isLeast i).2 (X.boundaries_le_cycles _ (R.death_isLeast i).1)

/-- The product columns give a common basis for the two filtrations of subspaces. -/
theorem adapted : X.quotient.Adapted R.joint R.birth R.death :=
  ⟨fun t ↦ R.cycles_eq t, fun t ↦ R.boundaries_eq t⟩

end Reduction

end TopComb.RelativePersistence
