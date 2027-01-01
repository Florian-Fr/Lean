module

public import TopComb.BigradedAlgorithm.Blocks

/-! # The presentation in reduced diagonal blocks -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

variable [Fintype I] [Fintype J] (P : Boundary K I J)

/-- Graded column transformation and separation of the resulting equal-grade pivots. -/
def preprocess (reduce : Reducer K) :
    {C : Change K P.rel // Separate P.row P.rel (P.mat * C.mat)} := by
  letI := (byGrade P.row).ord
  letI := (byGrade P.rel).ord
  let B : Blocks P.row P.rel P.mat :=
    fun g => reduce (matrixAt P.row P.rel P.mat g)
  exact ⟨B.change, fun _ _ _ hj hl => B.distinct hj.1 hl.1 hj.2 hl.2⟩

variable (C : Change K P.rel)

/-- Presentation after changing the source basis. -/
def adjusted : Boundary K I J where
  row := P.row
  rel := P.rel
  mat := P.mat * C.mat
  graded := P.graded.mul C.graded

variable {P}

omit [Fintype I] in
theorem adjusted_irredundant (hi : NoRedundancy P.mat P.rel) :
    NoRedundancy (adjusted P C).mat P.rel := by
  intro g x hx hz
  change (P.mat * C.mat) *ᵥ x = 0 at hz
  rw [← mulVec_mulVec] at hz
  have h := below_map C.inv_graded (hi (C.graded.mulVec hx) hz)
  rwa [inverse_left C.inj] at h

/-- Source basis change preserves the presented module. -/
def adjustPresentation {V : Persistence K} (pr : P.Presentation V) :
    (adjusted P C).Presentation V where
  proj := pr.proj
  natural h x hx := pr.natural h x hx
  onto := pr.onto
  exact_at g x hx := by
    rw [pr.exact_at g x hx]
    change _ ↔ ∃ y ∈ piece K P.rel g, (P.mat * C.mat) *ᵥ y = x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, C.inv_mem hy, by rw [← mulVec_mulVec, inverse_right C.inj]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, C.graded.mulVec hy, mulVec_mulVec _ _ _⟩

end TopComb.BigradedAlgorithm
