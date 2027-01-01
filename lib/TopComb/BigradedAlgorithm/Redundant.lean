module

public import TopComb.BigradedAlgorithm.Stripping

/-! # Deletion of redundant relations by the two pivot orders -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

variable [Fintype I] [Fintype J] [Fintype L] {A : Matrix I J K} {b : J → Grade}

namespace Kernel

omit [Fintype I]

variable (H : Kernel A b L)

/-- The retained relation indices. -/
def keep := keepRow b H.tips.deg H.mat

/-- The graded basis change using the same-grade pivot rows. -/
def shift := targetChange H.tips.graded

theorem separate : Separate b H.tips.deg H.mat :=
  fun _ _ _ h h' => H.tips.left _ _ _ h.1 h'.1

theorem kept_column {j : J} (hj : H.keep j) : H.shift.mat.col j = Pi.single j 1 :=
  complement_kept hj

theorem removed_column {j : J} (hj : ¬ H.keep j) : A *ᵥ H.shift.mat.col j = 0 := by
  obtain ⟨l, hl⟩ := not_not.mp hj
  change A *ᵥ (complement b H.tips.deg H.mat).col j = 0
  rw [complement_pair H.separate hl, ← mulVec_single_one]
  exact H.null _

theorem fixed (x : Subtype H.keep → K) :
    H.shift.mat *ᵥ pad H.keep x = pad H.keep x := by
  calc
    _ = (1 : Matrix J J K) *ᵥ pad H.keep x := by
      funext i
      apply sum_congr rfl
      intro j _
      by_cases hj : H.keep j
      · have he : H.shift.mat i j = (1 : Matrix J J K) i j := by
          have hh := congrFun (H.kept_column hj) i
          simpa [Pi.single_apply, Matrix.one_apply] using hh
        exact congrArg (· * pad H.keep x j) he
      simp [pad, hj]
    _ = _ := one_mulVec _

theorem reconstruct (x : J → K) :
    select A H.keep *ᵥ (fun j => (inverse H.shift.mat *ᵥ x) j.val) = A *ᵥ x := by
  let y := inverse H.shift.mat *ᵥ x
  have he : H.shift.mat *ᵥ y = x := inverse_right H.shift.inj x
  refine Eq.trans ?_ (congrArg A.mulVec he)
  rw [select_apply, ← H.fixed, mulVec_mulVec, mulVec_mulVec]
  funext i
  apply sum_congr rfl
  intro j _
  by_cases hj : H.keep j
  · rw [pad, dite_eq_left hj]
  have hz : (A * H.shift.mat) i j = 0 := congrFun (H.removed_column hj) i
  simp [hz]

/-- Theorem 11(ii), no grade-wise relation on the retained set has a
unit coefficient at its own grade. -/
theorem irredundant :
    NoRedundancy (select A H.keep) (b ∘ Subtype.val) := by
  intro g x hx hz
  refine below_iff.mpr ⟨hx, ?_⟩
  intro j hj
  change b j.val = g at hj
  subst g
  rw [select_apply] at hz
  have hy := H.coordinates (pad_mem hx) hz
  have he := stripped_sum_zero H.tips.graded H.separate j.2 hy
  unfold stripped at he
  change ((inverse H.shift.mat * H.mat) *ᵥ _) j.val = 0 at he
  rw [← mulVec_mulVec, H.right _ hz] at he
  have hi : inverse H.shift.mat *ᵥ pad H.keep x = pad H.keep x :=
    H.shift.inj ((inverse_right H.shift.inj _).trans (H.fixed x).symm)
  rwa [hi, pad_val] at he

end Kernel

namespace FirstStage

variable {P : Boundary K I J} (H : Kernel P.mat P.rel L)

/-- The presentation after deleting redundant relations. -/
def matrix : Boundary K I (Subtype H.keep) where
  row := P.row
  rel := P.rel ∘ Subtype.val
  mat := select P.mat H.keep
  graded j := P.graded j.val

/-- Retained columns give the same image at every grade. -/
def presentation {V : Persistence K} (pr : P.Presentation V) :
    (matrix H).Presentation V where
  proj := pr.proj
  natural h x hx := pr.natural h x hx
  onto := pr.onto
  exact_at g x hx := by
    rw [pr.exact_at g x hx]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, unpad_mem (H.shift.inv_mem hy), H.reconstruct y⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, pad_mem hy, (select_apply _ _ _).symm⟩

end FirstStage

end TopComb.BigradedAlgorithm
