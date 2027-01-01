module

public import TopComb.BigradedAlgorithm.Redundant

/-! # Simultaneous grade blocks for cancellation -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

variable [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
  (a : I → Grade) (b : J → Grade) (M : Matrix I J K)

/-- Labels of a single homogeneous block. -/
abbrev AtGrade (a : I → Grade) (g : Grade) := {i // a i = g}

/-- Diagonal block at the indicated grade. -/
abbrev matrixAt (g : Grade) : Matrix (AtGrade a g) (AtGrade b g) K :=
  M.submatrix Subtype.val Subtype.val

/-- One ordered reduction per nonempty diagonal block. -/
abbrev Blocks := ∀ g, Reduction (M.submatrix
  (Subtype.val : AtGrade a g → I) (Subtype.val : AtGrade b g → J))

namespace Blocks

omit [Fintype I]

variable {a b M} (B : Blocks a b M)

/-- Assemble the diagonal change of basis without mixing different grades. -/
def assembly : Matrix J J K :=
  Matrix.of fun k j => if h : b k = b j then (B (b j)).V ⟨k, h⟩ ⟨j, rfl⟩ else 0

theorem apply_same {g : Grade} {j k : J} (hj : b j = g) (hk : b k = g) :
    assembly B k j = (B g).V ⟨k, hk⟩ ⟨j, hj⟩ := by
  subst g
  simp [assembly, hk]

theorem apply_other {j k : J} (h : b k ≠ b j) : assembly B k j = 0 := by
  simp [assembly, h]

theorem assembly_pivot (j : J) : Pivot (assembly B) j j := by
  constructor
  · rw [apply_same B rfl rfl, (B _).diag]
    exact one_ne_zero
  intro i hi
  by_cases he : b i = b j
  · rw [apply_same B rfl he]
    exact (B _).upper _ _ hi
  exact apply_other B he

/-- Graded change for the relation module. -/
def change : Change K b where
  mat := assembly B
  graded _ _ hi := apply_other B (fun he => hi he.le)
  inj := mulVec_injective_iff_isUnit.mpr (triangular_unit (assembly_pivot B))

theorem block_eq {g : Grade} (i : AtGrade a g) (j : AtGrade b g) :
    (M * assembly B) i.val j.val =
      (matrixAt a b M g * (B g).V) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun k => b k = g)]
  have hh : ∑ k : {k // ¬ b k = g}, M i.val k.val * assembly B k.val j.val = 0 := by
    apply sum_eq_zero
    intro k _
    rw [apply_other B (fun he => k.2 (he.trans j.2)), mul_zero]
  rw [hh, add_zero]
  apply sum_congr rfl
  intro k _
  rw [apply_same B j.2 k.2]
  rfl

theorem distinct {i : I} {j l : J} (hj : Pivot (M * assembly B) i j)
    (hl : Pivot (M * assembly B) i l) (hij : a i = b j) (hil : a i = b l) : j = l := by
  have aux (m : AtGrade b (a i)) (hp : Pivot (M * assembly B) i m.val) :
      Pivot (matrixAt a b M (a i) * (B (a i)).V)
        (⟨i, rfl⟩ : AtGrade a (a i)) m := by
    constructor
    · rw [← block_eq]; exact hp.1
    intro k hk
    rw [← block_eq]
    exact hp.2 _ hk
  exact congrArg Subtype.val ((B (a i)).reduced _ _ _
    (aux ⟨j, hij.symm⟩ hj) (aux ⟨l, hil.symm⟩ hl))

end Blocks

end TopComb.BigradedAlgorithm
