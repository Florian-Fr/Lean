module

public import TopComb.BigradedAlgorithm.Cancellation
public import TopComb.BigradedAlgorithm.PivotPairs
public import TopComb.PresentationReduction.Algorithm

/-! # Assembly of a minimal presentation and its three free terms -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

open CategoryTheory

/-- Concrete instance of the ordered reduction at every size. -/
def algorithm (K : Type u) [Field K] : Reducer K :=
  fun {_ _} _ _ _ _ => PresentationReduction.reduce

/-- The three free terms, differentials and augmentation, indexed by finite
sets of at most `n` labels. -/
structure Solution (V : Persistence K) (n : ℕ) where
  /-- Basis of the target. -/
  rows : Type
  /-- Basis of the relations. -/
  cols : Type
  /-- Basis of the second syzygies. -/
  syz : Type
  /-- Finite target basis. -/
  [fr : Fintype rows]
  /-- Finite relation basis. -/
  [fc : Fintype cols]
  /-- Finite syzygy basis. -/
  [fs : Fintype syz]
  /-- First differential. -/
  out : Boundary K rows cols
  /-- Graded augmentation to the given module. -/
  aug : out.Presentation V
  minimal : out.Minimal
  /-- Second differential with coordinate recovery. -/
  higher : Kernel out.mat out.rel syz
  size₀ : Fintype.card rows ≤ n
  size₁ : Fintype.card cols ≤ n
  size₂ : Fintype.card syz ≤ n

attribute [instance] Solution.fr Solution.fc Solution.fs

namespace Solution

variable {n : ℕ} {V : Persistence K} (D : Solution V n)

/-- The list of births in each homological degree, including repetitions. -/
def births : ℕ → Multiset Grade
  | 0 => univ.val.map D.out.row
  | 1 => univ.val.map D.out.rel
  | 2 => univ.val.map D.higher.tips.deg
  | _ => 0

/-- Betti table stored by the three finite grade lists. -/
def betti (i : ℕ) (g : Grade) := (D.births i).count g

theorem betti_spec (g : Grade) :
    D.betti 0 g = (univ.filter fun i => D.out.row i = g).card ∧
    D.betti 1 g = (univ.filter fun j => D.out.rel j = g).card ∧
    D.betti 2 g = (univ.filter fun l => D.higher.tips.deg l = g).card ∧
    ∀ i ≥ 3, D.betti i g = 0 := by
  have hz : ∀ i ≥ 3, D.betti i g = 0 := by
    intro i hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]; simp [betti, births]
  refine ⟨?_, ?_, ?_, hz⟩ <;>
    simp only [betti, births, Multiset.count_map, Finset.card_def, Finset.filter_val,
      eq_comm (a := g)]

theorem higher_strict (j : D.cols) (l : D.syz)
    (he : D.out.rel j = D.higher.tips.deg l) : D.higher.mat j l = 0 := by
  have hz : D.out.mat *ᵥ D.higher.mat.col l = 0 := by
    rw [← mulVec_single_one]; exact D.higher.null _
  exact D.minimal.irredundant j _ (he.symm ▸ D.higher.tips.graded l) hz

theorem exact (g : Grade) (x : D.cols → K) :
    (x ∈ piece K D.out.rel g ∧ D.out.mat *ᵥ x = 0) ↔
      ∃! y, y ∈ piece K D.higher.tips.deg g ∧ D.higher.mat *ᵥ y = x :=
  D.higher.graded_basis g x

theorem cokernel : Nonempty (D.out.homology ≅ V) := ⟨D.aug.iso⟩

end Solution

variable [Fintype I] [Fintype J] [Fintype L] {n : ℕ}

/-- Algorithm 4 applied to any presentation, followed by one kernel call on
the minimized matrix. -/
def minimize {V : Persistence K} (P : Boundary K I J) (pr : P.Presentation V)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) : Solution V n := by
  let H := (kernel (algorithm K) P.mat P.rel).2
  let R := FirstStage.matrix H
  let C := preprocess R (algorithm K)
  let D := adjusted R C.val
  have hs : Separate D.row D.rel D.mat := C.property
  let Q := Cancellation.trim D
  have hk : Fintype.card (Subtype (Cancellation.cols D)) ≤ n :=
    (Fintype.card_subtype_le _).trans ((Fintype.card_subtype_le H.keep).trans hj)
  exact {
    rows := Subtype (Cancellation.rows D)
    cols := Subtype (Cancellation.cols D)
    syz := Subtype (kernel (algorithm K) Q.mat Q.rel).1
    out := Q
    aug := Cancellation.quotient D hs (Cancellation.fullPresentation D
      (adjustPresentation C.val (FirstStage.presentation H pr)))
    minimal := Cancellation.minimal D hs (adjusted_irredundant C.val H.irredundant)
    higher := (kernel (algorithm K) Q.mat Q.rel).2
    size₀ := (Fintype.card_subtype_le _).trans hi
    size₁ := hk
    size₂ := (Fintype.card_subtype_le _).trans hk
  }

/-- Minimal free presentation, minimal resolution and Betti table for the
homology of two arbitrary composable free bigraded differentials. -/
def solve (A : Matrix I J K) (P : Boundary K J L) (chain : A * P.mat = 0)
    (hj : Fintype.card J ≤ n) (hl : Fintype.card L ≤ n) :
    Solution (homology A P) n := by
  let H := (kernel (algorithm K) A P.row).2
  exact minimize (homPres A P chain H) (presentation A P chain H)
    ((Fintype.card_subtype_le _).trans hj) hl

end TopComb.BigradedAlgorithm
