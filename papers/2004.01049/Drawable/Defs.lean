module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Drawing with unit disks

The plane, disk neighborhoods, drawing stages, local drawability, and encircling of
arXiv:2004.01049, Sections 1 and 3.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Drawable

/-- The Euclidean plane used in arXiv:2004.01049. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- A point with the indicated Cartesian coordinates. -/
def pt (x y : ℝ) : P := !₂[x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

/-- The union of a family of disks with centers in `A`. -/
def neighborhood (B : P → Set P) (A : Set P) : Set P := ⋃ a ∈ A, B a

@[simp] theorem mem_neighborhood {B : P → Set P} {A : Set P} {x : P} :
    x ∈ neighborhood B A ↔ ∃ a ∈ A, x ∈ B a := by
  simp [neighborhood]

@[simp] theorem neighborhood_empty (B : P → Set P) : neighborhood B ∅ = ∅ := by
  simp [neighborhood]

/-- The open unit neighborhood of Section 1 of arXiv:2004.01049. -/
def N (A : Set P) : Set P := neighborhood (fun a => ball a 1) A

/-- The union of closed unit disks of Section 1 of arXiv:2004.01049. -/
def Nle (A : Set P) : Set P := neighborhood (fun a => closedBall a 1) A

@[simp] theorem mem_N {A : Set P} {x : P} :
    x ∈ N A ↔ ∃ a ∈ A, dist x a < 1 := by
  simp [N, mem_ball]

@[simp] theorem mem_Nle {A : Set P} {x : P} :
    x ∈ Nle A ↔ ∃ a ∈ A, dist x a ≤ 1 := by
  simp [Nle, mem_closedBall]

@[simp] theorem N_empty : N ∅ = ∅ := neighborhood_empty _
@[simp] theorem Nle_empty : Nle ∅ = ∅ := neighborhood_empty _

@[simp] theorem N_univ : N univ = univ := by
  ext x
  simp only [mem_N, mem_univ, true_and, iff_true]
  exact ⟨x, by simp⟩

@[simp] theorem Nle_univ : Nle univ = univ := by
  ext x
  simp only [mem_Nle, mem_univ, true_and, iff_true]
  exact ⟨x, by simp⟩

/-- Alternating painting and erasing, starting with an empty canvas. Stroke `w k`
is the paper's stroke numbered `k + 1`. -/
def stageWith (op : Set P → Set P) (w : ℕ → Set P) : ℕ → Set P
  | 0 => ∅
  | n + 1 => if Even n then stageWith op w n ∪ op (w n)
      else stageWith op w n \ op (w n)

@[simp] theorem stageWith_zero (op : Set P → Set P) (w : ℕ → Set P) :
    stageWith op w 0 = ∅ := rfl

@[simp] theorem stageWith_one (op : Set P → Set P) (w : ℕ → Set P) :
    stageWith op w 1 = op (w 0) := by
  simp [stageWith]

/-- The stages for open unit disks. -/
abbrev stage := stageWith N

/-- The stages for closed unit disks. -/
abbrev stageLe := stageWith Nle

/-- A finite nonempty sequence of alternating drawing and erasing operations. -/
def DrawableWith (op : Set P → Set P) (D : Set P) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ w : ℕ → Set P, stageWith op w n = D

set_option linter.dupNamespace false in
/-- Drawability with open unit disks, as in Section 1 of arXiv:2004.01049. -/
abbrev Drawable := DrawableWith N

/-- Drawability with closed unit disks, as in Section 1 of arXiv:2004.01049. -/
abbrev DrawableLe := DrawableWith Nle

/-- Agreement with a drawable set on a neighborhood of every point. -/
def LocallyDrawableWith (op : Set P → Set P) (A : Set P) : Prop :=
  ∀ x : P, ∃ U ∈ 𝓝 x, ∃ D, DrawableWith op D ∧ U ∩ A = U ∩ D

abbrev LocallyDrawable := LocallyDrawableWith N
abbrev LocallyDrawableLe := LocallyDrawableWith Nle

/-- The observation of Section 1 of arXiv:2004.01049 that drawability implies local drawability. -/
theorem DrawableWith.locally {op : Set P → Set P} {A : Set P} (hA : DrawableWith op A) :
    LocallyDrawableWith op A := fun _ => ⟨univ, Filter.univ_mem, A, hA, rfl⟩

/-- Definition 3.2 of arXiv:2004.01049, for an arbitrary family of disks. -/
def EncirclesWith (B : P → Set P) (S T : Set P) : Prop :=
  ∀ c, Disjoint (B c) S → Disjoint (B c) T

abbrev Encircles := EncirclesWith (fun c => ball c 1)
abbrev EncirclesLe := EncirclesWith (fun c => closedBall c 1)

/-- Every point of one finite collection has the opposite color to every point of the other. -/
def Opposite (A : Set P) (S T : Finset P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, (x ∈ A ↔ y ∉ A)

end Drawable
