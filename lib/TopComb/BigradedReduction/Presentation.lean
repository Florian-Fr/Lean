module

public import TopComb.PersistenceModules.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Bigraded presentations in coefficient coordinates

Following §2.1 of arXiv:2612.05934, a homogeneous matrix acts by the same field matrix
in every grade, restricted to coordinates born by that grade. For a complex concentrated
in two consecutive degrees, homology in the lower degree is the cokernel. Its structure
maps come from inclusions between the spaces of available coordinates.

A presentation of an arbitrary persistence module consists of a compatible family of
surjections with the prescribed kernels. The surjections are extended to ambient coordinate
spaces for convenience. Only their restrictions to the available coordinates enter the laws.
-/

@[expose] public section

noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace TopComb.BigradedReduction

open PersistenceModules

universe u

/-- Bidegrees with the product order. -/
abbrev Grade := ℕ × ℕ

/-- The product order supplies the category structure used by `structureMap`. -/
scoped instance (priority := high) : SmallCategory Grade := Preorder.smallCategory Grade

/-- Two-parameter persistence with the product order on the grades. -/
abbrev Persistence (K : Type u) [Field K] := Grade ⥤ ModuleCat.{u} K

variable {K : Type u} [Field K] {I J L : Type*}

/-- The degree-`g` part of a free module with basis grades `a`. -/
def piece (K : Type u) [Field K] (a : I → Grade) (g : Grade) : Submodule K (I → K) where
  carrier := {x | ∀ i, ¬a i ≤ g → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy i h := by simp [hx i h, hy i h]
  smul_mem' c _ hx i h := by simp [hx i h]

variable {a : I → Grade} {b : J → Grade} {c : L → Grade} {g t : Grade}

theorem piece_mono (h : g ≤ t) : piece K a g ≤ piece K a t :=
  fun _ hx i hi ↦ hx i fun hi' ↦ hi (hi'.trans h)

theorem single_mem (i : I) : Pi.single i (1 : K) ∈ piece K a (a i) := by
  intro j h
  exact Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact h le_rfl) _

/-- The field-coefficient version of the degree condition in equation (4). -/
def Graded (a : I → Grade) (b : J → Grade) (A : Matrix I J K) : Prop :=
  ∀ j, A.col j ∈ piece K a (b j)

theorem Graded.le {A : Matrix I J K} (h : Graded a b A) {i : I} {j : J}
    (hij : A i j ≠ 0) : a i ≤ b j := by
  by_contra hn
  exact hij (h j i hn)

theorem Graded.mulVec [Fintype J] {A : Matrix I J K} (h : Graded a b A)
    {x : J → K} (hx : x ∈ piece K b g) : A *ᵥ x ∈ piece K a g := by
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : b j ≤ g
  · exact mul_eq_zero_of_left (h j i fun h' ↦ hi (h'.trans hj)) _
  · exact mul_eq_zero_of_right _ (hx j hj)

theorem Graded.mul [Fintype J] {A : Matrix I J K} {B : Matrix J L K}
    (h : Graded a b A) (h' : Graded b c B) : Graded a c (A * B) :=
  fun j ↦ h.mulVec (h' j)

/-- A free bigraded boundary with its two lists of basis grades. -/
structure Boundary (K : Type u) [Field K] (I J : Type) where
  /-- Birth grades of the generators. -/
  row : I → Grade
  /-- Birth grades of the relations. -/
  rel : J → Grade
  /-- The field matrix representing the differential. -/
  mat : Matrix I J K
  graded : Graded row rel mat

namespace Boundary

variable {I J : Type} [Fintype J] (P : Boundary K I J)

/-- Minimality in the matrix criterion of §5.3 of arXiv:2612.05934. There are no
equal-grade nonzero entries, and no column can be expressed in terms of the other
columns available at its birth. -/
structure Minimal : Prop where
  strict (i : I) (j : J) : P.row i = P.rel j → P.mat i j = 0
  irredundant (j : J) (x : J → K) :
    x ∈ piece K P.rel (P.rel j) → P.mat *ᵥ x = 0 → x j = 0

/-- The surjection to a persistence module presented by `P`, exact in each grade. -/
structure Presentation (V : Persistence K) where
  /-- Projection onto the module, extended to all coordinates. -/
  proj (g : Grade) : (I → K) →ₗ[K] V.obj g
  natural {g t : Grade} (h : g ≤ t) (x : I → K) :
    x ∈ piece K P.row g → structureMap V h (proj g x) = proj t x
  onto (g : Grade) (v : V.obj g) : ∃ x ∈ piece K P.row g, proj g x = v
  exact_at (g : Grade) (x : I → K) : x ∈ piece K P.row g →
    (proj g x = 0 ↔ ∃ y ∈ piece K P.rel g, P.mat *ᵥ y = x)

/-- Boundaries at grade `g`, as a subspace of the cycles for zero outgoing differential. -/
def imageAt (g : Grade) : Submodule K (piece K P.row g) :=
  (Submodule.map P.mat.mulVecLin (piece K P.rel g)).comap (piece K P.row g).subtype

theorem mem_imageAt (g : Grade) (x : piece K P.row g) :
    x ∈ P.imageAt g ↔ ∃ y ∈ piece K P.rel g, P.mat *ᵥ y = x.val := Iff.rfl

/-- Structure maps on the degreewise quotients. -/
def quotientMap (h : g ≤ t) :
    (piece K P.row g ⧸ P.imageAt g) →ₗ[K] (piece K P.row t ⧸ P.imageAt t) :=
  (P.imageAt g).mapQ (P.imageAt t) (Submodule.inclusion (piece_mono h)) (by
    intro x hx
    obtain ⟨y, hy, he⟩ := (P.mem_imageAt g x).mp hx
    exact ⟨y, piece_mono h hy, he⟩)

/-- Persistent homology in the lower degree of the complex `P` followed by zero. -/
def homology : Persistence K where
  obj g := ModuleCat.of K (piece K P.row g ⧸ P.imageAt g)
  map h := ModuleCat.ofHom (P.quotientMap (leOfHom h))
  map_id g := by
    ext x
    rfl
  map_comp {g t s} h k := by
    ext x
    rfl

/-- Projection of the ambient coefficients onto the available coordinates. -/
def truncate (a : I → Grade) (g : Grade) : (I → K) →ₗ[K] piece K a g where
  toFun x := ⟨fun i ↦ if a i ≤ g then x i else 0, fun i hi ↦ ite_eq_right hi⟩
  map_add' x y := by
    ext i
    by_cases hi : a i ≤ g <;> simp [hi]
  map_smul' c x := by
    ext i
    by_cases hi : a i ≤ g <;> simp [hi]

theorem truncate_eq {a : I → Grade} {x : I → K} (hx : x ∈ piece K a g) :
    truncate a g x = ⟨x, hx⟩ := by
  ext i
  exact ite_eq_left_iff.mpr fun hi ↦ (hx i hi).symm

/-- The boundary itself presents homology, as in equation (2) of arXiv:2612.05934
for zero outgoing differential. -/
def presentation : P.Presentation P.homology where
  proj g := (P.imageAt g).mkQ.comp (truncate P.row g)
  natural {g t} h x hx := by
    change P.quotientMap h ((P.imageAt g).mkQ (truncate P.row g x)) =
      (P.imageAt t).mkQ (truncate P.row t x)
    rw [truncate_eq hx, truncate_eq (piece_mono h hx)]
    rfl
  onto g v := by
    obtain ⟨x, rfl⟩ := (P.imageAt g).mkQ_surjective v
    refine ⟨x.val, x.property, ?_⟩
    exact congrArg (P.imageAt g).mkQ (truncate_eq x.property)
  exact_at g x hx := by
    change (P.imageAt g).mkQ (truncate P.row g x) = 0 ↔ _
    rw [truncate_eq hx]
    exact Submodule.Quotient.mk_eq_zero (P.imageAt g)

end Boundary

end TopComb.BigradedReduction
