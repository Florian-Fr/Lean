module

public import TopComb.AcyclicCat.Stack
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Int.Order.Units

/-!
# Examples of acyclic categories

A *labelling* of a poset `P` by a monoid `M` prescribes for `p`, `q` a set of labels in `M`; it is
compatible with products. It defines an acyclic category with the objects of `P`, whose arrows
`p ⟶ q` for `p ≤ q` are the allowed labels. This gives small acyclic categories that are not posets.

## Main definitions and results

* `TopComb.AcyclicCat.Labelling`, `TopComb.AcyclicCat.Labelling.Obj`: labellings and their
  categories.
* `TopComb.AcyclicCat.triangleLabelling`: the category `x ⟶ y ⟶ z` with a second arrow `x ⟶ z` that
  is not the composition.
* `TopComb.AcyclicCat.squareLabelling`: the square `x ⟶ y ⟶ r`, `x ⟶ z ⟶ r` that does not commute.
* `TopComb.AcyclicCat.exists_edges_of_ne`: two parallel arrows between different objects give two
  edges of the nerve with the same vertices, so that the nerve is not a simplicial complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet

universe v u

namespace TopComb.AcyclicCat

/-- Two parallel arrows between different objects of an acyclic category are different nondegenerate
edges of the nerve with the same vertices. -/
theorem exists_edges_of_ne {C : Type u} [Category.{v} C] [IsAcyclicCat C] {x y : C} {f g : x ⟶ y}
    (h : f ≠ g) : ∃ s t : (nerve C) _⦋1⦌, s ∈ (nerve C).nonDegenerate 1 ∧
      t ∈ (nerve C).nonDegenerate 1 ∧ s ≠ t ∧ Set.range s.obj = {x, y} ∧
      Set.range t.obj = {x, y} := by
  have hxy : x ≠ y := by
    rintro rfl
    exact h (Subsingleton.elim _ _)
  have hf (f : x ⟶ y) : ComposableArrows.mk₁ f ∈ (nerve C).nonDegenerate 1 := by
    refine (mem_nonDegenerate_iff_ne _).2 fun i hi => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hxy hi
  have hr (f : x ⟶ y) : Set.range (ComposableArrows.mk₁ f).obj = {x, y} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  exact ⟨.mk₁ f, .mk₁ g, hf f, hf g,
    fun e => h ((Arrow.mk_inj _ _).1 (ComposableArrows.arrowEquiv.symm.injective e)), hr f, hr g⟩

/-- A **labelling** of a poset `P` by a monoid `M`: a set of labels for every pair of elements,
compatible with products, such that only `1` is a label of the pairs `(p, p)`. -/
structure Labelling (P : Type u) [PartialOrder P] (M : Type v) [Monoid M] where
  /-- The labels of a pair. -/
  labels : P → P → Set M
  /-- The label of the identity. -/
  labels_self (p : P) : labels p p = {1}
  /-- Products of labels are labels. -/
  mul_mem {p q r : P} (hpq : p ≤ q) (hqr : q ≤ r) {a b : M} :
    a ∈ labels p q → b ∈ labels q r → a * b ∈ labels p r

namespace Labelling

variable {P : Type u} [PartialOrder P] {M : Type v} [Monoid M]

/-- The objects of the category of a labelling are the elements of the poset. -/
structure Obj (L : Labelling P M) where
  /-- An element of the poset as an object. -/
  of ::
  /-- The underlying element. -/
  elem : P

variable (L : Labelling P M)

/-- The category of a labelling: the arrows `p ⟶ q` are the labels of `(p, q)` if `p ≤ q`. -/
instance : Category.{v} L.Obj where
  Hom p q := {a : M // p.elem ≤ q.elem ∧ a ∈ L.labels p.elem q.elem}
  id p := ⟨1, le_rfl, by simp [L.labels_self]⟩
  comp f g := ⟨f.1 * g.1, f.2.1.trans g.2.1, L.mul_mem f.2.1 g.2.1 f.2.2 g.2.2⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

variable {L}

/-- The arrow given by a label. -/
def homMk {p q : P} (h : p ≤ q) (a : M) (ha : a ∈ L.labels p q) : Obj.of (L := L) p ⟶ Obj.of q :=
  ⟨a, h, ha⟩

theorem homMk_comp {p q r : P} (h : p ≤ q) (h' : q ≤ r) {a b : M} (ha : a ∈ L.labels p q)
    (hb : b ∈ L.labels q r) :
    homMk h a ha ≫ homMk h' b hb = homMk (h.trans h') (a * b) (L.mul_mem h h' ha hb) := rfl

theorem homMk_inj {p q : P} {h : p ≤ q} {a b : M} {ha : a ∈ L.labels p q} {hb : b ∈ L.labels p q} :
    homMk h a ha = homMk h b hb ↔ a = b := Subtype.ext_iff

/-- The category of a labelling is acyclic. -/
instance : IsAcyclicCat L.Obj where
  end_eq_id {x} f := by
    refine Subtype.ext ?_
    have key {a : M} (h : a ∈ L.labels x.elem x.elem) : a = 1 := by rwa [L.labels_self] at h
    exact key f.2.2
  obj_eq {x y} f g := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    exact congrArg Obj.of (le_antisymm f.2.1 g.2.1)

end Labelling

/-- The labelling of `x < y < z` in which only `(x, z)` has two labels: its category consists of
`x ⟶ y ⟶ z` and an arrow `x ⟶ z` that is not the composition. -/
def triangleLabelling : Labelling (Fin 3) ℤˣ where
  labels p q := {a | a = 1 ∨ p = 0 ∧ q = 2}
  labels_self p := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert a p
    decide
  mul_mem {p q r} _ _ {a b} := by
    simp only [Set.mem_ofPred_eq]
    revert p q r a b
    decide

/-- The labelling of the square `x < y, z < r` with the label `1`, except that `z < r` has the other
label and `x < r` has both labels. Its category is the square that does not commute. -/
def squareLabelling : Labelling (Fin 2 × Fin 2) ℤˣ where
  labels p q := {a | a = (if p = (1, 0) ∧ q = (1, 1) then -1 else 1) ∨ p = (0, 0) ∧ q = (1, 1)}
  labels_self p := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert a p
    decide
  mul_mem {p q r} hpq hqr {a b} := by
    simp only [Set.mem_ofPred_eq]
    rintro (rfl | ⟨rfl, rfl⟩) (rfl | ⟨h, rfl⟩)
    · revert p q r
      decide
    · subst h
      exact .inr ⟨le_antisymm hpq (by clear hpq; revert p; decide), rfl⟩
    · exact .inr ⟨rfl, le_antisymm (by clear hqr; revert r; decide) hqr⟩
    · exact .inr ⟨rfl, rfl⟩

/-- In the category of `triangleLabelling`, the composition of the arrows `x ⟶ y ⟶ z` is not the
only arrow `x ⟶ z`. -/
theorem triangleLabelling_ne :
    ∃ (α : Labelling.Obj.of (L := triangleLabelling) 0 ⟶ .of 1)
      (β : Labelling.Obj.of (L := triangleLabelling) 1 ⟶ .of 2)
      (γ : Labelling.Obj.of (L := triangleLabelling) 0 ⟶ .of 2), γ ≠ α ≫ β :=
  ⟨Labelling.homMk (by decide) 1 (.inl rfl), Labelling.homMk (by decide) 1 (.inl rfl),
    Labelling.homMk (by decide) (-1) (.inr ⟨rfl, rfl⟩),
    fun h => absurd (congrArg Subtype.val h) (by decide)⟩

/-- In the category of `squareLabelling`, the two compositions `x ⟶ y ⟶ r` and `x ⟶ z ⟶ r` are
different. -/
theorem squareLabelling_ne :
    ∃ (α : Labelling.Obj.of (L := squareLabelling) (0, 0) ⟶ .of (0, 1))
      (β : Labelling.Obj.of (L := squareLabelling) (0, 1) ⟶ .of (1, 1))
      (γ : Labelling.Obj.of (L := squareLabelling) (0, 0) ⟶ .of (1, 0))
      (τ : Labelling.Obj.of (L := squareLabelling) (1, 0) ⟶ .of (1, 1)), α ≫ β ≠ γ ≫ τ :=
  ⟨Labelling.homMk (by decide) 1 (.inl rfl), Labelling.homMk (by decide) 1 (.inl rfl),
    Labelling.homMk (by decide) 1 (.inl rfl),
    Labelling.homMk (by decide) (-1) (.inl rfl),
    fun h => absurd (congrArg Subtype.val h) (by decide)⟩

/-- The category with two parallel arrows is acyclic. -/
instance : IsAcyclicCat WalkingParallelPair where
  end_eq_id {x} f := by
    change WalkingParallelPairHom x x at f
    cases f
    rfl
  obj_eq {x y} f g := by
    change WalkingParallelPairHom x y at f
    change WalkingParallelPairHom y x at g
    cases f <;> cases g
    rfl

end TopComb.AcyclicCat
