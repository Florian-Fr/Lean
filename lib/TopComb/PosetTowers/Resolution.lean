module

public import TopComb.PosetTowers.Grading

/-!
# Projective resolutions through the second syzygies

For every pointwise finite diagram on a finite poset, lifting a basis in
every grade gives a finite projective module over it. Iterating this
construction resolves the three terms needed in (9) of arXiv:2505.08755.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules
open scoped Classical

universe u

namespace TopComb.PosetTowers

variable {P : Type u} [Preorder P] {k : Type} [Field k]

variable {X Y Z : Diagram P k}

/-- Projective generators and their map onto the given module. -/
structure Generators (X : Diagram P k) where
  /-- Generating module. -/
  G : Diagram P k
  /-- Column grades. -/
  graded : Grading G
  /-- Augmentation. -/
  α : G ⟶ X
  onto : Onto α

/-- The first three projective terms of (9) in arXiv:2505.08755. -/
structure Resolution (X : Diagram P k) extends Generators X where
  /-- Relations. -/
  R : Diagram P k
  /-- Syzygies. -/
  RR : Diagram P k
  /-- Relation grades. -/
  rel : Grading R
  /-- Syzygy grades. -/
  syz : Grading RR
  /-- First differential. -/
  p : R ⟶ G
  /-- Second differential. -/
  q : RR ⟶ R
  first : Exact p α
  second : Exact q p

namespace Generators

variable (A : Generators X)

/-- A projective surjection using all pointwise bases, Proposition 12(1)
of arXiv:2505.08755 for the generating term. -/
def ofFinite [Finite P] (h : IsPointwiseFinite X) : Generators X := by
  let _ := Fintype.ofFinite P
  let I := Σ s : P, Fin (finrank k (X.obj s))
  let b (i : I) := i.1
  let G := barcodeModule k (fun i : I => Set.Ici (b i))
  let E : Grading G := ⟨I, inferInstance, b, barcodeDecomposition k _⟩
  let B (s : P) : Basis (Fin (finrank k (X.obj s))) k (X.obj s) :=
    have := h s
    finBasis k (X.obj s)
  let w (i : I) : X.obj (b i) := B i.1 i.2
  let α := E.extend (Y := X) w
  refine ⟨G, E, α, fun s => LinearMap.range_eq_top.mp ?_⟩
  refine top_unique ?_
  rw [← (B s).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  let i : I := ⟨s, j⟩
  refine ⟨E.columns.basis s ⟨i, le_rfl⟩, ?_⟩
  exact (E.extend_basis (Y := X) w s i le_rfl).trans (structureMap_refl X s _)

/-- Composing a surjection onto the kernel with the inclusion gives exactness. -/
theorem exact_ker (f : Y ⟶ Z) (B : Generators (ker f)) : Exact (B.α ≫ incl f) f := by
  intro s
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ((B.α.app s).hom y).property
  · intro hx
    obtain ⟨y, hy⟩ := B.onto s ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

/-- Extend any initial projective surjection by two terms. -/
def resolve [Finite P] : Resolution X := by
  let B := ofFinite (ker_finite A.α A.graded.pointwise)
  let p := B.α ≫ incl A.α
  let D := ofFinite (ker_finite p B.graded.pointwise)
  exact ⟨A, B.G, D.G, B.graded, D.graded, p, D.α ≫ incl p,
    exact_ker A.α B, exact_ker p D⟩

end Generators

/-- Every pointwise finite module on a finite poset has a partial
projective resolution of the form (9) in arXiv:2505.08755. -/
def Resolution.ofFinite [Finite P] (h : IsPointwiseFinite X) : Resolution X :=
  (Generators.ofFinite h).resolve

end TopComb.PosetTowers
