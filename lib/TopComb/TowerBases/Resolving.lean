module

public import TopComb.TowerBases.Edges

/-!
# Minimal resolutions of simplicial chain modules

For a system of partial functions, first take the simplex columns and
then the incidence columns. For the second syzygies a spanning set of
local cycles suffices. Each choice is reduced modulo inherited elements.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

/-- Selecting a basis among local cycles after factoring out earlier ones. -/
theorem reduce_cycles [Finite P] {A : Generators X} {B : Generators (ker A.α)}
    (h : Cover A.α) (h' : Cover B.α)
    (S : ∀ s, Set ((ker (B.α ≫ incl A.α)).obj s))
    (hs : ∀ s, rad (ker (B.α ≫ incl A.α)) s ⊔ Submodule.span k (S s) = ⊤) :
    ∃ D : Generators (ker (B.α ≫ incl A.α)),
      Minimal (X := X) ⟨A, B.G, D.G, B.graded, D.graded, B.α ≫ incl A.α,
        D.α ≫ incl _, Generators.exact_ker A.α B,
        Generators.exact_ker (B.α ≫ incl A.α) D⟩ ∧
      ∀ i, (D.α.app (D.graded.birth i)).hom
        (D.graded.columns.basis (D.graded.birth i) ⟨i,le_rfl⟩) ∈ S (D.graded.birth i) := by
  obtain ⟨C,hC⟩ := select_columns (ker_finite _ B.graded.pointwise) S hs
  refine ⟨C.generators,⟨h.2,?_,?_⟩,?_⟩
  · intro s x hx
    exact h'.2 s (LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hx)))
  · intro s x hx
    exact C.cover.2 s (LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hx)))
  · rintro ⟨s,i⟩
    change (C.aug.app s).hom (C.unit s i) ∈ S s
    rw [C.aug_unit]
    exact hC s i

theorem resolve [Finite P] {A : Generators X} {B : Generators (ker A.α)}
    (h : Cover A.α) (h' : Cover B.α) :
    ∃ R : Resolution X, Minimal R ∧ R.toGenerators = A ∧
      (Incidence A.graded B.graded (B.α ≫ incl A.α) → Incidence R.graded R.rel R.p) := by
  obtain ⟨D,hD,-⟩ := reduce_cycles h h' (fun _ => Set.univ)
    (by intro; rw [Submodule.span_univ, sup_top_eq])
  exact ⟨⟨A,B.G,D.G,B.graded,D.graded,B.α ≫ incl A.α,D.α ≫ incl _,
    Generators.exact_ker A.α B,Generators.exact_ker (B.α ≫ incl A.α) D⟩, hD,rfl,id⟩

/-- Minimality through term two with a graded incidence matrix for the presentation. -/
def Graphic (D : Coordinate X) (R : Resolution X) :=
  Minimal R ∧ Simplicial D R.toGenerators ∧ Incidence R.graded R.rel R.p

theorem graphic [Finite P] (hf : IsPointwiseFinite X) (D : Coordinate X) :
    ∃ R : Resolution X, Graphic D R := by
  obtain ⟨A,hA,hfA⟩ := simplex_cover hf D
  obtain ⟨B,hB,hfB⟩ := relation_cover hfA
  obtain ⟨R,hm,he,hi⟩ := resolve hA hB
  exact ⟨R,hm,he.symm ▸ hfA,hi hfB⟩

/-- Existence of minimal resolutions through the second syzygies without
a simplex basis, as in Proposition 17. -/
theorem minimal_resolution [Finite P] (hf : IsPointwiseFinite X) :
    ∃ R : Resolution X, Minimal R := by
  obtain ⟨C,-⟩ := select_columns hf (fun _ => Set.univ)
    (by intro; rw [Submodule.span_univ, sup_top_eq])
  obtain ⟨D,-⟩ := select_columns (ker_finite C.aug C.grade.pointwise) (fun _ => Set.univ)
    (by intro; rw [Submodule.span_univ, sup_top_eq])
  obtain ⟨R,hm,_⟩ := resolve (A := C.generators) (B := D.generators) C.cover D.cover
  exact ⟨R,hm⟩

end TopComb.TowerBases
