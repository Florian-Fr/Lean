module

public import TopComb.ForestResolution.Spanning

/-!
# Solving on the selected columns

A forest supports a solution for every right hand side in the image
of the incidence map. The solution is a left inverse on the forest,
so correcting a chord gives the corresponding fundamental cycle.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}
open TopComb.TowerBases

namespace Forest

variable {B : Grading Y} {p : Y ⟶ X} (F : Forest B p)
variable {s t : P} {i : B.Labels}

theorem coordinates (s : P) :
    ∃ g : X.obj s →ₗ[k] (F.tree s →₀ k), ∀ i : F.tree s,
      g (column B p s i.val) = Finsupp.single i 1 := by
  have hi : LinearIndependent k (fun j : F.tree s => column B p s j.val) := F.indep s
  obtain ⟨g,hg⟩ := hi.repr.exists_extend
  refine ⟨g,fun i => ?_⟩
  let x : Submodule.span k (Set.range fun j : F.tree s => column B p s j.val) :=
    ⟨column B p s i.val, Submodule.subset_span ⟨i,rfl⟩⟩
  exact (LinearMap.congr_fun hg x).trans (hi.repr_eq_single i x rfl)

/-- Linear solver, defined on all vectors and used on the incidence image. -/
def solve (s : P) : X.obj s →ₗ[k] Y.obj s :=
  (Finsupp.linearCombination k (fun i : F.tree s => unit B s i.val)).comp
    (F.coordinates s).choose

theorem solve_column (hi : i ∈ F.tree s) :
    F.solve s (column B p s i) = unit B s i := by
  have h := (F.coordinates s).choose_spec ⟨i,hi⟩
  rw [solve, LinearMap.comp_apply, h, Finsupp.linearCombination_single, one_smul]

theorem supported (s : P) (x : X.obj s) :
    F.solve s x ∈ Submodule.span k (unit B s '' F.tree s) := by
  rw [Set.image_eq_range, ← Finsupp.range_linearCombination]
  exact ⟨(F.coordinates s).choose x,rfl⟩

theorem solved [Finite P] (s : P) (x : X.obj s) (hx : x ∈ LinearMap.range (p.app s).hom) :
    (p.app s).hom (F.solve s x) = x := by
  refine LinearMap.eqOn_span (f := (p.app s).hom ∘ₗ F.solve s) (g := LinearMap.id)
    ?_ (F.full s hx)
  rintro _ ⟨i,hi,rfl⟩
  rw [LinearMap.comp_apply,F.solve_column hi]
  rfl

/-- Subtract the forest solution with the same boundary. -/
def project (s : P) : Y.obj s →ₗ[k] Y.obj s :=
  LinearMap.id - F.solve s ∘ₗ (p.app s).hom

theorem project_eq (s : P) (x : Y.obj s) :
    F.project s x = x - F.solve s ((p.app s).hom x) := rfl

theorem project_mem [Finite P] (s : P) (x : Y.obj s) :
    F.project s x ∈ LinearMap.ker (p.app s).hom := by
  rw [LinearMap.mem_ker,project_eq,map_sub,F.solved s _ ⟨x,rfl⟩,sub_self]

theorem project_tree (hi : i ∈ F.tree s) : F.project s (unit B s i) = 0 :=
  sub_eq_zero.mpr (F.solve_column hi).symm

theorem project_fixed (x : Y.obj s) (hx : x ∈ LinearMap.ker (p.app s).hom) :
    F.project s x = x := by
  rw [project_eq,LinearMap.mem_ker.mp hx,map_zero,sub_zero]

/-- The fundamental cycle associated with a discarded active edge. -/
def cycle [Finite P] (s : P) (i : F.chords s) : (ker p).obj s :=
  ⟨F.project s (unit B s i), F.project_mem s _⟩

end Forest

end TopComb.ForestResolution
