module

public import TopComb.Hocolim.ArrowPicture
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# Homotopy colimits over graphs

An arrow picture in which no two arrows are composed is a graph; its nerve has no simplices of
dimension two or more. The homotopy colimit of a diagram `D` over a graph is obtained from the
disjoint union of the spaces `D(a)` by gluing in the mapping cylinder of the map `D(α)` for every
arrow `α`: it is described by the maps `graphVertex a : D(a) → hocolim D` and
`graphCylinder α : [0, 1] × D(a) → hocolim D` for `α : a → b`, and by the universal property
`graphDesc`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 15.2.1.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Topology Convexity TopComb.TrispDiagram TopComb.GluingData

open scoped unitInterval

namespace TopComb.ArrowPicture

/-- An arrow picture is a **graph** if no two arrows are composed. -/
class IsGraph (A : ArrowPicture.{u}) : Prop where
  /-- No two arrows are composed. -/
  comp_eq_none : ∀ {a b c : A.Obj} (α : A.Hom a b) (β : A.Hom b c), A.comp α β = none

variable {A : ArrowPicture.{u}}

/-- The nerve of a graph has no simplices of dimension two or more. -/
theorem isEmpty_chain [A.IsGraph] (n : ℕ) : IsEmpty (A.Chain (n + 2)) := ⟨fun c => by
  have h := c.comp 0 1 2 (by simp) (by
    rw [Fin.lt_def, Fin.val_one, Fin.val_two]; decide)
  rw [IsGraph.comp_eq_none] at h
  exact Option.some_ne_none _ h.symm⟩

namespace Diagram

variable (D : A.Diagram TopCat.{u})

/-- The map of the space at an object to the homotopy colimit. -/
def graphVertex (a : A.Obj) : C(D.obj a, hocolim D.toTrisp) :=
  ⟨fun x => hocolimPoint D.toTrisp (vertexOf a) (.single 0) x,
    (continuous_hocolimPoint D.toTrisp (vertexOf a)).comp
      (continuous_const.prodMk continuous_id)⟩

/-- The map of the cylinder of an arrow to the homotopy colimit. -/
def graphCylinder {a b : A.Obj} (α : A.Hom a b) : C(I × D.obj a, hocolim D.toTrisp) :=
  ⟨fun p => hocolimPoint D.toTrisp (n := 1) (arrowChain α) (StdSimplex.homeomorphI.symm p.1) p.2,
    (continuous_hocolimPoint D.toTrisp (n := 1) (arrowChain α)).comp
      ((StdSimplex.homeomorphI.symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem hocolimPoint_zero (c : A.Chain 0) (t : StdSimplex ℝ (Fin 1)) (x : D.obj (c.obj 0)) :
    hocolimPoint D.toTrisp (n := 0) c t x = D.graphVertex (c.obj 0) x := by
  obtain ⟨a, rfl⟩ := vertexEquiv.surjective c
  obtain rfl : t = .single 0 := Subsingleton.elim _ _
  rfl

theorem exists_eq_arrowChain (c : A.Chain 1) : ∃ (a b : A.Obj) (α : A.Hom a b), arrowChain α = c :=
  ⟨_, _, _, arrowChain_hom c⟩

theorem hocolimPoint_one (c : A.Chain 1) (t : StdSimplex ℝ (Fin 2)) (x : D.obj (c.obj 0)) :
    hocolimPoint D.toTrisp (n := 1) c t x =
      D.graphCylinder (c.hom 0 1 Fin.zero_lt_one) (StdSimplex.homeomorphI t, x) := by
  obtain ⟨a, b, α, rfl⟩ := exists_eq_arrowChain c
  exact congrArg (fun t => hocolimPoint D.toTrisp (n := 1) (arrowChain α) t x)
    (StdSimplex.homeomorphI.symm_apply_apply t).symm

/-- The cylinder of `α : a → b` is glued to `D(a)` at `0` by the identity. -/
@[simp]
theorem graphCylinder_zero {a b : A.Obj} (α : A.Hom a b) (x : D.obj a) :
    D.graphCylinder α (0, x) = D.graphVertex a x := by
  have h := hocolimPoint_coface_succ D.toTrisp (n := 0) 0 (arrowChain α) (.single 0) x
  rw [StdSimplex.map_single] at h
  refine (congrArg (fun t => hocolimPoint D.toTrisp (n := 1) (arrowChain α) t x)
    StdSimplex.homeomorphI_symm_zero).trans (h.symm.trans ?_)
  exact hocolimPoint_zero D _ _ _

/-- The cylinder of `α : a → b` is glued to `D(b)` at `1` by the map `D(α)`. -/
@[simp]
theorem graphCylinder_one {a b : A.Obj} (α : A.Hom a b) (x : D.obj a) :
    D.graphCylinder α (1, x) = D.graphVertex b (D.map α x) := by
  have h := hocolimPoint_coface_zero D.toTrisp (n := 0) (arrowChain α) (.single 0) x
  rw [StdSimplex.map_single] at h
  refine (congrArg (fun t => hocolimPoint D.toTrisp (n := 1) (arrowChain α) t x)
    StdSimplex.homeomorphI_symm_one).trans (h.symm.trans ?_)
  refine (hocolimPoint_zero D _ _ _).trans ?_
  refine congrArg (D.graphVertex b) ?_
  exact ConcreteCategory.congr_hom (D.edgeMap_edge (arrowChain α) Fin.zero_lt_one rfl
    (vertex_coface_zero (S := A.nerve) (n := 0) (arrowChain α)).symm) x

section Graph

variable [A.IsGraph] {D}

/-- Every point of the homotopy colimit over a graph lies in one of the spaces or on one of the
cylinders. -/
@[elab_as_elim]
theorem graph_ind {P : hocolim D.toTrisp → Prop} (hv : ∀ a x, P (D.graphVertex a x))
    (hc : ∀ {a b : A.Obj} (α : A.Hom a b) (t : I) (x : D.obj a), P (D.graphCylinder α (t, x)))
    (z : hocolim D.toTrisp) : P z := by
  obtain ⟨n, s, t, x, rfl⟩ := exists_hocolimPoint D.toTrisp z
  match n, s with
  | 0, s => exact (congrArg P (hocolimPoint_zero D s t x)).mpr (hv _ _)
  | 1, s => exact (congrArg P (hocolimPoint_one D s t x)).mpr (hc _ _ _)
  | n + 2, s => exact ((isEmpty_chain (A := A) n).false s).elim

theorem homeomorphI_face_one (i : Fin 1) :
    StdSimplex.homeomorphI ((StdSimplex.single (0 : Fin 1)).map i.succ.succAbove) = 0 := by
  obtain rfl := Fin.eq_zero i
  exact (congrArg StdSimplex.homeomorphI (StdSimplex.map_single _ _)).trans
    StdSimplex.homeomorphI_single_zero

theorem homeomorphI_face_zero :
    StdSimplex.homeomorphI ((StdSimplex.single (0 : Fin 1)).map (Fin.succAbove 0)) = 1 :=
  (congrArg StdSimplex.homeomorphI (StdSimplex.map_single _ _)).trans
    StdSimplex.homeomorphI_single_one

variable (D) in
/-- Maps of the spaces `D(a)` and of the cylinders `[0, 1] × D(a)` of all arrows `α : a → b` to a
space `Z` that agree at the ends of the cylinders. -/
structure GraphCocone (Z : Type*) [TopologicalSpace Z] where
  /-- The map of the space at an object. -/
  vertex : ∀ a, C(D.obj a, Z)
  /-- The map of the cylinder of an arrow. -/
  cylinder : ∀ {a b : A.Obj}, A.Hom a b → C(I × D.obj a, Z)
  /-- The maps agree at the beginning of a cylinder. -/
  cylinder_zero : ∀ {a b : A.Obj} (α : A.Hom a b) (x : D.obj a), cylinder α (0, x) = vertex a x
  /-- The maps agree at the end of a cylinder. -/
  cylinder_one : ∀ {a b : A.Obj} (α : A.Hom a b) (x : D.obj a),
    cylinder α (1, x) = vertex b (D.map α x)

variable {Z : Type*} [TopologicalSpace Z]

/-- **The universal property of the homotopy colimit over a graph.** -/
def graphDesc (c : D.GraphCocone Z) : C(hocolim D.toTrisp, Z) :=
  hocolimDesc (D := D.toTrisp)
    (fun {n} (s : A.Chain n) => match n, s with
      | 0, s => (c.vertex (s.obj 0)).comp ContinuousMap.snd
      | 1, s => (c.cylinder (s.hom 0 1 Fin.zero_lt_one)).comp
          (.prodMap ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩ (.id _))
      | n + 2, s => ((isEmpty_chain (A := A) n).false s).elim)
    (fun {n} i (s : A.Chain (n + 1)) t x => by
      match n, s with
      | 0, s =>
        obtain rfl : t = .single 0 := Subsingleton.elim _ _
        refine Eq.trans ?_ (congrArg (fun u => c.cylinder (s.hom 0 1 Fin.zero_lt_one) (u, x))
          (homeomorphI_face_one i)).symm
        exact (c.cylinder_zero (s.hom 0 1 Fin.zero_lt_one) x).symm
      | n + 1, s => exact ((isEmpty_chain (A := A) n).false s).elim)
    (fun {n} (s : A.Chain (n + 1)) t x => by
      match n, s with
      | 0, s =>
        obtain rfl : t = .single 0 := Subsingleton.elim _ _
        refine Eq.trans ?_ (congrArg (fun u => c.cylinder (s.hom 0 1 Fin.zero_lt_one) (u, x))
          homeomorphI_face_zero).symm
        refine Eq.trans ?_ (c.cylinder_one (s.hom 0 1 Fin.zero_lt_one) x).symm
        exact congrArg (c.vertex (s.obj 1))
          (ConcreteCategory.congr_hom (D.edgeMap_edge s Fin.zero_lt_one
          rfl (vertex_coface_zero (S := A.nerve) (n := 0) s).symm) x)
      | n + 1, s => exact ((isEmpty_chain (A := A) n).false s).elim)

@[simp]
theorem graphDesc_vertex (c : D.GraphCocone Z) (a : A.Obj) (x : D.obj a) :
    graphDesc c (D.graphVertex a x) = c.vertex a x :=
  hocolimDesc_hocolimPoint (D := D.toTrisp) _ _ _ (n := 0) (vertexOf a) _ x

@[simp]
theorem graphDesc_cylinder (c : D.GraphCocone Z) {a b : A.Obj} (α : A.Hom a b) (p : I × D.obj a) :
    graphDesc c (D.graphCylinder α p) = c.cylinder α p :=
  (hocolimDesc_hocolimPoint (D := D.toTrisp) _ _ _ (n := 1) (arrowChain α) _ p.2).trans
    (congrArg (fun t => c.cylinder α (t, p.2)) (StdSimplex.homeomorphI.apply_symm_apply p.1))

end Graph

/-! ### The projections -/

@[simp]
theorem fiberProjection_graphVertex (a : A.Obj) (x : D.obj a) :
    fiberProjection D.toTrisp (D.graphVertex a x) = colimι D.toTrisp (vertexOf a) x :=
  fiberProjection_hocolimPoint D.toTrisp (n := 0) (vertexOf a) _ x

/-- The fiber projection collapses the segments of the cylinders to points. -/
@[simp]
theorem fiberProjection_graphCylinder {a b : A.Obj} (α : A.Hom a b) (p : I × D.obj a) :
    fiberProjection D.toTrisp (D.graphCylinder α p) = colimι D.toTrisp (vertexOf a) p.2 :=
  fiberProjection_hocolimPoint D.toTrisp (n := 1) (arrowChain α) _ p.2

theorem baseProjection_graphVertex (a : A.Obj) (x : D.obj a) :
    baseProjection D.toTrisp (D.graphVertex a x) =
      GluingData.point (S := A.nerve) (vertexOf a) (.single 0) :=
  baseProjection_hocolimPoint D.toTrisp (n := 0) (vertexOf a) _ x

/-- The base projection is the projection of the cylinder of an arrow to the edge of the arrow. -/
theorem baseProjection_graphCylinder {a b : A.Obj} (α : A.Hom a b) (p : I × D.obj a) :
    baseProjection D.toTrisp (D.graphCylinder α p) =
      GluingData.point (S := A.nerve) (n := 1) (arrowChain α)
        (StdSimplex.homeomorphI.symm p.1) :=
  baseProjection_hocolimPoint D.toTrisp (n := 1) (arrowChain α) _ p.2

end Diagram

end TopComb.ArrowPicture
