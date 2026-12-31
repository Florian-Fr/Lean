import RandomThresholds.TopologyTinyBranch

/-! Arbitrary genuine cellular projection induces an actual typed
word morphism and evaluates to the actual projected edge word. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F W D H : Type*} {X : TriComplex V E F} {Y : TriComplex W D H}

namespace CellMap
variable (g : X.CellMap Y)

theorem start_comm (d : Dart E) : Y.start (g.dart d) = g.vertex (X.start d) := g.endpoint_comm _ _
theorem finish_comm (d : Dart E) : Y.finish (g.dart d) = g.vertex (X.finish d) := g.endpoint_comm _ _

theorem mapWalk {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    Y.Walk (g.vertex a) (g.vertex b) (w.map g.dart) := by
  induction h with
  | nil => exact .nil _
  | cons d h ih =>
    have hf := g.finish_comm d
    have hs := g.start_comm d
    rw [← hf] at ih
    rw [← hs]
    exact .cons _ ih

def dartClass (d : Dart E) : Y.WordClass (g.vertex (X.start d)) (g.vertex (X.finish d)) :=
  WordClass.mk (g.mapWalk (Walk.single d))

theorem evalMapped_eq {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    X.evalMappedWord Y g.vertex g.dartClass w h = WordClass.mk (g.mapWalk h) := by
  induction h with
  | nil => rfl
  | cons d hp ih =>
    rw [X.evalMappedWord_cons Y g.vertex g.dartClass d hp,ih]
    rfl

def toVertexWordMorphism : X.VertexWordMorphism Y g.vertex where
  dart := g.dartClass
  spur d := by
    rw [g.evalMapped_eq]
    have h := WordClass.sound (PathRel.spur (X:=Y) (g.dart d))
    have hs := g.start_comm d
    have haux {a : W} (ha : a = Y.start (g.dart d))
        (hw : Y.Walk a a ([d,d.rev].map g.dart)) :
        WordClass.mk hw = WordClass.id a := by
      subst a
      exact h
    exact haux hs.symm _
  triangle f := by
    rw [g.evalMapped_eq]
    have hs : Y.start (Y.boundary (g.face f) 0) = g.vertex (X.start (X.boundary f 0)) := by
      rw [g.boundary_comm]
      exact g.start_comm _
    have hw : (X.faceWord f).map g.dart = Y.faceWord (g.face f) := by
      simp only [faceWord,List.map_cons,List.map_nil]
      exact congrArg₂ List.cons (g.boundary_comm f 0).symm
        (congrArg₂ List.cons (g.boundary_comm f 1).symm
          (congrArg₂ List.cons (g.boundary_comm f 2).symm rfl))
    have haux (a : W) (ha : a = Y.start (Y.boundary (g.face f) 0))
        (hp : Y.Walk a a ((X.faceWord f).map g.dart)) : WordClass.mk hp = WordClass.id a := by
      subst a
      have he (w : List (Dart D)) (hw' : w = Y.faceWord (g.face f))
          (hq : Y.Walk _ _ w) : WordClass.mk hq = WordClass.id (Y.start (Y.boundary (g.face f) 0)) := by
        subst w
        exact WordClass.sound (PathRel.triangle (X:=Y) (g.face f))
      exact he _ hw hp
    exact haux _ hs.symm _

end CellMap
end TriComplex
end RandomThresholds
