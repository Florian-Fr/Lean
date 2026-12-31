import RandomThresholds.TopologyMorphism

/-! Genuine cellular maps preserving oriented dart and face incidences,
but permitting a reversal of the chosen orientation of each edge. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F D H : Type*} (X : TriComplex V E F) (Y : TriComplex V D H)

structure SignedCellMap where
  dart : Dart E → Dart D
  face : F → H
  start : ∀ d, Y.start (dart d) = X.start d
  finish : ∀ d, Y.finish (dart d) = X.finish d
  rev : ∀ d, dart d.rev = (dart d).rev
  boundary : ∀ f i, dart (X.boundary f i) = Y.boundary (face f) i

namespace SignedCellMap

variable {X Y} (g : X.SignedCellMap Y)

theorem mapWalk {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    Y.Walk a b (w.map g.dart) := by
  induction h with
  | nil => exact .nil _
  | cons d hp ih =>
    rw [← g.finish d] at ih
    rw [← g.start d]
    exact .cons _ ih

def dartClass (d : Dart E) : Y.WordClass (X.start d) (X.finish d) :=
  WordClass.mk (g.mapWalk (Walk.single d))

theorem evalWord_eq {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    X.evalWord Y g.dartClass w h = WordClass.mk (g.mapWalk h) := by
  induction h with
  | nil => rfl
  | cons d hp ih =>
    rw [X.evalWord_cons Y g.dartClass d hp,ih]
    rfl

def toWordMorphism : X.WordMorphism Y where
  dart := g.dartClass
  spur d := by
    rw [g.evalWord_eq]
    have h := WordClass.sound (PathRel.spur (X := Y) (g.dart d))
    have haux {a : V} (ha : a = Y.start (g.dart d))
        (hw : Y.Walk a a ([d,d.rev].map g.dart)) :
        WordClass.mk hw = WordClass.id a := by
      subst a
      have hword : [d,d.rev].map g.dart = [g.dart d,(g.dart d).rev] := by simp [g.rev]
      have haux (w : List (Dart D)) (hw' : w = [g.dart d,(g.dart d).rev])
          (hp : Y.Walk (Y.start (g.dart d)) (Y.start (g.dart d)) w) :
          WordClass.mk hp = WordClass.id _ := by
        subst w
        exact h
      exact haux _ hword hw
    exact haux (g.start d).symm _
  triangle f := by
    rw [g.evalWord_eq]
    have hs : Y.start (Y.boundary (g.face f) 0) = X.start (X.boundary f 0) := by
      rw [← g.boundary]
      exact g.start _
    have hw : (X.faceWord f).map g.dart = Y.faceWord (g.face f) := by
      simp only [faceWord,List.map_cons,List.map_nil,g.boundary]
    have haux (a : V) (ha : a = Y.start (Y.boundary (g.face f) 0))
        (hp : Y.Walk a a ((X.faceWord f).map g.dart)) :
        WordClass.mk hp = WordClass.id a := by
      subst a
      have he (w : List (Dart D)) (hw' : w = Y.faceWord (g.face f))
          (hq : Y.Walk _ _ w) : WordClass.mk hq = WordClass.id
            (Y.start (Y.boundary (g.face f) 0)) := by
        subst w
        exact WordClass.sound (PathRel.triangle (X := Y) (g.face f))
      exact he _ hw hp
    exact haux _ hs.symm _

/-- Inverse on actual darts implies inverse on actual edge-word classes;
all face compatibility has already been checked. -/
theorem inverse_darts (h : Y.SignedCellMap X) (hinv : ∀ d, h.dart (g.dart d) = d) (d : Dart E) :
    h.toWordMorphism.mapClass (g.toWordMorphism.dart d) = WordClass.ofDart (X := X) d := by
  change h.toWordMorphism.mapClass (WordClass.mk (g.mapWalk (Walk.single d))) = _
  rw [h.toWordMorphism.mapClass_mk]
  change Y.evalWord X h.dartClass _ (g.mapWalk (Walk.single d)) = _
  rw [h.evalWord_eq]
  have hword : ([d].map g.dart).map h.dart = [d] := by simp [hinv]
  change WordClass.mk (h.mapWalk (g.mapWalk (Walk.single d))) = _
  exact (by
    have haux (w : List (Dart E)) (hw : w = [d]) (hp : X.Walk (X.start d) (X.finish d) w) :
        WordClass.mk hp = WordClass.ofDart (X := X) d := by subst w; rfl
    exact haux _ hword _)

noncomputable def loopEquiv (h : Y.SignedCellMap X)
    (hinv : ∀ d, h.dart (g.dart d) = d) (hrinv : ∀ d, g.dart (h.dart d) = d) (a : V) :
    X.EdgeLoopClass a ≃* Y.EdgeLoopClass a :=
  MulEquiv.ofBijective (g.toWordMorphism.loopHom a)
    ⟨(g.toWordMorphism.loopHom_leftInverse h.toWordMorphism (g.inverse_darts h hinv) a).injective,
      (h.toWordMorphism.loopHom_leftInverse g.toWordMorphism (h.inverse_darts g hrinv) a).surjective⟩

end SignedCellMap
end TriComplex
end RandomThresholds
