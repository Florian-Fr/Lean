import RandomThresholds.TopologyLocal

/-! Homomorphisms of actual triangular word presentations, given the
image of each genuine oriented edge and the prescribed relators. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F E' F' : Type*} (X : TriComplex V E F) (Y : TriComplex V E' F')

theorem Walk.nil_eq {a b : V} (h : X.Walk a b []) : a = b := by cases h; rfl

theorem Walk.cons_data {a b : V} {w : List (Dart E)} {d : Dart E}
    (h : X.Walk a b (d::w)) : X.start d = a ∧ X.Walk (X.finish d) b w := by
  cases h with
  | cons d h => exact ⟨rfl,h⟩

/-- Extend assigned oriented edge classes to arbitrary actual words. -/
def evalWord (φ : ∀ d : Dart E, Y.WordClass (X.start d) (X.finish d)) :
    (w : List (Dart E)) → {a b : V} → X.Walk a b w → Y.WordClass a b
  | [], a, _b, h => (Walk.nil_eq X h) ▸ WordClass.id a
  | d::w, _a, _b, h => (Walk.cons_data X h).1 ▸
      (φ d).comp (evalWord φ w (Walk.cons_data X h).2)

@[simp] theorem evalWord_nil (φ : ∀ d : Dart E, Y.WordClass (X.start d) (X.finish d))
    (a : V) : X.evalWord Y φ [] (.nil a) = WordClass.id a := rfl

@[simp] theorem evalWord_cons (φ : ∀ d : Dart E, Y.WordClass (X.start d) (X.finish d))
    (d : Dart E) {b : V} {w : List (Dart E)} (h : X.Walk (X.finish d) b w) :
    X.evalWord Y φ (d::w) (.cons d h) =
      (φ d).comp (X.evalWord Y φ w h) := rfl

theorem evalWord_single (φ : ∀ d : Dart E, Y.WordClass (X.start d) (X.finish d))
    (d : Dart E) :
    X.evalWord Y φ [d] (Walk.single (X := X) d) = φ d :=
  WordClass.comp_id _

theorem evalWord_append (φ : ∀ d : Dart E, Y.WordClass (X.start d) (X.finish d))
    {a b c : V} {u v : List (Dart E)} (hu : X.Walk a b u) (hv : X.Walk b c v) :
    X.evalWord Y φ (u++v) (hu.append hv) =
      (X.evalWord Y φ u hu).comp (X.evalWord Y φ v hv) := by
  induction hu with
  | nil => exact (WordClass.id_comp _).symm
  | cons d hu ih =>
    change X.evalWord Y φ (d::_ ) (.cons d (hu.append hv)) = _
    rw [X.evalWord_cons Y φ d (hu.append hv), ih hv, X.evalWord_cons Y φ d hu, WordClass.comp_assoc]

/-- A genuine edge-word presentation map is precisely a map sending the
backtracks and actual triangular relators to identity. -/
structure WordMorphism where
  dart : ∀ d : Dart E, Y.WordClass (X.start d) (X.finish d)
  spur : ∀ d : Dart E, X.evalWord Y dart [d,d.rev] (Walk.spur (X := X) d) =
    WordClass.id (X.start d)
  triangle : ∀ f : F, X.evalWord Y dart (X.faceWord f) (X.faceWord_walk f) =
    WordClass.id (X.start (X.boundary f 0))

namespace WordMorphism

variable {X Y} (g : X.WordMorphism Y)

theorem eval_pathRel {a b : V} {u v : List (Dart E)} (h : X.PathRel a b u v) :
    X.evalWord Y g.dart u h.valid.1 = X.evalWord Y g.dart v h.valid.2 := by
  induction h with
  | refl _ => rfl
  | spur d => exact g.spur d
  | triangle f => exact g.triangle f
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append h₁ h₂ ih₁ ih₂ =>
    change X.evalWord Y g.dart _ (h₁.valid.1.append h₂.valid.1) =
      X.evalWord Y g.dart _ (h₁.valid.2.append h₂.valid.2)
    rw [X.evalWord_append Y g.dart h₁.valid.1 h₂.valid.1,
      X.evalWord_append Y g.dart h₁.valid.2 h₂.valid.2, ih₁, ih₂]

def mapClass {a b : V} : X.WordClass a b → Y.WordClass a b :=
  Quotient.lift (fun u => X.evalWord Y g.dart u.1 u.2) (fun _ _ h => g.eval_pathRel h)

@[simp] theorem mapClass_mk {a b : V} {u : List (Dart E)} (h : X.Walk a b u) :
    g.mapClass (WordClass.mk h) = X.evalWord Y g.dart u h := rfl

@[simp] theorem mapClass_id (a : V) : g.mapClass (WordClass.id a) = WordClass.id a := rfl

@[simp] theorem mapClass_comp {a b c : V} (u : X.WordClass a b) (v : X.WordClass b c) :
    g.mapClass (u.comp v) = (g.mapClass u).comp (g.mapClass v) := by
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      exact X.evalWord_append Y g.dart u.2 v.2

@[simp] theorem mapClass_ofDart (d : Dart E) :
    g.mapClass (WordClass.ofDart (X := X) d) = g.dart d :=
  X.evalWord_single Y g.dart d


theorem mapClass_inv {a b : V} (u : X.WordClass a b) :
    g.mapClass u.inv = (g.mapClass u).inv := by
  have he := g.mapClass_comp u.inv u
  rw [WordClass.inv_comp, g.mapClass_id] at he
  have hh := congrArg (fun w => w.comp (g.mapClass u).inv) he
  rw [WordClass.id_comp, WordClass.comp_assoc, WordClass.comp_inv, WordClass.comp_id] at hh
  exact hh.symm

theorem mapClass_transport {a b c : V} (h : b = c) (u : X.WordClass a b) :
    g.mapClass (h ▸ u) = (h ▸ g.mapClass u) := by subst c; rfl

/-- To prove two presentation maps inverse, it suffices to check the images
on actual oriented edge generators. -/
theorem left_inverse_of_darts (h : Y.WordMorphism X)
    (hd : ∀ d : Dart E, h.mapClass (g.dart d) = WordClass.ofDart (X := X) d)
    {a b : V} (u : X.WordClass a b) :
    h.mapClass (g.mapClass u) = u := by
  induction u using Quotient.inductionOn with
  | _ u =>
    obtain ⟨w,hw⟩ := u
    change h.mapClass (g.mapClass (WordClass.mk hw)) = WordClass.mk hw
    induction hw with
    | nil => rfl
    | cons d hp ih =>
      change h.mapClass (g.mapClass ((WordClass.ofDart (X := X) d).comp
        (WordClass.mk hp))) = (WordClass.ofDart (X := X) d).comp (WordClass.mk hp)
      rw [g.mapClass_comp, h.mapClass_comp, g.mapClass_ofDart, hd, ih]

/-- Based loop homomorphism induced by an actual presentation map. -/
def loopHom (a : V) : X.EdgeLoopClass a →* Y.EdgeLoopClass a where
  toFun u := (Y.loopWordEquiv a).symm (g.mapClass (X.loopWordEquiv a u))
  map_one' := rfl
  map_mul' u v := by
    induction u using Quotient.inductionOn with
    | _ u =>
      induction v using Quotient.inductionOn with
      | _ v =>
        have he := g.mapClass_comp (WordClass.mk u.2) (WordClass.mk v.2)
        have hcomp (x y : Y.WordClass a a) :
            (Y.loopWordEquiv a).symm (x.comp y) =
              (Y.loopWordEquiv a).symm x * (Y.loopWordEquiv a).symm y := by
          induction x using Quotient.inductionOn with
          | _ x =>
            induction y using Quotient.inductionOn with
            | _ y => rfl
        exact (congrArg (Y.loopWordEquiv a).symm he).trans (hcomp _ _)

theorem loopHom_leftInverse (h : Y.WordMorphism X)
    (hd : ∀ d : Dart E, h.mapClass (g.dart d) = WordClass.ofDart (X := X) d) (a : V) :
    Function.LeftInverse (h.loopHom a) (g.loopHom a) := by
  intro u
  change (X.loopWordEquiv a).symm (h.mapClass
    (Y.loopWordEquiv a ((Y.loopWordEquiv a).symm (g.mapClass (X.loopWordEquiv a u))))) = u
  rw [Equiv.apply_symm_apply, g.left_inverse_of_darts h hd, Equiv.symm_apply_apply]

end WordMorphism

/-- Evaluation on a side, with its terminal vertex explicitly written as
the next corner. -/
def evalSide (φ : ∀ d : Dart E, Y.WordClass (X.start d) (X.finish d)) (f : F) (i : Fin 3) :
    Y.WordClass (X.corner f i) (X.corner f (i+1)) :=
  X.evalWord Y φ [X.boundary f i] (X.corner_finish f i ▸ Walk.single (X.boundary f i))

theorem evalFace_eq (φ : ∀ d : Dart E, Y.WordClass (X.start d) (X.finish d)) (f : F) :
    X.evalWord Y φ (X.faceWord f) (X.faceWord_walk f) =
      ((X.evalSide Y φ f 0).comp (X.evalSide Y φ f 1)).comp (X.evalSide Y φ f 2) := by
  let h0 : X.Walk (X.corner f 0) (X.corner f 1) [X.boundary f 0] :=
    X.corner_finish f 0 ▸ Walk.single (X.boundary f 0)
  let h1 : X.Walk (X.corner f 1) (X.corner f 2) [X.boundary f 1] :=
    X.corner_finish f 1 ▸ Walk.single (X.boundary f 1)
  let h2 : X.Walk (X.corner f 2) (X.corner f 0) [X.boundary f 2] :=
    X.corner_finish f 2 ▸ Walk.single (X.boundary f 2)
  exact (X.evalWord_append Y φ (h0.append h1) h2).trans
    (congrArg (fun p => p.comp (X.evalSide Y φ f 2)) (X.evalWord_append Y φ h0 h1))

/-- A genuine cellular edge map fixing vertices, and taking every
actual triangular face to an actual triangular face. -/
structure VertexFixedCellMap where
  edge : E → E'
  face : F → F'
  endpoint : ∀ e b, Y.endpoint (edge e) b = X.endpoint e b
  boundary : ∀ f i,
    (edge (X.boundary f i).1, (X.boundary f i).2) = Y.boundary (face f) i

namespace VertexFixedCellMap

variable {X Y} (g : X.VertexFixedCellMap Y)

def dart (d : Dart E) : Dart E' := (g.edge d.1,d.2)

theorem start (d : Dart E) : Y.start (g.dart d) = X.start d := g.endpoint _ _

theorem finish (d : Dart E) : Y.finish (g.dart d) = X.finish d := g.endpoint _ _

theorem dart_rev (d : Dart E) : g.dart d.rev = (g.dart d).rev := rfl

theorem mapWalk {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    Y.Walk a b (w.map g.dart) := by
  induction h with
  | nil => exact .nil _
  | cons d hp ih =>
    have hfinish := g.finish d
    have hstart := g.start d
    rw [← hfinish] at ih
    rw [← hstart]
    exact .cons _ ih

def dartClass (d : Dart E) : Y.WordClass (X.start d) (X.finish d) :=
  WordClass.mk (g.mapWalk (Walk.single d))

theorem evalWord_eq {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    X.evalWord Y g.dartClass w h = WordClass.mk (g.mapWalk h) := by
  induction h with
  | nil => rfl
  | cons d hp ih =>
    rw [X.evalWord_cons Y g.dartClass d hp, ih]
    rfl

def toWordMorphism : X.WordMorphism Y where
  dart := g.dartClass
  spur d := by
    rw [g.evalWord_eq]
    have h := WordClass.sound (PathRel.spur (X := Y) (g.dart d))
    have hs := g.start d
    -- Both paths use the very same image darts, with start transported.
    change WordClass.mk (g.mapWalk (Walk.spur d)) = _
    exact (by
      have haux {a : V} (ha : a = Y.start (g.dart d))
          (hw : Y.Walk a a ([d,d.rev].map g.dart)) :
          WordClass.mk hw = WordClass.id a := by
        subst a
        exact h
      exact haux hs.symm _)
  triangle f := by
    rw [g.evalWord_eq]
    have hs : Y.start (Y.boundary (g.face f) 0) = X.start (X.boundary f 0) := by
      rw [← g.boundary]
      exact g.start _
    have hw : (X.faceWord f).map g.dart = Y.faceWord (g.face f) := by
      simp only [faceWord, List.map_cons, List.map_nil]
      exact congrArg₂ List.cons (g.boundary f 0)
        (congrArg₂ List.cons (g.boundary f 1)
          (congrArg₂ List.cons (g.boundary f 2) rfl))
    have haux (a : V) (ha : a = Y.start (Y.boundary (g.face f) 0))
        (hp : Y.Walk a a ((X.faceWord f).map g.dart)) :
        WordClass.mk hp = WordClass.id a := by
      subst a
      -- Transport the word along the equality of actual lists.
      have he (w : List (Dart E')) (hw' : w = Y.faceWord (g.face f))
          (hq : Y.Walk _ _ w) : WordClass.mk hq = WordClass.id
              (Y.start (Y.boundary (g.face f) 0)) := by
        subst w
        exact WordClass.sound (PathRel.triangle (X := Y) (g.face f))
      exact he _ hw hp
    exact haux _ hs.symm _

end VertexFixedCellMap
end TriComplex
end RandomThresholds
