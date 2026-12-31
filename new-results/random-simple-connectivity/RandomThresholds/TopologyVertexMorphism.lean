import RandomThresholds.TopologyMorphism

/-! Maps of actual triangular word presentations allowing an arbitrary
map of vertex types. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F W D H : Type*} (X : TriComplex V E F) (Y : TriComplex W D H)
variable (vmap : V → W)

/-- Evaluate a word with endpoints mapped by an arbitrary vertex map. -/
def evalMappedWord (φ : ∀ d : Dart E, Y.WordClass (vmap (X.start d)) (vmap (X.finish d))) :
    (w : List (Dart E)) → {a b : V} → X.Walk a b w → Y.WordClass (vmap a) (vmap b)
  | [], a, _b, h => (Walk.nil_eq X h) ▸ WordClass.id (vmap a)
  | d::w, _a, _b, h => (Walk.cons_data X h).1 ▸
      (φ d).comp (evalMappedWord φ w (Walk.cons_data X h).2)

@[simp] theorem evalMappedWord_nil (φ : ∀ d : Dart E, Y.WordClass (vmap (X.start d)) (vmap (X.finish d)))
    (a : V) : X.evalMappedWord Y vmap φ [] (.nil a) = WordClass.id (vmap a) := rfl

@[simp] theorem evalMappedWord_cons (φ : ∀ d : Dart E, Y.WordClass (vmap (X.start d)) (vmap (X.finish d)))
    (d : Dart E) {b : V} {w : List (Dart E)} (h : X.Walk (X.finish d) b w) :
    X.evalMappedWord Y vmap φ (d::w) (.cons d h) =
      (φ d).comp (X.evalMappedWord Y vmap φ w h) := rfl

theorem evalMappedWord_single (φ : ∀ d : Dart E, Y.WordClass (vmap (X.start d)) (vmap (X.finish d)))
    (d : Dart E) :
    X.evalMappedWord Y vmap φ [d] (Walk.single (X := X) d) = φ d :=
  WordClass.comp_id _

theorem evalMappedWord_append (φ : ∀ d : Dart E, Y.WordClass (vmap (X.start d)) (vmap (X.finish d)))
    {a b c : V} {u v : List (Dart E)} (hu : X.Walk a b u) (hv : X.Walk b c v) :
    X.evalMappedWord Y vmap φ (u++v) (hu.append hv) =
      (X.evalMappedWord Y vmap φ u hu).comp (X.evalMappedWord Y vmap φ v hv) := by
  induction hu with
  | nil => exact (WordClass.id_comp _).symm
  | cons d hu ih =>
    change X.evalMappedWord Y vmap φ (d::_ ) (.cons d (hu.append hv)) = _
    rw [X.evalMappedWord_cons Y vmap φ d (hu.append hv), ih hv,
      X.evalMappedWord_cons Y vmap φ d hu, WordClass.comp_assoc]

def evalMappedSide (φ : ∀ d : Dart E, Y.WordClass (vmap (X.start d)) (vmap (X.finish d)))
    (f : F) (i : Fin 3) :
    Y.WordClass (vmap (X.corner f i)) (vmap (X.corner f (i+1))) :=
  X.evalMappedWord Y vmap φ [X.boundary f i] (X.corner_finish f i ▸ Walk.single (X.boundary f i))

theorem evalMappedFace_eq (φ : ∀ d : Dart E, Y.WordClass (vmap (X.start d)) (vmap (X.finish d)))
    (f : F) :
    X.evalMappedWord Y vmap φ (X.faceWord f) (X.faceWord_walk f) =
      ((X.evalMappedSide Y vmap φ f 0).comp (X.evalMappedSide Y vmap φ f 1)).comp
        (X.evalMappedSide Y vmap φ f 2) := by
  let h0 : X.Walk (X.corner f 0) (X.corner f 1) [X.boundary f 0] :=
    X.corner_finish f 0 ▸ Walk.single (X.boundary f 0)
  let h1 : X.Walk (X.corner f 1) (X.corner f 2) [X.boundary f 1] :=
    X.corner_finish f 1 ▸ Walk.single (X.boundary f 1)
  let h2 : X.Walk (X.corner f 2) (X.corner f 0) [X.boundary f 2] :=
    X.corner_finish f 2 ▸ Walk.single (X.boundary f 2)
  exact (X.evalMappedWord_append Y vmap φ (h0.append h1) h2).trans
    (congrArg (fun p => p.comp (X.evalMappedSide Y vmap φ f 2))
      (X.evalMappedWord_append Y vmap φ h0 h1))

theorem evalMappedSide_heq (φ : ∀ d : Dart E, Y.WordClass (vmap (X.start d)) (vmap (X.finish d)))
    (f : F) (i : Fin 3) :
    HEq (X.evalMappedSide Y vmap φ f i) (φ (X.boundary f i)) := by
  have haux (a b : V) (d : Dart E) (ha : X.start d = a)
      (hb : X.finish d = b) (hw : X.Walk a b [d]) :
      HEq (X.evalMappedWord Y vmap φ [d] hw) (φ d) := by
    subst a; subst b
    exact heq_of_eq (X.evalMappedWord_single Y vmap φ d)
  exact haux _ _ _ rfl (X.corner_finish f i) _

structure VertexWordMorphism where
  dart : ∀ d : Dart E, Y.WordClass (vmap (X.start d)) (vmap (X.finish d))
  spur : ∀ d : Dart E, X.evalMappedWord Y vmap dart [d,d.rev] (Walk.spur (X := X) d) =
    WordClass.id (vmap (X.start d))
  triangle : ∀ f : F, X.evalMappedWord Y vmap dart (X.faceWord f) (X.faceWord_walk f) =
    WordClass.id (vmap (X.start (X.boundary f 0)))

namespace VertexWordMorphism

variable {X Y vmap} (g : X.VertexWordMorphism Y vmap)

theorem eval_pathRel {a b : V} {u v : List (Dart E)} (h : X.PathRel a b u v) :
    X.evalMappedWord Y vmap g.dart u h.valid.1 = X.evalMappedWord Y vmap g.dart v h.valid.2 := by
  induction h with
  | refl _ => rfl
  | spur d => exact g.spur d
  | triangle f => exact g.triangle f
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append h₁ h₂ ih₁ ih₂ =>
    change X.evalMappedWord Y vmap g.dart _ (h₁.valid.1.append h₂.valid.1) =
      X.evalMappedWord Y vmap g.dart _ (h₁.valid.2.append h₂.valid.2)
    rw [X.evalMappedWord_append Y vmap g.dart h₁.valid.1 h₂.valid.1,
      X.evalMappedWord_append Y vmap g.dart h₁.valid.2 h₂.valid.2, ih₁, ih₂]

def mapClass {a b : V} : X.WordClass a b → Y.WordClass (vmap a) (vmap b) :=
  Quotient.lift (fun u => X.evalMappedWord Y vmap g.dart u.1 u.2) (fun _ _ h => g.eval_pathRel h)

@[simp] theorem mapClass_mk {a b : V} {u : List (Dart E)} (h : X.Walk a b u) :
    g.mapClass (WordClass.mk h) = X.evalMappedWord Y vmap g.dart u h := rfl

@[simp] theorem mapClass_id (a : V) : g.mapClass (WordClass.id a) = WordClass.id (vmap a) := rfl

@[simp] theorem mapClass_comp {a b c : V} (u : X.WordClass a b) (v : X.WordClass b c) :
    g.mapClass (u.comp v) = (g.mapClass u).comp (g.mapClass v) := by
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v => exact X.evalMappedWord_append Y vmap g.dart u.2 v.2

@[simp] theorem mapClass_ofDart (d : Dart E) :
    g.mapClass (WordClass.ofDart (X := X) d) = g.dart d :=
  X.evalMappedWord_single Y vmap g.dart d

theorem mapClass_inv {a b : V} (u : X.WordClass a b) :
    g.mapClass u.inv = (g.mapClass u).inv := by
  have he := g.mapClass_comp u.inv u
  rw [WordClass.inv_comp, g.mapClass_id] at he
  have hh := congrArg (fun w => w.comp (g.mapClass u).inv) he
  rw [WordClass.id_comp, WordClass.comp_assoc, WordClass.comp_inv, WordClass.comp_id] at hh
  exact hh.symm

/-- Transport in the endpoint is compatible with the mapped path class. -/
theorem mapClass_transport {a b c : V} (h : b = c) (u : X.WordClass a b) :
    g.mapClass (h ▸ u) = (congrArg vmap h ▸ g.mapClass u) := by subst c; rfl

def loopHom (a : V) : X.EdgeLoopClass a →* Y.EdgeLoopClass (vmap a) where
  toFun u := (Y.loopWordEquiv (vmap a)).symm (g.mapClass (X.loopWordEquiv a u))
  map_one' := rfl
  map_mul' u v := by
    induction u using Quotient.inductionOn with
    | _ u =>
      induction v using Quotient.inductionOn with
      | _ v =>
        have he := g.mapClass_comp (WordClass.mk u.2) (WordClass.mk v.2)
        have hcomp (x y : Y.WordClass (vmap a) (vmap a)) :
            (Y.loopWordEquiv (vmap a)).symm (x.comp y) =
              (Y.loopWordEquiv (vmap a)).symm x * (Y.loopWordEquiv (vmap a)).symm y := by
          induction x using Quotient.inductionOn with
          | _ x =>
            induction y using Quotient.inductionOn with
            | _ y => rfl
        exact (congrArg (Y.loopWordEquiv (vmap a)).symm he).trans (hcomp _ _)

end VertexWordMorphism
end TriComplex
end RandomThresholds
