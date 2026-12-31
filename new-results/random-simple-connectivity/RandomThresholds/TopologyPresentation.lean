import RandomThresholds.TopologyGroupoid
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Group

/-! A presentation of actual triangular multigraph fundamental groups by
genuine edge generators, triangular relators, and chosen root paths.
The tree version follows by choosing spanning-tree root paths. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

instance wordClassGroup (a : V) : Group (X.WordClass a a) where
  mul := WordClass.comp
  one := WordClass.id a
  inv := WordClass.inv
  mul_assoc := WordClass.comp_assoc
  one_mul := WordClass.id_comp
  mul_one := WordClass.comp_id
  inv_mul_cancel := WordClass.inv_comp

def loopWordMulEquiv (a : V) : X.EdgeLoopClass a ≃* X.WordClass a a where
  toEquiv := X.loopWordEquiv a
  map_mul' u v := by
    induction u using Quotient.inductionOn with
    | _ u =>
      induction v using Quotient.inductionOn with
      | _ v => rfl

section Evaluation

variable {G : Type*} [Group G] (φ : E → G)

def dartValue (d : Dart E) : G := if d.2 then (φ d.1)⁻¹ else φ d.1

@[simp] theorem dartValue_rev (d : Dart E) : dartValue φ d.rev = (dartValue φ d)⁻¹ := by
  rcases d with ⟨e,b⟩
  cases b <;> simp [dartValue,Dart.rev]

def wordValue (w : List (Dart E)) : G := (w.map (dartValue φ)).prod

@[simp] theorem wordValue_nil : wordValue φ [] = 1 := rfl

@[simp] theorem wordValue_cons (d : Dart E) (w : List (Dart E)) :
    wordValue φ (d::w) = dartValue φ d * wordValue φ w := rfl

@[simp] theorem wordValue_append (u v : List (Dart E)) :
    wordValue φ (u ++ v) = wordValue φ u * wordValue φ v := by
  simp [wordValue, List.prod_append]

@[simp] theorem wordValue_reverse (u : List (Dart E)) :
    wordValue φ (reverseWord u) = (wordValue φ u)⁻¹ := by
  induction u with
  | nil => simp
  | cons d u ih => simp [ih,mul_inv_rev]

theorem wordValue_pathRel
    (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)
    {a b : V} {u v : List (Dart E)} (h : X.PathRel a b u v) :
    wordValue φ u = wordValue φ v := by
  induction h with
  | refl _ => rfl
  | spur d => simp
  | triangle f => exact hφ f
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => simp [ih₁,ih₂]

/-- Evaluate actual word classes in any group respecting the triangular
relators. Endpoint identity and actual edge identity are not discarded
in the domain. -/
def evalClass (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1) {a b : V} :
    X.WordClass a b → G :=
  Quotient.lift (fun w => wordValue φ w.1) (fun _ _ h => X.wordValue_pathRel φ hφ h)

@[simp] theorem evalClass_mk (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)
    {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    X.evalClass φ hφ (WordClass.mk h) = wordValue φ w := rfl

theorem evalClass_comp (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)
    {a b c : V} (u : X.WordClass a b) (v : X.WordClass b c) :
    X.evalClass φ hφ (u.comp v) = X.evalClass φ hφ u * X.evalClass φ hφ v := by
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v => exact wordValue_append φ u.1 v.1

theorem evalClass_inv (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)
    {a b : V} (u : X.WordClass a b) : X.evalClass φ hφ u.inv = (X.evalClass φ hφ u)⁻¹ := by
  induction u using Quotient.inductionOn with
  | _ u => exact wordValue_reverse φ u.1

def evalLoop (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1) (a : V) :
    X.WordClass a a →* G where
  toFun := X.evalClass φ hφ
  map_one' := rfl
  map_mul' := X.evalClass_comp φ hφ

end Evaluation

/-- A root path system, e.g. the paths in any chosen spanning tree. -/
structure RootPaths (a : V) where
  path : ∀ v : V, X.EdgeWord a v
  base : (path a).1 = []

namespace RootPaths

variable {X} {a : V} (p : X.RootPaths a)

def pathClass (v : V) : X.WordClass a v := WordClass.mk (p.path v).2

theorem pathClass_base : p.pathClass a = WordClass.id a := by
  unfold pathClass
  change Quotient.mk _ (p.path a) = Quotient.mk _ ⟨[],.nil _⟩
  congr 1
  exact Subtype.ext p.base

def basedDart (d : Dart E) : X.WordClass a a :=
  ((p.pathClass (X.start d)).comp (WordClass.ofDart d)).comp (p.pathClass (X.finish d)).inv

def edgeGenerator (e : E) : X.WordClass a a := p.basedDart (e,false)

theorem basedDart_rev (d : Dart E) :
    p.basedDart d.rev = (p.basedDart d)⁻¹ := by
  rcases d with ⟨e,b⟩
  cases b
  all_goals
    change ((p.pathClass _).comp (WordClass.ofDart _)).comp (p.pathClass _).inv =
      (((p.pathClass _).comp (WordClass.ofDart _)).comp (p.pathClass _).inv).inv
    rw [WordClass.inv_comp_distrib, WordClass.inv_comp_distrib, WordClass.inv_inv,
      ← WordClass.comp_assoc]
    rfl

theorem dartValue_edgeGenerator (d : Dart E) :
    dartValue p.edgeGenerator d = p.basedDart d := by
  rcases d with ⟨e,b⟩
  cases b
  · rfl
  · exact (p.basedDart_rev (e,false)).symm

/-- Evaluated rooted edge loops telescope along any actual word. -/
theorem wordValue_edgeGenerator {u v : V} {w : List (Dart E)} (h : X.Walk u v w) :
    wordValue p.edgeGenerator w =
      ((p.pathClass u).comp (WordClass.mk h)).comp (p.pathClass v).inv := by
  induction h with
  | nil =>
    change WordClass.id a = ((p.pathClass _).comp (WordClass.id _)).comp (p.pathClass _).inv
    rw [WordClass.comp_id,WordClass.comp_inv]
  | cons d hp ih =>
    rw [wordValue_cons, p.dartValue_edgeGenerator, ih]
    change (((p.pathClass (X.start d)).comp (WordClass.ofDart d)).comp
      (p.pathClass (X.finish d)).inv).comp
        (((p.pathClass (X.finish d)).comp (WordClass.mk hp)).comp (p.pathClass _).inv) =
      ((p.pathClass (X.start d)).comp ((WordClass.ofDart d).comp (WordClass.mk hp))).comp
      (p.pathClass _).inv
    simp only [WordClass.comp_assoc]
    rw [← WordClass.comp_assoc (p.pathClass (X.finish d)).inv, WordClass.inv_comp, WordClass.id_comp]

theorem edgeGenerator_face (f : F) :
    wordValue p.edgeGenerator (X.faceWord f) = 1 := by
  have h := p.wordValue_edgeGenerator (X.faceWord_walk f)
  have ht : WordClass.mk (X.faceWord_walk f) = WordClass.id (X.start (X.boundary f 0)) := WordClass.sound (PathRel.triangle (X := X) f)
  rw [ht] at h
  rw [WordClass.comp_id,WordClass.comp_inv] at h
  exact h

theorem edgeGenerator_path (v : V) :
    wordValue p.edgeGenerator (p.path v).1 = 1 := by
  have h := p.wordValue_edgeGenerator (p.path v).2
  rw [p.pathClass_base,WordClass.id_comp] at h
  change _ = (p.pathClass v).comp (p.pathClass v).inv at h
  rw [WordClass.comp_inv] at h
  exact h

/-- Actual edge relators plus the selected root paths. Using all path
words instead of only a chosen tree permits an arbitrary coherent
root system. -/
def presentationRels : Set (FreeGroup E) :=
  Set.range (fun f : F => wordValue FreeGroup.of (X.faceWord f)) ∪
    Set.range (fun v : V => wordValue FreeGroup.of (p.path v).1)

theorem lift_wordValue {G : Type*} [Group G] (w : List (Dart E)) (φ : E → G) :
    FreeGroup.lift φ (wordValue FreeGroup.of w) = wordValue φ w := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [wordValue_cons, map_mul, ih, wordValue_cons]
    rcases d with ⟨e,b⟩
    cases b <;> simp [dartValue]

def presentationHom : PresentedGroup p.presentationRels →* X.WordClass a a :=
  PresentedGroup.toGroup (f := p.edgeGenerator) (by
    rintro r (⟨f,rfl⟩ | ⟨v,rfl⟩)
    · rw [lift_wordValue, p.edgeGenerator_face]
    · rw [lift_wordValue, p.edgeGenerator_path])

theorem presentationHom_of (e : E) :
    p.presentationHom (PresentedGroup.of e) = p.edgeGenerator e := PresentedGroup.toGroup.of _

theorem lift_presented_of :
    FreeGroup.lift (PresentedGroup.of (rels := p.presentationRels)) = PresentedGroup.mk p.presentationRels := by
  apply FreeGroup.ext_hom
  intro e
  rw [FreeGroup.lift_apply_of]
  rfl

theorem presented_face_value (f : F) :
    wordValue (PresentedGroup.of (rels := p.presentationRels)) (X.faceWord f) = 1 := by
  rw [← lift_wordValue, p.lift_presented_of]
  have h : wordValue FreeGroup.of (X.faceWord f) ∈ p.presentationRels := Or.inl ⟨f,rfl⟩
  exact PresentedGroup.one_of_mem h

theorem presented_path_value (v : V) :
    wordValue (PresentedGroup.of (rels := p.presentationRels)) (p.path v).1 = 1 := by
  rw [← lift_wordValue, p.lift_presented_of]
  have h : wordValue FreeGroup.of (p.path v).1 ∈ p.presentationRels := Or.inr ⟨v,rfl⟩
  exact PresentedGroup.one_of_mem h

def presentationInv : X.WordClass a a →* PresentedGroup p.presentationRels :=
  X.evalLoop PresentedGroup.of p.presented_face_value a

theorem presentationInv_basedDart (d : Dart E) :
    p.presentationInv (p.basedDart d) = dartValue (PresentedGroup.of (rels:=p.presentationRels)) d := by
  change X.evalClass _ p.presented_face_value
    (((p.pathClass (X.start d)).comp (WordClass.ofDart d)).comp (p.pathClass (X.finish d)).inv) = _
  rw [X.evalClass_comp, X.evalClass_comp, X.evalClass_inv]
  change wordValue _ (p.path (X.start d)).1 * wordValue _ [d] *
    (wordValue _ (p.path (X.finish d)).1)⁻¹ = _
  rw [p.presented_path_value,p.presented_path_value]
  simp

theorem presentationInv_comp_hom : p.presentationInv.comp p.presentationHom = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro e
  rw [MonoidHom.comp_apply,p.presentationHom_of]
  exact p.presentationInv_basedDart (e,false)

theorem presentationHom_comp_inv : p.presentationHom.comp p.presentationInv = MonoidHom.id _ := by
  ext u
  induction u using Quotient.inductionOn with
  | _ u =>
    have hmap (w : List (Dart E)) :
        p.presentationHom (wordValue (PresentedGroup.of (rels:=p.presentationRels)) w) =
          wordValue p.edgeGenerator w := by
      induction w with
      | nil => simp
      | cons d w ih =>
        rw [wordValue_cons,map_mul,ih,wordValue_cons]
        rcases d with ⟨e,b⟩
        cases b <;> simp [dartValue,p.presentationHom_of]
    change p.presentationHom (wordValue _ u.1) = WordClass.mk u.2
    rw [hmap,p.wordValue_edgeGenerator u.2,p.pathClass_base,WordClass.id_comp,
      WordClass.inv_id,WordClass.comp_id]

/-- Exact presentation of the actual triangular-cell based loop group. -/
def presentationEquiv : PresentedGroup p.presentationRels ≃* X.WordClass a a :=
  MonoidHom.toMulEquiv p.presentationHom p.presentationInv
    p.presentationInv_comp_hom p.presentationHom_comp_inv

end RootPaths
end TriComplex
end RandomThresholds
