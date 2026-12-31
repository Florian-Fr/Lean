import RandomThresholds.PruningTerminalVoltage

/-! Genuine triangular-cell isomorphisms with preserved oriented edge
identities induce exact word group equivalences and voltage-cover
graph equivalences. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex

variable {V E F W D H : Type*} (X : TriComplex V E F) (Y : TriComplex W D H)

structure CellRelabel where
  vertex : V ≃ W
  edge : E ≃ D
  face : F ≃ H
  endpoints : ∀ e b, vertex (X.endpoint e b) = Y.endpoint (edge e) b
  boundaries : ∀ f i, (edge (X.boundary f i).1,(X.boundary f i).2) = Y.boundary (face f) i

namespace CellRelabel
variable {X Y} (r : X.CellRelabel Y)

def dart (d : Dart E) : Dart D := (r.edge d.1,d.2)

theorem dart_start (d : Dart E) : Y.start (r.dart d) = r.vertex (X.start d) :=
  (r.endpoints d.1 d.2).symm

theorem dart_finish (d : Dart E) : Y.finish (r.dart d) = r.vertex (X.finish d) :=
  (r.endpoints d.1 (!d.2)).symm

def symm : Y.CellRelabel X where
  vertex := r.vertex.symm
  edge := r.edge.symm
  face := r.face.symm
  endpoints e b := by
    apply r.vertex.injective
    rw [Equiv.apply_symm_apply,r.endpoints,Equiv.apply_symm_apply]
  boundaries f i := by
    have h := r.boundaries (r.face.symm f) i
    rw [Equiv.apply_symm_apply] at h
    apply Prod.ext
    · exact r.edge.symm_apply_eq.mpr (congrArg Prod.fst h).symm
    · exact congrArg Prod.snd h |>.symm

@[simp] theorem dart_symm_dart (d : Dart E) : r.symm.dart (r.dart d) = d :=
  Prod.ext (r.edge.symm_apply_apply d.1) rfl

theorem mapWalk {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    Y.Walk (r.vertex a) (r.vertex b) (w.map r.dart) := by
  induction h with
  | nil => exact .nil _
  | cons d h ih =>
    rw [List.map_cons,← r.dart_start]
    apply Walk.cons
    rw [r.dart_finish]
    exact ih

theorem faceWord_map (f : F) : (X.faceWord f).map r.dart = Y.faceWord (r.face f) := by
  simp only [faceWord,List.map_cons,List.map_nil,dart,r.boundaries]

theorem mapPathRel {a b : V} {u v : List (Dart E)} (h : X.PathRel a b u v) :
    Y.PathRel (r.vertex a) (r.vertex b) (u.map r.dart) (v.map r.dart) := by
  induction h with
  | refl h => exact .refl (r.mapWalk h)
  | spur d =>
    rw [← r.dart_start]
    exact .spur _
  | triangle f =>
    rw [r.faceWord_map]
    have h := r.dart_start (X.boundary f 0)
    change Y.start (r.edge (X.boundary f 0).1,(X.boundary f 0).2) = _ at h
    rw [r.boundaries f 0] at h
    rw [← h]
    exact .triangle _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append _ _ ih₁ ih₂ => simpa only [List.map_append] using PathRel.append ih₁ ih₂

def mapClass {a b : V} : X.WordClass a b → Y.WordClass (r.vertex a) (r.vertex b) :=
  Quotient.lift (fun w => WordClass.mk (r.mapWalk w.2)) (fun _ _ h => WordClass.sound (r.mapPathRel h))

theorem mapClass_comp {a b c : V} (u : X.WordClass a b) (v : X.WordClass b c) :
    r.mapClass (u.comp v) = (r.mapClass u).comp (r.mapClass v) := by
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      change Quotient.mk (Y.edgeWordSetoid (r.vertex a) (r.vertex c)) ⟨(u.1++v.1).map r.dart,_⟩ =
        Quotient.mk (Y.edgeWordSetoid (r.vertex a) (r.vertex c)) ⟨u.1.map r.dart ++ v.1.map r.dart,_⟩
      congr 1
      exact Subtype.ext List.map_append

theorem mapClass_inj {a b : V} : Function.Injective (r.mapClass (a := a) (b := b)) := by
  intro u v h
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      have hr : Y.PathRel (r.vertex a) (r.vertex b) (u.1.map r.dart) (v.1.map r.dart) :=
        WordClass.eq_of_mk (r.mapWalk u.2) (r.mapWalk v.2) h
      have hb := r.symm.mapPathRel hr
      change X.PathRel (r.vertex.symm (r.vertex a)) (r.vertex.symm (r.vertex b))
        ((u.1.map r.dart).map r.symm.dart) ((v.1.map r.dart).map r.symm.dart) at hb
      have hmap (w : List (Dart E)) : (w.map r.dart).map r.symm.dart = w := by
        rw [List.map_map]
        have he : (r.symm.dart ∘ r.dart) = id := funext r.dart_symm_dart
        rw [he,List.map_id]
      rw [hmap,hmap] at hb
      have hb' : X.PathRel a b u.1 v.1 := by simpa only [Equiv.symm_apply_apply] using hb
      exact Quotient.sound hb'

theorem mapClass_surj {a b : V} : Function.Surjective (r.mapClass (a := a) (b := b)) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ q =>
    let w := q.1.map r.symm.dart
    have hw := r.symm.mapWalk q.2
    change X.Walk (r.vertex.symm (r.vertex a)) (r.vertex.symm (r.vertex b)) w at hw
    simp only [Equiv.symm_apply_apply] at hw
    refine ⟨WordClass.mk hw,?_⟩
    change Quotient.mk _ ⟨w.map r.dart,_⟩ = Quotient.mk _ q
    congr 1
    apply Subtype.ext
    simp only [w,List.map_map,Function.comp_def]
    have he : (fun x => r.dart (r.symm.dart x)) = id := by
      funext z
      exact Prod.ext (r.edge.apply_symm_apply z.1) rfl
    rw [he,List.map_id]

noncomputable def wordEquiv (a : V) : X.WordClass a a ≃* Y.WordClass (r.vertex a) (r.vertex a) :=
  MulEquiv.ofBijective
    ({ toFun := r.mapClass, map_one' := rfl, map_mul' := r.mapClass_comp } :
      X.WordClass a a →* Y.WordClass (r.vertex a) (r.vertex a))
    ⟨r.mapClass_inj,r.mapClass_surj⟩

end CellRelabel

variable {V₀ E₀ F₀ : Type} (Z : TriComplex V₀ E₀ F₀)
variable [LinearOrder V₀] [LinearOrder Z.normalize.GraphComponent]
variable (A : SimpleGraph Z.TerminalIndex) (hA : A ≤ Z.terminalIncidence)

noncomputable def terminalCellRelabel : (Z.terminalGraphAssembly A hA).CellRelabel Z.pointAssembly where
  vertex := Z.terminalVertexEquiv.symm
  edge := Z.terminalGraphEdgeEquiv A hA
  face := Z.terminalFaceEquiv.symm
  endpoints := Z.terminalGraphEndpoint A hA
  boundaries := Z.terminalGraphBoundary A hA

#print axioms CellRelabel.wordEquiv
#print axioms terminalCellRelabel
end RandomThresholds.TriComplex
