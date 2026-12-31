import RandomThresholds.PruningActualSharpMetric
import RandomThresholds.PruningCapSwap
import RandomThresholds.TopologyDiskCollapse

/-! Genuine capped leaf disk witness. A finite closed triangular sphere
may map noninjectively at vertices to the original state; deleting either
the cap or any old pivot has trivial actual word group. Thus mapped
relator redundancy is an actual homotopy statement. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

structure CappedPatch where
  V' : Type
  E' : Type
  F' : Type
  [finiteV : Fintype V']
  [finiteE : Fintype E']
  [finiteF : Fintype F']
  Z : TriComplex V' E' F'
  g : Z.CellMap X
  cap : F'
  pivot : F'
  different : cap ≠ pivot
  graphConnected : Z.GraphConnected
  dualConnected : Z.DualConnected
  degreeTwo : ∀ e, Z.degree e ≤ 2
  chiTwo : Z.chi = 2

attribute [instance] CappedPatch.finiteV CappedPatch.finiteE CappedPatch.finiteF

variable (P : CappedPatch X)

/-- The boundary of any actual missing marked face is null in the
punctured closed sphere, using the verified free-collapse theorem. -/
theorem CappedPatch.puncture_word_null (f : P.F') :
    (P.Z.restrictFaces {g | g ≠ f}).PathRel (P.Z.start (P.Z.boundary f 0))
      (P.Z.start (P.Z.boundary f 0)) (P.Z.faceWord f) [] := by
  classical
  let Y := P.Z.restrictFaces {g | g ≠ f}
  let a := P.Z.start (P.Z.boundary f 0)
  have hs := P.Z.punctured_sphere_trivial P.graphConnected P.dualConnected P.degreeTwo P.chiTwo f a
  let : Subsingleton (Y.EdgeLoopClass a) := hs
  let : Subsingleton (Y.WordClass a a) := (Y.loopWordEquiv a).symm.subsingleton
  have hw : Y.Walk a a (P.Z.faceWord f) := (P.Z.restrict_walk_iff _).mpr (P.Z.faceWord_walk f)
  exact WordClass.eq_of_mk hw (.nil _) (Subsingleton.elim _ _)

variable {S T : FaceState X.incident}
variable (h : S.edges = T.edges)

def CappedPatch.puncture_toState (f : P.F')
    (he : ∀ e, P.g.edge e ∈ S.edges)
    (hf : ∀ g, g ≠ f → P.g.face g ∈ S.faces) :
    (P.Z.restrictFaces {g | g ≠ f}).CellMap (stateComplex X S) where
  vertex := P.g.vertex
  edge e := ⟨P.g.edge e,he e⟩
  face g := ⟨P.g.face g.1,hf g.1 g.2⟩
  endpoint_comm := P.g.endpoint_comm
  boundary_comm g i := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (P.g.boundary_comm g.1 i))
    · exact congrArg (fun d : Dart E => d.2) (P.g.boundary_comm g.1 i)

def CappedPatch.puncture_toSwap (f : P.F')
    (he : ∀ e, P.g.edge e ∈ S.edges)
    (hf : ∀ g, g ≠ f → P.g.face g ∈ T.faces) :
    (P.Z.restrictFaces {g | g ≠ f}).CellMap (faceSwapComplex X h) where
  vertex := P.g.vertex
  edge e := ⟨P.g.edge e,he e⟩
  face g := ⟨P.g.face g.1,hf g.1 g.2⟩
  endpoint_comm := P.g.endpoint_comm
  boundary_comm g i := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (P.g.boundary_comm g.1 i))
    · exact congrArg (fun d : Dart E => d.2) (P.g.boundary_comm g.1 i)

/-- A new cap's actual loop is null in the old state, with the exact
common edge labels. -/
theorem CappedPatch.swapFace_null_old (f : P.F')
    (he : ∀ e, P.g.edge e ∈ S.edges)
    (hf : ∀ g, g ≠ f → P.g.face g ∈ S.faces)
    (hnew : P.g.face f ∈ T.faces) :
    (stateComplex X S).PathRel
      ((faceSwapComplex X h).start ((faceSwapComplex X h).boundary ⟨P.g.face f,hnew⟩ 0))
      ((faceSwapComplex X h).start ((faceSwapComplex X h).boundary ⟨P.g.face f,hnew⟩ 0))
      ((faceSwapComplex X h).faceWord ⟨P.g.face f,hnew⟩) [] := by
  let g := P.puncture_toState X f he hf
  have H := g.mapPathRel (P.puncture_word_null X f)
  have hv : P.g.vertex (P.Z.start (P.Z.boundary f 0)) =
      (faceSwapComplex X h).start ((faceSwapComplex X h).boundary ⟨P.g.face f,hnew⟩ 0) := by
    change P.g.vertex (P.Z.start (P.Z.boundary f 0)) = X.start (X.boundary (P.g.face f) 0)
    unfold TriComplex.start
    rw [P.g.boundary_comm,P.g.endpoint_comm]
  have hw : (P.Z.faceWord f).map g.dart =
      (faceSwapComplex X h).faceWord ⟨P.g.face f,hnew⟩ := by
    have hb (i : Fin 3) : g.dart (P.Z.boundary f i) =
        (faceSwapComplex X h).boundary ⟨P.g.face f,hnew⟩ i := by
      apply Prod.ext
      · apply Subtype.ext
        exact (congrArg Prod.fst (P.g.boundary_comm f i)).symm
      · exact (congrArg (fun d : Dart E => d.2) (P.g.boundary_comm f i)).symm
    simp only [faceWord,List.map_cons,List.map_nil,hb]
  change (stateComplex X S).PathRel (P.g.vertex (P.Z.start (P.Z.boundary f 0)))
    (P.g.vertex (P.Z.start (P.Z.boundary f 0))) ((P.Z.faceWord f).map g.dart) [] at H
  rwa [hv,hw] at H

/-- An old pivot's actual loop is null in the cap-swapped state, after
deleting it from its capped sphere witness. -/
theorem CappedPatch.swapFace_null_new (f : P.F')
    (he : ∀ e, P.g.edge e ∈ S.edges)
    (hf : ∀ g, g ≠ f → P.g.face g ∈ T.faces)
    (hold : P.g.face f ∈ S.faces) :
    (faceSwapComplex X h).PathRel
      ((stateComplex X S).start ((stateComplex X S).boundary ⟨P.g.face f,hold⟩ 0))
      ((stateComplex X S).start ((stateComplex X S).boundary ⟨P.g.face f,hold⟩ 0))
      ((stateComplex X S).faceWord ⟨P.g.face f,hold⟩) [] := by
  let g := P.puncture_toSwap X h f he hf
  have H := g.mapPathRel (P.puncture_word_null X f)
  have hv : P.g.vertex (P.Z.start (P.Z.boundary f 0)) =
      (stateComplex X S).start ((stateComplex X S).boundary ⟨P.g.face f,hold⟩ 0) := by
    change P.g.vertex (P.Z.start (P.Z.boundary f 0)) = X.start (X.boundary (P.g.face f) 0)
    unfold TriComplex.start
    rw [P.g.boundary_comm,P.g.endpoint_comm]
  have hw : (P.Z.faceWord f).map g.dart =
      (stateComplex X S).faceWord ⟨P.g.face f,hold⟩ := by
    have hb (i : Fin 3) : g.dart (P.Z.boundary f i) =
        (stateComplex X S).boundary ⟨P.g.face f,hold⟩ i := by
      apply Prod.ext
      · apply Subtype.ext
        exact (congrArg Prod.fst (P.g.boundary_comm f i)).symm
      · exact (congrArg (fun d : Dart E => d.2) (P.g.boundary_comm f i)).symm
    simp only [faceWord,List.map_cons,List.map_nil,hb]
  change (faceSwapComplex X h).PathRel (P.g.vertex (P.Z.start (P.Z.boundary f 0)))
    (P.g.vertex (P.Z.start (P.Z.boundary f 0))) ((P.Z.faceWord f).map g.dart) [] at H
  rwa [hv,hw] at H

#print axioms CappedPatch.puncture_word_null
#print axioms CappedPatch.swapFace_null_old
#print axioms CappedPatch.swapFace_null_new
end RandomThresholds.Pruning
