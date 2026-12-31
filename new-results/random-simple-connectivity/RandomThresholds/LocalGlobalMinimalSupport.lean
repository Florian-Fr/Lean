import RandomThresholds.PruningStateDensity
import RandomThresholds.PruningGeometricCover

/-! Actual minimum null-word supports, with all ambient vertices retained.
Minimizing faces first avoids replacing genuine relators by homological
conditions; the rational spine theorem supplies genuine removable relators. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable (X : TriComplex V E F)

def NullSupportingState (a : V) (w : List (Dart E)) (S : FaceState X.incident) : Prop :=
  ∃ q : List (Dart (StateEdge X S)), (stateComplex X S).PathRel a a q [] ∧
    q.map (stateCellMap X S).dart = w

structure MinimalNullState (a : V) (w : List (Dart E)) (S : FaceState X.incident) : Prop where
  null : NullSupportingState X a w S
  faces_min : ∀ T, NullSupportingState X a w T → S.faces.card ≤ T.faces.card
  edges_min : ∀ T, NullSupportingState X a w T → T.faces.card = S.faces.card →
    S.edges.card ≤ T.edges.card

theorem fullState_nullSupporting {a : V} {w : List (Dart E)}
    (hw : X.PathRel a a w []) : NullSupportingState X a w (fullState X) := by
  let R := fullState_relabel X
  refine ⟨w.map R.symm.dart,?_,?_⟩
  · simpa [R,fullState_relabel,CellRelabel.symm] using R.symm.mapPathRel hw
  · have h : (stateCellMap X (fullState X)).dart ∘ R.symm.dart = id := by
      funext d
      exact Prod.ext (R.edge.apply_symm_apply d.1) rfl
    rw [List.map_map,h,List.map_id]

theorem exists_minimalNullState {a : V} {w : List (Dart E)}
    (hw : X.PathRel a a w []) : ∃ S, MinimalNullState X a w S := by
  classical
  let P := fun n : ℕ => ∃ S, NullSupportingState X a w S ∧ S.faces.card = n
  have hp : ∃ n, P n := ⟨_,_, fullState_nullSupporting X hw,rfl⟩
  obtain ⟨S,hS,hs⟩ := Nat.find_spec hp
  let Q := fun n : ℕ => ∃ T, NullSupportingState X a w T ∧
    T.faces.card = Nat.find hp ∧ T.edges.card = n
  have hq : ∃ n, Q n := ⟨_,S,hS,hs,rfl⟩
  obtain ⟨T,hT,ht,hte⟩ := Nat.find_spec hq
  refine ⟨T,hT,?_,?_⟩
  · intro U hU
    rw [ht]
    exact Nat.find_min' hp ⟨U,hU,rfl⟩
  · intro U hU hUF
    rw [hte]
    exact Nat.find_min' hq ⟨U,hU,hUF.trans ht,rfl⟩

variable {X} {S : FaceState X.incident}

def eraseNullFace (f : StateFace X S) : FaceState X.incident where
  edges := S.edges
  faces := S.faces.erase f.1
  closed g hg e he := S.closed g (Finset.mem_erase.mp hg).2 e he

def eraseNullFace_relabel (f : StateFace X S) :
    ((stateComplex X S).restrictFaces {g | g ≠ f}).CellRelabel
      (stateComplex X (eraseNullFace f)) where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  face :=
    { toFun := fun g => ⟨g.1.1,Finset.mem_erase.mpr
        ⟨fun h => g.2 (Subtype.ext h),g.1.2⟩⟩
      invFun := fun g => ⟨⟨g.1,(Finset.mem_erase.mp g.2).2⟩,
        fun h => (Finset.mem_erase.mp g.2).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  endpoints _ _ := rfl
  boundaries _ _ := rfl

theorem NullSupportingState.erase_face {a : V} {w : List (Dart E)}
    (h : NullSupportingState X a w S) (f : StateFace X S)
    (hf : ((stateComplex X S).restrictFaces {g | g ≠ f}).PathRel
      ((stateComplex X S).start ((stateComplex X S).boundary f 0))
      ((stateComplex X S).start ((stateComplex X S).boundary f 0))
      ((stateComplex X S).faceWord f) []) :
    NullSupportingState X a w (eraseNullFace f) := by
  obtain ⟨q,hq,heq⟩ := h
  let R := eraseNullFace_relabel f
  have hq' := ((stateComplex X S).delete_one_face_pathRel f hf).mpr hq
  refine ⟨q.map R.dart,?_,?_⟩
  · simpa [R,eraseNullFace_relabel] using R.mapPathRel hq'
  · rw [List.map_map]
    exact heq

theorem MinimalNullState.rational_free {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) (flag : Bool) (hd : X.SelectiveDensity flag) :
    ((stateComplex X S).boundary2 (K:=ℚ)).ker = ⊥ := by
  classical
  by_contra h
  obtain ⟨f,hf⟩ := (stateComplex X S).selective_rational_cycle_redundancy flag
    (state_selective_density X S flag hd) h
  have hmin := H.faces_min _ (H.null.erase_face f hf)
  change S.faces.card ≤ (S.faces.erase f.1).card at hmin
  rw [Finset.card_erase_of_mem f.2] at hmin
  have := Finset.card_pos.mpr ⟨f.1,f.2⟩
  omega

#print axioms exists_minimalNullState
#print axioms NullSupportingState.erase_face
#print axioms MinimalNullState.rational_free
end RandomThresholds.Pruning
