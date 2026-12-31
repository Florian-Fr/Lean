import RandomThresholds.PruningGeometricPhase
import RandomThresholds.PruningGeometricCover

/-! Actual null words transfer through genuine cap/collapse histories
that retain their literal original edge labels. This gives a precise
minimum-face support obstruction to any clean unmarked leaf phase.
No use of homological nullity in place of word-group nullity. -/
namespace RandomThresholds
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false

namespace TriComplex.FreePair
variable {V E F : Type} {X : TriComplex V E F} (p : X.FreePair)

theorem keptWalk_retract {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (he : ∀ d∈w, d.1≠p.removedEdge) :
    ∃ q : List (Dart p.EKeep), ∃ hq : p.collapse.Walk a b q,
      p.retraction.mapClass (WordClass.mk hw) = WordClass.mk hq ∧
      q.map p.inclusion.dart=w := by
  induction hw with
  | nil => exact ⟨[],.nil _,rfl,rfl⟩
  | cons d h ih =>
    let D := p.includedDart d (he d (by simp))
    obtain ⟨q,hq,hcl,hmap⟩ := ih (fun e he' => he e (by simp [he']))
    refine ⟨D::q,.cons D hq,?_,?_⟩
    · change p.retraction.mapClass ((WordClass.ofDart d).comp (WordClass.mk h)) =
        (WordClass.ofDart D).comp (WordClass.mk hq)
      rw [WordMorphism.mapClass_comp,WordMorphism.mapClass_ofDart]
      change (p.replaceDart d).comp (p.retraction.mapClass (WordClass.mk h)) = (p.keptDartClass d (he d (by simp))).comp (WordClass.mk hq)
      rw [p.replaceDart_of_kept _ (he d (by simp)),hcl]
    · rw [List.map_cons,hmap]
      rfl

theorem keptNull_retract {a : V} {w : List (Dart E)} (hw : X.PathRel a a w [])
    (he : ∀ d∈w, d.1≠p.removedEdge) :
    ∃ q : List (Dart p.EKeep), p.collapse.PathRel a a q [] ∧ q.map p.inclusion.dart=w := by
  obtain ⟨q,hq,h,hmap⟩ := p.keptWalk_retract hw.valid.1 he
  have hh : WordClass.mk hw.valid.1=WordClass.id a := WordClass.sound hw
  rw [hh,WordMorphism.mapClass_id] at h
  exact ⟨q,WordClass.eq_of_mk hq (.nil _) h.symm,hmap⟩
end TriComplex.FreePair

namespace Pruning
variable {V E F : Type} (X : TriComplex V E F)
variable [DecidableEq E] [DecidableEq F]
variable {a : V} {w : List (Dart E)}

/-- A retained actual state supplies nullity of an original word
only by a genuine typed word with exact labels. -/
def StateNull (S : FaceState X.incident) (a : V) (w : List (Dart E)) : Prop :=
  ∃ q : List (Dart (StateEdge X S)), (stateComplex X S).PathRel a a q [] ∧
    q.map (stateCellMap X S).dart=w

theorem StateNull.swap {S T : FaceState X.incident} (R : StateSwap X S T)
    (h : StateNull X S a w) : StateNull X T a w := by
  obtain ⟨q,hq,hmap⟩ := h
  have H := (faceSwapSkeleton X R.sameEdges).pathRel R.oldNull hq
  let g := faceSwapRelabel X R.sameEdges
  have H' := g.mapPathRel H
  refine ⟨q.map g.dart,?_,?_⟩
  · exact H'
  · rw [List.map_map]
    exact hmap

theorem StateNull.freeSingleton {S : FaceState X.incident} (P : FreeStep S)
    (f : F) (hf : f∈P.remove) (h : StateNull X S a w)
    (he : ∀ d∈w, d.1≠P.pivot f) :
    StateNull X (P.partial X {f} (singleton_subset_iff.mpr hf)).reduced a w := by
  obtain ⟨q,hq,hmap⟩ := h
  let p := P.onePair X f hf
  have hkept (d : Dart (StateEdge X S)) (hd : d∈q) : d.1≠p.removedEdge := by
    intro H
    apply he ((stateCellMap X S).dart d) (hmap ▸ List.mem_map.mpr ⟨d,hd,rfl⟩)
    exact (congrArg Subtype.val H).trans (P.onePair_edge X f hf)
  obtain ⟨q',hq',hmap'⟩ := p.keptNull_retract hq hkept
  let g := P.onePair_relabel X f hf
  refine ⟨q'.map g.dart,?_,?_⟩
  · exact g.mapPathRel hq'
  · rw [List.map_map,← hmap,← hmap',List.map_map]
    rfl

/-- Every simultaneous free round can transfer nullity if the
original word uses only the surviving actual edge labels. -/
theorem StateNull.freeRound {S : FaceState X.incident} (P : FreeStep S)
    (h : StateNull X S a w) (he : ∀ d∈w, d.1∈P.reduced.edges) :
    StateNull X P.reduced a w := by
  classical
  induction hn : P.remove.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hz : P.remove = ∅
    · have heq : P.reduced = S := by
        apply FaceState.ext_sets
        · change S.edges \ P.remove.image P.pivot = _
          simp [hz]
        · change S.faces \ P.remove = _
          simp [hz]
      exact heq.symm ▸ h
    · obtain ⟨f,hf⟩ := nonempty_iff_ne_empty.mpr hz
      have hne (d) (hd : d∈w) : d.1≠P.pivot f := by
        intro heq
        exact (mem_sdiff.mp (he d hd)).2 (mem_image.mpr ⟨f,hf,heq.symm⟩)
      have h' := StateNull.freeSingleton X P f hf h hne
      let Q := P.remainingAfter X f hf
      have hQ : Q.reduced=P.reduced := P.remainingAfter_reduced X f hf
      have hlt : Q.remove.card<n := by
        change (P.remove.erase f).card<n
        exact (card_erase_lt_of_mem hf).trans_le (Nat.le_of_eq hn)
      have hh := ih Q.remove.card hlt Q h' (fun d hd => hQ.symm ▸ he d hd) rfl
      exact hQ ▸ hh

theorem StateNull.history {S T : FaceState X.incident} {n : ℕ}
    (H : StateHistory X S T n) (h : StateNull X S a w)
    (he : ∀ d∈w, d.1∈T.edges) : StateNull X T a w := by
  induction H with
  | nil => exact h
  | free P H ih =>
    have hkeep (d) (hd : d∈w) := H.edges_subset X (he d hd)
    exact ih (StateNull.freeRound X P h hkeep) he
  | swap R H ih => exact ih (StateNull.swap X R h) he

/-- Finite minimum-face support, with lexicographic edge minimization
available separately when needed. -/
structure MinimumNullState (a : V) (w : List (Dart E)) where
  state : FaceState X.incident
  null : StateNull X state a w
  minimal : ∀ S, StateNull X S a w → state.faces.card ≤ S.faces.card

theorem MinimumNullState.no_shrinking_history (N : MinimumNullState X a w)
    {T : FaceState X.incident} {n : ℕ} (H : StateHistory X N.state T n)
    (hkeep : ∀ d∈w,d.1∈T.edges) : N.state.faces.card ≤ T.faces.card :=
  N.minimal T (StateNull.history X H N.null hkeep)

variable [Fintype E] [Fintype F]
theorem minimumNullState_exists (hw : X.PathRel a a w []) : Nonempty (MinimumNullState X a w) := by
  classical
  let g := fullState_relabel X
  have hfull := g.symm.mapPathRel hw
  have hex : ∃ n : ℕ, ∃ S : FaceState X.incident, StateNull X S a w ∧ S.faces.card=n := by
    refine ⟨_,fullState X,⟨_,hfull,?_⟩,rfl⟩
    rw [List.map_map]
    have he : (stateCellMap X (fullState X)).dart ∘ g.symm.dart=id := by
      funext d
      exact Prod.ext (g.edge.apply_symm_apply d.1) rfl
    rw [he,List.map_id]
  obtain ⟨S,hs,hcard⟩ := Nat.find_spec hex
  refine ⟨⟨S,hs,?_⟩⟩
  intro T hT
  exact hcard.trans_le (Nat.find_min' hex ⟨T,hT,rfl⟩)


def eraseStateFace (S : FaceState X.incident) (f : F) : FaceState X.incident where
  edges := S.edges
  faces := S.faces.erase f
  closed g hg e he := S.closed g (mem_erase.mp hg).2 e he

def eraseStateRelabel (S : FaceState X.incident) (f : StateFace X S) :
    ((stateComplex X S).restrictFaces {g | g≠f}).CellRelabel (stateComplex X (eraseStateFace X S f.1)) where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  face := {
    toFun := fun g => ⟨g.1.1,mem_erase.mpr ⟨fun h => g.2 (Subtype.ext h),g.1.2⟩⟩
    invFun := fun g => ⟨⟨g.1,(mem_erase.mp g.2).2⟩,fun h => (mem_erase.mp g.2).1 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  endpoints _ _ := rfl
  boundaries _ _ := rfl

theorem StateNull.eraseRedundant {S : FaceState X.incident} (f : StateFace X S)
    (hr : ((stateComplex X S).restrictFaces {g | g≠f}).PathRel
      ((stateComplex X S).start ((stateComplex X S).boundary f 0))
      ((stateComplex X S).start ((stateComplex X S).boundary f 0))
      ((stateComplex X S).faceWord f) [])
    (h : StateNull X S a w) : StateNull X (eraseStateFace X S f.1) a w := by
  obtain ⟨q,hq,hmap⟩ := h
  let Y := stateComplex X S
  have H := (Y.delete_one_face_pathRel f hr).mpr hq
  let g := eraseStateRelabel X S f
  exact ⟨_,g.mapPathRel H,by rw [List.map_map]; exact hmap⟩

variable [Fintype V] [DecidableEq V]

/-- The minimum actual null support has no rational 2-cycle,
using the real selective-density redundancy theorem, not merely
a homological or group-rank condition. -/
theorem MinimumNullState.rational_free (N : MinimumNullState X a w)
    (flag : Bool) (hd : X.SelectiveDensity flag) :
    ((stateComplex X N.state).boundary2 (K:=ℚ)).ker=⊥ := by
  classical
  by_contra hn
  let Y := stateComplex X N.state
  obtain ⟨f,hf⟩ := Y.selective_rational_cycle_redundancy flag
    (state_selective_density X N.state flag hd) hn
  have hnull := StateNull.eraseRedundant X f hf N.null
  have hmin := N.minimal _ hnull
  exact (Nat.not_le_of_gt (card_erase_lt_of_mem f.2)) hmin

/-- Ambient rational face columns in the minimum state are genuinely
independent, including their original retained-cell labels. -/
theorem MinimumNullState.column_independent (N : MinimumNullState X a w)
    (flag : Bool) (hd : X.SelectiveDensity flag) :
    LinearIndependent ℚ (fun f : OldFace N.state => X.faceChain (K:=ℚ) f.1) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg f
  have hker := N.rational_free X flag hd
  have hz : (stateComplex X N.state).boundary2 g=0 := by
    funext e
    have h := congrArg (fun x : E → ℚ => x e.1) hg
    change (∑ f : OldFace N.state, g f • (stateComplex X N.state).faceChain f) e=0
    change (∑ f : OldFace N.state, g f • X.faceChain f.1) e.1=0 at h
    simpa only [Finset.sum_apply,Pi.smul_apply,state_faceChain] using h
  have heq : g=0 := by
    have hm : g∈((stateComplex X N.state).boundary2 (K:=ℚ)).ker := hz
    rwa [hker,Submodule.mem_bot] at hm
  exact congrFun heq f

/-- One or many genuine geometric clean leaves violate minimum-face
null support whenever their collapse history leaves the literal
root edges untouched. -/
theorem MinimumNullState.no_clean_cap_phase (N : MinimumNullState X a w)
    (flag : Bool) (hd : X.SelectiveDensity flag)
    [Nonempty E] [Nonempty (OldFace N.state)]
    (C : CapSwap N.state (fun f => X.faceChain (K:=ℚ) f))
    (K : CapSwapGeometry X N.state _ C)
    (L : CleanDiskDualData X C) (D : ℕ)
    (hD : ∀ i∈C.P, (diskSet X C i).card≤D)
    (hthree : ∀ i∈C.P, 3≤(C.D i).card)
    (hkeep : ∀ d∈w, d.1∈(capPhaseEnd X C (N.column_independent X flag hd) L D).edges) :
    C.P=∅ := by
  have hB := N.column_independent X flag hd
  have H := capPhaseHistory X C K hB L D
  have hmin := N.no_shrinking_history X H hkeep
  have hdrop := capPhase_drop X C hB L D hD hthree
  apply card_eq_zero.mp
  omega

#print axioms MinimumNullState.no_clean_cap_phase
#print axioms MinimumNullState.rational_free
#print axioms StateNull.history
#print axioms MinimumNullState.no_shrinking_history
#print axioms minimumNullState_exists
end Pruning
end
end RandomThresholds
