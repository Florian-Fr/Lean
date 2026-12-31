import RandomThresholds.LocalGlobalMinimalSupport
import RandomThresholds.TopologyCollapse

/-! No free edge of an actual minimum support can lie off the specified
word. The retraction and its effect on the literal word are essential. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} {X : TriComplex V E F} (p : X.FreePair)

theorem FreePair.lift_walk {a b : V} {w : List (Dart E)} (h : X.Walk a b w)
    (hh : ∀ d ∈ w, d.1 ≠ p.removedEdge) :
    ∃ q, p.collapse.Walk a b q ∧ q.map p.inclusion.dart = w := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons d hp ih =>
    obtain ⟨q,hq,heq⟩ := ih (fun d hd => hh d (by simp [hd]))
    let k := p.includedDart d (hh d (by simp))
    refine ⟨k::q,.cons k hq,?_⟩
    rw [List.map_cons,heq]
    rfl

theorem FreePair.lift_null {a : V} {w : List (Dart E)} (h : X.PathRel a a w [])
    (hh : ∀ d ∈ w, d.1 ≠ p.removedEdge) :
    ∃ q, p.collapse.PathRel a a q [] ∧ q.map p.inclusion.dart = w := by
  obtain ⟨q,hq,heq⟩ := p.lift_walk h.valid.1 hh
  have H := p.inclusion.toWordMorphism.left_inverse_of_darts p.retraction
    p.retraction_inclusion_dart (WordClass.mk hq)
  change p.retraction.mapClass (p.collapse.evalWord X p.inclusion.dartClass q hq) = _ at H
  rw [p.inclusion.evalWord_eq] at H
  have hn : WordClass.mk (p.inclusion.mapWalk hq) = WordClass.id a := by
    subst w
    exact WordClass.sound h
  rw [hn,p.retraction.mapClass_id] at H
  exact ⟨q,WordClass.eq_of_mk hq (.nil _) H.symm,heq⟩

end TriComplex
namespace Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable {X : TriComplex V E F} {S : FaceState X.incident}

def eraseNullPair (p : (stateComplex X S).FreePair) : FaceState X.incident where
  edges := S.edges.erase p.removedEdge.1
  faces := S.faces.erase p.face.1
  closed g hg e he := by
    have hf := (Finset.mem_erase.mp hg).2
    have hE := S.closed g hf e he
    refine Finset.mem_erase.mpr ⟨?_,hE⟩
    intro h
    have hi := (state_incident_iff X S ⟨e,hE⟩ ⟨g,hf⟩).mpr he
    obtain ⟨i,hi⟩ := hi
    have eqf := p.free ⟨g,hf⟩ i (hi.trans (Subtype.ext h))
    exact (Finset.mem_erase.mp hg).1 (congrArg Subtype.val eqf)

def eraseNullPair_relabel (p : (stateComplex X S).FreePair) :
    p.collapse.CellRelabel (stateComplex X (eraseNullPair p)) where
  vertex := Equiv.refl _
  edge :=
    { toFun := fun e => ⟨e.1.1,Finset.mem_erase.mpr ⟨fun h => e.2 (Subtype.ext h),e.1.2⟩⟩
      invFun := fun e => ⟨⟨e.1,(Finset.mem_erase.mp e.2).2⟩,
        fun h => (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  face :=
    { toFun := fun f => ⟨f.1.1,Finset.mem_erase.mpr ⟨fun h => f.2 (Subtype.ext h),f.1.2⟩⟩
      invFun := fun f => ⟨⟨f.1,(Finset.mem_erase.mp f.2).2⟩,
        fun h => (Finset.mem_erase.mp f.2).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  endpoints _ _ := rfl
  boundaries _ _ := rfl

theorem MinimalNullState.freePair_used {a : V} {w : List (Dart E)}
    (H : MinimalNullState X a w S) (p : (stateComplex X S).FreePair) :
    ∃ d ∈ w, d.1 = p.removedEdge.1 := by
  classical
  by_contra hh
  obtain ⟨q,hq,heq⟩ := H.null
  have havoid : ∀ d ∈ q, d.1 ≠ p.removedEdge := by
    intro d hd he
    apply hh
    refine ⟨(stateCellMap X S).dart d,?_,congrArg Subtype.val he⟩
    rw [← heq]
    exact List.mem_map.mpr ⟨d,hd,rfl⟩
  obtain ⟨u,hu,hueq⟩ := p.lift_null hq havoid
  let R := eraseNullPair_relabel p
  have hnew : NullSupportingState X a w (eraseNullPair p) := by
    refine ⟨u.map R.dart,?_,?_⟩
    · simpa [R,eraseNullPair_relabel] using R.mapPathRel hu
    · rw [List.map_map,← heq,← hueq,List.map_map]
      rfl
  have Hmin := H.faces_min _ hnew
  change S.faces.card ≤ (S.faces.erase p.face.1).card at Hmin
  rw [Finset.card_erase_of_mem p.face.2] at Hmin
  have := Finset.card_pos.mpr ⟨p.face.1,p.face.2⟩
  omega

#print axioms TriComplex.FreePair.lift_null
#print axioms MinimalNullState.freePair_used
end Pruning
end RandomThresholds
