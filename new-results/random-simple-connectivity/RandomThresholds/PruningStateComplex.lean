import RandomThresholds.PruningTerminalSharpMetric
import RandomThresholds.PruningFaceSwapVoltage
import RandomThresholds.PruningVoltageScheduleMetric

/-! Realize finite retained edge/face states as actual triangular cell
complexes. A partial simultaneous round cut out by a finite subfamily
has exactly the expected residual cell labels. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type*} [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) (S : FaceState X.incident)

abbrev StateEdge := {e : E // e ∈ S.edges}
abbrev StateFace := {f : F // f ∈ S.faces}

def stateComplex : TriComplex V (StateEdge X S) (StateFace X S) where
  endpoint e := X.endpoint e.1
  endpoint_ne e := X.endpoint_ne e.1
  boundary f i := (⟨(X.boundary f.1 i).1,S.closed f.1 f.2 _ ⟨i,rfl⟩⟩,(X.boundary f.1 i).2)
  cyclic f i := X.cyclic f.1 i
  edge_inj f _ _ h := X.edge_inj f.1 (congrArg Subtype.val h)
  corner_inj f := X.corner_inj f.1

def stateCellMap : (stateComplex X S).CellMap X where
  vertex := id
  edge := Subtype.val
  face := Subtype.val
  endpoint_comm _ _ := rfl
  boundary_comm _ _ := rfl

variable {S} (P : FreeStep S)

def FreeStep.partial (Q : Finset F) (hQ : Q ⊆ P.remove) : FreeStep S where
  remove := Q
  pivot := P.pivot
  sub := fun _ hf => P.sub (hQ hf)
  incident := fun f hf => P.incident f (hQ hf)
  unique := fun f hf => P.unique f (hQ hf)

theorem FreeStep.partial_reduced_subset (Q : Finset F) (hQ : Q ⊆ P.remove) :
    P.reduced.edges ⊆ (P.partial X Q hQ).reduced.edges ∧
      P.reduced.faces ⊆ (P.partial X Q hQ).reduced.faces := by
  constructor
  · intro e he
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_sdiff.mpr ⟨h₁,?_⟩
    intro hi
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hi
    exact h₂ (Finset.mem_image.mpr ⟨f,hQ hf,rfl⟩)
  · intro f hf
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hf
    exact Finset.mem_sdiff.mpr ⟨h₁,fun h => h₂ (hQ h)⟩

/-- Removing one face of a parallel round leaves every other pivot
eligible, with all incidences and uniqueness unchanged. -/
def FreeStep.remainingAfter (f : F) (hf : f ∈ P.remove) :
    FreeStep ((P.partial X {f} (Finset.singleton_subset_iff.mpr hf)).reduced) where
  remove := P.remove.erase f
  pivot := P.pivot
  sub g hg := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hg
    exact Finset.mem_sdiff.mpr ⟨P.sub h₂,by change g ∉ ({f} : Finset F); simpa using h₁⟩
  incident g hg := P.incident g (Finset.mem_erase.mp hg).2
  unique g hg t ht hi := P.unique g (Finset.mem_erase.mp hg).2 t
    (Finset.mem_sdiff.mp ht).1 hi

theorem FaceState.ext_sets {inc : E → F → Prop} {S T : FaceState inc}
    (he : S.edges = T.edges) (hf : S.faces = T.faces) : S = T := by
  cases S; cases T
  cases he; cases hf
  rfl

theorem FreeStep.remainingAfter_reduced (f : F) (hf : f ∈ P.remove) :
    (P.remainingAfter X f hf).reduced = P.reduced := by
  have hunion : ({f} : Finset F) ∪ P.remove.erase f = P.remove := by
    ext g
    simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_erase]
    by_cases h : g = f
    · subst g; simp [hf]
    · simp [h]
  apply FaceState.ext_sets
  · change (S.edges \ ({f} : Finset F).image P.pivot) \
      (P.remove.erase f).image P.pivot = S.edges \ P.remove.image P.pivot
    have h : ({f} : Finset F).image P.pivot ∪ (P.remove.erase f).image P.pivot =
        P.remove.image P.pivot := by rw [← Finset.image_union,hunion]
    rw [← h]
    ext e
    simp
    tauto
  · change (S.faces \ {f}) \ P.remove.erase f = S.faces \ P.remove
    rw [← hunion]
    ext g
    simp
    tauto

/-- The actual free pair in the current triangular state chosen from
any face of the simultaneous round. -/
noncomputable def FreeStep.onePair (f : F) (hf : f ∈ P.remove) :
    (stateComplex X S).FreePair where
  face := ⟨f,P.sub hf⟩
  side := Classical.choose (P.incident f hf)
  free := by
    intro g j h
    apply Subtype.ext
    apply P.unique f hf g.1 g.2
    exact ⟨j,(congrArg Subtype.val h).trans (Classical.choose_spec (P.incident f hf))⟩

theorem FreeStep.onePair_edge (f : F) (hf : f ∈ P.remove) :
    (P.onePair X f hf).removedEdge.1 = P.pivot f := Classical.choose_spec (P.incident f hf)

noncomputable def FreeStep.onePair_edgeEquiv (f : F) (hf : f ∈ P.remove) :
    (P.onePair X f hf).EKeep ≃ StateEdge X ((P.partial X {f} (Finset.singleton_subset_iff.mpr hf)).reduced) where
  toFun e := ⟨e.1.1,Finset.mem_sdiff.mpr ⟨e.1.2,by
    change _ ∉ ({f} : Finset F).image P.pivot
    simp only [Finset.image_singleton,Finset.mem_singleton]
    intro h
    apply e.2
    exact Subtype.ext (h.trans (P.onePair_edge X f hf).symm)⟩⟩
  invFun e := ⟨⟨e.1,(Finset.mem_sdiff.mp e.2).1⟩,by
    intro h
    apply (Finset.mem_sdiff.mp e.2).2
    change _ ∈ ({f} : Finset F).image P.pivot
    simp only [Finset.image_singleton,Finset.mem_singleton]
    exact (congrArg Subtype.val h).trans (P.onePair_edge X f hf)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

def FreeStep.onePair_faceEquiv (f : F) (hf : f ∈ P.remove) :
    (P.onePair X f hf).FKeep ≃ StateFace X ((P.partial X {f} (Finset.singleton_subset_iff.mpr hf)).reduced) where
  toFun g := ⟨g.1.1,Finset.mem_sdiff.mpr ⟨g.1.2,by
    change _ ∉ ({f} : Finset F)
    simp only [Finset.mem_singleton]
    intro h
    exact g.2 (Subtype.ext h)⟩⟩
  invFun g := ⟨⟨g.1,(Finset.mem_sdiff.mp g.2).1⟩,by
    intro h
    exact (Finset.mem_sdiff.mp g.2).2 (Finset.mem_singleton.mpr (congrArg Subtype.val h))⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Actual elementary collapse and removal of the chosen singleton in
the parallel schedule have exactly equivalent cell models. -/
noncomputable def FreeStep.onePair_relabel (f : F) (hf : f ∈ P.remove) :
    (P.onePair X f hf).collapse.CellRelabel
      (stateComplex X ((P.partial X {f} (Finset.singleton_subset_iff.mpr hf)).reduced)) where
  vertex := Equiv.refl _
  edge := P.onePair_edgeEquiv X f hf
  face := P.onePair_faceEquiv X f hf
  endpoints _ _ := rfl
  boundaries _ _ := Prod.ext (Subtype.ext rfl) rfl

#print axioms FreeStep.remainingAfter_reduced
#print axioms FreeStep.onePair_relabel
end RandomThresholds.Pruning
