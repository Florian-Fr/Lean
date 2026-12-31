import RandomThresholds.PruningMinimumNull
import RandomThresholds.PruningFiniteFlagChart

namespace RandomThresholds.Pruning
open TriComplex Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F W D H : Type} {X : TriComplex V E F} {Y : TriComplex W D H}
variable [DecidableEq E] [DecidableEq F] [DecidableEq D] [DecidableEq H]
variable (g : X.CellRelabel Y)

def relabelState (S : FaceState X.incident) : FaceState Y.incident where
  edges := S.edges.map g.edge.toEmbedding
  faces := S.faces.map g.face.toEmbedding
  closed f hf e he := by
    obtain ⟨f',hf',rfl⟩ := mem_map.mp hf
    obtain ⟨i,hi⟩ := he
    have hb := congrArg Prod.fst (g.boundaries f' i)
    refine mem_map.mpr ⟨(X.boundary f' i).1,S.closed _ hf' _ ⟨i,rfl⟩,?_⟩
    exact hb.trans hi

@[simp] theorem relabelState_symm (S : FaceState X.incident) :
    relabelState g.symm (relabelState g S)=S := by
  apply FaceState.ext_sets
  · ext e
    simp [relabelState,CellRelabel.symm,Equiv.toEmbedding]
  · ext f
    simp [relabelState,CellRelabel.symm,Equiv.toEmbedding]

def stateRelabel (S : FaceState X.incident) :
    (stateComplex X S).CellRelabel (stateComplex Y (relabelState g S)) where
  vertex := g.vertex
  edge := {
    toFun := fun e => ⟨g.edge e.1,mem_map.mpr ⟨e.1,e.2,rfl⟩⟩
    invFun := fun e => ⟨g.edge.symm e.1,by
      obtain ⟨d,hd,hEq⟩ := mem_map.mp e.2
      change g.edge d=e.1 at hEq
      rwa [← hEq,Equiv.symm_apply_apply]⟩
    left_inv := fun e=>Subtype.ext (g.edge.symm_apply_apply e.1)
    right_inv := fun e=>Subtype.ext (g.edge.apply_symm_apply e.1) }
  face := {
    toFun := fun f => ⟨g.face f.1,mem_map.mpr ⟨f.1,f.2,rfl⟩⟩
    invFun := fun f => ⟨g.face.symm f.1,by
      obtain ⟨d,hd,hEq⟩ := mem_map.mp f.2
      change g.face d=f.1 at hEq
      rwa [← hEq,Equiv.symm_apply_apply]⟩
    left_inv := fun f=>Subtype.ext (g.face.symm_apply_apply f.1)
    right_inv := fun f=>Subtype.ext (g.face.apply_symm_apply f.1) }
  endpoints e b := g.endpoints e.1 b
  boundaries f i := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (g.boundaries f.1 i))
    · change (X.boundary f.1 i).2 = (Y.boundary (g.face f.1) i).2
      exact congrArg Prod.snd (g.boundaries f.1 i)

theorem StateNull.relabel {a : V} {w : List (Dart E)} {S : FaceState X.incident}
    (h : StateNull X S a w) :
    StateNull Y (relabelState g S) (g.vertex a) (w.map g.dart) := by
  obtain ⟨q,hq,hmap⟩ := h
  let r := stateRelabel g S
  refine ⟨q.map r.dart,r.mapPathRel hq,?_⟩
  rw [List.map_map,← hmap,List.map_map]
  rfl

def MinimumNullState.relabel {a : V} {w : List (Dart E)}
    (N : MinimumNullState X a w) : MinimumNullState Y (g.vertex a) (w.map g.dart) where
  state := relabelState g N.state
  null := N.null.relabel g
  minimal T hT := by
    have H := hT.relabel g.symm
    have hw : (w.map g.dart).map g.symm.dart=w := by
      rw [List.map_map,show g.symm.dart ∘ g.dart=id from funext g.dart_symm_dart,List.map_id]
    rw [hw,show g.symm.vertex (g.vertex a)=a from g.vertex.symm_apply_apply a] at H
    have hm := N.minimal _ H
    simpa [relabelState] using hm

#print axioms MinimumNullState.relabel
#print axioms stateRelabel
end
end RandomThresholds.Pruning
