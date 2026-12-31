import RandomThresholds.PruningMinimumRelabel
import RandomThresholds.LocalGlobalAmbientPureSupport

namespace RandomThresholds.Pruning
open TriComplex Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F W D H : Type} {X : TriComplex V E F} {Y : TriComplex W D H}
variable [DecidableEq E] [DecidableEq F] [DecidableEq D] [DecidableEq H]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable (g : X.CellRelabel Y) (S : FaceState X.incident) (c : PureClass X S)

def relabelPureFaces : Finset H := by
  classical
  exact ((S.faces.attach.filter (fun f=>pureClass (X:=X) f=c)).image (fun f=>g.face f.1))

theorem relabelPureFaces_mem (f : H) :
    f∈relabelPureFaces g S c ↔ ∃ q : StateFace X S, pureClass q=c ∧ g.face q.1=f := by
  classical
  unfold relabelPureFaces
  simp only [mem_image,mem_filter,mem_attach,true_and]

theorem relabelPureFaces_subset :
    relabelPureFaces g S c ⊆ (relabelState g S).faces := by
  intro f hf
  obtain ⟨q,hq,rfl⟩ := (relabelPureFaces_mem g S c f).mp hf
  exact mem_map.mpr ⟨q.1,q.2,rfl⟩

theorem relabelPureFaces_adjacency (f : H) (hf : f∈relabelPureFaces g S c)
    (h : H) (hh : h∈(relabelState g S).faces) (e : D)
    (hef : Y.incident e f) (heh : Y.incident e h) :
    h∈relabelPureFaces g S c := by
  obtain ⟨q,hq,rfl⟩ := (relabelPureFaces_mem g S c f).mp hf
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hh
  change Y.incident e (g.face t) at heh
  obtain ⟨i,hi⟩ := hef
  obtain ⟨j,hj⟩ := heh
  have hb := congrArg Prod.fst (g.boundaries q.1 i)
  have hd := congrArg Prod.fst (g.boundaries t j)
  have hEq : (X.boundary q.1 i).1 = (X.boundary t j).1 :=
    g.edge.injective ((hb.trans hi).trans (hd.trans hj).symm)
  let d : StateEdge X S := ⟨(X.boundary q.1 i).1,S.closed q.1 q.2 _ ⟨i,rfl⟩⟩
  let t' : StateFace X S := ⟨t,ht⟩
  have h1 : (stateComplex X S).incident d q := ⟨i,rfl⟩
  have h2 : (stateComplex X S).incident d t' := ⟨j,Subtype.ext hEq.symm⟩
  exact (relabelPureFaces_mem g S c _).mpr
    ⟨t', (pureClass_eq.mpr (.rel _ _ ⟨d,h2,h1⟩)).trans hq,rfl⟩

#print axioms relabelPureFaces_adjacency
end
end RandomThresholds.Pruning
