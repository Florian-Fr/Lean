import RandomThresholds.PruningParallelHistory

/-! A faithful voltage on each genuine finite state gives its actual
lifted graph. Shared edge voltages identify the corresponding lifted
edge identities; all inverse free-round shortcuts follow from actual
currently retained triangular relations. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F G : Type*} [DecidableEq E] [DecidableEq F] [Group G]
variable (X : TriComplex V E F)
variable {S T : FaceState X.incident}
variable (φ : StateVoltage (G := G) X S) (ψ : StateVoltage (G := G) X T)

abbrev StateVoltage.cover : TriComplex (G × V) (G × StateEdge X S) (G × StateFace X S) :=
  (stateComplex X S).voltageCover φ.val φ.faces

abbrev StateVoltage.graph : SimpleGraph (G × V) := (φ.cover X).dartGraph

def StateVoltage.agrees (h : T.edges ⊆ S.edges) : Prop :=
  ∀ e : StateEdge X T, φ.val ⟨e.1,h e.2⟩ = ψ.val e

/-- Exact coordinates of any kept dart agree in both actual covers. -/
theorem StateVoltage.kept_dart (h : T.edges ⊆ S.edges)
    (he : StateVoltage.agrees X φ ψ h)
    (d : Dart (G × StateEdge X T)) :
    let k : Dart (G × StateEdge X S) := ((d.1.1,⟨d.1.2.1,h d.1.2.2⟩),d.2)
    (φ.cover X).start k = (ψ.cover X).start d ∧
      (φ.cover X).finish k = (ψ.cover X).finish d := by
  rcases d with ⟨⟨g,e⟩,b⟩
  have he' := he e
  constructor <;> cases b <;> simp [TriComplex.start,TriComplex.finish,
    TriComplex.voltageCover,TriComplex.voltageEndpoint,stateComplex,Dart.rev,he']

theorem StateVoltage.graph_mono (h : T.edges ⊆ S.edges)
    (he : StateVoltage.agrees X φ ψ h) : ψ.graph X ≤ φ.graph X := by
  intro x y hxy
  obtain ⟨d,hs,hf⟩ := hxy
  have H := StateVoltage.kept_dart X φ ψ h he d
  exact ⟨((d.1.1,⟨d.1.2.1,h d.1.2.2⟩),d.2),H.1.trans hs,H.2.trans hf⟩

/-- An old lifted dart whose base edge survives lives in the new
lifted graph with the identical endpoints, not just isomorphic labels. -/
theorem StateVoltage.retained_adj (h : T.edges ⊆ S.edges)
    (he : StateVoltage.agrees X φ ψ h)
    (d : Dart (G × StateEdge X S)) (hd : d.1.2.1 ∈ T.edges) :
    (ψ.graph X).Adj ((φ.cover X).start d) ((φ.cover X).finish d) := by
  let k : Dart (G × StateEdge X T) := ((d.1.1,⟨d.1.2.1,hd⟩),d.2)
  have H := StateVoltage.kept_dart X φ ψ h he k
  exact ⟨k,H.1.symm,H.2.symm⟩

theorem FreeStep.edgeSubset (P : FreeStep S) : P.reduced.edges ⊆ S.edges := Finset.sdiff_subset

variable (P : FreeStep S) (θ : StateVoltage (G := G) X P.reduced)
variable (he : StateVoltage.agrees X φ θ (P.edgeSubset X))

include he in
/-- Actual simultaneous inverse round in the faithful lifted graphs,
with two surviving edges for every removed lifted edge. -/
theorem FreeStep.state_inverse {x y : G × V} (hxy : (φ.graph X).Adj x y) :
    (θ.graph X).Adj x y ∨ ∃ z, (θ.graph X).Adj x z ∧ (θ.graph X).Adj z y := by
  obtain ⟨d,hs,hf⟩ := hxy
  rw [← hs,← hf]
  by_cases hk : d.1.2.1 ∈ P.reduced.edges
  · exact Or.inl (StateVoltage.retained_adj X φ θ (P.edgeSubset X) he d hk)
  · right
    have hm : d.1.2.1 ∈ P.remove.image P.pivot := by
      by_contra h
      exact hk (Finset.mem_sdiff.mpr ⟨d.1.2.2,h⟩)
    obtain ⟨f,hf,hdf⟩ := Finset.mem_image.mp hm
    obtain ⟨i,hi⟩ := P.incident f hf
    let f' : StateFace X S := ⟨f,P.sub hf⟩
    let Z := stateComplex X S
    obtain ⟨g,hg,_⟩ := Z.face_lift_unique_side φ.val φ.faces f' i d.1.1
    let Y := φ.cover X
    let q := Y.boundary (g,f') i
    let e := Y.boundary (g,f') (i+1)
    let k := Y.boundary (g,f') ((i+1)+1)
    have h₁ : Y.finish q = Y.start e := Y.finish_boundary_cycle (g,f') i
    have h₂ : Y.finish e = Y.start k := Y.finish_boundary_cycle (g,f') (i+1)
    have h₃ : Y.finish k = Y.start q := by
      change Y.finish (Y.boundary (g,f') ((i+1)+1)) = _
      rw [Y.finish_boundary_cycle]
      have hh : ∀ j : Fin 3, ((j+1)+1)+1 = j := by decide
      rw [hh]
    have hn₁ : i+1 ≠ i := by
      have H : ∀ j : Fin 3, j+1 ≠ j := by decide
      exact H i
    have hn₂ : (i+1)+1 ≠ i := by
      have H : ∀ j : Fin 3, (j+1)+1 ≠ j := by decide
      exact H i
    have hke : e.1.2.1 ∈ P.reduced.edges := by
      change (X.boundary f (i+1)).1 ∈ _
      exact P.other_edge_retained hf ⟨i+1,rfl⟩ (fun h => hn₁ (X.edge_inj f (h.trans hi.symm)))
    have hkk : k.1.2.1 ∈ P.reduced.edges := by
      change (X.boundary f ((i+1)+1)).1 ∈ _
      exact P.other_edge_retained hf ⟨(i+1)+1,rfl⟩ (fun h => hn₂ (X.edge_inj f (h.trans hi.symm)))
    have hqe : d.1 = q.1 := by
      change _ = (Y.boundary (g,f') i).1
      rw [hg]
      exact Prod.ext rfl (Subtype.ext (hdf.symm.trans hi.symm))
    have H : ∃ z, (θ.graph X).Adj (Y.start q) z ∧ (θ.graph X).Adj z (Y.finish q) :=
      ⟨Y.finish e,by rw [h₂,← h₃]; exact (StateVoltage.retained_adj X φ θ (P.edgeSubset X) he k hkk).symm,
        by rw [h₁]; exact (StateVoltage.retained_adj X φ θ (P.edgeSubset X) he e hke).symm⟩
    by_cases hb : d.2 = q.2
    · have hh : d = q := Prod.ext hqe hb
      rwa [hh]
    · have hb' : d.2 = !q.2 := by cases h₁ : d.2 <;> cases h₂ : q.2 <;> simp_all
      have hh : d = q.rev := Prod.ext hqe hb'
      rw [hh,Y.start_rev,Y.finish_rev]
      obtain ⟨z,hxz,hzy⟩ := H
      exact ⟨z,hzy.symm,hxz.symm⟩

#print axioms StateVoltage.graph_mono
#print axioms FreeStep.state_inverse
end RandomThresholds.Pruning
