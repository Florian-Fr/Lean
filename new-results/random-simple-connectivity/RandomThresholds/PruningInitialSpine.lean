import RandomThresholds.PruningComponentMargin

/-! Start actual pruning from the rationally independent defining
face spine supplied by selective redundancy. All old edge labels
are retained. Genuine face-relator equivalence then transfers the
metric cover back to the original full triangular chart. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V] [Fintype V] [Fintype E] [Fintype F]
variable (X : TriComplex V E F)

noncomputable def fullEdgeState (P : Set F) : FaceState X.incident := by
  classical
  exact ⟨Finset.univ,Finset.univ.filter fun f => f ∈ P,fun _ _ e _ => Finset.mem_univ e⟩

noncomputable abbrev fullState := fullEdgeState X Set.univ

noncomputable def fullEdgeState_edgeEquiv (P : Set F) : StateEdge X (fullEdgeState X P) ≃ E where
  toFun := Subtype.val
  invFun e := ⟨e,Finset.mem_univ e⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def fullEdgeState_faceEquiv (P : Set F) : StateFace X (fullEdgeState X P) ≃ P := by
  classical
  exact {
    toFun := fun f => ⟨f.1,by have h := f.2; simpa [fullEdgeState] using h⟩
    invFun := fun f => ⟨f.1,by simp [fullEdgeState,f.2]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

noncomputable def fullEdgeState_relabel (P : Set F) :
    (stateComplex X (fullEdgeState X P)).CellRelabel (X.restrictFaces P) where
  vertex := Equiv.refl _
  edge := fullEdgeState_edgeEquiv X P
  face := fullEdgeState_faceEquiv X P
  endpoints _ _ := rfl
  boundaries _ _ := rfl

/-- Rational H2-free actual defining face spine gives independence of
its ambient cellular boundary columns, by the exact finite-domain
boundary map, with no assumption about local homology simplification. -/
theorem fullEdgeState_independent (P : Set F) [Fintype P]
    (hk : ((X.restrictFaces P).boundary2 (K := ℚ)).ker = ⊥) :
    LinearIndependent ℚ (fun f : OldFace (fullEdgeState X P) => X.faceChain (K := ℚ) f.1) := by
  classical
  let Y := X.restrictFaces P
  have hB : LinearIndependent ℚ (fun f : P => X.faceChain (K := ℚ) f.1) := by
    rw [linearIndependent_iff']
    intro s c hz f hf
    let x : P → ℚ := fun g => if g ∈ s then c g else 0
    have hx : Y.boundary2 x = 0 := by
      change (∑ g : P, x g • Y.faceChain (K := ℚ) g) = 0
      have he : (∑ g : P, x g • Y.faceChain (K := ℚ) g) = ∑ g ∈ s, c g • X.faceChain (K := ℚ) g.1 := by
        simp only [x,ite_smul,zero_smul,Finset.sum_ite_mem,Finset.univ_inter]
        rfl
      exact he.trans hz
    rw [LinearMap.ker_eq_bot] at hk
    have h := hk (hx.trans (map_zero Y.boundary2).symm)
    have H := congrFun h f
    simpa [x,hf] using H
  exact hB.comp (fullEdgeState_faceEquiv X P) (fullEdgeState_faceEquiv X P).injective

/-- The full original chart and the rationally independent defining
face spine are actual mutually redundant states with identical edges. -/
theorem fullEdgeState_definingSwap (P : Set F) (hP : X.DefiningFaceSet P) :
    StateSwap X (fullState X) (fullEdgeState X P) := by
  classical
  refine ⟨rfl,?_,?_⟩
  · intro f
    let Y := X.restrictFaces P
    have h : Y.PathRel (X.start (X.boundary f.1 0)) (X.start (X.boundary f.1 0))
        (X.faceWord f.1) [] := by
      by_cases hf : f.1 ∈ P
      · exact PathRel.triangle (X := Y) ⟨f.1,hf⟩
      · exact hP f.1 hf
    let r := (fullEdgeState_relabel X P).symm
    have H := r.mapPathRel h
    -- Transport to shared old edge labels, where endpoints and faces agree literally.
    change (stateComplex X (fullEdgeState X P)).PathRel _ _ _ [] at H
    have hword : (X.faceWord f.1).map r.dart = (stateComplex X (fullState X)).faceWord f := rfl
    rw [hword] at H
    exact H
  · intro f
    let g : StateFace X (fullState X) :=
      ⟨f.1,by simp [fullState,fullEdgeState]⟩
    exact PathRel.triangle (X := stateComplex X (fullState X)) g

/-- Initial configuration on the defining rational spine, with the
genuinely empty frozen union. -/
noncomputable def initialConfig (P : Set F) [Fintype P]
    (hk : ((X.restrictFaces P).boundary2 (K := ℚ)).ker = ⊥) (M : ℕ) :
    ActiveConfig X M := by
  let fr : FrozenFaces X (fullEdgeState X P) :=
    ⟨∅,Finset.empty_subset _,by simp⟩
  refine ⟨fullEdgeState X P,fr,fullEdgeState_independent X P hk,?_,?_⟩
  · intro Q hQ _
    have h : Q = ∅ := Finset.subset_empty.mp hQ
    simp [h]
  · intro f hf
    exact False.elim (Finset.notMem_empty _ hf)

/-- A genuinely connected ambient chart remains connected on the
initial defining face spine, because the actual old graph is unchanged. -/
theorem fullEdgeState_connected (P : Set F) (hc : X.GraphConnected) :
    (stateComplex X (fullEdgeState X P)).GraphConnected := by
  intro a b
  obtain ⟨w,hw⟩ := hc a b
  have H : (X.restrictFaces P).Walk a b w := (X.restrict_walk_iff _).mpr hw
  exact ⟨_,(fullEdgeState_relabel X P).symm.mapWalk H⟩

/-- Transfer any actual thin-cover certificate across a genuine
face-only change, preserving the entire lifted graph. -/
noncomputable def ThinVoltageCertificate.extendSwap {S T : FaceState X.incident} {m : ℕ}
    (Q : ThinVoltageCertificate X T m) (R : StateSwap X S T) :
    ThinVoltageCertificate X S m := by
  let φ := R.extend X Q.voltage
  have he : φ.graph X = Q.voltage.graph X := R.extend_graph X Q.voltage
  exact ⟨Q.G,φ,Q.tree,Q.isTree,he.symm ▸ Q.tree_le,he.symm ▸ Q.intervals⟩

#print axioms fullEdgeState_independent
#print axioms fullEdgeState_definingSwap
#print axioms initialConfig
#print axioms ThinVoltageCertificate.extendSwap
end RandomThresholds.Pruning
