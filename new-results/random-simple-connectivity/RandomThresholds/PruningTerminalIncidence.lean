import RandomThresholds.PruningTerminalBlocks

/-! Actual chosen spanning-tree connectors, with all unchosen connector
identities retained as chord labels (including parallel incidence edges).
The orientation is original vertex to normalized vertex-space. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open SimpleGraph
variable {V E F : Type} (X : TriComplex V E F)
variable [LinearOrder V] [LinearOrder X.normalize.GraphComponent]

theorem terminalSrc_lt_dst (n : X.NormalVertex) :
    X.terminalSrc n < X.terminalDst n :=
  Sum.Lex.inl_lt_inr _ _

variable (A : SimpleGraph X.TerminalIndex) (hA : A ≤ X.terminalIncidence)

include hA in
theorem terminal_choose_connector (k : Pruning.BaseTreeEdge A) :
    ∃ n : X.NormalVertex, X.terminalSrc n = k.1.1 ∧ X.terminalDst n = k.1.2 := by
  obtain ⟨n,hn⟩ := hA k.2.1
  rcases hn with h|h
  · exact ⟨n,h⟩
  · have he := X.terminalSrc_lt_dst n
    rw [h.1,h.2] at he
    exact False.elim (lt_asymm he k.2.2)

noncomputable def terminalTreeConnector (k : Pruning.BaseTreeEdge A) : X.NormalVertex :=
  (X.terminal_choose_connector A hA k).choose

theorem terminalTreeConnector_src (k : Pruning.BaseTreeEdge A) :
    X.terminalSrc (X.terminalTreeConnector A hA k) = k.1.1 :=
  (X.terminal_choose_connector A hA k).choose_spec.1

theorem terminalTreeConnector_dst (k : Pruning.BaseTreeEdge A) :
    X.terminalDst (X.terminalTreeConnector A hA k) = k.1.2 :=
  (X.terminal_choose_connector A hA k).choose_spec.2

theorem terminalTreeConnector_injective : Function.Injective (X.terminalTreeConnector A hA) := by
  intro k l h
  apply Subtype.ext
  apply Prod.ext
  · rw [← X.terminalTreeConnector_src A hA k,← X.terminalTreeConnector_src A hA l,h]
  · rw [← X.terminalTreeConnector_dst A hA k,← X.terminalTreeConnector_dst A hA l,h]

abbrev TerminalChord := {n : X.NormalVertex // n ∉ Set.range (X.terminalTreeConnector A hA)}

noncomputable def terminalConnectorEquiv :
    Pruning.BaseTreeEdge A ⊕ X.TerminalChord A hA ≃ X.NormalVertex :=
  Equiv.ofBijective
    (Sum.elim (X.terminalTreeConnector A hA) Subtype.val) (by
      constructor
      · intro k l h
        rcases k with k|k <;> rcases l with l|l
        · exact congrArg Sum.inl (X.terminalTreeConnector_injective A hA h)
        · exact False.elim (l.2 ⟨_,h⟩)
        · exact False.elim (k.2 ⟨_,h.symm⟩)
        · exact congrArg Sum.inr (Subtype.ext h)
      · intro n
        classical
        by_cases h : n ∈ Set.range (X.terminalTreeConnector A hA)
        · obtain ⟨k,rfl⟩ := h
          exact ⟨.inl k,rfl⟩
        · exact ⟨.inr ⟨n,h⟩,rfl⟩)

def terminalSourcePort (n : X.NormalVertex) : X.terminalV (X.terminalSrc n) := PUnit.unit
def terminalTargetPort (n : X.NormalVertex) : X.terminalV (X.terminalDst n) := ⟨n,rfl⟩

/-- Genuine source/target ports on every actual tree connector and
actual non-tree connector. -/
noncomputable def terminalPorts :
    Pruning.GraphPorts X.terminalV A
      (fun j : X.TerminalChord A hA => X.terminalSrc j.1)
      (fun j : X.TerminalChord A hA => X.terminalDst j.1) where
  treeStart k := (X.terminalTreeConnector_src A hA k) ▸ X.terminalSourcePort (X.terminalTreeConnector A hA k)
  treeFinish k := (X.terminalTreeConnector_dst A hA k) ▸ X.terminalTargetPort (X.terminalTreeConnector A hA k)
  chordStart j := X.terminalSourcePort j.1
  chordFinish j := X.terminalTargetPort j.1
  chord_ne j h := (X.terminalSrc_lt_dst j.1).ne (congrArg Sigma.fst h)

noncomputable def terminalGraphAssembly :
    TriComplex (Sigma X.terminalV)
      (Pruning.AssemblyEdge X.terminalE A (J := X.TerminalChord A hA)) (Sigma X.terminalF) :=
  Pruning.graphAssembly X.terminalV X.terminalE X.terminalF X.terminalBlock A
    (fun j => X.terminalSrc j.1) (fun j => X.terminalDst j.1) (X.terminalPorts A hA)

/-- Exact edge relabeling of the extracted graph of spaces onto the
genuine point-gluing assembly. -/
noncomputable def terminalGraphEdgeEquiv :
    Pruning.AssemblyEdge X.terminalE A (J := X.TerminalChord A hA) ≃ X.PointEdge :=
  Equiv.sumCongr X.terminalEdgeEquiv.symm (X.terminalConnectorEquiv A hA)

theorem terminalVertexEquiv_src (n : X.NormalVertex) :
    X.terminalVertexEquiv (.inl (X.normalProjection n)) = ⟨X.terminalSrc n,X.terminalSourcePort n⟩ := rfl

theorem terminalVertexEquiv_dst (n : X.NormalVertex) :
    X.terminalVertexEquiv (.inr n) = ⟨X.terminalDst n,X.terminalTargetPort n⟩ := rfl

/-- Exact endpoints of all actual relabeled graph-of-spaces edges. -/
theorem terminalGraphEndpoint (e : Pruning.AssemblyEdge X.terminalE A (J := X.TerminalChord A hA))
    (b : Bool) :
    X.terminalVertexEquiv.symm ((X.terminalGraphAssembly A hA).endpoint e b) =
      X.pointAssembly.endpoint (X.terminalGraphEdgeEquiv A hA e) b := by
  rcases e with ⟨i,e⟩|k
  · cases i with
    | inl _ => exact e.elim
    | inr c => rfl
  · rcases k with k|j
    · cases b
      · change X.terminalVertexEquiv.symm (⟨k.1.1,(X.terminalTreeConnector_src A hA k) ▸
          X.terminalSourcePort (X.terminalTreeConnector A hA k)⟩) =
          .inl (X.normalProjection (X.terminalTreeConnector A hA k))
        have hcast {i j : X.TerminalIndex} (h : i = j) (v : X.terminalV i) :
            (⟨j,h ▸ v⟩ : Sigma X.terminalV) = ⟨i,v⟩ := by subst j; rfl
        rw [hcast,← X.terminalVertexEquiv_src,Equiv.symm_apply_apply]
      · change X.terminalVertexEquiv.symm (⟨k.1.2,(X.terminalTreeConnector_dst A hA k) ▸
          X.terminalTargetPort (X.terminalTreeConnector A hA k)⟩) =
          .inr (X.terminalTreeConnector A hA k)
        have hcast {i j : X.TerminalIndex} (h : i = j) (v : X.terminalV i) :
            (⟨j,h ▸ v⟩ : Sigma X.terminalV) = ⟨i,v⟩ := by subst j; rfl
        rw [hcast,← X.terminalVertexEquiv_dst,Equiv.symm_apply_apply]
    · cases b <;> rfl

/-- Exact face-boundary labels under the extracted graph-of-spaces
cell relabeling. -/
theorem terminalGraphBoundary (f : Sigma X.terminalF) (i : Fin 3) :
    (X.terminalGraphEdgeEquiv A hA ((X.terminalGraphAssembly A hA).boundary f i).1,
      ((X.terminalGraphAssembly A hA).boundary f i).2) =
      X.pointAssembly.boundary (X.terminalFaceEquiv.symm f) i := by
  rcases f with ⟨c,f⟩
  cases c with
  | inl _ => exact f.elim
  | inr _ => rfl

#print axioms terminalConnectorEquiv
#print axioms terminalGraphEndpoint
#print axioms terminalGraphBoundary
end RandomThresholds.TriComplex
