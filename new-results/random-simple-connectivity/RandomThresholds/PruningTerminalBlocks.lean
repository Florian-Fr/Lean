import RandomThresholds.PruningComponents

/-! Exact vertex-space family and multigraph of connector incidences
for the normalized point-gluing assembly, with actual spanning tree
chosen from the genuine incidence graph. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open SimpleGraph
variable {V E F : Type} (X : TriComplex V E F)

abbrev TerminalIndex := Lex (V ⊕ X.normalize.GraphComponent)

def terminalV (i : X.TerminalIndex) : Type :=
  match ofLex i with
  | .inl _ => PUnit
  | .inr c => X.normalize.ComponentV c

def terminalE (i : X.TerminalIndex) : Type :=
  match ofLex i with
  | .inl _ => Empty
  | .inr c => X.normalize.ComponentE c

def terminalF (i : X.TerminalIndex) : Type :=
  match ofLex i with
  | .inl _ => Empty
  | .inr c => X.normalize.ComponentF c

def terminalBlock (i : X.TerminalIndex) :
    TriComplex (X.terminalV i) (X.terminalE i) (X.terminalF i) :=
  match i with
  | .inl _ =>
    { endpoint := fun e => e.elim, endpoint_ne := fun e => e.elim
      boundary := fun f => f.elim, cyclic := fun f => f.elim
      edge_inj := fun f => f.elim, corner_inj := fun f => f.elim }
  | .inr c => X.normalize.componentComplex c

theorem terminalBlock_nonempty (i : X.TerminalIndex) : Nonempty (X.terminalV i) := by
  cases i with
  | inl _ => exact ⟨PUnit.unit⟩
  | inr c => exact X.normalize.component_nonempty c

theorem terminalBlock_connected (i : X.TerminalIndex) (b c : X.terminalV i) :
    ∃ w, (X.terminalBlock i).Walk b c w := by
  cases i with
  | inl _ =>
    cases b; cases c
    exact ⟨[],.nil _⟩
  | inr i => exact X.normalize.component_connected i b c

noncomputable def terminalRoot (i : X.TerminalIndex) : X.terminalV i :=
  Classical.choice (X.terminalBlock_nonempty i)

noncomputable def terminalRootPaths (i : X.TerminalIndex) :
    (X.terminalBlock i).RootPaths (X.terminalRoot i) := by
  classical
  let q (v : X.terminalV i) : (X.terminalBlock i).EdgeWord (X.terminalRoot i) v :=
    if h : v = X.terminalRoot i then ⟨[],h.symm ▸ Walk.nil (X.terminalRoot i)⟩
    else ⟨(X.terminalBlock_connected i (X.terminalRoot i) v).choose,
      (X.terminalBlock_connected i (X.terminalRoot i) v).choose_spec⟩
  refine ⟨q,?_⟩
  simp [q]

/-- Label of the genuine vertex-space containing a point in the
point-gluing assembly. -/
def terminalLabel : X.PointVertex → X.TerminalIndex
  | .inl v => toLex (.inl v)
  | .inr n => toLex (.inr (X.normalize.componentVertex n))

def terminalVertexEquiv : X.PointVertex ≃ Σ i : X.TerminalIndex, X.terminalV i where
  toFun
    | .inl v => ⟨toLex (.inl v),PUnit.unit⟩
    | .inr n => ⟨toLex (.inr (X.normalize.componentVertex n)),⟨n,rfl⟩⟩
  invFun v := match v with
    | ⟨.inl v,_⟩ => .inl v
    | ⟨.inr _,n⟩ => .inr n.1
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with ⟨i,v⟩
    cases i with
    | inl _ => cases v; rfl
    | inr i => rcases v with ⟨n,hn⟩; subst i; rfl

/-- Actual original edge labels partition into sheet edges of the
actual normalized components. -/
def terminalEdgeEquiv : E ≃ Σ i : X.TerminalIndex, X.terminalE i where
  toFun e := ⟨toLex (.inr (X.normalize.componentEdge e)),⟨e,rfl⟩⟩
  invFun e := match e with
    | ⟨.inl _,e⟩ => e.elim
    | ⟨.inr _,e⟩ => e.1
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨i,e⟩
    cases i with
    | inl _ => exact e.elim
    | inr i => rcases e with ⟨e,he⟩; subst i; rfl

def terminalFaceEquiv : F ≃ Σ i : X.TerminalIndex, X.terminalF i where
  toFun f := ⟨toLex (.inr (X.normalize.componentFace f)),⟨f,rfl⟩⟩
  invFun f := match f with
    | ⟨.inl _,f⟩ => f.elim
    | ⟨.inr _,f⟩ => f.1
  left_inv _ := rfl
  right_inv f := by
    rcases f with ⟨i,f⟩
    cases i with
    | inl _ => exact f.elim
    | inr i => rcases f with ⟨f,hf⟩; subst i; rfl

def terminalSrc (n : X.NormalVertex) : X.TerminalIndex := toLex (.inl (X.normalProjection n))
def terminalDst (n : X.NormalVertex) : X.TerminalIndex := toLex (.inr (X.normalize.componentVertex n))

/-- The simple incidence graph has one adjacency for every actual
connector pair. Multiple actual connectors are preserved separately. -/
def terminalIncidence : SimpleGraph X.TerminalIndex where
  Adj i j := ∃ n : X.NormalVertex,
    (X.terminalSrc n = i ∧ X.terminalDst n = j) ∨
    (X.terminalSrc n = j ∧ X.terminalDst n = i)
  symm := ⟨fun {_i _j} ⟨n,h⟩ => ⟨n,h.symm⟩⟩
  loopless := ⟨fun _ ⟨n,h⟩ => by
    rcases h with h|h <;> have he := h.1.trans h.2.symm <;>
      change Sum.inl (X.normalProjection n) = Sum.inr (X.normalize.componentVertex n) at he <;> cases he⟩

theorem terminalLabel_surj : Function.Surjective X.terminalLabel := by
  intro i
  obtain ⟨v,hv⟩ := X.terminalVertexEquiv.surjective ⟨i,X.terminalRoot i⟩
  refine ⟨v,?_⟩
  cases v <;> exact congrArg Sigma.fst hv

theorem pointAssembly_connected (hc : ∀ u v : V, ∃ w, X.Walk u v w) (u v : X.PointVertex) :
    ∃ w, X.pointAssembly.Walk u v w := by
  obtain ⟨w,hw⟩ := hc (X.pointProjection u) (X.pointProjection v)
  let q := (X.pointLeg u).inv.comp
    ((X.pointLiftMorphism.mapClass (WordClass.mk hw)).comp (X.pointLeg v))
  induction q using Quotient.inductionOn with
  | _ q => exact ⟨q.1,q.2⟩

theorem terminalLabel_edge (d : Dart X.PointEdge) :
    X.terminalLabel (X.pointAssembly.start d) = X.terminalLabel (X.pointAssembly.finish d) ∨
      X.terminalIncidence.Adj (X.terminalLabel (X.pointAssembly.start d)) (X.terminalLabel (X.pointAssembly.finish d)) := by
  rcases d with ⟨e,b⟩
  cases e with
  | inl e =>
    left
    change toLex (Sum.inr (α := V) (X.normalize.componentVertex (X.normalize.endpoint e b))) =
      toLex (Sum.inr (α := V) (X.normalize.componentVertex (X.normalize.endpoint e (!b))))
    rw [X.normalize.component_endpoint,X.normalize.component_endpoint]
  | inr n =>
    right
    cases b
    · exact ⟨n,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨n,Or.inr ⟨rfl,rfl⟩⟩

theorem terminalIncidence_connected [Nonempty V]
    (hc : ∀ u v : V, ∃ w, X.Walk u v w) : X.terminalIncidence.Connected := by
  let : Nonempty X.TerminalIndex := ⟨toLex (.inl (Classical.choice inferInstance))⟩
  refine ⟨?_⟩
  intro i j
  obtain ⟨u,rfl⟩ := X.terminalLabel_surj i
  obtain ⟨v,rfl⟩ := X.terminalLabel_surj j
  obtain ⟨w,hw⟩ := X.pointAssembly_connected hc u v
  have hh := X.pointAssembly.walk_reachable hw
  apply Pruning.reachable_project X.terminalLabel _ hh
  intro a b h
  obtain ⟨d,rfl,rfl⟩ := h
  exact X.terminalLabel_edge d

#print axioms terminalBlock_connected
#print axioms terminalVertexEquiv
#print axioms terminalIncidence_connected
end RandomThresholds.TriComplex
