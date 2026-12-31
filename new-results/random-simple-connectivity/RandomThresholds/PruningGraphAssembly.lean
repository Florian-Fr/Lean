import RandomThresholds.PruningLiftedBlockNull

/-! A graph of actual triangular vertex spaces joined by genuine
connector edges. All cells and ports are retained. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))
variable (A : SimpleGraph I) (src dst : J → I)

abbrev BaseTreeEdge := {x : I × I // A.Adj x.1 x.2 ∧ x.1 < x.2}

/-- Every port is a point in the specified actual space. Chords may have
the same vertex-space at both ends but must join distinct actual vertices. -/
structure GraphPorts where
  treeStart : ∀ k : BaseTreeEdge A, V k.1.1
  treeFinish : ∀ k : BaseTreeEdge A, V k.1.2
  chordStart : ∀ j : J, V (src j)
  chordFinish : ∀ j : J, V (dst j)
  chord_ne : ∀ j : J,
    (⟨src j,chordStart j⟩ : Sigma V) ≠ ⟨dst j,chordFinish j⟩

variable (P : GraphPorts V A src dst)
abbrev AssemblyEdge := (Σ i, E i) ⊕ (BaseTreeEdge A ⊕ J)

def graphEndpoint : AssemblyEdge E A (J := J) → Bool → Sigma V
  | .inl ⟨i,e⟩, b => ⟨i,(X i).endpoint e b⟩
  | .inr (.inl k), false => ⟨k.1.1,P.treeStart k⟩
  | .inr (.inl k), true => ⟨k.1.2,P.treeFinish k⟩
  | .inr (.inr j), false => ⟨src j,P.chordStart j⟩
  | .inr (.inr j), true => ⟨dst j,P.chordFinish j⟩

def graphBoundary (f : Sigma F) (i : Fin 3) : Dart (AssemblyEdge E A (J := J)) :=
  (.inl ⟨f.1,((X f.1).boundary f.2 i).1⟩,((X f.1).boundary f.2 i).2)

/-- The actual graph of spaces: all triangles lie in exactly one vertex
space, while all outside edges retain their connector identities. -/
def graphAssembly : TriComplex (Sigma V) (AssemblyEdge E A (J := J)) (Sigma F) where
  endpoint := graphEndpoint V E F X A src dst P
  endpoint_ne k h := by
    rcases k with ⟨i,e⟩|k
    · exact (X i).endpoint_ne e (heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2)
    · rcases k with k|j
      · exact k.2.2.ne (congrArg Sigma.fst h)
      · exact P.chord_ne j h
  boundary := graphBoundary V E F X A
  cyclic f i := congrArg (Sigma.mk f.1) ((X f.1).cyclic f.2 i)
  edge_inj f _i _j h := (X f.1).edge_inj f.2
    (heq_iff_eq.mp (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)
  corner_inj f _i _j h := (X f.1).corner_inj f.2 (heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2)

/-- Genuine graph-of-spaces voltage: tree connectors preserve group
coordinate; directed chords multiply by inverse cyclic generator (the
incidence development uses inverse words and left multiplication). -/
def graphVoltage : AssemblyEdge E A (J := J) → BlockFreeProduct (J := J) V E F X a
  | .inl ⟨i,e⟩ => blockVoltage V E F X a p i e
  | .inr (.inl _) => 1
  | .inr (.inr j) => (of (M := graphFactors (J := J) (blockGroup V E F X a))
      (chordGenerator (blockGroup V E F X a) j))⁻¹

theorem graphVoltage_dart_internal (i : I) (d : Dart (E i)) :
    dartValue (graphVoltage V E F X a p A) (.inl ⟨i,d.1⟩,d.2) =
      dartValue (blockVoltage (J := J) V E F X a p i) d := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

theorem graphVoltage_face (f : Sigma F) :
    wordValue (graphVoltage V E F X a p A)
      ((graphAssembly V E F X A src dst P).faceWord f) = 1 := by
  change dartValue (graphVoltage V E F X a p A) (graphBoundary V E F X A f 0) *
    (dartValue (graphVoltage V E F X a p A) (graphBoundary V E F X A f 1) *
    (dartValue (graphVoltage V E F X a p A) (graphBoundary V E F X A f 2) * 1)) = 1
  simp only [graphBoundary,graphVoltage_dart_internal]
  exact blockVoltage_face (J := J) V E F X a p f.1 f.2

/-- Actual covering cells on the assembled triangular complex. -/
def graphAssemblyCover := (graphAssembly V E F X A src dst P).voltageCover
  (graphVoltage V E F X a p A) (graphVoltage_face V E F X a p A src dst P)

#print axioms graphAssembly
#print axioms graphVoltage_face
#print axioms graphAssemblyCover

end RandomThresholds.Pruning
