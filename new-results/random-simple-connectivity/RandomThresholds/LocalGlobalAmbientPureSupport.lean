import RandomThresholds.LocalGlobalCompressionAssembly

/-! An actual pure support of a bounded induced chart is literally
the corresponding pure support in the ambient quotient. No extra
quotient incidence or invented cellular labels arise. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds.TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F]
variable (X : TriComplex V E F) (U : Finset V) (P : Set (X.ChartF U))
noncomputable section

def chartFaceImage : Set F := {f | ∃ g ∈ P, g.1 = f}

def chartSupportFaceEquiv : P ≃ X.chartFaceImage U P :=
  Equiv.ofBijective (fun f => ⟨f.1.1,f.1,f.2,rfl⟩)
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun f : X.chartFaceImage U P => f.1) h)),
      fun f => by obtain ⟨g,hg,hgf⟩ := f.2; exact ⟨⟨g,hg⟩,Subtype.ext hgf⟩⟩

def chartSupportEdgeEquiv :
    (X.vertexChart U).SupportEdge P ≃ X.SupportEdge (X.chartFaceImage U P) :=
  Equiv.ofBijective (fun e => ⟨e.1.1,by
    obtain ⟨f,hf,i,hi⟩ := e.2
    exact ⟨f.1,⟨f,hf,rfl⟩,i,congrArg Subtype.val hi⟩⟩)
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun e : X.SupportEdge (X.chartFaceImage U P) => e.1) h)),
      fun e => by
        obtain ⟨f,⟨g,hg,rfl⟩,i,hi⟩ := e.2
        let k : X.ChartE U := ((X.vertexChart U).boundary g i).1
        exact ⟨⟨k,g,hg,i,rfl⟩,Subtype.ext hi⟩⟩

def chartSupportVertexEquiv :
    (X.vertexChart U).SupportVertex P ≃ X.SupportVertex (X.chartFaceImage U P) :=
  Equiv.ofBijective (fun v => ⟨v.1.1,by
    obtain ⟨e,b,h⟩ := v.2
    exact ⟨X.chartSupportEdgeEquiv U P e,b,congrArg Subtype.val h⟩⟩)
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : X.SupportVertex (X.chartFaceImage U P) => v.1) h)),
      fun v => by
        obtain ⟨e,b,h⟩ := v.2
        obtain ⟨k,rfl⟩ := (X.chartSupportEdgeEquiv U P).surjective e
        exact ⟨⟨(X.vertexChart U).endpoint k.1 b,k,b,rfl⟩,Subtype.ext h⟩⟩

def chartSupportRelabel :
    ((X.vertexChart U).supportComplex P).SupportCellEquiv (X.supportComplex (X.chartFaceImage U P)) where
  vertex := X.chartSupportVertexEquiv U P
  edge := X.chartSupportEdgeEquiv U P
  face := X.chartSupportFaceEquiv U P
  endpoint_comm _ _ := Subtype.ext rfl
  boundary_comm _ _ := Prod.ext (Subtype.ext rfl) rfl

theorem chartSupportVertex_card_le :
    Nat.card (X.SupportVertex (X.chartFaceImage U P)) ≤ U.card := by
  rw [← Nat.card_congr (X.chartSupportVertexEquiv U P)]
  have h := Nat.card_le_card_of_injective
    (fun v : (X.vertexChart U).SupportVertex P => v.1) Subtype.val_injective
  simpa [Nat.card_eq_fintype_card,Fintype.card_coe] using h

/-- Selective closed-core density on every bounded original pure
support is inherited by each actual induced local chart. -/
theorem chart_selective_density [Fintype (ChartV U)] [Fintype (X.ChartE U)] [Fintype (X.ChartF U)] (flag : Bool) (h : X.SelectiveDensity flag) :
    (X.vertexChart U).SelectiveDensity flag := by
  classical
  intro Q hd hc hχ
  let : Fintype Q := Fintype.ofFinite _
  let : Fintype ((X.vertexChart U).SupportEdge Q) := Fintype.ofFinite _
  exact X.selective_support_transport (X.vertexChart U) flag h Q (X.chartFaceImage U Q)
    (X.chartSupportRelabel U Q) hd hc hχ

end
end RandomThresholds.TriComplex

namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable (X : TriComplex V E F)

noncomputable section
variable (U : Finset V) (T : FaceState (X.vertexChart U).incident)
variable [Fintype (ChartV U)] [Fintype (X.ChartE U)] [Fintype (X.ChartF U)]
variable [Nonempty (ChartV U)] [Nonempty (X.ChartE U)]

def ambientPureFaceSet (c : PureClass (X.vertexChart U) T) : Set F :=
  X.chartFaceImage U (stateFaceImage (X.vertexChart U) T (pureFaceSet c))

def ambientPureSupportRelabel (c : PureClass (X.vertexChart U) T) :
    (pureSupport c).SupportCellEquiv (X.supportComplex (ambientPureFaceSet X U T c)) := by
  let g := stateSupportRelabel (X.vertexChart U) T (pureFaceSet c)
  let h := X.chartSupportRelabel U (stateFaceImage (X.vertexChart U) T (pureFaceSet c))
  exact
    { vertex := g.vertex.trans h.vertex
      edge := g.edge.trans h.edge
      face := g.face.trans h.face
      endpoint_comm := fun e b => (h.endpoint_comm (g.edge e) b).trans
        (congrArg h.vertex (g.endpoint_comm e b))
      boundary_comm := fun f i => (h.boundary_comm (g.face f) i).trans
        (congrArg (fun d => (h.edge d.1,d.2)) (g.boundary_comm f i)) }

theorem ambientPureSupport_vertex_bound (c : PureClass (X.vertexChart U) T) :
    Nat.card (X.SupportVertex (ambientPureFaceSet X U T c)) ≤ U.card :=
  X.chartSupportVertex_card_le U _

theorem ambientPureSupport_dual (c : PureClass (X.vertexChart U) T) :
    (X.supportComplex (ambientPureFaceSet X U T c)).DualConnected :=
  (ambientPureSupportRelabel X U T c).dualConnected (pureSupport_dual c)

theorem ambientPureSupport_chi (c : PureClass (X.vertexChart U) T)
    (h : ((stateComplex (X.vertexChart U) T).boundary2 (K:=ℚ)).ker = ⊥) :
    (X.supportComplex (ambientPureFaceSet X U T c)).normalizedChi ≤ 1 := by
  rw [normalizedChi_equiv (ambientPureSupportRelabel X U T c)]
  exact pureSupport_normalizedChi_le_one c h

theorem ambientPureSupport_labels (c : PureClass (X.vertexChart U) T) :
    (pureSupportLabels c).card = Nat.card (X.SupportVertex (ambientPureFaceSet X U T c)) := by
  rw [pureSupportLabels_card]
  exact Nat.card_congr (ambientPureSupportRelabel X U T c).vertex

theorem ambientPureSupport_free_count {a : ChartV U} {w : List (Dart (X.ChartE U))}
    (H : MinimalNullState (X.vertexChart U) a w T)
    {q : List (Dart (StateEdge (X.vertexChart U) T))}
    (hq : q.map (stateCellMap (X.vertexChart U) T).dart = w)
    (c : PureClass (X.vertexChart U) T) :
    letI : Fintype (ambientPureFaceSet X U T c) := Fintype.ofFinite _
    letI : Fintype (X.SupportEdge (ambientPureFaceSet X U T c)) := Fintype.ofFinite _
    (X.supportComplex (ambientPureFaceSet X U T c)).freeEdges.card ≤
      (componentUsed q (some c)).card := by
  classical
  let P := ambientPureFaceSet X U T c
  letI : Fintype P := Fintype.ofFinite _
  letI : Fintype (X.SupportEdge P) := Fintype.ofFinite _
  letI : Fintype (pureFaceSet c) := Fintype.ofFinite _
  letI : Fintype (PureSupportEdge c) := Fintype.ofFinite _
  let g := ambientPureSupportRelabel X U T c
  have hcard : (X.supportComplex P).freeEdges.card = (pureSupport c).freeEdges.card := by
    symm
    apply Finset.card_bij (fun e _ => g.edge e)
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(g.degree_eq e).trans (Finset.mem_filter.mp he).2⟩
    · intro e _ f _ h
      exact g.edge.injective h
    · intro e he
      obtain ⟨f,rfl⟩ := g.edge.surjective e
      exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(g.degree_eq f).symm.trans (Finset.mem_filter.mp he).2⟩,rfl⟩
  change (X.supportComplex P).freeEdges.card ≤ _
  rw [hcard]
  exact H.pureSupport_freeEdges_count hq c

end
#print axioms TriComplex.chartSupportRelabel
#print axioms TriComplex.chart_selective_density
#print axioms ambientPureSupport_chi
#print axioms ambientPureSupport_free_count
end RandomThresholds.Pruning
