import RandomThresholds.PruningVoltageCoveringMap
import RandomThresholds.PruningGraphMetric
import TauCeti.AlgebraicTopology.NotSimplyConnected

/-! The actual word-cover realization is a simply connected
topological covering space. The existing barycentric edge-path
surjectivity transports actual word contractions to all loops. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open AbstractSimplicialComplex

variable {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

theorem realization_pathConnected_of_walks (a : V)
    (hc : ∀ v : V, ∃ w, X.Walk a v w) : PathConnectedSpace X.barycentric.Realization := by
  apply X.barycentric.pathConnectedSpace_realization_of_edgePath (.vertex a)
  intro c
  obtain ⟨w,hw⟩ := hc (X.anchor c)
  exact ⟨(X.baryPath hw).append (.single (X.anchorEdge c))⟩

theorem realization_simplyConnected_of_words (a : V)
    (hc : ∀ v : V, ∃ w, X.Walk a v w)
    (hn : ∀ w : List (Dart E), X.Walk a a w → X.PathRel a a w []) :
    SimplyConnectedSpace X.barycentric.Realization := by
  let hpc := X.realization_pathConnected_of_walks a hc
  apply TauCeti.simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.mpr
  refine ⟨hpc,?_⟩
  have hs : Subsingleton (X.WordClass a a) := by
    refine ⟨fun u v => ?_⟩
    have hu (q : X.WordClass a a) : q = WordClass.id a := by
      induction q using Quotient.inductionOn with
      | _ q => exact WordClass.sound (hn q.1 q.2)
    exact (hu u).trans (hu v).symm
  have hs' : Subsingleton (X.EdgeLoopClass a) := (X.loopWordEquiv a).subsingleton
  have hf := (X.realizationLoopHom_surjective a).subsingleton
  intro x
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x
    (vertex X.barycentric (.vertex a))).toEquiv.subsingleton

variable {G : Type*} [Group G] [DecidableEq G]
variable {a : V} (p : X.RootPaths a) (e : X.WordClass a a ≃* G)

/-- A genuine universal voltage cover is geometrically simply connected. -/
theorem RootPaths.universalWordCover_realization_simplyConnected :
    SimplyConnectedSpace (p.universalWordCover e).barycentric.Realization :=
  (p.universalWordCover e).realization_simplyConnected_of_words (1,a)
    (p.universalWordCover_connected e) (fun _ h => p.universalWordCover_null e h)

/-- The actual universal covering projection on geometric realizations. -/
theorem RootPaths.universalWordCover_realization_isCoveringMap :
    IsCoveringMap (X.voltageRealizationCover (p.rootVoltage e) (p.rootVoltage_face e)) :=
  X.voltageRealization_isCoveringMap _ _

#print axioms realization_simplyConnected_of_words
#print axioms RootPaths.universalWordCover_realization_simplyConnected
#print axioms RootPaths.universalWordCover_realization_isCoveringMap
end RandomThresholds.TriComplex

namespace RandomThresholds.Pruning
open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))
variable (A : SimpleGraph I) (src dst : J → I) (P : GraphPorts V A src dst)
variable [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (F i)]
noncomputable section
local instance : DecidableEq (GAGroup (J := J) V E F X a) := Classical.decEq _
local instance : DecidableEq (BaseTreeEdge A) := Classical.decEq _

/-- The actual geometric realization of the developed graph of spaces
is simply connected, and the deck projection is a covering map. -/
theorem graph_cover_realization_simplyConnected (hA : A.IsTree) :
    SimplyConnectedSpace (graphAssemblyCover V E F X a p A src dst P).barycentric.Realization := by
  let : Nonempty I := hA.connected.nonempty
  let i : I := Classical.choice inferInstance
  exact (graphAssemblyCover V E F X a p A src dst P).realization_simplyConnected_of_words
    (1,⟨i,a i⟩) (graphAssemblyCover_connected V E F X a p A src dst P hA _)
    (fun _ h => graphAssemblyCover_null V E F X a p A src dst P hA h)

theorem graph_cover_realization_isCoveringMap :
    IsCoveringMap ((graphAssembly V E F X A src dst P).voltageRealizationCover
      (graphVoltage V E F X a p A) (graphVoltage_face V E F X a p A src dst P)) :=
  (graphAssembly V E F X A src dst P).voltageRealization_isCoveringMap _ _

#print axioms graph_cover_realization_simplyConnected
#print axioms graph_cover_realization_isCoveringMap
end
end RandomThresholds.Pruning
