import RandomThresholds.TwoPoleLaw
import RandomThresholds.RootActiveUniform

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical ENNReal
namespace RandomThresholds
open RootRelabel ActualWitnessPaths WitnessCounting WitnessTransport RootAggregate RootActiveUniform UpperPathMoments

/-- Sampling diagonal Bernoulli bits is irrelevant to the actual simple
graph law. -/
theorem bernoulli_all_map_graph {V : Type*} [Fintype V] (p : unitInterval) :
    (setBernoulli (Set.univ : Set (Sym2 V)) p).map SimpleGraph.fromEdgeSet =
      SimpleGraph.binomialRandom V p := by
  rw [SimpleGraph.binomialRandom_eq_map]
  have H := congrArg (Measure.map (SimpleGraph.fromEdgeSet (V:=V)))
    (map_inter_setBernoulli (Set.univ : Set (Sym2 V)) Sym2.diagSetᶜ p)
  rw [Set.univ_inter,Measure.map_map measurable_fromEdgeSet (measurable_inter_const _)] at H
  have hcomp : (SimpleGraph.fromEdgeSet (V:=V)) ∘ (fun S : Set (Sym2 V) => S ∩ Sym2.diagSetᶜ) =
    SimpleGraph.fromEdgeSet := by
    funext S
    apply SimpleGraph.edgeSet_injective
    simp only [Function.comp_apply,edgeSet_fromEdgeSet]
    ext e
    simp [Set.mem_sdiff,Set.mem_compl_iff]
  rwa [hcomp] at H

theorem rootTests_notDiag {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) {k m A B D : ℕ}
    (r : Fin (m+1)) (f : Candidates typ k (m+1) A B D) :
    ∀ e ∈ rootTests typ (Tp typ T) r f, ¬ e.IsDiag := by
  intro e he
  obtain ⟨e1,he1,rfl⟩ := mem_image.mp he
  change e1 ∈ candidateTests typ (Tp typ T) f.1 f.2 at he1
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp he1
  obtain ⟨e2,he2,rfl⟩ := mem_image.mp hj
  have hE : e2 ∈ (T (f.1 j)).block.graph.edgeSet := by
    rw [← (T (f.1 j)).edges_eq]
    exact he2
  have hnd := not_isDiag_of_mem_edgeSet _ hE
  induction e2 using Sym2.inductionOn with
  | hf u v =>
    simp only [Sym2.map_mk,Sym2.mk_isDiag_iff] at hnd ⊢
    exact fun h => hnd ((blockMap typ f.1 f.2 j).injective ((rootPoolEquiv r).injective h))

theorem rootCount_fromEdgeSet_eq {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) {k m A B D : ℕ}
    (r : Fin (m+1)) (ω : Set (Sym2 (FullPool m A B D))) :
    rootCount typ (Tp typ T) (k:=k) r (SimpleGraph.fromEdgeSet ω).edgeSet =
      rootCount typ (Tp typ T) (k:=k) r ω := by
  unfold rootCount pathCount
  apply sum_congr rfl
  intro f _
  have H : (SimpleGraph.fromEdgeSet ω).edgeSet ∈ testEvent (rootTests typ (Tp typ T) r f) ↔
    ω ∈ testEvent (rootTests typ (Tp typ T) r f) := by
    simp only [testEvent,Set.mem_ofPred_eq,edgeSet_fromEdgeSet,Set.mem_sdiff]
    exact ⟨fun h e he => (h e he).1,fun h e he => ⟨h e he,rootTests_notDiag typ T r f e he⟩⟩
  by_cases h : ω ∈ testEvent (rootTests typ (Tp typ T) r f)
  · rw [Set.indicator_of_mem (H.mpr h),Set.indicator_of_mem h]; rfl
  · rw [Set.indicator_of_notMem (fun h' => h (H.mp h')),Set.indicator_of_notMem h]

/-- Exact active-root tail under the actual binomial simple graph law,
as opposed to a law that includes meaningless diagonal bits. -/
theorem activeFailure_graph_eq {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (k m A B D : ℕ) (p : unitInterval) (θ : ℝ) :
    (SimpleGraph.binomialRandom (FullPool (m+1) A B D) p).real {G |
      ((univ.filter fun r : Fin (m+2) => 0<rootCount typ (Tp typ T) (k:=k) r G.edgeSet).card:ℝ) <
        θ*(m+2)} = activeFailure typ T k m A B D p θ := by
  rw [← bernoulli_all_map_graph,measureReal_def,Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
    ← measureReal_def,activeFailure]
  congr 1
  ext ω
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,rootCount_fromEdgeSet_eq]

/-- Conditioned active-root bound at an exact two-pole observation. All
pool labels are actual original graph labels, and the conditional law
is proved independently of their adaptive selection. -/
theorem conditional_activeFailure_eq {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (k : ℕ)
    {n : ℕ} (p : unitInterval) (r x : Fin n)
    (O : Finset (Sym2 (Fin n))) (hO : O ⊆ twoPoleTests r x)
    (hpos : (flagGraphLaw n p) {G | observedEdges (twoPoleTests r x) G = O} ≠ 0)
    (P : PolePool r x O) (θ : ℝ) :
    (cond (flagGraphLaw n p) {G | observedEdges (twoPoleTests r x) G = O}).real {G |
      ((univ.filter fun u : Fin (P.m+2) => 0<rootCount typ (Tp typ T) (k:=k) u
        (G.comap P.embed).edgeSet).card:ℝ) < θ*(P.m+2)} =
      activeFailure typ T k P.m P.A P.B P.D p θ := by
  let F := fun G : SimpleGraph (Fin n) => G.comap P.embed
  let E := {G : SimpleGraph (FullPool (P.m+1) P.A P.B P.D) |
    ((univ.filter fun u : Fin (P.m+2) => 0<rootCount typ (Tp typ T) (k:=k) u G.edgeSet).card:ℝ) <
      θ*(P.m+2)}
  change (cond (flagGraphLaw n p) {G | observedEdges (twoPoleTests r x) G = O}).real (F ⁻¹' E) = _
  rw [measureReal_def,← Measure.map_apply (measurable_of_finite _) (Set.toFinite E).measurableSet,← measureReal_def]
  rw [conditional_polePool_law p r x O hO hpos P]
  exact activeFailure_graph_eq typ T k P.m P.A P.B P.D p θ

end RandomThresholds
