module

public import TopologicalFLM.CliqueGap
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision

/-!
# A polynomial-time transfer to the index and coindex of the box complex

An instance is an encoded graph and a binary natural threshold. This reduction preserves the
graph encoding and decrements the threshold. It transfers NP-hardness of a size-dependent
clique gap to a smaller power gap for either box-complex invariant.
-/

@[expose] public section

open Set TopComb TopComb.BoxComplex
open Cslib.Complexity Turing.MultiTapeTM

namespace TopologicalFLM.Box

/-- The graph order counts distinct declared vertices. -/
def graphOrder (x : CliqueInstance) : ℕ :=
  x.graph.vertices.toFinset.card

private theorem card_vertices (x : CliqueInstance) :
    Fintype.card {v // v ∈ x.graph.vertices} = graphOrder x :=
  x.graph.card_vertexSubtype

private theorem nonempty_vertices (x : CliqueInstance) (hx : 0 < graphOrder x) :
    Nonempty {v // v ∈ x.graph.vertices} :=
  Fintype.card_pos_iff.mp ((card_vertices x).symm ▸ hx)

noncomputable section

/-- The size-dependent clique gap on instances with at least `N` distinct vertices and
threshold `k ≥ 2`. The no case asks for clique number at most `k / n^β`. For `n ≥ 2`
and `β > 0`, the two cases are disjoint. -/
def powerCliqueGap (N : ℕ) (β : ℝ) (hN : 2 ≤ N) (hβ : 0 < β) :
    PromiseProblem CliqueInstance where
  yes := {x | N ≤ graphOrder x ∧ 2 ≤ x.m ∧ x.m ≤ x.graph.cliqueNum}
  no := {x | N ≤ graphOrder x ∧ 2 ≤ x.m ∧
    (x.graph.cliqueNum : ℝ) ≤ (x.m : ℝ) / (graphOrder x : ℝ) ^ β}
  disjoint := by
    apply Set.disjoint_left.mpr
    intro x ⟨hn, hk, hyes⟩ ⟨_, _, hno⟩
    have hn' : (1 : ℝ) < graphOrder x := by
      exact_mod_cast (show 1 < graphOrder x by omega)
    have hk' : (0 : ℝ) < x.m := by exact_mod_cast (show 0 < x.m by omega)
    have hpow : (1 : ℝ) < (graphOrder x : ℝ) ^ β := Real.one_lt_rpow hn' hβ
    have htop : (x.m : ℝ) ≤ x.graph.cliqueNum := by exact_mod_cast hyes
    have hlt : (x.m : ℝ) / (graphOrder x : ℝ) ^ β < x.m :=
      (div_lt_iff₀ (zero_lt_one.trans hpow)).mpr
        (by simpa using mul_lt_mul_of_pos_left hpow hk')
    exact (not_lt_of_ge htop) (hno.trans_lt hlt)

/-- The no-case cutoff for a box-complex threshold and power gap. -/
def boxGapCutoff (γ : ℝ) (x : CliqueInstance) : ℝ :=
  (x.m : ℝ) / (graphOrder x : ℝ) ^ γ

private theorem boxGapCutoff_le (γ : ℝ) (hγ : 0 ≤ γ) {x : CliqueInstance}
    (hx : 0 < graphOrder x) : boxGapCutoff γ x ≤ x.m := by
  have horder : (1 : ℝ) ≤ graphOrder x := by exact_mod_cast hx
  exact div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow horder hγ)

/-- The power gap for the box-complex index, with positive threshold and a nonempty graph. -/
def powerIndexGap (γ : ℝ) (hγ : 0 ≤ γ) : PromiseProblem CliqueInstance where
  yes := {x | 0 < graphOrder x ∧ 0 < x.m ∧
    ((x.m : ℝ) : WithTop ℝ) ≤ index (involution x.graph.induced)}
  no := {x | 0 < graphOrder x ∧ 0 < x.m ∧
    index (involution x.graph.induced) < (boxGapCutoff γ x : WithTop ℝ)}
  disjoint := by
    apply Set.disjoint_left.mpr
    intro x ⟨hx, _, hyes⟩ ⟨_, _, hno⟩
    exact (not_lt_of_ge hyes)
      (hno.trans_le (WithTop.coe_le_coe.mpr (boxGapCutoff_le γ hγ hx)))

/-- The power gap for the box-complex coindex, expressed using admissible sphere dimensions. -/
def powerCoindexGap (γ : ℝ) (hγ : 0 ≤ γ) : PromiseProblem CliqueInstance where
  yes := {x | 0 < graphOrder x ∧ 0 < x.m ∧ CoindexGE (involution x.graph.induced) x.m}
  no := {x | 0 < graphOrder x ∧ 0 < x.m ∧
    ∀ d : ℕ, CoindexGE (involution x.graph.induced) d → (d : ℝ) < boxGapCutoff γ x}
  disjoint := by
    apply Set.disjoint_left.mpr
    intro x ⟨hx, _, hyes⟩ ⟨_, _, hno⟩
    exact (not_lt_of_ge (boxGapCutoff_le γ hγ hx)) (hno x.m hyes)

end

/-- Copy the graph and decrement the binary threshold. -/
def cliqueToBoxThreshold (x : CliqueInstance) : CliqueInstance :=
  ⟨x.graph, x.m - 1⟩

/-- The encoded threshold transfer is computable by a polynomial-time multitape machine. -/
theorem computableInPolyTime_cliqueToBoxThreshold :
    ComputableInPolyTime cliqueToBoxThreshold encCliqueInstance encCliqueInstance := by
  have hid : ComputableInPolyTime (id : CliqueInstance → CliqueInstance)
      encCliqueInstance encCliqueInstance := ComputableInPolyTime.id'
  have hm := ComputableInPolyTime.binary_sub.comp
    ((encCliqueInstance_m_polyTime hid).prod (ComputableInPolyTime.const (encOut := encNat) 1))
  exact encCliqueInstance_mk_polyTime (encCliqueInstance_graph_polyTime hid) hm

private theorem cliqueToBoxThreshold_yes {N : ℕ} {β : ℝ} {hN : 2 ≤ N} {hβ : 0 < β}
    {γ : ℝ} {hγ : 0 ≤ γ} {x : CliqueInstance} (hx : x ∈ (powerCliqueGap N β hN hβ).yes) :
    cliqueToBoxThreshold x ∈ (powerCoindexGap γ hγ).yes := by
  obtain ⟨hn, hk, hc⟩ := hx
  have ho : 0 < graphOrder x := by omega
  let _ := nonempty_vertices x ho
  exact ⟨ho, Nat.sub_pos_of_lt (by omega), coindexGE_of_clique_threshold x.graph.induced hc⟩

/-- For sufficiently large graph order, the polynomial-time threshold transfer preserves the
yes and no cases for both box-complex invariants. -/
theorem polyTimeReducible_powerCliqueGap_box {β γ : ℝ} (hγ : 0 ≤ γ) (hγβ : γ < β) :
    ∃ (N : ℕ) (hN : 2 ≤ N),
      PromiseProblem.PolyTimeReducible encCliqueInstance encCliqueInstance
          (powerCliqueGap N β hN (hγ.trans_lt hγβ)) (powerCoindexGap γ hγ) ∧
      PromiseProblem.PolyTimeReducible encCliqueInstance encCliqueInstance
          (powerCliqueGap N β hN (hγ.trans_lt hγβ)) (powerIndexGap γ hγ) := by
  obtain ⟨N, hN, hgap⟩ := index_lt_of_clique_gap hγβ
  have hno (x : CliqueInstance) (hx : x ∈ (powerCliqueGap N β hN (hγ.trans_lt hγβ)).no) :
      cliqueToBoxThreshold x ∈ (powerIndexGap γ hγ).no := by
    obtain ⟨hn, hk, hc⟩ := hx
    have ho : 0 < graphOrder x := by omega
    let _ := nonempty_vertices x ho
    refine ⟨ho, Nat.sub_pos_of_lt (by omega), ?_⟩
    have hn' : N ≤ Fintype.card {v // v ∈ x.graph.vertices} := by rwa [card_vertices]
    have hc' : (x.graph.induced.cliqueNum : ℝ) ≤
        (x.m : ℝ) / (Fintype.card {v // v ∈ x.graph.vertices} : ℝ) ^ β := by
      rw [card_vertices]
      exact hc
    have hi := hgap x.graph.induced x.m hn' hk hc'
    rw [card_vertices] at hi
    exact hi
  refine ⟨N, hN, ⟨cliqueToBoxThreshold, computableInPolyTime_cliqueToBoxThreshold, ?_, ?_⟩,
    ⟨cliqueToBoxThreshold, computableInPolyTime_cliqueToBoxThreshold, ?_, hno⟩⟩
  · exact fun _ hx => cliqueToBoxThreshold_yes hx
  · intro x hx
    obtain ⟨ho, hk, hi⟩ := hno x hx
    exact ⟨ho, hk, fun d hd => WithTop.coe_lt_coe.mp (hd.le_index.trans_lt hi)⟩
  · intro x hx
    obtain ⟨ho, hk, hc⟩ := cliqueToBoxThreshold_yes (hγ := hγ) hx
    exact ⟨ho, hk, hc.le_index⟩

/-- NP-hardness of the large-order `n^β` clique gap implies NP-hardness of the `n^γ` gap
for each box-complex invariant when `0 ≤ γ < β`. The source hardness is an explicit hypothesis. -/
theorem npHard_powerBoxGaps_of_powerCliqueGap {β γ : ℝ} (hγ : 0 ≤ γ) (hγβ : γ < β)
    (hClique : ∀ (N : ℕ) (hN : 2 ≤ N), PromiseProblem.NPHard encCliqueInstance
      (powerCliqueGap N β hN (hγ.trans_lt hγβ))) :
    PromiseProblem.NPHard encCliqueInstance (powerCoindexGap γ hγ) ∧
      PromiseProblem.NPHard encCliqueInstance (powerIndexGap γ hγ) := by
  obtain ⟨N, hN, hc, hi⟩ := polyTimeReducible_powerCliqueGap_box hγ hγβ
  exact ⟨(hClique N hN).trans hc, (hClique N hN).trans hi⟩

end TopologicalFLM.Box
