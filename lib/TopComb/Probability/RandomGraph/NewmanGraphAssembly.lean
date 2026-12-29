module

public import TopComb.Probability.RandomGraph.DeferredOracleGrowth
public import TopComb.Probability.RandomGraph.ActualFlagDensity
public import TopComb.Probability.RandomGraph.NewmanFlagDensityCollapse
public import TopComb.Probability.RandomGraph.ActualCrosspolytopeTerminal
public import TopComb.Probability.RandomGraph.ActualFlagTopHomology

@[expose] public section

/-! # Actual deterministic assembly of the first-phase flag collapse

The only remaining random exploration condition in this assembly is the
absence of a deep ordinary bush in the actual reached forest, together with
the checked numerical caps. The small-support density assumption is the
actual graph event already proved with high probability in ActualFlagDensity.
-/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A fallback d-ridge exists whenever the root d-simplex exists. -/
def rootFallback (G : SimpleGraph V) (d : ℕ) (root : DFace d (allCliqueFaces G)) :
    DRidge d V :=
  let x := (card_pos.1 (by rw [root.property.2]; omega)).choose
  ⟨root.val.erase x,by
    rw [card_erase_of_mem (card_pos.1 (by rw [root.property.2]; omega)).choose_spec,
      root.property.2]
    omega⟩

/-- The concrete finite exploration condition: a rank certificate with the
actual exceptional hit count and no downward bush of height R at any ridge. -/
def NoDeepOrdinaryBush (G : SimpleGraph V) (d L R : ℕ)
    (root : DFace d (allCliqueFaces G)) : Prop :=
  ∃ C : ArrivalRanks G d root.val (runCliqueBreadth G d root.val L).arrived,
    C.extraTotal = (runCliqueOracle d root.val L).hits G ∧
    ∀ q, ¬ DownwardBush C.ordinary (C.ordinaryParent (rootFallback G d root))
      (C.ordinaryCreated (rootFallback G d root)) R q

/-- Actual root-by-root breadth, rank and mark localization for the complete
flag complex. The terminal peeled support is contained in the reached set. -/
theorem terminal_dualSupport_subset_arrived (G : SimpleGraph V) {d L R J : ℕ}
    (hd : 0<d) (hRL : R≤L)
    {T : Set (Finset V)} (hpeel : RidgePeels d (allCliqueFaces G) T)
    (hterminal : RidgePeelTerminal d T) (root : DFace d T)
    (hmark : (1+J*(d+J).choose d)*(2*R+1) < L-R+1)
    (hhits : (runCliqueOracle d root.val L).hits G ≤ J)
    (hbush : NoDeepOrdinaryBush G d L R (root.mono hpeel.toHighCollapses.subset)) :
    {x | ∃ t : DFace d T, (dFaceDual d T).Reachable root t ∧ x ∈ t.val} ⊆
      ((runCliqueBreadth G d root.val L).arrived : Set V) := by
  let a := root.mono hpeel.toHighCollapses.subset
  obtain ⟨C,hC,hno⟩ := hbush
  have hbudget : C.extraTotal ≤ J := hC ▸ hhits
  refine hpeel.dualSupport_subset_arrived_of_localization G hd hRL hterminal root
    C.ordinary (C.ordinaryParent (rootFallback G d a))
    (C.ordinaryCreated (rootFallback G d a)) C.marks
    (C.hasOrdinaryChildren _) ?_ hno ?_
  · apply C.ordinaryOffMarks_of_arrived
    intro f hf
    exact dualLevel_subset_arrived G d L a f hf
  · exact (Nat.mul_le_mul_right _ (C.card_marks_le root.property.2 J hbudget)).trans_lt hmark

/-- Finite actual first-phase theorem once the graph-level coface, exception,
bush, and density events hold. This is not an assumption of collapse or
homology: the deterministic local-to-global topological conclusion follows. -/
theorem graph_almostHighCollapsible_of_exploration (G : SimpleGraph V) {d D J L R B : ℕ}
    (hd : 2 ≤ d) (hRL : R≤L)
    (hB : oracleGrowth d D J L ≤ B)
    (hmark : (1+J*(d+J).choose d)*(2*R+1) < L-R+1)
    (hcap : CofaceCap G d D)
    (hhits : ∀ root : DFace d (allCliqueFaces G), (runCliqueOracle d root.val L).hits G ≤ J)
    (hbush : ∀ root : DFace d (allCliqueFaces G), NoDeepOrdinaryBush G d L R root)
    (hdense : ∀ W : Finset V, W.card ≤ B →
      NewmanDegreeDensity d (inducedFaces (allCliqueFaces G) (W : Set V))) :
    AlmostHighCollapsible d (allCliqueFaces G) := by
  obtain ⟨T,hpeel,hterminal⟩ := exists_terminal_ridgePeels d (allCliqueFaces G)
  apply hpeel.almostHighCollapsible_of_local_dual_support (allCliqueFaces_downward G)
  intro root
  let a := root.mono hpeel.toHighCollapses.subset
  let W : Finset V := {x | ∃ t : DFace d T, (dFaceDual d T).Reachable root t ∧ x ∈ t.val}.toFinset
  have hsub := terminal_dualSupport_subset_arrived G (by omega : 0<d) hRL hpeel hterminal root
    hmark (hhits a) (hbush a)
  have hWC : W ⊆ (runCliqueBreadth G d root.val L).arrived := by
    intro x hx
    exact hsub (Set.mem_toFinset.1 hx)
  have hprev : ∀ k < L, (runCliqueOracle d root.val k).hits G ≤ J := by
    intro k hk
    have hm : Monotone (fun k => (runCliqueOracle d root.val k).hits G) := by
      apply monotone_nat_of_le_succ
      intro k
      rw [runCliqueOracle,BundleProgram.hits_bind]
      omega
    exact (hm hk.le).trans (hhits a)
  have hcard := (card_le_card hWC).trans ((card_arrived_run_le_growth G d D J hcap
    root.val a.property.1 root.property.2 L hprev).trans hB)
  have hh := almostHighCollapsible_of_newmanDegreeDensity hd
    (isFlagFaces_induced_allCliqueFaces G (W : Set V))
    (inducedFaces_downwardClosed _ _ (allCliqueFaces_downward G)) (hdense W hcard)
  simpa [W] using hh

end TopComb.RandomGraph
