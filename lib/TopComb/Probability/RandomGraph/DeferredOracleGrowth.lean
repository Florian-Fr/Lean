module

public import TopComb.Probability.RandomGraph.DeferredOracleCap

@[expose] public section

/-! # Deterministic growth bound before the first exceptional-budget failure -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Uniform coface cap for every d-set, whether or not it is a clique. -/
def CofaceCap (G : SimpleGraph V) (d D : ℕ) : Prop :=
  ∀ S : Finset V, S.card=d → (ridgeArrivals G S S).card ≤ D

theorem ridgeArrivals_subset_all (G : SimpleGraph V) (A S : Finset V) (hs : S ⊆ A) :
    ridgeArrivals G A S ⊆ ridgeArrivals G S S := by
  intro x hx
  obtain ⟨hn,hb⟩ := (mem_ridgeArrivals_iff G A S x).1 hx
  exact (mem_ridgeArrivals_iff G S S x).2 ⟨fun h => hn (hs h),hb⟩

theorem CliqueBreadthState.card_arrived_testList_le (G : SimpleGraph V) (d D : ℕ)
    (hcap : CofaceCap G d D) (state : CliqueBreadthState V)
    (l : List (Finset V)) (hl : ∀ S ∈ l, S ⊆ state.arrived ∧ S.card=d) :
    (state.testList G l).arrived.card ≤ state.arrived.card+D*l.length := by
  induction l generalizing state with
  | nil => simp [CliqueBreadthState.testList]
  | cons S l ih =>
    obtain ⟨hS,hcard⟩ := hl S List.mem_cons_self
    have h1 : (ridgeArrivals G state.arrived S).card ≤ D :=
      (card_le_card (ridgeArrivals_subset_all G state.arrived S hS)).trans (hcap S hcard)
    have h2 := ih (state.test G S) (fun T hT => by
      obtain ⟨hs,hc⟩ := hl T (List.mem_cons_of_mem _ hT)
      exact ⟨hs.trans (state.arrived_subset_test G S),hc⟩)
    simp only [CliqueBreadthState.testList,List.length_cons,Nat.mul_succ]
    rw [state.card_arrived_test G S] at h2
    omega

namespace ArrivalRanks

variable {G : SimpleGraph V} {d : ℕ} {root A : Finset V}

theorem card_discoveredFacets_le (C : ArrivalRanks G d root A) :
    (discoveredFacets G d A).card ≤ A.card + C.marks.card := by
  let normal := A.image (fun x => Insert.insert x (C.parent x))
  have hsub : discoveredFacets G d A ⊆ normal ∪ C.marks.image Subtype.val := by
    intro U hU
    obtain ⟨hA,hcard,hcl⟩ := (mem_discoveredFacets_iff G d A U).1 hU
    let f : DFace d (allCliqueFaces G) := ⟨U,hcl,hcard⟩
    by_cases h : C.ordinary f
    · obtain ⟨x,hx,_,he⟩ := h
      exact mem_union_left _ (mem_image.2 ⟨x,hx,he.symm⟩)
    · exact mem_union_right _ (mem_image.2 ⟨f,mem_filter.2 ⟨mem_univ _,hA,h⟩,rfl⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem card_discoveredRidges_le (C : ArrivalRanks G d root A) :
    (discoveredRidges G d A).card ≤ (d+1)*(A.card+C.marks.card) := by
  unfold discoveredRidges
  calc
    _ ≤ ∑ U ∈ discoveredFacets G d A, (U.powersetCard d).card := card_biUnion_le
    _ = ∑ _U ∈ discoveredFacets G d A, (d+1) := by
      apply sum_congr rfl
      intro U hU
      rw [card_powersetCard,((mem_discoveredFacets_iff G d A U).1 hU).2.1,
        Nat.choose_succ_self_right]
    _ = (discoveredFacets G d A).card*(d+1) := by simp
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ C.card_discoveredFacets_le

end ArrivalRanks

/-- Each completed round grows by at most D times the number of previously
discovered ridges. Exceptional facets contribute only a constant additive
mark term as long as the preceding exceptional budget is bounded. -/
theorem card_arrived_round_le (G : SimpleGraph V) (d D : ℕ) (hcap : CofaceCap G d D)
    (root : Finset V) (state : CliqueBreadthState V)
    (C : ArrivalRanks G d root state.arrived) (J : ℕ) (hroot : root.card=d+1)
    (hbudget : C.extraTotal ≤ J) :
    (state.round G d).arrived.card ≤
      state.arrived.card + D*((d+1)*(state.arrived.card+(1+J*(d+J).choose d))) := by
  have h1 : (state.round G d).arrived.card ≤
      state.arrived.card+D*(state.pending G d).card := by
    unfold CliqueBreadthState.round
    rw [← length_toList (state.pending G d)]
    apply CliqueBreadthState.card_arrived_testList_le G d D hcap state
    intro S hS
    have hs := (mem_sdiff.1 (mem_toList.1 hS)).1
    exact ⟨discoveredRidges_subset_arrived hs,(discoveredRidges_card_clique G d _ S hs).1⟩
  have h2 : (state.pending G d).card ≤ (d+1)*(state.arrived.card+(1+J*(d+J).choose d)) :=
    (card_le_card sdiff_subset).trans (C.card_discoveredRidges_le.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (C.card_marks_le hroot J hbudget) _)))
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)

/-- Uniform deterministic cap obtained by iterating the preceding growth
bound. In the intended application D=O(log n) and L=O(loglog n). -/
def oracleGrowth (d D J : ℕ) : ℕ → ℕ
  | 0 => d+1
  | L+1 => let b := oracleGrowth d D J L
    b + D*((d+1)*(b+(1+J*(d+J).choose d)))

theorem oracleGrowth_mono (d D J : ℕ) : Monotone (oracleGrowth d D J) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

/-- Bound the reached vertices whenever previous completed rounds remain
within the exceptional-hit budget. No conditioning on this cap is used in
the stochastic estimate. -/
theorem card_arrived_run_le_growth (G : SimpleGraph V) (d D J : ℕ) (hcap : CofaceCap G d D)
    (root : Finset V) (hroot : G.IsClique (root : Set V)) (hc : root.card=d+1) (L : ℕ)
    (hprev : ∀ k < L, (runCliqueOracle d root k).hits G ≤ J) :
    (runCliqueBreadth G d root L).arrived.card ≤ oracleGrowth d D J L := by
  induction L with
  | zero => exact hc.le
  | succ L ih =>
    obtain ⟨C,hC⟩ := ArrivalRanks.runCliqueBreadth_exists_hits G d root hroot L
    have hbudget : C.extraTotal ≤ J := hC ▸ hprev L (Nat.lt_succ_self _)
    have hb := card_arrived_round_le G d D hcap root _ C J hc hbudget
    have hi := ih (fun k hk => hprev k (Nat.lt_succ_of_lt hk))
    change (runCliqueBreadth G d root (L+1)).arrived.card ≤ oracleGrowth d D J (L+1)
    simp only [runCliqueBreadth,oracleGrowth]
    exact hb.trans (Nat.add_le_add hi (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _))))

/-- If the exception bound first fails during any of the first L completed
rounds, that round is still within the L-round deterministic growth cap.
This is why the probabilistic cap may be imposed without biasing the graph. -/
theorem exists_first_bad_round_bounded (G : SimpleGraph V) (d D J : ℕ)
    (hcap : CofaceCap G d D) (root : Finset V)
    (hroot : G.IsClique (root : Set V)) (hc : root.card=d+1) (L : ℕ)
    (hbad : J < (runCliqueOracle d root L).hits G) :
    ∃ k ≤ L, J < (runCliqueOracle d root k).hits G ∧
      (runCliqueBreadth G d root k).arrived.card ≤ oracleGrowth d D J L := by
  let P := fun k => J < (runCliqueOracle d root k).hits G
  let k := Nat.find (show ∃ k, P k from ⟨L,hbad⟩)
  have hk : k ≤ L := Nat.find_le hbad
  have hb : P k := Nat.find_spec _
  have hprev : ∀ j < k, (runCliqueOracle d root j).hits G ≤ J := by
    intro j hj
    exact Nat.le_of_not_gt (Nat.find_min (show ∃ k, P k from ⟨L,hbad⟩) hj)
  exact ⟨k,hk,hb,(card_arrived_run_le_growth G d D J hcap root hroot hc k hprev).trans
    (oracleGrowth_mono d D J hk)⟩

end TopComb.RandomGraph
