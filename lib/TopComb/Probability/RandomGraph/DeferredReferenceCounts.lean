module

public import TopComb.Probability.RandomGraph.DeferredReferenceFresh

@[expose] public section

/-! # Completed-test counts are witnessed by the actual addressed path log -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V A X : Type} [Fintype V] [DecidableEq V] [DecidableEq A]

/-- For each tested ridge its current stable primary address and its
maintained count are witnessed by one actual completed query record. -/
def ReferenceCountLog (scheme : RidgeAddressScheme V A X) (counts : X → Finset V → ℕ)
    (state : RefState V A X) : Prop :=
  ∀ S ∈ state.oracle.breadth.tested, ∃ a aux,
    scheme.address state.data.labels S=some (a,aux) ∧
    ∃ r ∈ state.log, r.ridge=S ∧ r.address=a ∧ r.count=counts state.data.labels S

/-- Transfer the count-log invariant to the exact end of the actual finite
reference schedule. The update assumptions are direct identities of the
online state; no distributional assumptions are made. -/
theorem referenceRun_countLog (scheme : RidgeAddressScheme V A X)
    (counts : X → Finset V → ℕ) (Extra : RefState V A X → Prop) (d : ℕ)
    (G : SimpleGraph V) (fallback : A)
    (hextra : ∀ state next, ReferenceValid G d state → Extra state →
      referenceNext scheme d G fallback state=some next → Extra next)
    (hstable : ∀ state next, ReferenceValid G d state → Extra state →
      referenceNext scheme d G fallback state=some next →
      ∀ S, scheme.address state.data.labels S ≠ none →
        scheme.address next.data.labels S=scheme.address state.data.labels S)
    (hcount : ∀ state next, ReferenceValid G d state → Extra state →
      referenceNext scheme d G fallback state=some next →
      ∀ S l, state.data.nextPending d state.oracle=S::l →
        counts next.data.labels S=(ridgeArrivals G state.oracle.breadth.arrived S).card ∧
        ∀ T≠S, counts next.data.labels T=counts state.data.labels T)
    (fuel : ℕ) (avail : Finset A) (state : RefState V A X)
    (hv : ReferenceValid G d state) (hx : Extra state) (hlog : ReferenceCountLog scheme counts state)
    (haddr : referenceAddressOK scheme d G fuel avail state) :
    ReferenceCountLog scheme counts (referenceRun scheme d G fallback fuel state) := by
  induction fuel generalizing avail state with
  | zero => exact hlog
  | succ fuel ih =>
    cases hp : state.data.nextPending d state.oracle with
    | nil => simpa [referenceRun,referenceNext,hp] using hlog
    | cons S l =>
      simp only [referenceAddressOK,hp] at haddr
      obtain ⟨a,aux,ha,havail,haux,hrec⟩ := haddr
      let next := state.after (addressedBreadthPolicy d scheme) S a ((state.oracle.test S).actualPath G)
      have hn : referenceNext scheme d G fallback state=some next := by
        simp [referenceNext,hp,ha,next]
      have hnext := referenceNext_valid scheme d G fallback state next hv hn
      have hxt := hextra state next hv hx hn
      have htested := referenceNext_tested scheme d G fallback state next hv hn S l hp
      have hcnt := hcount state next hv hx hn S l hp
      have hlogeq : next.log=state.log ++ [⟨S,a,(ridgeArrivals G state.oracle.breadth.arrived S).card⟩] := by
        simp [next,AddressedRidgeState.after,BundleProgram.pathResult_actualPath,ridgeResultCount_eval_test]
      have hlog' : ReferenceCountLog scheme counts next := by
        intro T hT
        rw [htested] at hT
        rcases mem_insert.1 hT with rfl | hT
        · refine ⟨a,aux,?_,⟨T,a,(ridgeArrivals G state.oracle.breadth.arrived T).card⟩,?_,rfl,rfl,hcnt.1.symm⟩
          · rw [hstable state next hv hx hn T (by rw [ha]; simp),ha]
          · rw [hlogeq]; exact List.mem_append.2 (Or.inr (by simp))
        · obtain ⟨b,c,hbc,r,hr,hrr,hra,hrc⟩ := hlog T hT
          have hne : T≠S := by
            intro he
            rw [he] at hT
            exact (hv.nextPending_valid G d state).2.2 S (by rw [hp]; exact List.mem_cons_self) hT
          refine ⟨b,c,?_,r,?_,hrr,hra,?_⟩
          · rw [hstable state next hv hx hn T (by rw [hbc]; simp),hbc]
          · rw [hlogeq]; exact List.mem_append.2 (Or.inl hr)
          · rw [hcnt.2 T hne]; exact hrc
      rw [referenceRun,hn]
      exact ih _ next hnext hxt hlog' hrec

/-- Actual primary counts at all tested ridges are simultaneously bounded
by the iid array along a dominated actual graph path. -/
theorem reference_counts_le_of_dominated (scheme : RidgeAddressScheme V A X)
    (counts : X → Finset V → ℕ) (d : ℕ) (G : SimpleGraph V) (fallback : A)
    (fuel : ℕ) (avail : Finset A) (state : RefState V A X)
    (hv : ReferenceValid G d state) (haddr : referenceAddressOK scheme d G fuel avail state)
    (upper : A→ℕ) (hstart : ∀ r ∈ state.log,r.count≤upper r.address)
    (hdom : (runAddressedRidgeTree (addressedBreadthPolicy d scheme) d fuel avail state).PathDominated upper
      ((runAddressedRidgeTree (addressedBreadthPolicy d scheme) d fuel avail state).actualPath G))
    (hlog : ReferenceCountLog scheme counts (referenceRun scheme d G fallback fuel state)) :
    let last := referenceRun scheme d G fallback fuel state
    ∀ S ∈ last.oracle.breadth.tested, ∀ a aux, scheme.address last.data.labels S = some (a,aux) →
      counts last.data.labels S ≤ upper a := by
  let last := referenceRun scheme d G fallback fuel state
  have h := actual_log_count_le_of_dominated (addressedBreadthPolicy d scheme) d G fuel avail state
    upper hstart hdom
  rw [addressedActual_eq_referenceRun scheme d G fallback fuel avail state hv haddr] at h
  change ∀ S ∈ last.oracle.breadth.tested, ∀ a aux, scheme.address last.data.labels S = some (a,aux) → counts last.data.labels S ≤ upper a
  intro S hS a aux ha
  obtain ⟨b,c,hbc,r,hr,_,hra,hrc⟩ := hlog S hS
  have he : a=b := congrArg Prod.fst (Option.some.inj (ha.symm.trans hbc))
  rw [he,← hrc,← hra]
  exact h r hr

end TopComb.RandomGraph
