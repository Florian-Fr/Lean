module

public import TopComb.Probability.RandomGraph.DeferredReferenceSchedule
public import TopComb.Probability.RandomGraph.DeferredOnlineForestAgreement
public import TopComb.Probability.RandomGraph.DeferredArrivalBudgetInvariant
public import TopComb.Probability.RandomGraph.DeferredOracleGrowth

/-!
# Joint certificate along the actual frozen reference schedule

The complete reference execution simultaneously preserves the serial
rank/round certificate, online address validity and contiguity, the
actual ordinary child/count relation, and the depth and group caps.
The certificate is independent of whether the finite address encoder
has already exhausted its cap; the final good-event bound then implies
all earlier addresses were in range.
-/

@[expose] public section
noncomputable section

open Finset Function
open scoped Classical

namespace TopComb.RandomGraph

variable {V A : Type} [Fintype V] [DecidableEq V]

/-- Joint certificate at an arbitrary reference cursor. -/
structure OnlineReferenceJoint (G : SimpleGraph V) (d D L : ℕ) (root : Finset V)
    (state : CliqueBreadthState V) (X : OnlineCountLabels V d)
    (remaining : ℕ) (pending : List (Finset V)) where
  /-- The number of the current round. -/
  roundNo : ℕ
  round_eq : roundNo+remaining=L
  /-- The order and the rounds of arrival. -/
  ranks : ArrivalRoundRanks G d root state.arrived roundNo
  valid : X.labels.Valid (discoveredRidges G d state.arrived) state.tested
  seedComplete : X.labels.SeedComplete
  agreement : ArrivalAddressAgreement ranks.toArrivalRanks X state.tested
  depth : ∀ q a, X.labels.labels q = some a → a.2.length ≤ roundNo
  groups : ∀ q a, X.labels.labels q = some a → ∀ b ∈ a.2, b.1 < D
  pending_pos : pending ≠ [] → 0 < roundNo
  pending_depth : ∀ S ∈ pending, ∀ a, X.labels.labels S = some a → a.2.length < roundNo
  pending_facet : ∀ S ∈ pending, S.card=d ∧ ∃ U : Finset V,
    U ⊆ state.arrived ∧ U.card=d+1 ∧ G.IsClique (U : Set V) ∧ S ⊆ U ∧
    ∀ y ∈ U, ranks.round y < roundNo

namespace OnlineReferenceJoint

/-- At initialization all reached ridges receive distinct seed labels. -/
def initial (G : SimpleGraph V) (d D L : ℕ) (root : Finset V) :
    OnlineReferenceJoint G d D L root (CliqueBreadthState.initial root)
      (OnlineCountLabels.initial G d root) L [] where
  roundNo := 0
  round_eq := by simp
  ranks := ArrivalRoundRanks.initial G d root
  valid := OnlineRidgeLabels.initial_valid _ _
  seedComplete := OnlineRidgeLabels.initial_seedComplete _ _
  agreement := arrivalAddressAgreement_initial G d root _
  depth := by
    intro q a ha
    by_cases hq : q ∈ discoveredRidges G d root
    · simp [OnlineCountLabels.initial,OnlineRidgeLabels.initial,hq] at ha
      rw [← ha]
      simp
    · simp [OnlineCountLabels.initial,OnlineRidgeLabels.initial,hq] at ha
  groups := by
    intro q a ha b hb
    by_cases hq : q ∈ discoveredRidges G d root
    · simp [OnlineCountLabels.initial,OnlineRidgeLabels.initial,hq] at ha
      rw [← ha] at hb
      simp at hb
    · simp [OnlineCountLabels.initial,OnlineRidgeLabels.initial,hq] at ha
  pending_pos := by simp
  pending_depth := by simp
  pending_facet := by simp

/-- Prepare the current frozen pending list (or the list at the start of
a new round), preserving the underlying serial rank certificate. -/
structure Prepared {G : SimpleGraph V} {d D L : ℕ} {root : Finset V}
    {state : CliqueBreadthState V} {X : OnlineCountLabels V d}
    {remaining : ℕ} {pending : List (Finset V)}
    (C : OnlineReferenceJoint G d D L root state X remaining pending)
    (nextPending : List (Finset V)) (nextRemaining : ℕ) where
  /-- The number of the current round. -/
  roundNo : ℕ
  round_eq : roundNo+nextRemaining=L
  round_pos : 0 < roundNo
  /-- The order and the rounds of arrival. -/
  ranks : ArrivalRoundRanks G d root state.arrived roundNo
  same_rank : ranks.toArrivalRanks = C.ranks.toArrivalRanks
  depth : ∀ q a, X.labels.labels q = some a → a.2.length ≤ roundNo
  pending_depth : ∀ S ∈ nextPending, ∀ a, X.labels.labels S = some a → a.2.length < roundNo
  pending_facet : ∀ S ∈ nextPending, S.card=d ∧ ∃ U : Finset V,
    U ⊆ state.arrived ∧ U.card=d+1 ∧ G.IsClique (U : Set V) ∧ S ⊆ U ∧
    ∀ y ∈ U, ranks.round y < roundNo

omit [Fintype V] in
/-- Prepare a nonempty pending list from a reference state whose exposed
oracle graph agrees with the actual graph. -/
theorem prepare {G : SimpleGraph V} {d D L : ℕ} {root : Finset V}
    (state : RefState V A (OnlineCountLabels V d))
    (hRef : ReferenceValid G d state)
    (C : OnlineReferenceJoint G d D L root state.oracle.breadth state.data.labels
      state.data.remaining state.data.pending)
    (hn : state.data.nextPending d state.oracle ≠ []) :
    Nonempty (C.Prepared (state.data.nextPending d state.oracle) state.data.nextRemaining) := by
  by_cases hp : state.data.pending=[]
  · have hr : state.data.remaining≠0 := by
      intro he
      exact hn (by simp [AddressedBreadthData.nextPending,hp,he])
    have hpend : state.data.nextPending d state.oracle =
        (state.oracle.breadth.pending G d).toList := by
      have hk := (congrArg (addressedPending d) hRef.known).trans (addressedPending_actual G d _)
      simp [AddressedBreadthData.nextPending,hp,hr,hk]
    have hrem : state.data.nextRemaining = state.data.remaining-1 := by
      simp [AddressedBreadthData.nextRemaining,hp]
    refine ⟨⟨C.roundNo+1,by rw [hrem]; have := C.round_eq; omega,by omega,
      C.ranks.nextRound,rfl,?_,?_,?_⟩⟩
    · intro q a ha
      exact (C.depth q a ha).trans (Nat.le_succ _)
    · intro S hS a ha
      exact Nat.lt_succ_of_le (C.depth S a ha)
    · intro S hS
      rw [hpend] at hS
      have hs := (mem_sdiff.mp (mem_toList.mp hS)).1
      obtain ⟨U,hU,hSU⟩ := mem_biUnion.mp hs
      obtain ⟨hUA,hUc,hUcl⟩ := (mem_discoveredFacets_iff G d _ U).mp hU
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hSU
      exact ⟨hc,U,hUA,hUc,hUcl,hsub,fun y hy => Nat.lt_succ_of_le (C.ranks.round_bound y (hUA hy))⟩
  · have hpend : state.data.nextPending d state.oracle = state.data.pending := by
      cases hh : state.data.pending with
      | nil => exact (hp hh).elim
      | cons x xs => simp [AddressedBreadthData.nextPending,hh]
    have hrem : state.data.nextRemaining = state.data.remaining := by
      cases hh : state.data.pending with
      | nil => exact (hp hh).elim
      | cons x xs => simp [AddressedBreadthData.nextRemaining,hh]
    refine ⟨⟨C.roundNo,by rw [hrem]; exact C.round_eq,C.pending_pos hp,C.ranks,rfl,C.depth,?_,?_⟩⟩
    · rw [hpend]
      exact C.pending_depth
    · rw [hpend]
      exact C.pending_facet

/-- One actual reference test preserves the entire joint certificate
when its scheme updates labels from the exposed oracle states. -/
theorem referenceNext_joint
    {d : ℕ} (scheme : RidgeAddressScheme V A (OnlineCountLabels V d))
    {D L : ℕ} (G : SimpleGraph V) (root : Finset V) (fallback : A)
    (hcap : CofaceCap G d D) (hScheme : scheme.update = OnlineCountLabels.completeFromOracle d)
    (state next : RefState V A (OnlineCountLabels V d))
    (hRef : ReferenceValid G d state)
    (C : OnlineReferenceJoint G d D L root state.oracle.breadth state.data.labels
      state.data.remaining state.data.pending)
    (hn : referenceNext scheme d G fallback state = some next) :
    Nonempty (OnlineReferenceJoint G d D L root next.oracle.breadth next.data.labels
      next.data.remaining next.data.pending) := by
  unfold referenceNext at hn
  cases hp : state.data.nextPending d state.oracle with
  | nil => simp [hp] at hn
  | cons S l =>
    simp only [hp,Option.some.injEq] at hn
    subst next
    obtain ⟨P⟩ := C.prepare state hRef (by simp [hp])
    have hSm : S ∈ state.data.nextPending d state.oracle := by rw [hp]; exact List.mem_cons_self
    obtain ⟨hc,U,hU,hUc,hUcl,hSU,hEarlier⟩ := P.pending_facet S hSm
    have hS : S ∈ discoveredRidges G d state.oracle.breadth.arrived := mem_biUnion.mpr
      ⟨U,(mem_discoveredFacets_iff G d _ U).mpr ⟨hU,hUc,hUcl⟩,mem_powersetCard.mpr ⟨hSU,hc⟩⟩
    have ht := (hRef.nextPending_valid G d state).2.2 S hSm
    obtain ⟨a,ha⟩ := (C.valid.assigned S).mpr hS
    have hsub : S ⊆ state.oracle.breadth.arrived := hSU.trans hU
    let addr := ((scheme.address state.data.labels S).getD (fallback,fallback)).1
    let nxt := state.after (addressedBreadthPolicy d scheme) S addr ((state.oracle.test S).actualPath G)
    obtain ⟨hOracle,hE,hpending,hrem⟩ := addressedBreadth_after_actual scheme d G state S addr
      hRef.known hRef.evidence hsub
    have hnP : nxt.data.pending = l := by simpa [hp] using hpending
    let X := state.data.labels
    let X' := X.completeActual G d state.oracle.breadth S hS a
    have hlabels : nxt.data.labels = X' := by
      change scheme.update X state.oracle S nxt.oracle = X'
      rw [hScheme,hOracle]
      conv_lhs => rw [hRef.known]
      exact OnlineCountLabels.completeFromOracle_eq G d _ S hS X a ha
    obtain ⟨C',_,hold,hnew⟩ := P.ranks.test_exists_hits_full P.round_pos S U state.oracle.breadth
      rfl hU hSU hUc hc hUcl hEarlier
    have hagree : ArrivalAddressAgreement P.ranks.toArrivalRanks X state.oracle.breadth.tested := by
      rw [P.same_rank]
      exact C.agreement
    let B := ridgeArrivals G state.oracle.breadth.arrived S
    have hdis : Disjoint B S := Finset.disjoint_left.mpr fun x hx hy =>
      ((mem_ridgeArrivals_iff G _ _ _).mp hx).1 (hsub hy)
    have hB : B.card ≤ D := (card_le_card (ridgeArrivals_subset_all G _ _ hsub)).trans (hcap S hc)
    change Nonempty (OnlineReferenceJoint G d D L root nxt.oracle.breadth nxt.data.labels
      nxt.data.remaining nxt.data.pending)
    rw [hOracle,hlabels,hrem,hnP]
    refine ⟨⟨P.roundNo,P.round_eq,C',?_,?_,?_,?_,?_,fun _ => P.round_pos,?_,?_⟩⟩
    · exact completeActual_valid G d state.oracle.breadth S hS ht X.labels C.valid a ha
    · exact OnlineRidgeLabels.complete_seedComplete C.valid C.seedComplete
        (ordinaryNewSlot S B hc hdis) a
    · exact arrivalAddressAgreement_test G d P.roundNo root state.oracle.breadth S hS ht
        P.ranks C' hold hnew X a ha hagree
    · exact OnlineRidgeLabels.complete_length_bound X.labels _ _ _
        (ordinaryNewSlot S B hc hdis) a P.roundNo P.depth (P.pending_depth S hSm a ha)
    · exact OnlineRidgeLabels.complete_group_bound X.labels _ _ _
        (ordinaryNewSlot S B hc hdis) a D C.groups (C.groups S a ha)
        (fun q => (ordinaryNewSlot_group_lt S B hc hdis q).trans_le hB)
    · intro T hT b hb
      have hTm : T ∈ state.data.nextPending d state.oracle := by
        rw [hp]; exact List.mem_cons_of_mem _ hT
      obtain ⟨hcT,W,hW,hWc,hWcl,hTW,hWE⟩ := P.pending_facet T hTm
      have hTold : T ∈ discoveredRidges G d state.oracle.breadth.arrived := mem_biUnion.mpr
        ⟨W,(mem_discoveredFacets_iff G d _ W).mpr ⟨hW,hWc,hWcl⟩,
          mem_powersetCard.mpr ⟨hTW,hcT⟩⟩
      have he : X'.labels.labels T = X.labels.labels T :=
        completeActual_old_label G d _ S hS X.labels a hTold
      exact P.pending_depth T hTm b (he.symm.trans hb)
    · intro T hT
      have hTm : T ∈ state.data.nextPending d state.oracle := by
        rw [hp]; exact List.mem_cons_of_mem _ hT
      obtain ⟨hcT,W,hW,hWc,hWcl,hTW,hWE⟩ := P.pending_facet T hTm
      refine ⟨hcT,W,hW.trans (state.oracle.breadth.arrived_subset_test G S),hWc,hWcl,hTW,?_⟩
      intro y hy
      rw [(hold y (hW hy)).2.2]
      exact hWE y hy

/-- The simultaneous certificate holds along the whole reference
execution, even without assuming a finite address encoder succeeds. -/
theorem referenceRun_joint {d D L : ℕ}
    (scheme : RidgeAddressScheme V A (OnlineCountLabels V d))
    (G : SimpleGraph V) (root : Finset V) (fallback : A)
    (hcap : CofaceCap G d D) (hScheme : scheme.update = OnlineCountLabels.completeFromOracle d)
    (state : RefState V A (OnlineCountLabels V d)) (fuel : ℕ)
    (hRef : ReferenceValid G d state)
    (C : OnlineReferenceJoint G d D L root state.oracle.breadth state.data.labels
      state.data.remaining state.data.pending) :
    let final := referenceRun scheme d G fallback fuel state
    Nonempty (OnlineReferenceJoint G d D L root final.oracle.breadth final.data.labels
      final.data.remaining final.data.pending) := by
  induction fuel generalizing state with
  | zero => exact ⟨C⟩
  | succ fuel ih =>
    cases hn : referenceNext scheme d G fallback state with
    | none => simpa [referenceRun,hn] using (Nonempty.intro C)
    | some next =>
      obtain ⟨C'⟩ := referenceNext_joint scheme G root fallback hcap hScheme state next hRef C hn
      have hRef' := referenceNext_valid scheme d G fallback state next hRef hn
      simpa [referenceRun,hn] using ih next hRef' C'

/-- The full initial reference run has the joint certificate and its
exact exceptional-edge total is the actual full breadth oracle's
hit count. No address-bound hypothesis is needed to obtain it. -/
theorem referenceRun_initial_joint {d D L : ℕ}
    (scheme : RidgeAddressScheme V A (OnlineCountLabels V d))
    (G : SimpleGraph V) (root : Finset V) (fallback : A)
    (hroot : G.IsClique (root : Set V))
    (hcap : CofaceCap G d D) (hScheme : scheme.update = OnlineCountLabels.completeFromOracle d) :
    let state := addressedBreadthInitial (A := A) root L (OnlineCountLabels.initial G d root)
    let final := referenceRun scheme d G fallback (L*(Fintype.card (Finset V)+1)) state
    ∃ C : OnlineReferenceJoint G d D L root final.oracle.breadth final.data.labels
      final.data.remaining final.data.pending,
      C.ranks.toArrivalRanks.extraTotal = (runCliqueOracle d root L).hits G := by
  let X := OnlineCountLabels.initial G d root
  let state := addressedBreadthInitial (A := A) root L X
  let final := referenceRun scheme d G fallback (L*(Fintype.card (Finset V)+1)) state
  have hRef := referenceValid_initial G d root hroot L X (A := A)
  obtain ⟨C⟩ := referenceRun_joint scheme G root fallback hcap hScheme state
    (L*(Fintype.card (Finset V)+1)) hRef (initial G d D L root)
  refine ⟨C,?_⟩
  have hb : final.oracle.breadth = runCliqueBreadth G d root L :=
    referenceRun_initial_breadth scheme d L G root hroot X fallback
  obtain ⟨C₀,hC₀⟩ := ArrivalRanks.runCliqueBreadth_exists_hits G d root hroot L
  have hArr := congrArg CliqueBreadthState.arrived hb
  have hEq := C.ranks.toArrivalRanks.extraTotal_eq (hArr.symm ▸ C₀)
  exact hEq.trans ((ArrivalRanks.extraTotal_cast hArr.symm C₀).trans hC₀)

end OnlineReferenceJoint

end TopComb.RandomGraph
