module

public import TopComb.Probability.RandomGraph.DeferredReferenceReached
public import TopComb.Probability.RandomGraph.DeferredReferenceCounts
public import TopComb.Probability.RandomGraph.DeferredFiniteRidgeWords
public import TopComb.Probability.RandomGraph.DeferredOnlineForestAgreement

@[expose] public section

/-! # The concrete finite online address scheme for actual Newman BFS -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Addresses with a tag that separates the counts from the auxiliary observations. -/
abbrev TaggedRidgeAddress (S D d cap : ℕ) := FiniteRidgeAddress S D d cap × Bool

/-- A finite word gives two disjoint addresses: its primary count and its
auxiliary complete-history observation. -/
def finiteOnlineScheme (S D d cap : ℕ) :
    RidgeAddressScheme V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d) where
  address X q := (X.labels.labels q >>= finiteRidgeEncode S D d cap).map
    (fun a => ((a,false),(a,true)))
  update := OnlineCountLabels.completeFromOracle d

/-- Root initialization from its exposed clique edges, not from the unseen graph. -/
def finiteOnlineInitial (S D d cap L : ℕ) (root : Finset V) :
    RefState V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d) :=
  addressedBreadthInitial root L
    (OnlineCountLabels.initial (SimpleGraph.fromEdgeSet (↑(rootEdgeSet root))) d root)

omit [Fintype V] in
theorem finiteOnlineInitial_labels_actual (S D d cap L : ℕ) (root : Finset V)
    (G : SimpleGraph V) (hroot : G.IsClique (root : Set V)) :
    (finiteOnlineInitial S D d cap L root).data.labels = OnlineCountLabels.initial G d root := by
  unfold finiteOnlineInitial addressedBreadthInitial OnlineCountLabels.initial
  simp only
  rw [← knownInternal_root G root hroot,discoveredRidges_knownInternal]

omit [Fintype V] in
/-- Finite online scheme address at a known bounded raw word. -/
theorem finiteOnline_address_of_word (S D d cap : ℕ) (X : OnlineCountLabels V d) (q : Finset V)
    (w : RidgeWord d) (a : FiniteRidgeAddress S D d cap)
    (hw : X.labels.labels q=some w) (ha : finiteRidgeDecode S D d cap a=w) :
    (finiteOnlineScheme (V:=V) S D d cap).address X q=some ((a,false),(a,true)) := by
  simp [finiteOnlineScheme,hw,(finiteRidgeEncode_eq_some_iff S D d cap w a).2 ha]

omit [Fintype V] in
/-- A valid returned address decodes to the stored raw word and has the
stipulated primary and auxiliary tags. -/
theorem finiteOnline_address_cases (S D d cap : ℕ) (X : OnlineCountLabels V d) (q : Finset V)
    (a aux : TaggedRidgeAddress S D d cap)
    (h : (finiteOnlineScheme (V:=V) S D d cap).address X q=some (a,aux)) :
    ∃ u : FiniteRidgeAddress S D d cap,
      a=(u,false) ∧ aux=(u,true) ∧ X.labels.labels q=some (finiteRidgeDecode S D d cap u) := by
  cases hw : X.labels.labels q with
  | none => simp [finiteOnlineScheme,hw] at h
  | some w =>
    cases hu : finiteRidgeEncode S D d cap w with
    | none => simp [finiteOnlineScheme,hw,hu] at h
    | some u =>
      simp [finiteOnlineScheme,hw,hu] at h
      exact ⟨u,h.1.symm,h.2.symm,by rw [(finiteRidgeEncode_eq_some_iff S D d cap w u).1 hu]⟩

/-- Structural online-label invariants needed for actual address allocation. -/
def FiniteOnlineExtra (G : SimpleGraph V) (S D d cap : ℕ)
    (state : RefState V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d)) : Prop :=
  ReferenceReached G d state ∧
    state.data.labels.labels.Valid (discoveredRidges G d state.oracle.breadth.arrived)
      state.oracle.breadth.tested

/-- Final finite range condition on every assigned raw word. -/
def FiniteOnlineBound (S D d cap : ℕ)
    (state : RefState V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d)) : Prop :=
  ∀ q w, state.data.labels.labels.labels q=some w → FiniteRidgeWordBound S D d cap w

omit [Fintype V] in
theorem finiteOnlineExtra_initial (G : SimpleGraph V) (S D d cap L : ℕ) (root : Finset V)
    (hroot : G.IsClique (root : Set V)) :
    FiniteOnlineExtra G S D d cap (finiteOnlineInitial S D d cap L root) := by
  refine ⟨referenceReached_initial G d root L _,?_⟩
  rw [finiteOnlineInitial_labels_actual S D d cap L root G hroot]
  exact OnlineRidgeLabels.initial_valid _ _

/-- The actual scheme's next state is the graph-defined label update; useful
for all invariants, including final-range backwards propagation. -/
theorem finiteOnline_next_cases (G : SimpleGraph V) (S D d cap : ℕ)
    (fallback : TaggedRidgeAddress S D d cap)
    (state next : RefState V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d))
    (hv : ReferenceValid G d state) (hx : FiniteOnlineExtra G S D d cap state)
    (hn : referenceNext (finiteOnlineScheme S D d cap) d G fallback state=some next) :
    ∃ q l w, ∃ hq : q ∈ discoveredRidges G d state.oracle.breadth.arrived,
      state.data.nextPending d state.oracle=q::l ∧
      q ∉ state.oracle.breadth.tested ∧ state.data.labels.labels.labels q=some w ∧
      next.oracle = CliqueOracleState.ofActual G (state.oracle.breadth.test G q) ∧
      next.data.labels = state.data.labels.completeActual G d state.oracle.breadth q hq w := by
  unfold referenceNext at hn
  cases hp : state.data.nextPending d state.oracle with
  | nil => simp [hp] at hn
  | cons q l =>
    simp only [hp,Option.some.injEq] at hn
    subst next
    have hqpend : q ∈ state.data.nextPending d state.oracle := by rw [hp]; exact List.mem_cons_self
    have hq := hx.1.nextPending_reached G d state hv q hqpend
    have ht := (hv.nextPending_valid G d state).2.2 q hqpend
    obtain ⟨w,hw⟩ := (hx.2.assigned q).2 hq
    let a := (((finiteOnlineScheme (V:=V) S D d cap).address state.data.labels q).getD (fallback,fallback)).1
    let nxt := state.after (addressedBreadthPolicy d (finiteOnlineScheme S D d cap)) q a
      ((state.oracle.test q).actualPath G)
    obtain ⟨hOracle,_,_,_⟩ := addressedBreadth_after_actual (finiteOnlineScheme S D d cap)
      d G state q a hv.known hv.evidence (discoveredRidges_subset_arrived hq)
    refine ⟨q,l,w,hq,rfl,ht,hw,hOracle,?_⟩
    change nxt.data.labels = _
    have htest : (state.oracle.test q).eval G = CliqueOracleState.ofActual G (state.oracle.breadth.test G q) := by
      conv_lhs => rw [hv.known]
      exact CliqueOracleState.eval_test G _ _ (discoveredRidges_subset_arrived hq)
    simp only [nxt,AddressedRidgeState.after,BundleProgram.pathResult_actualPath,
      addressedBreadthPolicy,finiteOnlineScheme,htest]
    conv_lhs => rw [hv.known]
    exact OnlineCountLabels.completeFromOracle_eq G d state.oracle.breadth q hq _ w hw

theorem finiteOnline_extra_next (G : SimpleGraph V) (S D d cap : ℕ)
    (fallback : TaggedRidgeAddress S D d cap)
    (state next : RefState V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d))
    (hv : ReferenceValid G d state) (hx : FiniteOnlineExtra G S D d cap state)
    (hn : referenceNext (finiteOnlineScheme S D d cap) d G fallback state=some next) :
    FiniteOnlineExtra G S D d cap next := by
  refine ⟨referenceNext_reached _ d G fallback state next hv hx.1 hn,?_⟩
  obtain ⟨q,l,w,hq,hp,ht,hw,ho,hl⟩ := finiteOnline_next_cases G S D d cap fallback state next hv hx hn
  rw [ho,hl]
  exact completeActual_valid G d _ q hq ht _ hx.2 w hw

theorem finiteOnline_raw_stable (G : SimpleGraph V) (S D d cap : ℕ)
    (fallback : TaggedRidgeAddress S D d cap)
    (state next : RefState V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d))
    (hv : ReferenceValid G d state) (hx : FiniteOnlineExtra G S D d cap state)
    (hn : referenceNext (finiteOnlineScheme S D d cap) d G fallback state=some next)
    (q : Finset V) (w : RidgeWord d) (hw : state.data.labels.labels.labels q=some w) :
    next.data.labels.labels.labels q=some w := by
  obtain ⟨r,l,a,hr,hp,ht,ha,ho,hl⟩ := finiteOnline_next_cases G S D d cap fallback state next hv hx hn
  rw [hl]
  exact (completeActual_old_label G d _ r hr _ a ((hx.2.assigned q).1 ⟨w,hw⟩)).trans hw

theorem finiteOnline_bound_back (G : SimpleGraph V) (S D d cap : ℕ)
    (fallback : TaggedRidgeAddress S D d cap)
    (state next : RefState V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d))
    (hv : ReferenceValid G d state) (hx : FiniteOnlineExtra G S D d cap state)
    (hn : referenceNext (finiteOnlineScheme S D d cap) d G fallback state=some next)
    (hb : FiniteOnlineBound S D d cap next) : FiniteOnlineBound S D d cap state :=
  fun q w hw => hb q w (finiteOnline_raw_stable G S D d cap fallback state next hv hx hn q w hw)

theorem finiteOnline_address_stable (G : SimpleGraph V) (S D d cap : ℕ)
    (fallback : TaggedRidgeAddress S D d cap)
    (state next : RefState V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d))
    (hv : ReferenceValid G d state) (hx : FiniteOnlineExtra G S D d cap state)
    (hn : referenceNext (finiteOnlineScheme S D d cap) d G fallback state=some next)
    (q : Finset V)
    (ha : (finiteOnlineScheme (V:=V) S D d cap).address state.data.labels q ≠ none) :
    (finiteOnlineScheme (V:=V) S D d cap).address next.data.labels q =
      (finiteOnlineScheme (V:=V) S D d cap).address state.data.labels q := by
  cases he : (finiteOnlineScheme (V:=V) S D d cap).address state.data.labels q with
  | none => exact (ha he).elim
  | some pair =>
    obtain ⟨a,aux⟩ := pair
    obtain ⟨u,rfl,rfl,hw⟩ := finiteOnline_address_cases S D d cap _ q a aux he
    exact finiteOnline_address_of_word S D d cap _ q _ u
      (finiteOnline_raw_stable G S D d cap fallback state next hv hx hn q _ hw) rfl

omit [Fintype V] in
theorem finiteOnline_address_fresh_of_bound (G : SimpleGraph V) (S D d cap : ℕ)
    (state : RefState V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d))
    (hv : ReferenceValid G d state) (hx : FiniteOnlineExtra G S D d cap state)
    (hb : FiniteOnlineBound S D d cap state) (q : Finset V)
    (hq : q ∈ state.data.nextPending d state.oracle) :
    ∃ a aux, (finiteOnlineScheme (V:=V) S D d cap).address state.data.labels q=some (a,aux) ∧ a≠aux ∧
      ∀ T ∈ state.oracle.breadth.tested, ∀ b c,
        (finiteOnlineScheme (V:=V) S D d cap).address state.data.labels T=some (b,c) →
        a≠b ∧ a≠c ∧ aux≠b ∧ aux≠c := by
  obtain ⟨w,hw⟩ := (hx.2.assigned q).2 (hx.1.nextPending_reached G d state hv q hq)
  let u := finiteRidgeEncodeBounded S D d cap w (hb q w hw)
  have hu : finiteRidgeDecode S D d cap u=w := finiteRidgeDecode_encodeBounded S D d cap w _
  refine ⟨(u,false),(u,true),finiteOnline_address_of_word S D d cap _ q w u hw hu,by simp,?_⟩
  intro T hT b c hbc
  obtain ⟨v,rfl,rfl,hv'⟩ := finiteOnline_address_cases S D d cap _ T b c hbc
  have hne : u≠v := by
    intro he
    have hwv : w = finiteRidgeDecode S D d cap v := hu.symm.trans (congrArg _ he)
    rw [← hwv] at hv'
    have hqT := hx.2.injective_labels q T w hw hv'
    exact (hv.nextPending_valid G d state).2.2 q hq (hqT.symm ▸ hT)
  simp [hne]

theorem finiteOnline_count_update (G : SimpleGraph V) (S D d cap : ℕ)
    (fallback : TaggedRidgeAddress S D d cap)
    (state next : RefState V (TaggedRidgeAddress S D d cap) (OnlineCountLabels V d))
    (hv : ReferenceValid G d state) (hx : FiniteOnlineExtra G S D d cap state)
    (hn : referenceNext (finiteOnlineScheme S D d cap) d G fallback state=some next)
    (q : Finset V) (l : List (Finset V)) (hp : state.data.nextPending d state.oracle=q::l) :
    next.data.labels.counts q=(ridgeArrivals G state.oracle.breadth.arrived q).card ∧
      ∀ T≠q,next.data.labels.counts T=state.data.labels.counts T := by
  obtain ⟨r,rest,w,hr,hp',ht,hw,ho,hl⟩ := finiteOnline_next_cases G S D d cap fallback state next hv hx hn
  obtain ⟨hh,_⟩ := List.cons.inj (hp.symm.trans hp')
  subst r
  rw [hl]
  simp [OnlineCountLabels.completeActual]
  intro T hT
  exact Function.update_of_ne hT _ _

end TopComb.RandomGraph
