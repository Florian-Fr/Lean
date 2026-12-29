module

public import TopComb.Probability.RandomGraph.DeferredOnlineForest

/-!
# Actual oracle update and caps on online ridge addresses

The online policy depends only on fully exposed arrived edges and the
successful batch of new vertices. At an actual completed test it
coincides with the graph-defined update. All existing seeds remain
present, fresh seed numbers are assigned contiguously, and address depth
and group indices have the expected local bounds.
-/

@[expose] public section
noncomputable section

open Finset Function
open scoped Classical

namespace TopComb.RandomGraph

section Caps

variable {Q : Type*} [DecidableEq Q] {d : ℕ}

namespace OnlineRidgeLabels

/-- The contiguous supply of allocated seed numbers is fully used. -/
def SeedComplete (labels : OnlineRidgeLabels Q d) : Prop :=
  ∀ n < labels.nextSeed, ∃ q, labels.labels q = some (n,[])

theorem initial_seedComplete (U : Finset Q) (d : ℕ) : (initial U d).SeedComplete := by
  intro n hn
  let q := (setIndex U).symm ⟨n,hn⟩
  refine ⟨q.val,?_⟩
  simp [initial,q.property,q]

theorem complete_seedComplete {labels : OnlineRidgeLabels Q d}
    {old new O tested : Finset Q} (h : labels.Valid old tested)
    (hseed : labels.SeedComplete) (slot : O ↪ ℕ × Fin d) (a : RidgeWord d) :
    (labels.complete old new O slot a).SeedComplete := by
  intro n hn
  by_cases hn' : n < labels.nextSeed
  · obtain ⟨q,hq⟩ := hseed n hn'
    have hqo := (h.assigned q).mp ⟨_,hq⟩
    exact ⟨q,(labels.complete_old old new O slot a hqo).trans hq⟩
  · have hi : n-labels.nextSeed < (newSeedRidges old new O).card := by
      change n < labels.nextSeed + (newSeedRidges old new O).card at hn
      omega
    let q := (setIndex (newSeedRidges old new O)).symm ⟨n-labels.nextSeed,hi⟩
    refine ⟨q.val,?_⟩
    rw [labels.complete_seed old new O slot a q.property]
    simp [q]
    omega

omit [DecidableEq Q] in
/-- A bound on the number of seed ridges gives the corresponding bound
on the allocated seed-number counter. -/
theorem seed_count_le_card_of_cover (labels : OnlineRidgeLabels Q d)
    (hseed : labels.SeedComplete) (U : Finset Q)
    (hcover : ∀ q n, labels.labels q = some (n,[]) → q ∈ U) :
    labels.nextSeed ≤ U.card := by
  classical
  let f (n : Fin labels.nextSeed) : U :=
    ⟨(hseed n.val n.isLt).choose,hcover _ _ (hseed n.val n.isLt).choose_spec⟩
  have hinj : Function.Injective f := by
    intro n m he
    have hh := congrArg Subtype.val he
    have hn := (hseed n.val n.isLt).choose_spec
    have hm := (hseed m.val m.isLt).choose_spec
    change (hseed n.val n.isLt).choose = (hseed m.val m.isLt).choose at hh
    rw [hh,hm] at hn
    exact Fin.ext (congrArg Prod.fst (Option.some.inj hn).symm)
  simpa using Fintype.card_le_of_injective f hinj

/-- A bound on word lengths is propagated at one test, with one extra
letter beyond the tested parent's depth. -/
theorem complete_length_bound (labels : OnlineRidgeLabels Q d)
    (old new O : Finset Q) (slot : O ↪ ℕ × Fin d) (a : RidgeWord d)
    (L : ℕ) (hOld : ∀ q b, labels.labels q = some b → b.2.length ≤ L)
    (hParent : a.2.length < L) :
    ∀ q b, (labels.complete old new O slot a).labels q = some b → b.2.length ≤ L := by
  intro q b hb
  rcases labels.complete_cases old new O slot a q b hb with ⟨_,hb⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact hOld q b hb
  · simp only [List.length_append,List.length_singleton]
    omega
  · simp

/-- Group indices in all labels stay below a fixed batch cap. -/
theorem complete_group_bound (labels : OnlineRidgeLabels Q d)
    (old new O : Finset Q) (slot : O ↪ ℕ × Fin d) (a : RidgeWord d)
    (D : ℕ) (hOld : ∀ q b, labels.labels q = some b → ∀ z ∈ b.2, z.1 < D)
    (hParent : ∀ z ∈ a.2, z.1 < D) (hSlot : ∀ q, (slot q).1 < D) :
    ∀ q b, (labels.complete old new O slot a).labels q = some b →
      ∀ z ∈ b.2, z.1 < D := by
  intro q b hb z hz
  rcases labels.complete_cases old new O slot a q b hb with ⟨_,hb⟩ | ⟨hq,rfl⟩ | ⟨_,rfl⟩
  · exact hOld q b hb z hz
  · rcases List.mem_append.mp hz with hz | hz
    · exact hParent z hz
    · obtain rfl := List.mem_singleton.mp hz
      exact hSlot ⟨q,hq⟩
  · simp at hz

end OnlineRidgeLabels
end Caps

section Oracle

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Online update from the stored oracle states alone. It uses the
difference of the two arrived sets and the two exposed internal graphs.
Invalid data leave the labels unchanged; none of those guards fail on a
genuine ridge test. -/
def completeFromOracle (d : ℕ) (labels : OnlineRidgeLabels (Finset V) d)
    (old : CliqueOracleState V) (S : Finset V) (new : CliqueOracleState V) :
    OnlineRidgeLabels (Finset V) d :=
  let B := new.breadth.arrived \ old.breadth.arrived
  let R := discoveredRidges (SimpleGraph.fromEdgeSet (↑old.known)) d old.breadth.arrived
  let R' := discoveredRidges (SimpleGraph.fromEdgeSet (↑new.known)) d new.breadth.arrived
  if hc : S.card=d then
    if hdis : Disjoint B S then
      match labels.labels S with
      | none => labels
      | some a => labels.complete R R' (ordinaryNewRidges S B) (ordinaryNewSlot S B hc hdis) a
    else labels
  else labels

/-- The actual post-test batch is recovered from the two arrived sets. -/
theorem actual_test_arrivals_sdiff (G : SimpleGraph V) (state : CliqueBreadthState V)
    (S : Finset V) : (state.test G S).arrived \ state.arrived = ridgeArrivals G state.arrived S := by
  ext x
  simp only [CliqueBreadthState.test,mem_sdiff,mem_union]
  have hh := (ridgeArrivals_disjoint G state.arrived S)
  constructor
  · rintro ⟨hx | hx,hn⟩
    · exact (hn hx).elim
    · exact hx
  · intro hx
    exact ⟨Or.inr hx,fun h => (Finset.disjoint_left.mp hh) h hx⟩

/-- On actual completed test states, the oracle-only update agrees
exactly with the graph-defined update. -/
theorem completeFromOracle_eq_completeActual (G : SimpleGraph V) (d : ℕ)
    (state : CliqueBreadthState V) (S : Finset V)
    (hS : S ∈ discoveredRidges G d state.arrived)
    (labels : OnlineRidgeLabels (Finset V) d) (a : RidgeWord d)
    (ha : labels.labels S = some a) :
    completeFromOracle d labels (CliqueOracleState.ofActual G state) S
      (CliqueOracleState.ofActual G (state.test G S)) =
      completeActual G d state.arrived S hS labels a := by
  have hcard := (discoveredRidges_card_clique G d _ _ hS).1
  have hdis : Disjoint (ridgeArrivals G state.arrived S) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ((mem_ridgeArrivals_iff G state.arrived S x).mp hx).1
      (discoveredRidges_subset_arrived hS hy)
  simp only [completeFromOracle,CliqueOracleState.ofActual,discoveredRidges_knownInternal,
    actual_test_arrivals_sdiff,dite_eq_left hcard,dite_eq_left hdis,ha,completeActual]
  have hdiff : (state.arrived ∪ ridgeArrivals G state.arrived S) \ state.arrived =
      ridgeArrivals G state.arrived S := actual_test_arrivals_sdiff G state S
  simp only [CliqueBreadthState.test]
  have hcongr (B₁ B₂ : Finset V) (he : B₁ = B₂) (h₁ : Disjoint B₁ S)
      (h₂ : Disjoint B₂ S) :
      labels.complete (discoveredRidges G d state.arrived)
        (discoveredRidges G d (state.arrived ∪ ridgeArrivals G state.arrived S))
        (ordinaryNewRidges S B₁) (ordinaryNewSlot S B₁ hcard h₁) a =
      labels.complete (discoveredRidges G d state.arrived)
        (discoveredRidges G d (state.arrived ∪ ridgeArrivals G state.arrived S))
        (ordinaryNewRidges S B₂) (ordinaryNewSlot S B₂ hcard h₂) a := by
    subst B₂
    rfl
  exact hcongr _ _ hdiff _ _

/-- Every reached ridge which has not been ordinarily created lies in
a marked facet. Choose its earliest containing facet in the serial rank
order. If that facet were ordinary, a ridge different from its parent
would have been created by it, while its parent has an earlier containing
facet by the checked round certificate. -/
theorem seedRidge_mem_markRidges {G : SimpleGraph V} {d L : ℕ} {root A : Finset V}
    (C : ArrivalRoundRanks G d root A L) (labels : OnlineRidgeLabels (Finset V) d)
    {tested : Finset (Finset V)}
    (hvalid : labels.Valid (discoveredRidges G d A) tested)
    (hcreated : ∀ f (hf : C.toArrivalRanks.ordinary f) i n,
      labels.labels (C.toArrivalRanks.actualCreated f hf i).val ≠ some (n,[]))
    (q : Finset V) (n : ℕ) (hqseed : labels.labels q = some (n,[])) :
    q ∈ C.toArrivalRanks.marks.biUnion (fun f => f.val.powersetCard d) := by
  have hq := (hvalid.assigned q).mp ⟨_,hqseed⟩
  have hqcard := (discoveredRidges_card_clique G d A q hq).1
  let P := (discoveredFacets G d A).filter (fun U => q ⊆ U)
  have hP : P.Nonempty := by
    obtain ⟨U,hU,hqU⟩ := mem_biUnion.mp hq
    exact ⟨U,mem_filter.mpr ⟨hU,(mem_powersetCard.mp hqU).1⟩⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image P (fun U => U.sup C.rank) hP
  obtain ⟨hUF,hqU⟩ := mem_filter.mp hU
  obtain ⟨hUA,hUc,hUcl⟩ := (mem_discoveredFacets_iff G d A U).mp hUF
  let f : DFace d (allCliqueFaces G) := ⟨U,hUcl,hUc⟩
  have hnord : ¬ C.toArrivalRanks.ordinary f := by
    intro hf
    let x := C.toArrivalRanks.latest f hf
    have hxA := C.toArrivalRanks.latest_mem f hf
    have hxr := C.toArrivalRanks.latest_not_root f hf
    have hxU := C.toArrivalRanks.mem_latest f hf
    have hxrank := C.toArrivalRanks.rank_latest_pos f hf
    have hEq := C.toArrivalRanks.val_eq_insert_latest f hf
    by_cases he : q = C.parent x
    · obtain ⟨W,hWA,hWc,hWcl,hqW,hearlier⟩ := C.earlierFacet x hxA hxr
      have hWP : W ∈ P := mem_filter.mpr
        ⟨(mem_discoveredFacets_iff G d A W).mpr ⟨hWA,hWc,hWcl⟩,he ▸ hqW⟩
      have hsup : W.sup C.rank < C.rank x :=
        (Finset.sup_lt_iff hxrank).mpr (fun y hy => (hearlier y hy).1)
      have hsup' : C.rank x ≤ U.sup C.rank := Finset.le_sup hxU
      have hh := hmin W hWP
      omega
    · have hproper : q ⊂ U  := Finset.ssubset_iff_subset_ne.mpr ⟨hqU,fun h => by
        have := congrArg Finset.card h
        omega⟩
      obtain ⟨y,hyU,hyq⟩ := Finset.exists_of_ssubset hproper
      have hsub : q ⊆ U.erase y := by
        intro z hz
        exact mem_erase.mpr ⟨fun h => hyq (h ▸ hz),hqU hz⟩
      have hEqerase : U.erase y = q := (Finset.eq_of_subset_of_card_le hsub
        (by rw [card_erase_of_mem hyU,hUc,hqcard]; omega)).symm
      have hyx : y ≠ x := by
        intro h
        apply he
        rw [← hEqerase,h]
        change f.val.erase x = C.parent x
        rw [hEq,erase_insert (C.toArrivalRanks.latest_not_mem_parent f hf)]
      have hyP : y ∈ C.parent x := by
        change y ∈ f.val at hyU
        rw [hEq] at hyU
        exact (mem_insert.mp hyU).resolve_left hyx
      let j := (C.toArrivalRanks.parentEnum f hf).symm ⟨y,hyP⟩
      have hj : (C.toArrivalRanks.parentEnum f hf j).val = y :=
        congrArg Subtype.val ((C.toArrivalRanks.parentEnum f hf).apply_symm_apply ⟨y,hyP⟩)
      have hq' : (C.toArrivalRanks.actualCreated f hf j).val = q := by
        change f.val.erase (C.toArrivalRanks.parentEnum f hf j).val = q
        rw [hj]
        exact hEqerase
      exact hcreated f hf j n (hq'.symm ▸ hqseed)
  have hmark : f ∈ C.toArrivalRanks.marks := mem_filter.mpr ⟨mem_univ _,hUA,hnord⟩
  exact mem_biUnion.mpr ⟨f,hmark,mem_powersetCard.mpr ⟨hqU,hqcard⟩⟩

/-- The actual number of allocated seed addresses is bounded by d+1
times the number of exceptional marked facets. -/
theorem seed_count_le_marks {G : SimpleGraph V} {d L : ℕ} {root A : Finset V}
    (C : ArrivalRoundRanks G d root A L) (labels : OnlineRidgeLabels (Finset V) d)
    {tested : Finset (Finset V)}
    (hvalid : labels.Valid (discoveredRidges G d A) tested) (hseed : labels.SeedComplete)
    (hcreated : ∀ f (hf : C.toArrivalRanks.ordinary f) i n,
      labels.labels (C.toArrivalRanks.actualCreated f hf i).val ≠ some (n,[])) :
    labels.nextSeed ≤ (d+1)*C.toArrivalRanks.marks.card := by
  calc
    _ ≤ (C.toArrivalRanks.marks.biUnion fun f => f.val.powersetCard d).card :=
      labels.seed_count_le_card_of_cover hseed _
        (seedRidge_mem_markRidges C labels hvalid hcreated)
    _ ≤ ∑ f ∈ C.toArrivalRanks.marks, (f.val.powersetCard d).card := Finset.card_biUnion_le
    _ = _ := by
      simp_rw [Finset.card_powersetCard,show ∀ f : DFace d (allCliqueFaces G), f.val.card=d+1
        from fun f => f.property.2,Nat.choose_succ_self_right]
      simp [Nat.mul_comm]

end Oracle
end TopComb.RandomGraph
