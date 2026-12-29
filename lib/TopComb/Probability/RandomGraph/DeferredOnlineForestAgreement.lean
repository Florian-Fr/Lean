module

public import TopComb.Probability.RandomGraph.DeferredOnlineForestCaps

/-!
# Agreement of online ridge labels with the actual ordinary attachments

For every serially introduced vertex, its parent ridge was tested and
labelled, its group index is the position of the vertex in that test's
successful batch, and each created ridge receives the stipulated child
address. The agreement survives each actual oracle test. Its maintained
count map is updated only at the tested ridge.
-/

@[expose] public section
noncomputable section

open Finset Function
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Label state together with the actual completed-test offspring counts. -/
structure OnlineCountLabels (V : Type) (d : ℕ) where
  /-- The addresses of the ridges. -/
  labels : OnlineRidgeLabels (Finset V) d
  /-- The number of vertices that arrive at the test of a ridge. -/
  counts : Finset V → ℕ

namespace OnlineCountLabels

/-- Initial state for a root clique, with no completed tests. -/
def initial (G : SimpleGraph V) (d : ℕ) (root : Finset V) : OnlineCountLabels V d :=
  ⟨OnlineRidgeLabels.initial (discoveredRidges G d root) d,fun _ => 0⟩

/-- Observable online state update, including the actual number of fresh
vertices introduced by the completed test. -/
def completeFromOracle (d : ℕ) (X : OnlineCountLabels V d)
    (old : CliqueOracleState V) (S : Finset V) (new : CliqueOracleState V) :
    OnlineCountLabels V d :=
  ⟨TopComb.RandomGraph.completeFromOracle d X.labels old S new,
    Function.update X.counts S (new.breadth.arrived \ old.breadth.arrived).card⟩

/-- Graph-defined actual state update. -/
def completeActual (G : SimpleGraph V) (d : ℕ) (state : CliqueBreadthState V)
    (S : Finset V) (hS : S ∈ discoveredRidges G d state.arrived)
    (X : OnlineCountLabels V d) (a : RidgeWord d) : OnlineCountLabels V d :=
  ⟨TopComb.RandomGraph.completeActual G d state.arrived S hS X.labels a,
    Function.update X.counts S (ridgeArrivals G state.arrived S).card⟩

theorem completeFromOracle_eq (G : SimpleGraph V) (d : ℕ) (state : CliqueBreadthState V)
    (S : Finset V) (hS : S ∈ discoveredRidges G d state.arrived)
    (X : OnlineCountLabels V d) (a : RidgeWord d) (ha : X.labels.labels S = some a) :
    X.completeFromOracle d (CliqueOracleState.ofActual G state) S
      (CliqueOracleState.ofActual G (state.test G S)) =
      X.completeActual G d state S hS a := by
  unfold completeFromOracle completeActual
  rw [completeFromOracle_eq_completeActual G d state S hS X.labels a ha]
  congr 1
  exact congrArg (fun k => Function.update X.counts S k.card)
    (actual_test_arrivals_sdiff G state S)

end OnlineCountLabels

/-- Enumeration of the omitted vertex in a d-vertex parent ridge. -/
def parentAxisIndex {d : ℕ} (S : Finset V) (hc : S.card=d) (y : S) : Fin d :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hc)) y

omit [Fintype V] [DecidableEq V] in
theorem parentAxisIndex_congr {d : ℕ} {S T : Finset V} (h : S = T)
    (hc : S.card=d) (ht : T.card=d) (y : V) (hy : y ∈ S) (hyt : y ∈ T) :
    parentAxisIndex S hc ⟨y,hy⟩ = parentAxisIndex T ht ⟨y,hyt⟩ := by
  subst T
  rfl

omit [Fintype V] in
/-- The actual ordinary slot formula on the created ridge of a specified
new vertex and omitted parent vertex. -/
theorem ordinaryNewSlot_apply_map (S B : Finset V) {d : ℕ} (hc : S.card=d)
    (hdis : Disjoint B S) (p : ↥B × ↥S) :
    ordinaryNewSlot S B hc hdis (ordinaryRidgeMap S B p) =
      (B.toList.idxOf p.1.val,parentAxisIndex S hc p.2) := by
  change (B.toList.idxOf ((ordinaryRidgeEquiv S B hdis).symm
    (ordinaryRidgeMap S B p)).1.val,parentAxisIndex S hc
      ((ordinaryRidgeEquiv S B hdis).symm (ordinaryRidgeMap S B p)).2) = _
  have he : (ordinaryRidgeEquiv S B hdis).symm (ordinaryRidgeMap S B p) = p :=
    (ordinaryRidgeEquiv S B hdis).symm_apply_apply p
  rw [he]

/-- Old reached ridges keep their addresses under the actual update. -/
theorem completeActual_old_label (G : SimpleGraph V) (d : ℕ) (A S : Finset V)
    (hS : S ∈ discoveredRidges G d A) (labels : OnlineRidgeLabels (Finset V) d)
    (a : RidgeWord d) {q : Finset V} (hq : q ∈ discoveredRidges G d A) :
    (completeActual G d A S hS labels a).labels q = labels.labels q :=
  OnlineRidgeLabels.complete_old _ _ _ _ _ _ hq

/-- A particular fresh arrival creates exactly the advertised child
address at the ridge opposite the specified old parent vertex. -/
theorem completeActual_child_label (G : SimpleGraph V) (d : ℕ) (A S : Finset V)
    (hS : S ∈ discoveredRidges G d A) (labels : OnlineRidgeLabels (Finset V) d)
    (a : RidgeWord d) (x y : V) (hx : x ∈ ridgeArrivals G A S) (hy : y ∈ S) :
    (completeActual G d A S hS labels a).labels (Insert.insert x (S.erase y)) =
      some (a.1,a.2 ++ [( (ridgeArrivals G A S).toList.idxOf x,
        parentAxisIndex S (discoveredRidges_card_clique G d _ _ hS).1 ⟨y,hy⟩)]) := by
  let B := ridgeArrivals G A S
  have hdis : Disjoint B S := Finset.disjoint_left.mpr fun z hz hzs =>
    ((mem_ridgeArrivals_iff G A S z).mp hz).1 (discoveredRidges_subset_arrived hS hzs)
  let p : ↥B × ↥S := (⟨x,hx⟩,⟨y,hy⟩)
  have hq := (ordinaryRidgeMap S B p).property
  have hh := OnlineRidgeLabels.complete_ordinary labels (discoveredRidges G d A)
    (discoveredRidges G d (A ∪ B)) (ordinaryNewRidges S B)
    (ordinaryNewSlot S B (discoveredRidges_card_clique G d _ _ hS).1 hdis)
    a (ordinaryNewRidges_disjoint_old G d A S) hq
  change (completeActual G d A S hS labels a).labels (Insert.insert x (S.erase y)) = _
  rw [show completeActual G d A S hS labels a =
    labels.complete (discoveredRidges G d A) (discoveredRidges G d (A ∪ B))
      (ordinaryNewRidges S B) (ordinaryNewSlot S B
        (discoveredRidges_card_clique G d _ _ hS).1 hdis) a from rfl]
  exact hh.trans (by
    change some (a.1,a.2 ++ [ordinaryNewSlot S B _ hdis (ordinaryRidgeMap S B p)]) = _
    rw [ordinaryNewSlot_apply_map])

namespace ArrivalRanks

variable {G : SimpleGraph V} {d : ℕ} {root A : Finset V}

omit [Fintype V] in
/-- The ordinary facet of each nonroot arrival is discovered. -/
theorem ordinaryFacet_mem_discovered (C : ArrivalRanks G d root A) (x : V)
    (hx : x ∈ A) (hxr : x ∉ root) : Insert.insert x (C.parent x) ∈ discoveredFacets G d A := by
  have hnx : x ∉ C.parent x := fun h =>
    (lt_irrefl _) (C.parent_earlier x hx hxr x h)
  exact (mem_discoveredFacets_iff G d A _).mpr
    ⟨insert_subset hx (C.parent_subset x hx hxr),by rw [card_insert_of_notMem hnx,C.parent_card x hx hxr],
      C.parent_clique x hx hxr⟩

omit [Fintype V] in
theorem parent_mem_discoveredRidges (C : ArrivalRanks G d root A) (x : V)
    (hx : x ∈ A) (hxr : x ∉ root) : C.parent x ∈ discoveredRidges G d A :=
  mem_biUnion.mpr ⟨Insert.insert x (C.parent x),C.ordinaryFacet_mem_discovered x hx hxr,
    mem_powersetCard.mpr ⟨subset_insert _ _,C.parent_card x hx hxr⟩⟩

omit [Fintype V] in
theorem created_mem_discoveredRidges (C : ArrivalRanks G d root A) (x y : V)
    (hx : x ∈ A) (hxr : x ∉ root) (hy : y ∈ C.parent x) :
    Insert.insert x ((C.parent x).erase y) ∈ discoveredRidges G d A := by
  have hnx : x ∉ C.parent x := fun h =>
    (lt_irrefl _) (C.parent_earlier x hx hxr x h)
  refine mem_biUnion.mpr ⟨Insert.insert x (C.parent x),C.ordinaryFacet_mem_discovered x hx hxr,
    mem_powersetCard.mpr ⟨Finset.insert_subset_insert _ (erase_subset _ _),?_⟩⟩
  rw [card_insert_of_notMem (fun h => hnx (mem_of_mem_erase h)),card_erase_of_mem hy,
    C.parent_card x hx hxr]
  have h := card_pos.mpr ⟨y,hy⟩
  have hc := C.parent_card x hx hxr
  omega

end ArrivalRanks

/-- Every actual ordinary arrival agrees with the online address and
completed-test count maps. -/
def ArrivalAddressAgreement {G : SimpleGraph V} {d : ℕ} {root A : Finset V}
    (C : ArrivalRanks G d root A) (X : OnlineCountLabels V d)
    (tested : Finset (Finset V)) : Prop :=
  ∀ (x : V) (hx : x ∈ A) (hxr : x ∉ root), C.parent x ∈ tested ∧
    ∃ a : RidgeWord d, ∃ k : ℕ, X.labels.labels (C.parent x) = some a ∧
      k < X.counts (C.parent x) ∧ ∀ y, ∀ hy : y ∈ C.parent x,
      X.labels.labels (Insert.insert x ((C.parent x).erase y)) =
        some (a.1,a.2 ++ [(k,parentAxisIndex (C.parent x) (C.parent_card x hx hxr) ⟨y,hy⟩)])

omit [Fintype V] in
theorem arrivalAddressAgreement_initial (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (X : OnlineCountLabels V d) : ArrivalAddressAgreement (ArrivalRanks.initial G d root) X ∅ := by
  intro x hx hxr
  exact (hxr hx).elim

/-- The agreement is preserved by a genuine completed test whenever the
round certificate is extended with its actual fresh batch. -/
theorem arrivalAddressAgreement_test (G : SimpleGraph V) (d L : ℕ) (root : Finset V)
    (state : CliqueBreadthState V) (S : Finset V)
    (hS : S ∈ discoveredRidges G d state.arrived) (ht : S ∉ state.tested)
    (C : ArrivalRoundRanks G d root state.arrived L)
    (C' : ArrivalRoundRanks G d root (state.test G S).arrived L)
    (hold : ∀ y ∈ state.arrived, C'.rank y=C.rank y ∧ C'.parent y=C.parent y ∧ C'.round y=C.round y)
    (hnew : ∀ y ∈ ridgeArrivals G state.arrived S, C'.parent y=S ∧ C'.round y=L)
    (X : OnlineCountLabels V d) (a : RidgeWord d) (ha : X.labels.labels S = some a)
    (h : ArrivalAddressAgreement C.toArrivalRanks X state.tested) :
    ArrivalAddressAgreement C'.toArrivalRanks (X.completeActual G d state S hS a)
      (state.test G S).tested := by
  intro x hx hxr
  change x ∈ state.arrived ∪ ridgeArrivals G state.arrived S at hx
  rcases mem_union.mp hx with hxold | hxnew
  · obtain ⟨htest,b,k,hlabel,hcount,hchildren⟩ := h x hxold hxr
    have hp := (hold x hxold).2.1
    have hne : C.parent x ≠ S := fun he => ht (he ▸ htest)
    refine ⟨by exact mem_insert_of_mem (hp.symm ▸ htest),b,k,?_,?_,?_⟩
    · change (completeActual G d state.arrived S hS X.labels a).labels (C'.parent x) = some b
      rw [hp,completeActual_old_label G d state.arrived S hS X.labels a
        (C.toArrivalRanks.parent_mem_discoveredRidges x hxold hxr)]
      exact hlabel
    · change k < Function.update X.counts S (ridgeArrivals G state.arrived S).card (C'.parent x)
      rw [hp,Function.update_of_ne hne]
      exact hcount
    · intro y hy
      have hyold : y ∈ C.parent x := hp ▸ hy
      change (completeActual G d state.arrived S hS X.labels a).labels
        (Insert.insert x ((C'.parent x).erase y)) = _
      have hidx := parentAxisIndex_congr hp (C'.parent_card x (mem_union_left _ hxold) hxr)
        (C.parent_card x hxold hxr) y hy hyold
      rw [hidx]
      -- Rewriting the parent separately avoids dependent enumeration casts.
      have he : Insert.insert x ((C'.parent x).erase y) = Insert.insert x ((C.parent x).erase y) :=
        congrArg (fun Q => Insert.insert x (Q.erase y)) hp
      rw [he,completeActual_old_label G d state.arrived S hS X.labels a
        (C.toArrivalRanks.created_mem_discoveredRidges x y hxold hxr hyold)]
      exact hchildren y hyold
  · have hp := (hnew x hxnew).1
    let k := (ridgeArrivals G state.arrived S).toList.idxOf x
    refine ⟨by exact mem_insert.mpr (Or.inl hp),a,k,?_,?_,?_⟩
    · change (completeActual G d state.arrived S hS X.labels a).labels (C'.parent x) = some a
      rw [hp,completeActual_old_label G d state.arrived S hS X.labels a hS]
      exact ha
    · change k < Function.update X.counts S (ridgeArrivals G state.arrived S).card (C'.parent x)
      rw [hp,Function.update_self]
      dsimp [k]
      rw [← Finset.length_toList]
      exact List.idxOf_lt_length_of_mem (mem_toList.mpr hxnew)
    · intro y hy
      have hyS : y ∈ S := hp ▸ hy
      have hidx := parentAxisIndex_congr hp (C'.parent_card x (mem_union_right _ hxnew) hxr)
        (discoveredRidges_card_clique G d _ _ hS).1 y hy hyS
      change (completeActual G d state.arrived S hS X.labels a).labels
        (Insert.insert x ((C'.parent x).erase y)) = _
      rw [hidx]
      have he : Insert.insert x ((C'.parent x).erase y) = Insert.insert x (S.erase y) :=
        congrArg (fun Q => Insert.insert x (Q.erase y)) hp
      rw [he]
      exact completeActual_child_label G d state.arrived S hS X.labels a x y hxnew hyS

omit [Fintype V] in
/-- The actual ordinary facet has a labelled parent and a genuine
successful group index; each of its d new ridges has the corresponding
child address. -/
theorem ArrivalAddressAgreement.ordinary_has_address
    {G : SimpleGraph V} {d : ℕ} {root A : Finset V}
    {C : ArrivalRanks G d root A} {X : OnlineCountLabels V d}
    {tested : Finset (Finset V)} (h : ArrivalAddressAgreement C X tested)
    (f : DFace d (allCliqueFaces G)) (hf : C.ordinary f) :
    (C.actualParent f hf).val ∈ tested ∧ ∃ a : RidgeWord d, ∃ k : ℕ,
      X.labels.labels (C.actualParent f hf).val = some a ∧
      k < X.counts (C.actualParent f hf).val ∧
      ∀ i, X.labels.labels (C.actualCreated f hf i).val =
        some (a.1,a.2 ++ [(k,i)]) := by
  let x := C.latest f hf
  have hx := C.latest_mem f hf
  have hxr := C.latest_not_root f hf
  obtain ⟨ht,a,k,ha,hk,hchildren⟩ := h x hx hxr
  refine ⟨ht,a,k,ha,hk,fun i => ?_⟩
  let y := C.parentEnum f hf i
  have hy : y.val ∈ C.parent x := y.property
  have hne : y.val ≠ x := by
    intro he
    have hh : x ∈ C.parent x := he ▸ hy
    exact C.latest_not_mem_parent f hf hh
  have hq : (C.actualCreated f hf i).val = Insert.insert x ((C.parent x).erase y.val) := by
    change f.val.erase y.val = _
    rw [C.val_eq_insert_latest f hf]
    change (Insert.insert x (C.parent x)).erase y.val = _
    rw [Finset.erase_insert_of_ne hne.symm]
  rw [hq,hchildren y.val hy]
  have hi : parentAxisIndex (C.parent x) (C.parent_card x hx hxr) y = i :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact C.parent_card x hx hxr)).apply_symm_apply i
  rw [hi]

omit [Fintype V] in
/-- An ordinarily created ridge can never have a seed address, since
its child word has a last letter. -/
theorem ArrivalAddressAgreement.created_not_seed
    {G : SimpleGraph V} {d : ℕ} {root A : Finset V}
    {C : ArrivalRanks G d root A} {X : OnlineCountLabels V d}
    {tested : Finset (Finset V)} (h : ArrivalAddressAgreement C X tested)
    (f : DFace d (allCliqueFaces G)) (hf : C.ordinary f) (i : Fin d) (n : ℕ) :
    X.labels.labels (C.actualCreated f hf i).val ≠ some (n,[]) := by
  obtain ⟨_,a,k,_,_,hc⟩ := h.ordinary_has_address f hf
  intro hn
  have he := congrArg Prod.snd (Option.some.inj ((hc i).symm.trans hn))
  simp at he

/-- The joint online/round invariant implies the sharp deterministic
seed budget in terms of the actual exceptional older-edge count. -/
theorem arrivalAddress_seed_bound {G : SimpleGraph V} {d L : ℕ} {root A : Finset V}
    (C : ArrivalRoundRanks G d root A L) (X : OnlineCountLabels V d)
    {tested : Finset (Finset V)} (hroot : root.card=d+1)
    (hvalid : X.labels.Valid (discoveredRidges G d A) tested)
    (hseed : X.labels.SeedComplete) (h : ArrivalAddressAgreement C.toArrivalRanks X tested)
    (J : ℕ) (hJ : C.toArrivalRanks.extraTotal ≤ J) :
    X.labels.nextSeed ≤ (d+1)*(1+J*(d+J).choose d) := by
  calc
    _ ≤ (d+1)*C.toArrivalRanks.marks.card :=
      seed_count_le_marks C X.labels hvalid hseed h.created_not_seed
    _ ≤ _ := Nat.mul_le_mul_left _ (C.toArrivalRanks.card_marks_le hroot J hJ)

end TopComb.RandomGraph
