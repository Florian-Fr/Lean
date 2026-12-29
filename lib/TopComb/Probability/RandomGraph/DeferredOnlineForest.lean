module

public import TopComb.Probability.RandomGraph.DeferredForestRounds

/-!
# Stable online addresses at completed ridge blocks

A reached ridge is assigned exactly once. A newly created ordinary ridge
extends the address of the ridge just tested; all other newly reached
ridges are assigned fresh seed numbers. The crucial invariant is that
the immediate prefix of every existing nonseed address belongs to an
already tested ridge. Thus assigning children of a hitherto untested
ridge cannot reuse a previous address.
-/

@[expose] public section
noncomputable section

open Finset Function
open scoped Classical

namespace TopComb.RandomGraph

/-- Addresses of ridges: the number of an initial ridge and the sequence of descendants, each given by
the position of a facet and the index of its new ridge. -/
abbrev RidgeWord (d : ℕ) := ℕ × List (ℕ × Fin d)

/-- The addresses that have been given to ridges, and the number for the next initial ridge. -/
structure OnlineRidgeLabels (Q : Type*) (d : ℕ) where
  /-- The address of a ridge, if it has one. -/
  labels : Q → Option (RidgeWord d)
  /-- The number for the next initial ridge. -/
  nextSeed : ℕ

/-- Every reached ridge has exactly one address; the parent of every
nonseed address has already been tested. -/
structure OnlineRidgeLabels.Valid {Q : Type*} {d : ℕ}
    (state : OnlineRidgeLabels Q d) (reached tested : Finset Q) : Prop where
  assigned : ∀ q, (∃ a, state.labels q = some a) ↔ q ∈ reached
  injective_labels : ∀ q r a, state.labels q = some a → state.labels r = some a → q = r
  seed_bound : ∀ q a, state.labels q = some a → a.1 < state.nextSeed
  prefix_tested : ∀ q s l b, state.labels q = some (s,l ++ [b]) →
    ∃ p ∈ tested, state.labels p = some (s,l)

namespace OnlineRidgeLabels

variable {Q : Type*} [DecidableEq Q] {d : ℕ}

/-- A fixed bijective enumeration of a finite set. -/
def setIndex (U : Finset Q) : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)

/-- Initial reached ridges are all seeds, numbered before testing. -/
def initial (U : Finset Q) (d : ℕ) : OnlineRidgeLabels Q d where
  labels q := if h : q ∈ U then some ((setIndex U ⟨q,h⟩).val,[]) else none
  nextSeed := U.card

theorem initial_valid (U : Finset Q) (d : ℕ) : (initial U d).Valid U ∅ := by
  constructor
  · intro q
    simp [initial]
  · intro q r a hq hr
    by_cases hq' : q ∈ U <;> by_cases hr' : r ∈ U <;> simp [initial,hq',hr'] at hq hr
    have he := congrArg Prod.fst (hq.trans hr.symm)
    exact congrArg Subtype.val ((setIndex U).injective (Fin.ext he))
  · intro q a hq
    by_cases h : q ∈ U
    · simp [initial,h] at hq
      rw [← hq]
      exact (setIndex U ⟨q,h⟩).isLt
    · simp [initial,h] at hq
  · intro q s l b hq
    by_cases h : q ∈ U
    · simp [initial,h] at hq
    · simp [initial,h] at hq

/-- New nonordinary ridges receive fresh seed numbers. -/
def newSeedRidges (old new ordinary : Finset Q) : Finset Q :=
  new \ (old ∪ ordinary)

/-- Extend labels at the completion of one ridge test. The ordinary
ridges carry injective group-and-position slots relative to their parent;
the residual newly reached ridges get fresh seed addresses. -/
def complete (state : OnlineRidgeLabels Q d) (old new O : Finset Q)
    (slot : O ↪ ℕ × Fin d) (a : RidgeWord d) : OnlineRidgeLabels Q d where
  labels q := if q ∈ old then state.labels q else
    if h : q ∈ O then some (a.1,a.2 ++ [slot ⟨q,h⟩]) else
    if h : q ∈ newSeedRidges old new O then
      some (state.nextSeed + (setIndex _ ⟨q,h⟩).val,[]) else none
  nextSeed := state.nextSeed + (newSeedRidges old new O).card

theorem complete_old (state : OnlineRidgeLabels Q d) (old new O : Finset Q)
    (slot : O ↪ ℕ × Fin d) (a : RidgeWord d) {q : Q} (hq : q ∈ old) :
    (state.complete old new O slot a).labels q = state.labels q := by simp [complete,hq]

theorem complete_ordinary (state : OnlineRidgeLabels Q d) (old new O : Finset Q)
    (slot : O ↪ ℕ × Fin d) (a : RidgeWord d) (hdis : Disjoint old O)
    {q : Q} (hq : q ∈ O) :
    (state.complete old new O slot a).labels q = some (a.1,a.2 ++ [slot ⟨q,hq⟩]) := by
  have hn : q ∉ old := fun h => Finset.disjoint_left.mp hdis h hq
  simp [complete,hn,hq]

theorem complete_seed (state : OnlineRidgeLabels Q d) (old new O : Finset Q)
    (slot : O ↪ ℕ × Fin d) (a : RidgeWord d)
    {q : Q} (hq : q ∈ newSeedRidges old new O) :
    (state.complete old new O slot a).labels q =
      some (state.nextSeed + (setIndex _ ⟨q,hq⟩).val,[]) := by
  have hh := (mem_sdiff.mp hq).2
  have hn : q ∉ old := fun h => hh (mem_union_left _ h)
  have ho : q ∉ O := fun h => hh (mem_union_right _ h)
  simp [complete,hn,ho,hq]

/-- Classify every address after completing a ridge test. -/
theorem complete_cases (state : OnlineRidgeLabels Q d) (old new O : Finset Q)
    (slot : O ↪ ℕ × Fin d) (a : RidgeWord d) (q : Q) (b : RidgeWord d)
    (hb : (state.complete old new O slot a).labels q = some b) :
    (q ∈ old ∧ state.labels q = some b) ∨
    (∃ h : q ∈ O, b = (a.1,a.2 ++ [slot ⟨q,h⟩])) ∨
    (∃ h : q ∈ newSeedRidges old new O,
      b = (state.nextSeed + (setIndex _ ⟨q,h⟩).val,[])) := by
  by_cases ho : q ∈ old
  · exact Or.inl ⟨ho,by simpa [complete,ho] using hb⟩
  · by_cases hO : q ∈ O
    · exact Or.inr (Or.inl ⟨hO,by simpa [complete,ho,hO] using hb.symm⟩)
    · by_cases hs : q ∈ newSeedRidges old new O
      · exact Or.inr (Or.inr ⟨hs,by simpa [complete,ho,hO,hs] using hb.symm⟩)
      · simp [complete,ho,hO,hs] at hb

omit [DecidableEq Q] in
/-- Appending a child letter at an untested parent cannot be an old
address, since its immediate prefix would force the parent to be tested. -/
theorem fresh_child {state : OnlineRidgeLabels Q d} {old tested : Finset Q}
    (h : state.Valid old tested) {p : Q} {a : RidgeWord d}
    (hp : p ∉ tested) (ha : state.labels p = some a)
    (b : ℕ × Fin d) (q : Q) :
    state.labels q ≠ some (a.1,a.2 ++ [b]) := by
  intro he
  obtain ⟨r,hr,hra⟩ := h.prefix_tested q a.1 a.2 b he
  have hrp := h.injective_labels r p a hra ha
  exact hp (hrp ▸ hr)

/-- The online label invariant survives completion of a previously
untested ridge. No past label is reused or changed. -/
theorem complete_valid {state : OnlineRidgeLabels Q d} {old tested new O : Finset Q}
    (h : state.Valid old tested) {p : Q} (hp : p ∉ tested)
    {a : RidgeWord d} (ha : state.labels p = some a)
    (hOld : old ⊆ new) (hO : O ⊆ new) (hdis : Disjoint old O)
    (slot : O ↪ ℕ × Fin d) :
    (state.complete old new O slot a).Valid new (insert p tested) := by
  have hab := h.seed_bound p a ha
  constructor
  · intro q
    constructor
    · rintro ⟨b,hb⟩
      rcases state.complete_cases old new O slot a q b hb with ⟨hq,_⟩ | ⟨hq,_⟩ | ⟨hq,_⟩
      · exact hOld hq
      · exact hO hq
      · exact (mem_sdiff.mp hq).1
    · intro hq
      by_cases hqold : q ∈ old
      · obtain ⟨b,hb⟩ := (h.assigned q).mpr hqold
        exact ⟨b,(state.complete_old old new O slot a hqold).trans hb⟩
      · by_cases hqO : q ∈ O
        · exact ⟨_,state.complete_ordinary old new O slot a hdis hqO⟩
        · have hs : q ∈ newSeedRidges old new O := mem_sdiff.mpr
            ⟨hq,fun hh => (mem_union.mp hh).elim hqold hqO⟩
          exact ⟨_,state.complete_seed old new O slot a hs⟩
  · intro q r b hq hr
    rcases state.complete_cases old new O slot a q b hq with ⟨hq,hq'⟩ | ⟨hq,hq'⟩ | ⟨hq,hq'⟩ <;>
      rcases state.complete_cases old new O slot a r b hr with ⟨hr,hr'⟩ | ⟨hr,hr'⟩ | ⟨hr,hr'⟩
    · exact h.injective_labels q r b hq' hr'
    · exact (state.fresh_child h hp ha (slot ⟨r,hr⟩) q (hq'.trans (congrArg some hr'))).elim
    · have hb := h.seed_bound q b hq'
      rw [hr'] at hb
      omega
    · exact (state.fresh_child h hp ha (slot ⟨q,hq⟩) r (hr'.trans (congrArg some hq'))).elim
    · have he := congrArg Prod.snd (hq'.symm.trans hr')
      have hh := List.append_cancel_left he
      exact congrArg Subtype.val (slot.injective (List.singleton_inj.mp hh))
    · have he := congrArg Prod.fst (hq'.symm.trans hr')
      change a.1 = state.nextSeed + _ at he
      omega
    · have hb := h.seed_bound r b hr'
      rw [hq'] at hb
      omega
    · have he := congrArg Prod.fst (hr'.symm.trans hq')
      change a.1 = state.nextSeed + _ at he
      omega
    · have he := congrArg Prod.fst (hq'.symm.trans hr')
      have hidx : (setIndex (newSeedRidges old new O) ⟨q,hq⟩).val =
          (setIndex (newSeedRidges old new O) ⟨r,hr⟩).val := Nat.add_left_cancel he
      exact congrArg Subtype.val ((setIndex _).injective (Fin.ext hidx))
  · intro q b hb
    rcases state.complete_cases old new O slot a q b hb with ⟨_,hb⟩ | ⟨_,rfl⟩ | ⟨hq,rfl⟩
    · exact lt_of_lt_of_le (h.seed_bound q b hb) (Nat.le_add_right _ _)
    · exact lt_of_lt_of_le hab (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (setIndex (newSeedRidges old new O) ⟨q,hq⟩).isLt _
  · intro q s l b hb
    rcases state.complete_cases old new O slot a q (s,l ++ [b]) hb with
      ⟨hq,hq'⟩ | ⟨hq,hq'⟩ | ⟨hq,hq'⟩
    · obtain ⟨r,hr,hr'⟩ := h.prefix_tested q s l b hq'
      have hrold := (h.assigned r).mp ⟨_,hr'⟩
      exact ⟨r,mem_insert_of_mem hr,(state.complete_old old new O slot a hrold).trans hr'⟩
    · have hseed := congrArg Prod.fst hq'
      have hlist := congrArg Prod.snd hq'
      change l ++ [b] = a.2 ++ [slot ⟨q,hq⟩] at hlist
      have hh := congrArg List.reverse hlist
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at hh
      have hl : l = a.2 := by
        have he := congrArg List.reverse (List.cons.inj hh).2
        simpa using he
      exact ⟨p,mem_insert_self _ _,by
        rw [state.complete_old old new O slot a ((h.assigned p).mp ⟨a,ha⟩),ha]
        exact congrArg some (Prod.ext hseed.symm hl.symm)⟩
    · have hh := congrArg (List.length ∘ Prod.snd) hq'
      simp at hh

end OnlineRidgeLabels

section Actual

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The ordinary new ridges made by introducing a batch of new vertices
on a common parent ridge S. -/
def ordinaryNewRidges (S B : Finset V) : Finset (Finset V) :=
  (B.product S).image fun p => insert p.1 (S.erase p.2)

/-- Every batch-position and omitted-parent-position pair produces its
ordinary created ridge. -/
def ordinaryRidgeMap (S B : Finset V) : ↥B × ↥S →
    ↥(ordinaryNewRidges S B) := fun p =>
  ⟨insert p.1.val (S.erase p.2.val),mem_image.mpr
    ⟨(p.1.val,p.2.val),mem_product.mpr ⟨p.1.property,p.2.property⟩,rfl⟩⟩

omit [Fintype V] in
/-- Different fresh vertices or different omitted parent vertices give
different ordinary new ridges. -/
theorem ordinaryRidgeMap_injective (S B : Finset V) (hdis : Disjoint B S) :
    Function.Injective (ordinaryRidgeMap S B) := by
  intro p q he
  have hval := congrArg Subtype.val he
  change insert p.1.val (S.erase p.2.val) = insert q.1.val (S.erase q.2.val) at hval
  have h₁ : p.1.val = q.1.val := by
    have hp : p.1.val ∈ insert q.1.val (S.erase q.2.val) :=
      hval ▸ mem_insert_self _ _
    rcases mem_insert.mp hp with h | h
    · exact h
    · exact (Finset.disjoint_left.mp hdis p.1.property (mem_of_mem_erase h)).elim
  have hpn : p.1.val ∉ S := fun h => Finset.disjoint_left.mp hdis p.1.property h
  have h₂ : S.erase p.2.val = S.erase q.2.val := by
    rw [← h₁] at hval
    have hh := congrArg (fun t : Finset V => t.erase p.1.val) hval
    rw [erase_insert (fun h => hpn (mem_of_mem_erase h)),
      erase_insert (fun h => hpn (mem_of_mem_erase h))] at hh
    exact hh
  have hy : p.2.val = q.2.val := by
    by_contra hn
    have hm : p.2.val ∈ S.erase q.2.val := mem_erase.mpr ⟨hn,p.2.property⟩
    rw [← h₂] at hm
    exact notMem_erase _ _ hm
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext hy)

/-- Ordinary new ridge labels are in exact bijection with the fresh
batch vertex and the erased parent vertex. -/
def ordinaryRidgeEquiv (S B : Finset V) (hdis : Disjoint B S) :
    (↥B × ↥S) ≃ ↥(ordinaryNewRidges S B) :=
  Equiv.ofBijective (ordinaryRidgeMap S B) ⟨ordinaryRidgeMap_injective S B hdis,by
    intro q
    obtain ⟨⟨x,y⟩,hxy,hq⟩ := mem_image.mp q.property
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext hq⟩⟩

/-- Ordinary slots use the actual batch list ordering of the successful
fresh batch and the same finite enumeration of S as the parent enumeration. -/
def ordinaryNewSlot (S B : Finset V) {d : ℕ} (hcard : S.card=d)
    (hdis : Disjoint B S) : ↥(ordinaryNewRidges S B) ↪ ℕ × Fin d where
  toFun q :=
    let p := (ordinaryRidgeEquiv S B hdis).symm q
    (B.toList.idxOf p.1.val,(Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]; exact hcard)) p.2)
  inj' := by
    intro q r he
    let p := (ordinaryRidgeEquiv S B hdis).symm q
    let p' := (ordinaryRidgeEquiv S B hdis).symm r
    apply (ordinaryRidgeEquiv S B hdis).symm.injective
    apply Prod.ext
    · apply Subtype.ext
      exact (List.idxOf_inj (mem_toList.mpr p.1.property)).mp (congrArg Prod.fst he)
    · exact (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard)).injective
        (congrArg Prod.snd he)

omit [Fintype V] in
theorem ordinaryNewSlot_group_lt (S B : Finset V) {d : ℕ} (hcard : S.card=d)
    (hdis : Disjoint B S) (q : ordinaryNewRidges S B) :
    (ordinaryNewSlot S B hcard hdis q).1 < B.card := by
  change B.toList.idxOf ((ordinaryRidgeEquiv S B hdis).symm q).1.val < _
  rw [← Finset.length_toList]
  exact List.idxOf_lt_length_of_mem (mem_toList.mpr ((ordinaryRidgeEquiv S B hdis).symm q).1.property)

/-- Every ordinary new ridge includes a fresh vertex, so none was
reached before the test. -/
theorem ordinaryNewRidges_disjoint_old (G : SimpleGraph V) (d : ℕ)
    (A S : Finset V) : Disjoint (discoveredRidges G d A)
      (ordinaryNewRidges S (ridgeArrivals G A S)) := by
  apply Finset.disjoint_left.mpr
  intro q hq ho
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ho
  have hx := (mem_product.mp hxy).1
  exact ((mem_ridgeArrivals_iff G A S x).mp hx).1
    (discoveredRidges_subset_arrived hq (mem_insert_self _ _))

/-- Each ordinary new ridge is indeed discovered by the completed test,
as a ridge of the new ordinary facet. -/
theorem ordinaryNewRidges_subset_new (G : SimpleGraph V) (d : ℕ)
    (A S : Finset V) (hS : S ⊆ A) (hc : S.card=d) (hcl : G.IsClique (S : Set V)) :
    ordinaryNewRidges S (ridgeArrivals G A S) ⊆
      discoveredRidges G d (A ∪ ridgeArrivals G A S) := by
  intro q hq
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hq
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hxA := ((mem_ridgeArrivals_iff G A S x).mp hx).1
  have hxS : x ∉ S := fun h => hxA (hS h)
  have hxcl := clique_insert_of_candidate G S x hcl
    ((mem_bundleSuccess_ridgeBundle_iff G x S).mpr ((mem_ridgeArrivals_iff G A S x).mp hx).2)
  have hcard : (insert x S).card = d+1 := by rw [card_insert_of_notMem hxS,hc]
  refine mem_biUnion.mpr ⟨insert x S,?_,?_⟩
  · exact (mem_discoveredFacets_iff G d _ _).mpr
      ⟨insert_subset (mem_union_right _ hx) (hS.trans subset_union_left),hcard,hxcl⟩
  · apply mem_powersetCard.mpr
    refine ⟨Finset.insert_subset_insert _ (erase_subset _ _),?_⟩
    rw [card_insert_of_notMem (fun h => hxS (mem_of_mem_erase h)),card_erase_of_mem hy,hc]
    have := card_pos.mpr ⟨y,hy⟩
    omega

omit [Fintype V] in
/-- The set of reached ridges only grows as more vertices arrive. -/
theorem discoveredRidges_mono (G : SimpleGraph V) (d : ℕ) {A B : Finset V} (h : A ⊆ B) :
    discoveredRidges G d A ⊆ discoveredRidges G d B := by
  intro q hq
  obtain ⟨U,hU,hqU⟩ := mem_biUnion.mp hq
  obtain ⟨hUA,hcard,hcl⟩ := (mem_discoveredFacets_iff G d _ _).mp hU
  exact mem_biUnion.mpr ⟨U,(mem_discoveredFacets_iff G d _ _).mpr
    ⟨hUA.trans h,hcard,hcl⟩,hqU⟩

/-- Complete an actual ridge test with the deterministic online policy. -/
def completeActual (G : SimpleGraph V) (d : ℕ) (A S : Finset V)
    (hS : S ∈ discoveredRidges G d A) (labels : OnlineRidgeLabels (Finset V) d)
    (a : RidgeWord d) : OnlineRidgeLabels (Finset V) d :=
  let B := ridgeArrivals G A S
  have hdis : Disjoint B S := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ((mem_ridgeArrivals_iff G A S x).mp hx).1 (discoveredRidges_subset_arrived hS hy)
  labels.complete (discoveredRidges G d A) (discoveredRidges G d (A ∪ B))
    (ordinaryNewRidges S B) (ordinaryNewSlot S B (discoveredRidges_card_clique G d A S hS).1 hdis) a

/-- The online addressing invariant is retained by each actual ridge
test. -/
theorem completeActual_valid (G : SimpleGraph V) (d : ℕ) (state : CliqueBreadthState V)
    (S : Finset V) (hS : S ∈ discoveredRidges G d state.arrived) (ht : S ∉ state.tested)
    (labels : OnlineRidgeLabels (Finset V) d)
    (h : labels.Valid (discoveredRidges G d state.arrived) state.tested)
    (a : RidgeWord d) (ha : labels.labels S = some a) :
    (completeActual G d state.arrived S hS labels a).Valid
      (discoveredRidges G d (state.test G S).arrived) (state.test G S).tested :=
  OnlineRidgeLabels.complete_valid h ht ha (discoveredRidges_mono G d subset_union_left)
    (ordinaryNewRidges_subset_new G d state.arrived S (discoveredRidges_subset_arrived hS)
      (discoveredRidges_card_clique G d _ _ hS).1
      (discoveredRidges_card_clique G d _ _ hS).2)
    (ordinaryNewRidges_disjoint_old G d state.arrived S) _

end Actual

end TopComb.RandomGraph
