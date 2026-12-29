module

public import TopComb.Probability.RandomGraph.DeferredOracleEvidence
public import TopComb.Probability.RandomGraph.ActualCliqueComponents

@[expose] public section

/-! # Certified ordered ordinary attachments in the actual ridge exploration -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A rank certificate for the arrived vertices: the root comes first, and
every subsequent ordinary parent consists of exactly d earlier vertices. -/
structure ArrivalRanks (G : SimpleGraph V) (d : ℕ) (root A : Finset V) where
  /-- The position of a vertex in the order of arrival, with the value 0 on the root. -/
  rank : V → ℕ
  /-- The ridge whose test adds the vertex. -/
  parent : V → Finset V
  root_subset : root ⊆ A
  rank_zero : ∀ x ∈ A, rank x = 0 ↔ x ∈ root
  rank_bound : ∀ x ∈ A, rank x ≤ A.card
  rank_inj : ∀ x ∈ A, ∀ y ∈ A, 0 < rank x → rank x = rank y → x=y
  parent_subset : ∀ x ∈ A, x ∉ root → parent x ⊆ A
  parent_card : ∀ x ∈ A, x ∉ root → (parent x).card=d
  parent_earlier : ∀ x ∈ A, x ∉ root → ∀ y ∈ parent x, rank y < rank x
  parent_clique : ∀ x ∈ A, x ∉ root → G.IsClique (↑(insert x (parent x)) : Set V)

/-- The root alone has rank zero. -/
def ArrivalRanks.initial (G : SimpleGraph V) (d : ℕ) (root : Finset V) :
    ArrivalRanks G d root root where
  rank := fun _ => 0
  parent := fun _ => ∅
  root_subset := subset_rfl
  rank_zero := by simp
  rank_bound := by simp
  rank_inj := by simp
  parent_subset := by simp
  parent_card := by intro x hx hn; exact (hn hx).elim
  parent_earlier := by simp
  parent_clique := by simp

/-- Inserting one ordinary arrival extends the rank certificate without
changing any earlier rank or parent. -/
def ArrivalRanks.insert (G : SimpleGraph V) (d : ℕ) (root A S : Finset V) (x : V)
    (C : ArrivalRanks G d root A) (hx : x ∉ A) (hS : S ⊆ A) (hcard : S.card=d)
    (hcl : G.IsClique (↑(insert x S) : Set V)) :
    ArrivalRanks G d root (insert x A) where
  rank y := if y=x then A.card+1 else C.rank y
  parent y := if y=x then S else C.parent y
  root_subset := C.root_subset.trans (subset_insert _ _)
  rank_zero := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hyA
    · simp; exact fun h => hx (C.root_subset h)
    · have hne : y ≠ x := fun h => hx (h ▸ hyA)
      simpa [hne] using C.rank_zero y hyA
  rank_bound := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hyA
    · simp [card_insert_of_notMem hx]
    · have hne : y ≠ x := fun h => hx (h ▸ hyA)
      simp [hne,card_insert_of_notMem hx,Nat.le_succ_of_le (C.rank_bound y hyA)]
  rank_inj := by
    intro y hy z hz hpos heq
    by_cases hyx : y=x
    · subst y
      by_cases hzx : z=x
      · exact hzx.symm
      · have hzA : z ∈ A := (mem_insert.1 hz).resolve_left hzx
        simp [hzx] at heq
        have hb := C.rank_bound z hzA
        omega
    · have hyA : y ∈ A := (mem_insert.1 hy).resolve_left hyx
      by_cases hzx : z=x
      · subst z
        simp [hyx] at heq
        have hb := C.rank_bound y hyA
        omega
      · have hzA : z ∈ A := (mem_insert.1 hz).resolve_left hzx
        simp [hyx,hzx] at hpos heq
        exact C.rank_inj y hyA z hzA hpos heq
  parent_subset := by
    intro y hy hyr
    by_cases hyx : y=x
    · simpa [hyx] using hS.trans (subset_insert x A)
    · have hyA : y ∈ A := (mem_insert.1 hy).resolve_left hyx
      simpa [hyx] using (C.parent_subset y hyA hyr).trans (subset_insert x A)
  parent_card := by
    intro y hy hyr
    by_cases hyx : y=x
    · simp [hyx,hcard]
    · simpa [hyx] using C.parent_card y ((mem_insert.1 hy).resolve_left hyx) hyr
  parent_earlier := by
    intro y hy hyr z hz
    by_cases hyx : y=x
    · subst y
      simp only [ite_true] at hz
      have hzA := hS hz
      have hzx : z ≠ x := fun h => hx (h ▸ hzA)
      simp [hzx]
      exact C.rank_bound z hzA
    · have hyA : y ∈ A := (mem_insert.1 hy).resolve_left hyx
      simp only [ite_eq_right hyx] at hz
      have hzA := C.parent_subset y hyA hyr hz
      have hzx : z ≠ x := fun h => hx (h ▸ hzA)
      simpa [hyx,hzx] using C.parent_earlier y hyA hyr z hz
  parent_clique := by
    intro y hy hyr
    by_cases hyx : y=x
    · simpa [hyx] using hcl
    · simpa [hyx] using C.parent_clique y ((mem_insert.1 hy).resolve_left hyx) hyr

omit [Fintype V] in
theorem clique_insert_of_candidate (G : SimpleGraph V) (S : Finset V) (x : V)
    (hS : G.IsClique (S : Set V)) (h : G ∈ bundleSuccess (ridgeBundle x S)) :
    G.IsClique (↑(insert x S) : Set V) := by
  have h := (mem_bundleSuccess_ridgeBundle_iff G x S).1 h
  intro y hy z hz hn
  change y ∈ insert x S at hy
  change z ∈ insert x S at hz
  rcases mem_insert.1 hy with rfl | hyS
  · rcases mem_insert.1 hz with rfl | hz
    · exact (hn rfl).elim
    · exact h z hz
  · rcases mem_insert.1 hz with rfl | hz
    · exact (h y hyS).symm
    · exact hS hyS hz hn

/-- A whole ridge test extends the certificate. -/
theorem ArrivalRanks.test_exists (G : SimpleGraph V) (d : ℕ) (root A S : Finset V)
    (C : ArrivalRanks G d root A) (hS : S ⊆ A) (hc : S.card=d)
    (hcl : G.IsClique (S : Set V)) :
    Nonempty (ArrivalRanks G d root (A ∪ ridgeArrivals G A S)) := by
  let B := ridgeArrivals G A S
  have hB : ∀ x ∈ B, x ∉ A ∧ G ∈ bundleSuccess (ridgeBundle x S) := by
    intro x hx
    obtain ⟨hna,hx'⟩ := (mem_ridgeArrivals_iff G A S x).1 hx
    exact ⟨hna,(mem_bundleSuccess_ridgeBundle_iff G x S).2 hx'⟩
  have aux (T : Finset V) (hT : T ⊆ B) : Nonempty (ArrivalRanks G d root (A ∪ T)) := by
    induction T using Finset.induction_on with
    | empty => simpa using Nonempty.intro C
    | insert x T hx ih =>
      obtain ⟨CT⟩ := ih ((subset_insert x T).trans hT)
      have hxB := hB x (hT (mem_insert_self _ _))
      have hx' : x ∉ A ∪ T := by simp [hx,hxB.1]
      have hS' : S ⊆ A ∪ T := hS.trans subset_union_left
      have hcl' := clique_insert_of_candidate G S x hcl hxB.2
      rw [union_insert]
      exact ⟨CT.insert G d root _ S x hx' hS' hc hcl'⟩
  exact aux B subset_rfl

omit [Fintype V] in
theorem discoveredRidges_card_clique (G : SimpleGraph V) (d : ℕ) (A S : Finset V)
    (h : S ∈ discoveredRidges G d A) : S.card=d ∧ G.IsClique (S : Set V) := by
  obtain ⟨U,hU,hSU⟩ := mem_biUnion.1 h
  obtain ⟨_,_,hcl⟩ := (mem_discoveredFacets_iff G d A U).1 hU
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.1 hSU
  exact ⟨hcard,fun x hx y hy hn => hcl (hsub hx) (hsub hy) hn⟩

theorem ArrivalRanks.testList_exists (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (state : CliqueBreadthState V) (l : List (Finset V))
    (C : ArrivalRanks G d root state.arrived)
    (hl : ∀ S ∈ l, S ⊆ state.arrived ∧ S.card=d ∧ G.IsClique (S : Set V)) :
    Nonempty (ArrivalRanks G d root (state.testList G l).arrived) := by
  induction l generalizing state with
  | nil => exact ⟨C⟩
  | cons S l ih =>
    obtain ⟨hS,hcard,hcl⟩ := hl S List.mem_cons_self
    obtain ⟨C'⟩ := C.test_exists G d root state.arrived S hS hcard hcl
    apply ih (state.test G S) C'
    intro T hT
    obtain ⟨hsub,hcard,hcl⟩ := hl T (List.mem_cons_of_mem _ hT)
    exact ⟨hsub.trans (state.arrived_subset_test G S),hcard,hcl⟩

/-- The actual breadth exploration admits a rank certificate. -/
theorem arrivalRanks_runCliqueBreadth (G : SimpleGraph V) (d : ℕ) (root : Finset V) (L : ℕ) :
    Nonempty (ArrivalRanks G d root (runCliqueBreadth G d root L).arrived) := by
  induction L with
  | zero => exact ⟨ArrivalRanks.initial G d root⟩
  | succ L ih =>
    obtain ⟨C⟩ := ih
    apply C.testList_exists G d root
    intro S hS
    have h := (mem_sdiff.1 (mem_toList.1 hS)).1
    exact ⟨discoveredRidges_subset_arrived h,discoveredRidges_card_clique G d _ S h⟩

end TopComb.RandomGraph
