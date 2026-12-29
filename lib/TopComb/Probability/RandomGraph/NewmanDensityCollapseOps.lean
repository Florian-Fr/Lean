module

public import TopComb.Probability.RandomGraph.NewmanClosedStar

/-! # Induced density and isolated-boundary collapse operations -/

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
/-- Supported vertices of an induced complex are the original supported
vertices that remain in the inducing set. -/
theorem newmanVertices_induced (K : Set (Finset α)) (W : Set α) :
    newmanVertices (inducedFaces K W) = (newmanVertices K).filter (· ∈ W) := by
  ext v
  simp [mem_newmanVertices]

/-- Neighbors in an induced complex are the original neighbors that remain
in the inducing set, for a vertex in that set. -/
theorem newmanNeighbors_induced {K : Set (Finset α)} {W : Set α} {v : α} (hv : v ∈ W) :
    newmanNeighbors (inducedFaces K W) v = (newmanNeighbors K v).filter (· ∈ W) := by
  ext w
  simp [hv,and_assoc,Set.insert_subset_iff]

/-- The essential density condition passes to arbitrary induced subsets. -/
theorem NewmanDegreeDensity.induced {d : ℕ} {K : Set (Finset α)}
    (h : NewmanDegreeDensity d K) (W : Set α) : NewmanDegreeDensity d (inducedFaces K W) := by
  intro U hne hsub
  have hW : (↑U : Set α) ⊆ W := fun v hv =>
    (mem_filter.mp (newmanVertices_induced K W ▸ hsub hv)).2
  have hsub' : U ⊆ newmanVertices K := fun v hv =>
    (mem_filter.mp (newmanVertices_induced K W ▸ hsub hv)).1
  have he : inducedFaces (inducedFaces K W) (↑U : Set α) = inducedFaces K (↑U : Set α) := by
    ext s
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hW⟩,h.2⟩⟩
  rw [he]
  exact h U hne hsub'

omit [DecidableEq α] [Fintype α] in
/-- A high collapse sequence transfers across the union with a second
complex whenever no active lower face can be contained in that complex. -/
theorem HighCollapses.union_separated {d : ℕ} {A T B : Set (Finset α)}
    (h : HighCollapses d A T)
    (hsep : ∀ s ∈ A, d ≤ s.card → ∀ t ∈ B, ¬ s ⊆ t) :
    HighCollapses d (A ∪ B) (T ∪ B) := by
  induction h with
  | refl A => exact .refl _
  | @cons A T ρ τ hp hd htail ih =>
    have hρ : ρ ∉ B := fun hh => hsep ρ hp.lower_mem hd ρ hh Finset.Subset.rfl
    have hτ : τ ∉ B := fun hh => hsep ρ hp.lower_mem hd τ hh hp.proper.subset
    have hp' : FreePair (A ∪ B) ρ τ := by
      refine ⟨Or.inl hp.lower_mem,Or.inl hp.upper_mem,hp.proper,hp.card_succ,?_⟩
      intro t ht hpt
      rcases ht with ht|ht
      · exact hp.unique _ ht hpt
      · exact (hsep ρ hp.lower_mem hd t ht hpt.subset).elim
    have he : erasePair (A ∪ B) ρ τ = erasePair A ρ τ ∪ B := by
      ext s
      constructor
      · rintro ⟨hs,hne,hne'⟩
        exact hs.elim (fun ha => Or.inl ⟨ha,hne,hne'⟩) Or.inr
      · rintro (hs|hs)
        · exact ⟨Or.inl hs.1,hs.2⟩
        · exact ⟨Or.inr hs,fun he => hρ (he ▸ hs),fun he => hτ (he ▸ hs)⟩
    apply HighCollapses.cons hp' hd
    rw [he]
    exact ih (fun s hs hcard t ht => hsep s hs.1 hcard t ht)

omit [Fintype α] in
/-- A separated crosspolytope family can be retained during an actual
almost-collapse of another part of the complex. -/
theorem almostHighCollapsible_union_cross {d : ℕ} {A B : Set (Finset α)}
    (hA : AlmostHighCollapsible d A) (hB : CrosspolytopeTopFamily d B)
    (hsep : ∀ s ∈ A, d ≤ s.card → ∀ t ∈ B, ¬ s ⊆ t) :
    AlmostHighCollapsible d (A ∪ B) := by
  obtain ⟨T,hT,hcross⟩ := hA
  refine ⟨T ∪ B,hT.union_separated hsep,?_⟩
  intro s hs hd
  rcases hs with hs|hs
  · obtain ⟨e,c,he,hf⟩ := hcross s hs hd
    exact ⟨e,c,he,fun b => Or.inl (hf b)⟩
  · obtain ⟨e,c,he,hf⟩ := hB s hs hd
    exact ⟨e,c,he,fun b => Or.inr (hf b)⟩

/-- An exposed crosspolytope link facet permits removal of all high faces
containing the center, then any almost-collapse of the original deletion. -/
theorem almostHighCollapsible_of_exposed_link {d : ℕ} {K : Set (Finset α)}
    (hK : DownwardFaces K) {u : α}
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ newmanVertexLink K u ↔ ∃ c,s ⊆ crosspolytopeFacet e c)
    (c : Fin (d+1) → Bool)
    (hexposed : ∀ t ∈ K, crosspolytopeFacet e c ⊂ t →
      t = insert u (crosspolytopeFacet e c))
    (hdel : AlmostHighCollapsible (d+1) (newmanDeleteVertex K u)) :
    AlmostHighCollapsible (d+1) K := by
  let s := crosspolytopeFacet e c
  let t := insert u s
  let U := erasePair K s t
  have hsL : s ∈ newmanVertexLink K u := (he _).mpr ⟨c,Finset.Subset.rfl⟩
  have hs : s ∈ K := newmanVertexLink_subset hK u hsL
  have hsc : s.card = d+1 := crosspolytopeFacet_card _ _
  have htc : t.card = d+2 := by rw [show t = insert u s from rfl,card_insert_of_notMem hsL.1,hsc]
  have hp : FreePair K s t := by
    refine ⟨hs,hsL.2,Finset.ssubset_iff_subset_ne.mpr ⟨subset_insert _ _,?_⟩,by omega,hexposed⟩
    intro h
    have hh := congrArg Finset.card h
    omega
  have hlink : HighCollapsible d (newmanVertexLink U u) := by
    refine highCollapsible_of_punctured_crosspolytope (newmanVertexLink_downward
      (erasePair_downwardClosed hK hp) u) (K := newmanVertexLink K u) ?_ e he ?_
    · exact fun a ha => ⟨ha.1,ha.2.1⟩
    · exact ⟨c,fun h => h.2.2.2 rfl⟩
  have ha : ActiveAgree (d+1) (newmanDeleteVertex K u) (newmanDeleteVertex U u) := by
    constructor
    · intro a hac
      constructor
      · intro ha
        have hane : a ≠ s := fun h => by rw [h,hsc] at hac; omega
        have hant : a ≠ t := fun h => (mem_newmanDeleteVertex.mp ha).2 (h ▸ Finset.mem_insert_self _ _)
        exact mem_newmanDeleteVertex.mpr ⟨⟨(mem_newmanDeleteVertex.mp ha).1,hane,hant⟩,
          (mem_newmanDeleteVertex.mp ha).2⟩
      · exact fun ha => mem_newmanDeleteVertex.mpr
          ⟨(mem_newmanDeleteVertex.mp ha).1.1,(mem_newmanDeleteVertex.mp ha).2⟩
    · intro a b _ ha hb hab
      have hane : a ≠ s := fun h => by
        subst a
        exact (mem_newmanDeleteVertex.mp hb).2
          ((hexposed b (mem_newmanDeleteVertex.mp hb).1 hab).symm ▸ Finset.mem_insert_self _ _)
      have hant : a ≠ t := fun h => (mem_newmanDeleteVertex.mp ha).2 (h ▸ Finset.mem_insert_self _ _)
      exact mem_newmanDeleteVertex.mpr ⟨⟨(mem_newmanDeleteVertex.mp ha).1,hane,hant⟩,
        (mem_newmanDeleteVertex.mp ha).2⟩
  have hdelU : AlmostHighCollapsible (d+1) (newmanDeleteVertex U u) := by
    obtain ⟨T,hT,hcross⟩ := hdel
    obtain ⟨S,hS,hagree⟩ := hT.transport ha
    exact ⟨S,hS,hcross.of_agreeAbove hagree.1⟩
  obtain ⟨T,hT,hcross⟩ := almostHighCollapsible_of_link_and_delete hlink hdelU
  exact ⟨T,.cons hp hsc.ge hT,hcross⟩

end TopComb.RandomGraph
