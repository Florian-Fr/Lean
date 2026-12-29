module

public import TopComb.Probability.RandomGraph.NewmanCrossLinkGraph

/-! # Closed minimum-degree stars

When a vertex has a crosspolytope link and every link vertex has the
minimum degree, the absence of exposed link facets makes all outside
neighbors coincide. This is the local graph argument of Claim 4.4.
-/

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Every face supported on neighbors of a vertex belongs to that vertex's
link in a flag complex. -/
theorem newmanVertexLink_mem_iff_face_neighbors {K : Set (Finset α)}
    (hflag : IsFlagFaces K) (hK : DownwardFaces K) {u : α}
    (hu : u ∈ newmanVertices K) {s : Finset α} :
    s ∈ newmanVertexLink K u ↔ s ∈ K ∧ s ⊆ newmanNeighbors K u := by
  constructor
  · intro hs
    exact ⟨newmanVertexLink_subset hK u hs,by
      rw [← newmanVertices_link]
      exact face_subset_newmanVertices (newmanVertexLink_downward hK u) hs⟩
  · rintro ⟨hs,hN⟩
    refine ⟨fun h => (mem_newmanNeighbors.mp (hN h)).1 rfl,?_⟩
    apply hflag.mem_of_edges hK ⟨u,hu⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact hu
      · exact face_subset_newmanVertices hK hs hv
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with h|ha <;> rcases Finset.mem_insert.mp hb with h'|hb
      · exact (hab (h.trans h'.symm)).elim
      · exact h.symm ▸ hN hb
      · exact h'.symm ▸ newmanNeighbors_symm.mp (hN ha)
      · exact mem_newmanNeighbors.mpr ⟨hab.symm,hK _ hs _
          (insert_subset ha (singleton_subset_iff.mpr hb))⟩

/-- If a link facet has a second strict coface, it extends by a vertex
outside the closed star, adjacent to all its vertices. -/
theorem newman_outside_exists_of_other_coface {d : ℕ} {K : Set (Finset α)}
    (hflag : IsFlagFaces K) (hK : DownwardFaces K) {u : α}
    (hu : u ∈ newmanVertices K)
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ newmanVertexLink K u ↔ ∃ c,s ⊆ crosspolytopeFacet e c)
    (c : Fin (d+1) → Bool)
    {t : Finset α} (ht : t ∈ K) (hproper : crosspolytopeFacet e c ⊂ t)
    (htne : t ≠ insert u (crosspolytopeFacet e c)) :
    ∃ w, w ∉ insert u (newmanNeighbors K u) ∧
      ∀ a ∈ crosspolytopeFacet e c, w ∈ newmanOutsideNeighbors K u a := by
  let s := crosspolytopeFacet e c
  have hsL : s ∈ newmanVertexLink K u := (he _).mpr ⟨c,Finset.Subset.rfl⟩
  have hsn : s ⊆ newmanNeighbors K u :=
    ((newmanVertexLink_mem_iff_face_neighbors hflag hK hu).mp hsL).2
  have hx : ∃ w ∈ t, w ∉ insert u s := by
    by_contra! h
    have hsub : t ⊆ insert u s := h
    have hut : u ∈ t := by
      obtain ⟨w,hw,hwn⟩ := Finset.exists_of_ssubset hproper
      exact (Finset.mem_insert.mp (hsub hw)).elim (fun he' => he' ▸ hw)
        (fun h => (hwn h).elim)
    exact htne (Finset.Subset.antisymm hsub (insert_subset hut hproper.subset))
  obtain ⟨w,hw,hwn⟩ := hx
  have hwne : w ≠ u := fun h => hwn (h ▸ Finset.mem_insert_self _ _)
  have hws : w ∉ s := fun h => hwn (mem_insert_of_mem h)
  have hwN : w ∉ newmanNeighbors K u := by
    intro h
    have hsub : insert w s ⊆ t := insert_subset hw hproper.subset
    have hface := hK _ ht _ hsub
    have hm : insert w s ∈ newmanVertexLink K u :=
      (newmanVertexLink_mem_iff_face_neighbors hflag hK hu).mpr ⟨hface,insert_subset h hsn⟩
    obtain ⟨b,hb⟩ := (he _).mp hm
    have hc := card_le_card hb
    rw [card_insert_of_notMem hws,crosspolytopeFacet_card,crosspolytopeFacet_card] at hc
    omega
  refine ⟨w,by simp [hwne,hwN],?_⟩
  intro a ha
  have hwa : w ≠ a := fun h => hws (h ▸ ha)
  have hpair := hK _ ht _ (insert_subset (hproper.subset ha) (singleton_subset_iff.mpr hw))
  exact mem_sdiff.mpr ⟨mem_newmanNeighbors.mpr ⟨hwa,hpair⟩,by simp [hwne,hwN]⟩

/-- In a crosspolytope link, if every facet lies in a second strict coface,
the unique outside neighbor of each minimum-degree link vertex is the same. -/
theorem newman_common_outside_of_no_exposed {d : ℕ} (hd : 0 < d)
    {K : Set (Finset α)} (hflag : IsFlagFaces K) (hK : DownwardFaces K)
    {u : α} (hu : u ∈ newmanVertices K)
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ newmanVertexLink K u ↔ ∃ c,s ⊆ crosspolytopeFacet e c)
    (hdeg : ∀ a ∈ newmanNeighbors K u, newmanDegree K a = 2*(d+1))
    (hext : ∀ c, ∃ t ∈ K, crosspolytopeFacet e c ⊂ t ∧
      t ≠ insert u (crosspolytopeFacet e c)) :
    ∃ w, w ∉ insert u (newmanNeighbors K u) ∧ ∀ a ∈ newmanNeighbors K u,
      newmanOutsideNeighbors K u a = {w} := by
  classical
  let O (i : Fin (d+1)) (b : Bool) := newmanOutsideNeighbors K u (e (i,b))
  have hV : newmanNeighbors K u = univ.map e := by
    rw [← newmanVertices_link,newman_crossVertices e he]
  have hcard (i : Fin (d+1)) (b : Bool) : (O i b).card = 1 :=
    newmanOutsideNeighbors_card hflag hK e he i b
      (hdeg _ (hV ▸ mem_map.mpr ⟨(i,b),mem_univ _,rfl⟩))
  have hcommon (i j : Fin (d+1)) (hij : i ≠ j) (b c : Bool) : O i b = O j c := by
    let a (k : Fin (d+1)) := if k = i then b else c
    obtain ⟨t,ht,hst,htne⟩ := hext a
    obtain ⟨w,_,hw⟩ := newman_outside_exists_of_other_coface hflag hK hu e he a ht hst htne
    have hwi : w ∈ O i b := hw _ ((newman_mem_crossFacet_iff e a i b).mpr (by simp [a]))
    have hwj : w ∈ O j c := hw _ ((newman_mem_crossFacet_iff e a j c).mpr (by simp [a,hij.symm]))
    have hsi : O i b = {w} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hwi)
      (by rw [hcard]; simp) |>.symm
    have hsj : O j c = {w} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hwj)
      (by rw [hcard]; simp) |>.symm
    exact hsi.trans hsj.symm
  have hall (i j : Fin (d+1)) (b c : Bool) : O i b = O j c := by
    by_cases hij : i = j
    · subst j
      let k : Fin (d+1) := if i = 0 then ⟨1,by omega⟩ else 0
      have hik : i ≠ k := by
        by_cases hi : i = 0
        · subst i
          simp [k]
        · simp [k,hi]
      exact (hcommon i k hik b false).trans (hcommon i k hik c false).symm
    · exact hcommon i j hij b c
  obtain ⟨w,hw⟩ := card_eq_one.mp (hcard 0 false)
  have hm : w ∈ O 0 false := by rw [hw]; simp
  refine ⟨w,(mem_sdiff.mp hm).2,?_⟩
  intro a ha
  rw [hV] at ha
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_map.mp ha
  exact (hall i 0 b false).trans hw

end TopComb.RandomGraph
