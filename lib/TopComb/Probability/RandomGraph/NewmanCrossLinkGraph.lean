module

public import TopComb.Probability.RandomGraph.NewmanPuncturedCross

/-! # Graph structure of crosspolytope vertex links

The link support carries exactly the opposite-pair graph. In a flag
complex its graph agrees with the induced graph on its neighbors.
If every link vertex has the minimum degree, it has precisely one
neighbor outside the closed star.
-/

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The vertices of a labeled crosspolytope boundary. -/
theorem newman_crossVertices {d : ℕ} {K : Set (Finset α)}
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ K ↔ ∃ c, s ⊆ crosspolytopeFacet e c) :
    newmanVertices K = univ.map e := by
  ext v
  constructor
  · intro hv
    obtain ⟨c,hc⟩ := (he {v}).mp (mem_newmanVertices.mp hv)
    obtain ⟨i,_,hi⟩ := mem_image.mp (hc (mem_singleton_self _))
    exact mem_map.mpr ⟨(i,c i),mem_univ _,hi⟩
  · intro hv
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_map.mp hv
    exact mem_newmanVertices.mpr ((he _).mpr ⟨fun _ => b,
      singleton_subset_iff.mpr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩)

/-- Two labeled vertices are neighbors exactly when their axes are distinct. -/
theorem newman_crossNeighbor_iff {d : ℕ} {K : Set (Finset α)}
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ K ↔ ∃ c, s ⊆ crosspolytopeFacet e c)
    (i j : Fin (d+1)) (b c : Bool) :
    e (j,c) ∈ newmanNeighbors K (e (i,b)) ↔ i ≠ j := by
  constructor
  · intro hn hij
    subst j
    obtain ⟨hne,hpair⟩ := mem_newmanNeighbors.mp hn
    obtain ⟨a,ha⟩ := (he _).mp hpair
    have hb := (newman_mem_crossFacet_iff e a i b).mp (ha (by simp))
    have hc := (newman_mem_crossFacet_iff e a i c).mp (ha (by simp))
    exact hne (by rw [hb,hc])
  · intro hij
    refine mem_newmanNeighbors.mpr ⟨fun h => hij (congrArg Prod.fst (e.injective h)).symm,?_⟩
    let a (k : Fin (d+1)) := if k = i then b else c
    apply (he _).mpr
    refine ⟨a,insert_subset ?_ (singleton_subset_iff.mpr ?_)⟩
    · exact (newman_mem_crossFacet_iff e a i b).mpr (by simp [a])
    · exact (newman_mem_crossFacet_iff e a j c).mpr (by simp [a,hij.symm])

/-- The crosspolytope boundary graph has degree twice the number of other axes. -/
theorem newman_crossDegree {d : ℕ} {K : Set (Finset α)}
    (hK : DownwardFaces K)
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ K ↔ ∃ c, s ⊆ crosspolytopeFacet e c)
    (i : Fin (d+1)) (b : Bool) : newmanDegree K (e (i,b)) = 2*d := by
  classical
  have hN : newmanNeighbors K (e (i,b)) =
      ((univ.erase i) ×ˢ (univ : Finset Bool)).map e := by
    ext x
    constructor
    · intro hx
      have hv := mem_of_mem_erase (newmanNeighbors_subset_erase hK _ hx)
      rw [newman_crossVertices e he] at hv
      obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_map.mp hv
      have hj := (newman_crossNeighbor_iff e he i j b c).mp hx
      exact mem_map.mpr ⟨(j,c),mem_product.mpr ⟨mem_erase.mpr ⟨hj.symm,mem_univ _⟩,mem_univ _⟩,rfl⟩
    · intro hx
      obtain ⟨⟨j,c⟩,hj,rfl⟩ := mem_map.mp hx
      exact (newman_crossNeighbor_iff e he i j b c).mpr (mem_erase.mp (mem_product.mp hj).1).1.symm
  rw [newmanDegree,hN,card_map,card_product,card_erase_of_mem (mem_univ _),card_univ,card_univ,
    Fintype.card_fin,Fintype.card_bool]
  omega

/-- On the neighbor set of the central vertex, adjacency in the link and in
the original flag complex are identical. -/
theorem newman_linkNeighbors_eq_inter {K : Set (Finset α)} (hflag : IsFlagFaces K)
    (hK : DownwardFaces K) {u a : α} (ha : a ∈ newmanNeighbors K u) :
    newmanNeighbors (newmanVertexLink K u) a =
      newmanNeighbors K a ∩ newmanNeighbors K u := by
  ext b
  constructor
  · intro hb
    refine mem_inter.mpr ⟨?_,?_⟩
    obtain ⟨hne,he⟩ := mem_newmanNeighbors.mp hb
    · exact mem_newmanNeighbors.mpr ⟨hne,newmanVertexLink_subset hK u he⟩
    · rw [← newmanVertices_link]
      exact mem_of_mem_erase (newmanNeighbors_subset_erase
        (newmanVertexLink_downward hK u) _ hb)
  · intro hb
    obtain ⟨hba,hbu⟩ := mem_inter.mp hb
    obtain ⟨hne,hab⟩ := mem_newmanNeighbors.mp hba
    have hua := mem_newmanNeighbors.mp ha
    have hub := mem_newmanNeighbors.mp hbu
    apply mem_newmanNeighbors.mpr
    refine ⟨hne,⟨by simp [hua.1.symm,hub.1.symm],?_⟩⟩
    apply hflag.mem_of_edges hK ⟨u,mem_of_mem_erase (newmanNeighbors_subset_erase hK a (newmanNeighbors_symm.mp ha))⟩
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact mem_of_mem_erase (newmanNeighbors_subset_erase hK a (newmanNeighbors_symm.mp ha))
      · exact mem_of_mem_erase (newmanNeighbors_subset_erase hK u ha)
      · exact mem_of_mem_erase (newmanNeighbors_subset_erase hK u hbu)
    · intro x hx y hy hxy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
      all_goals
        first
        | exact (hxy rfl).elim
        | exact ha
        | exact hbu
        | exact hba
        | exact newmanNeighbors_symm.mp ha
        | exact newmanNeighbors_symm.mp hbu
        | exact newmanNeighbors_symm.mp hba

/-- The outside neighbors of a link vertex, excluding the center and its
entire link support. -/
def newmanOutsideNeighbors (K : Set (Finset α)) (u a : α) : Finset α :=
  newmanNeighbors K a \ insert u (newmanNeighbors K u)

/-- A vertex of minimum ambient degree in a crosspolytope link has exactly
one outside neighbor. -/
theorem newmanOutsideNeighbors_card {d : ℕ} {K : Set (Finset α)}
    (hflag : IsFlagFaces K) (hK : DownwardFaces K) {u : α}
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ newmanVertexLink K u ↔ ∃ c,s ⊆ crosspolytopeFacet e c)
    (i : Fin (d+1)) (b : Bool) (hdeg : newmanDegree K (e (i,b)) = 2*(d+1)) :
    (newmanOutsideNeighbors K u (e (i,b))).card = 1 := by
  let a := e (i,b)
  have ha : a ∈ newmanNeighbors K u := by
    rw [← newmanVertices_link,newman_crossVertices e he]
    exact mem_map.mpr ⟨(i,b),mem_univ _,rfl⟩
  have hau := newmanNeighbors_symm.mp ha
  have hN := newman_linkNeighbors_eq_inter hflag hK ha
  have hdegL := newman_crossDegree (newmanVertexLink_downward hK u) e he i b
  have hI : newmanNeighbors K a ∩ insert u (newmanNeighbors K u) =
      insert u (newmanNeighbors (newmanVertexLink K u) a) := by
    ext x
    rw [hN]
    simp only [Finset.mem_inter,Finset.mem_insert]
    exact ⟨fun ⟨hx,h⟩ => h.elim Or.inl (fun hx' => Or.inr ⟨hx,hx'⟩),
      fun h => h.elim (fun he' => ⟨he'.symm ▸ hau,Or.inl he'⟩) (fun hx => ⟨hx.1,Or.inr hx.2⟩)⟩
  have hnou : u ∉ newmanNeighbors (newmanVertexLink K u) a := by
    rw [hN]
    exact fun h => (mem_newmanNeighbors.mp (mem_inter.mp h).2).1 rfl
  have hc := card_sdiff_add_card_inter (newmanNeighbors K a) (insert u (newmanNeighbors K u))
  rw [hI,card_insert_of_notMem hnou] at hc
  change (newmanOutsideNeighbors K u a).card + (newmanDegree (newmanVertexLink K u) a+1) =
    newmanDegree K a at hc
  change newmanDegree K a = 2*(d+1) at hdeg
  change newmanDegree (newmanVertexLink K u) a = 2*d at hdegL
  change (newmanOutsideNeighbors K u a).card = 1
  omega

end TopComb.RandomGraph
