module

public import TopComb.Probability.RandomGraph.NewmanLinkCollapse
public import Mathlib.Data.Finset.Max

/-! # Finite flag complexes, support, and cone collapse

The graph of a finite flag complex is represented by its actual supported
vertices and neighboring edges. The vertex link support is exactly the
neighbor set, and deletion erases the corresponding support vertex.
An all-neighbor vertex is a cone point; coning permits a genuine high-collapse
sequence in any dimension. These are the local induction operations for the
small-density collapse criterion.
-/

@[expose] public section
noncomputable section
open Set Finset
open scoped Classical

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The finite vertex support of a face set. -/
def newmanVertices (K : Set (Finset α)) : Finset α := univ.filter (fun v => ({v} : Finset α) ∈ K)

omit [DecidableEq α] in
@[simp] theorem mem_newmanVertices {K : Set (Finset α)} {v : α} :
    v ∈ newmanVertices K ↔ ({v} : Finset α) ∈ K := by simp [newmanVertices]

omit [DecidableEq α] in
/-- Every face is contained in its complex's vertex support. -/
theorem face_subset_newmanVertices {K : Set (Finset α)} (hK : DownwardFaces K)
    {s : Finset α} (hs : s ∈ K) : s ⊆ newmanVertices K := by
  intro v hv
  exact mem_newmanVertices.mpr (hK _ hs _ (singleton_subset_iff.mpr hv))

/-- The set of neighbors of a vertex. -/
def newmanNeighbors (K : Set (Finset α)) (v : α) : Finset α :=
  univ.filter (fun w => w ≠ v ∧ ({v,w} : Finset α) ∈ K)

@[simp] theorem mem_newmanNeighbors {K : Set (Finset α)} {v w : α} :
    w ∈ newmanNeighbors K v ↔ w ≠ v ∧ ({v,w} : Finset α) ∈ K := by
  simp [newmanNeighbors]

/-- Degree in the graph of the face set. -/
def newmanDegree (K : Set (Finset α)) (v : α) : ℕ := (newmanNeighbors K v).card

theorem newmanVertices_link (K : Set (Finset α)) (v : α) :
    newmanVertices (newmanVertexLink K v) = newmanNeighbors K v := by
  ext w
  simp [mem_newmanVertexLink, ne_comm]

theorem newmanVertices_delete (K : Set (Finset α)) (v : α) :
    newmanVertices (newmanDeleteVertex K v) = (newmanVertices K).erase v := by
  ext w
  simp [and_comm,ne_comm]

theorem newmanNeighbors_subset_erase {K : Set (Finset α)} (hK : DownwardFaces K) (v : α) :
    newmanNeighbors K v ⊆ (newmanVertices K).erase v := by
  intro w hw
  obtain ⟨hne,he⟩ := mem_newmanNeighbors.mp hw
  exact mem_erase.mpr ⟨hne, mem_newmanVertices.mpr (hK _ he _ (singleton_subset_iff.mpr (by simp)))⟩

/-- Graph degree bounds the number of vertices of a vertex link. -/
theorem newmanDegree_eq_linkCard (K : Set (Finset α)) (v : α) :
    newmanDegree K v = (newmanVertices (newmanVertexLink K v)).card := by
  rw [newmanVertices_link,newmanDegree]

omit [DecidableEq α] [Fintype α] in
/-- Restricting a flag face-set to an induced subset keeps its flag property. -/
theorem IsFlagFaces.induced {K : Set (Finset α)} (hK : IsFlagFaces K) (W : Set α) :
    IsFlagFaces (inducedFaces K W) := by
  intro s hs
  rw [newmanFlagClosure_inducedFaces (by decide)] at hs
  exact ⟨hK hs.1,hs.2⟩

omit [Fintype α] in
/-- Vertex links in a flag face-set are flag. -/
theorem IsFlagFaces.vertexLink {K : Set (Finset α)} (hK : IsFlagFaces K)
    (hdown : DownwardFaces K) (v : α) : IsFlagFaces (newmanVertexLink K v) := by
  intro s hs
  have hvs : v ∉ s := by
    intro h
    exact (hs {v} (singleton_subset_iff.mpr h) (by simp)).1 (mem_singleton_self _)
  refine ⟨hvs,hK ?_⟩
  intro t hts ht
  by_cases hvt : v ∈ t
  · have he : (t.erase v).card ≤ 1 := by rw [card_erase_of_mem hvt]; omega
    have hsub : t.erase v ⊆ s := fun w hw =>
      (mem_insert.mp (hts (mem_of_mem_erase hw))).resolve_left (mem_erase.mp hw).1
    have h := (hs _ hsub (he.trans (by decide))).2
    rwa [insert_erase hvt] at h
  · have hsub : t ⊆ s := fun w hw => (mem_insert.mp (hts hw)).resolve_left
      (fun h => hvt (h ▸ hw))
    exact newmanVertexLink_subset hdown v (hs t hsub ht)

/-- A cone vertex belongs to every enlarged face. -/
def NewmanConeAt (K : Set (Finset α)) (v : α) : Prop := ∀ s ∈ K, insert v s ∈ K

/-- A vertex adjacent to every other supported vertex is a cone point in a flag complex. -/
theorem coneAt_of_universal {K : Set (Finset α)} (hflag : IsFlagFaces K)
    (hdown : DownwardFaces K) {v : α} (hv : v ∈ newmanVertices K)
    (h : ∀ w ∈ newmanVertices K, w ≠ v → w ∈ newmanNeighbors K v) : NewmanConeAt K v := by
  intro s hs
  apply hflag
  intro t hts ht
  by_cases hvt : v ∈ t
  · by_cases he : t = {v}
    · exact he.symm ▸ mem_newmanVertices.mp hv
    · obtain ⟨w,hw,hne⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hvt,Ne.symm he⟩)
      have hnv : w ≠ v := fun he => hne (by simp [he])
      have hws : w ∈ s := (mem_insert.mp (hts hw)).resolve_left hnv
      have hwV := face_subset_newmanVertices hdown hs hws
      have hp := (mem_newmanNeighbors.mp (h w hwV hnv)).2
      have hsub : ({v,w} : Finset α) ⊆ t := Finset.insert_subset hvt (singleton_subset_iff.mpr hw)
      have hcard : ({v,w} : Finset α).card = 2 := card_pair hnv.symm
      have he' := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact he' ▸ hp
  · exact hdown s hs t (fun w hw => (mem_insert.mp (hts hw)).resolve_left
      (fun he => hvt (he ▸ hw)))

omit [Fintype α] in
/-- Removing a maximal non-cone face and its cone retains the cone property. -/
theorem NewmanConeAt.erasePair {K : Set (Finset α)} {v : α} {s : Finset α}
    (h : NewmanConeAt K v) (hvs : v ∉ s) : NewmanConeAt (erasePair K s (insert v s)) v := by
  intro t ht
  refine ⟨h t ht.1, ?_, ?_⟩
  · intro he
    exact hvs (he ▸ mem_insert_self _ _)
  · intro he
    by_cases hvt : v ∈ t
    · exact ht.2.2 ((Finset.insert_eq_of_mem hvt).symm.trans he)
    · have he' := congrArg (fun a : Finset α => a.erase v) he
      have hts : t = s := by simpa [hvt,hvs] using he'
      exact ht.2.1 hts

/-- Any nonempty cone collapses above any given skeleton. A maximal face not
containing the cone vertex can be deleted together with its unique coface. -/
theorem highCollapsible_of_coneAt {d : ℕ} {K : Set (Finset α)} {v : α}
    (hK : DownwardFaces K) (hc : NewmanConeAt K v) : HighCollapsible d K := by
  classical
  let measure (K : Set (Finset α)) : ℕ := (univ.filter (fun s : Finset α => s ∈ K)).card
  generalize hn : measure K = n
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    by_cases hh : ∀ s ∈ K, v ∉ s → s.card < d
    · apply highCollapsible_of_card_le
      intro s hs
      by_cases hvs : v ∈ s
      · have he := hh (s.erase v) (hK _ hs _ (erase_subset _ _)) (notMem_erase _ _)
        rw [card_erase_of_mem hvs] at he
        omega
      · exact (hh s hs hvs).le
    · push Not at hh
      obtain ⟨s,hs,hvs,hds⟩ := hh
      let Q : Finset (Finset α) := univ.filter fun t => t ∈ K ∧ v ∉ t ∧ s ⊆ t
      have hQ : Q.Nonempty := ⟨s,by simp [Q,hs,hvs]⟩
      obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image Q Finset.card hQ
      have ht' : t ∈ K ∧ v ∉ t ∧ s ⊆ t := by simpa [Q] using ht
      have htd := hds.trans (card_le_card ht'.2.2)
      have hmaximal : ∀ u ∈ K, v ∉ u → t ⊆ u → u = t := by
        intro u hu hvu htu
        have hm : u ∈ Q := by simp [Q,hu,hvu,ht'.2.2.trans htu]
        exact (eq_of_subset_of_card_le htu (hmax u hm)).symm
      have hpair : FreePair K t (insert v t) := by
        have hcard := card_insert_of_notMem ht'.2.1
        refine ⟨ht'.1,hc _ ht'.1,Finset.ssubset_iff_subset_ne.mpr ⟨subset_insert _ _,fun he => by
          have he' := congrArg Finset.card he; omega⟩,hcard,?_⟩
        intro u hu htu
        by_cases hvu : v ∈ u
        · have herase : t ⊆ u.erase v := fun a ha => mem_erase.mpr
            ⟨fun he => ht'.2.1 (he ▸ ha),htu.subset ha⟩
          have he := hmaximal (u.erase v) (hK _ hu _ (erase_subset _ _)) (notMem_erase _ _) herase
          rw [← he,insert_erase hvu]
        · exact (htu.ne (hmaximal u hu hvu htu.subset).symm).elim
      let K' := erasePair K t (insert v t)
      have hlt : measure K' < n := by
        rw [← hn]
        apply card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩,?_⟩
        intro he
        have hmem : t ∈ univ.filter (fun s : Finset α => s ∈ K) := by simp [ht'.1]
        have hh : t ∈ K' := by
          have h := he.symm ▸ hmem
          simpa using h
        exact hh.2.1 rfl
      obtain ⟨U,hU,hcard⟩ := ih (measure K') hlt (erasePair_downwardClosed hK hpair)
        (hc.erasePair ht'.2.1) rfl
      exact ⟨U,.cons hpair htd hU,hcard⟩

end TopComb.RandomGraph
