module

public import TopComb.SkeletonChordal.Subflag
public import TopComb.Leray.AlexanderDual

/-!
# Shedding in Alexander duals

The notion of vertex decomposition here is the nonpure version in
Definition 120 of arXiv:2607.21166. In the Alexander dual, shedding can
be tested by exchanges at nonfaces. A nonface of size two in that test
detects exactly the obstruction to simpliciality in the 1-skeleton.
-/

@[expose] public section

open Finset TopComb.Leray

namespace TopComb.SkeletonChordal

variable {V : Type*} [LinearOrder V] {K D : Set (Finset V)} {S F : Finset V} {v : V}

/-- No facet of the link is a facet of the deletion. -/
def Shedding (D : Set (Finset V)) (v : V) : Prop :=
  ∀ F, Maximal (· ∈ vertexLink D v) F → ¬ Maximal (· ∈ vertexDeletion D v) F

/-- Nonpure vertex decomposability (Definition 120 of arXiv:2607.21166).
The simplex on the empty set includes just the empty face. -/
inductive Decomposable : Set (Finset V) → Prop
  /-- The void complex. -/
  | empty : Decomposable ∅
  /-- A simplex, possibly on no vertices. -/
  | simplex (S : Finset V) : Decomposable {F | F ⊆ S}
  /-- Decompose the deletion and the link at a shedding vertex. -/
  | step {D : Set (Finset V)} (v : V) (hv : {v} ∈ D) (h : Shedding D v)
      (hd : Decomposable (vertexDeletion D v)) (hl : Decomposable (vertexLink D v)) :
      Decomposable D

/-- The dual in the complement of a vertex agrees with its link in the dual. -/
theorem link_dual (hv : v ∈ S) (K : Set (Finset V)) :
    vertexLink (dualOn S K) v = dualOn (S.erase v) K := by
  ext F
  have e : S \ insert v F = S.erase v \ F := by ext x; simp; tauto
  rw [mem_vertexLink, mem_dualOn, mem_dualOn, e, insert_subset_iff, subset_erase]
  tauto

theorem deletion_dual (hv : v ∈ S) (K : Set (Finset V)) :
    vertexDeletion (dualOn S K) v = dualOn (S.erase v) (vertexLink K v) := by
  rw [vertexLink_eq_link, ← sdiff_singleton_eq_erase, dualOn_link (singleton_subset_iff.mpr hv)]
  ext F
  rw [mem_vertexDeletion, sdiff_singleton_eq_erase]
  change _ ↔ F ∈ dualOn S K ∧ F ⊆ S.erase v
  rw [subset_erase]
  exact ⟨fun h => ⟨h.1, (mem_dualOn.mp h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- For each nonface avoiding v, exchanging some element for v
produces another nonface. -/
def Exchange (K : Set (Finset V)) (S : Finset V) (v : V) : Prop :=
  ∀ H ⊆ S.erase v, H ∉ K → ∃ a ∈ H, insert v (H.erase a) ∉ K

theorem Exchange.shedding (h : Exchange K S v) (hv : v ∈ S) :
    Shedding (dualOn S K) v := by
  intro F hlink hdel
  rw [link_dual hv] at hlink
  obtain ⟨hf, hnon⟩ := mem_dualOn.mp hlink.1
  obtain ⟨a, ha, he⟩ := h _ sdiff_subset hnon
  have hav := (mem_erase.mp (mem_sdiff.mp ha).1).1
  have hnv := (subset_erase.mp hf).2
  have hF := (subset_erase.mp hf).1
  have ht : insert a F ∈ vertexDeletion (dualOn S K) v := by
    have e : S \ insert a F = insert v (((S.erase v) \ F).erase a) := by
      ext x
      by_cases hx : x = v
      · subst x
        simp [hv, hnv, Ne.symm hav]
      simp [hx]; tauto
    rw [mem_vertexDeletion, mem_dualOn, e]
    exact ⟨⟨insert_subset (mem_of_mem_erase (mem_sdiff.mp ha).1) hF, he⟩,
      by simp [Ne.symm hav, hnv]⟩
  exact (mem_sdiff.mp ha).2 ((hdel.2 ht (subset_insert _ _)) (mem_insert_self _ _))

theorem Shedding.exchange (h : Shedding (dualOn S K) v) (hv : v ∈ S)
    (hK : IsLowerSet K) : Exchange K S v := by
  intro H hh hnon
  let F := S.erase v \ H
  have hl : F ∈ vertexLink (dualOn S K) v := by
    rw [link_dual hv, mem_dualOn]
    exact ⟨sdiff_subset, by unfold F; rwa [Finset.sdiff_sdiff_eq_self hh]⟩
  have hsub : vertexLink (dualOn S K) v ⊆ vertexDeletion (dualOn S K) v :=
    vertexLink_subset_vertexDeletion (isLowerSet_dualOn _ hK)
  have hm : ¬ Maximal (· ∈ vertexDeletion (dualOn S K) v) F := fun hd =>
    h F ⟨hl, fun _ ht => hd.2 (hsub ht)⟩ hd
  obtain ⟨G, hg, hs⟩ : ∃ G ∈ vertexDeletion (dualOn S K) v, F ⊂ G := by
    by_contra! h'
    exact hm ⟨hsub hl, fun G hg' hFG => by
      by_contra hn
      exact h' G hg' ⟨hFG, hn⟩⟩
  obtain ⟨a, ha, hna⟩ := exists_of_ssubset hs
  have ga : a ∈ S.erase v := (subset_erase.mpr ⟨hg.1.1, hg.2⟩) ha
  refine ⟨a, Classical.byContradiction fun nh => hna (mem_sdiff.mpr ⟨ga, nh⟩),
    fun he => hg.1.2 (hK ?_ he)⟩
  intro x hx
  obtain ⟨hxS, hxG⟩ := mem_sdiff.mp hx
  by_cases h' : x = v
  · exact mem_insert.mpr (.inl h')
  have hxa : x ≠ a := fun e => hxG (e.symm ▸ ha)
  exact mem_insert_of_mem (mem_erase.mpr ⟨hxa, Classical.byContradiction fun hh' =>
    hxG (hs.1 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h', hxS⟩, hh'⟩))⟩)

/-- A shedding vertex of the Alexander dual has a clique of neighbors. -/
theorem Shedding.graph (h : Shedding (dualOn S K) v) (hv : v ∈ S)
    (hK : IsLowerSet K) : GraphSimplicial K S v := by
  intro x hx ex y hy ey hxy
  by_contra hn
  have hxv : x ≠ v := by rintro rfl; exact hn ey
  have hyv : y ≠ v := by rintro rfl; exact hn (by rwa [pair_comm])
  obtain ⟨a, ha, hmiss⟩ := h.exchange hv hK {x, y}
    (insert_subset (mem_erase.mpr ⟨hxv, hx⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨hyv, hy⟩))) hn
  rcases mem_insert.mp ha with rfl | ha
  · exact hmiss (by simpa [hxy])
  obtain rfl := mem_singleton.mp ha
  exact hmiss (by rw [pair_comm x]; simpa [Ne.symm hxy])

end TopComb.SkeletonChordal
