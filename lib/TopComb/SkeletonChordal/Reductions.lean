module

public import TopComb.SkeletonChordal.Pure

/-!
# Deletion sequences in pure complexes

Main Theorem IV of arXiv:2607.21166. The vertex of greatest label
can be deleted directly under the E or mid hypothesis. For a very
weakly chordal order, its deletion factors into ridge deletions.
-/

@[expose] public section

open Finset

namespace TopComb.SkeletonChordal

variable {V : Type*} [DecidableEq V] {A B : Finset (Finset V)}
  {F G H R : Finset V} {p : Kind} {d j b : ℕ} {l : V → ℕ} {v : V}

theorem star_pair (hr : R ∈ generated A)
    (h : ∀ F ∈ A, R ⊆ F → ∀ G ∈ A, R ⊆ G → F ≠ G →
      ∀ x ∈ F, x ∉ G → ∀ y ∈ G, y ∉ F → ({x, y} : Finset V) ∈ generated A) :
    StarComplete A R 2 := by
  intro T ht hT
  by_cases he : T.Nonempty
  · obtain ⟨x, hx⟩ := he
    obtain ⟨F, hf, hrf, hxf⟩ := hT x hx
    by_cases htf : T ⊆ F
    · exact ⟨F, hf, htf⟩
    obtain ⟨y, hy, hyf⟩ := Finset.not_subset.mp htf
    obtain ⟨G, hg, hrg, hyg⟩ := hT y hy
    have hxy : x ≠ y := fun e => hyf (e ▸ hxf)
    have eq : ({x, y} : Finset V) = T :=
      eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
        (by rwa [card_pair_eq_two_iff.mpr hxy])
    rw [← eq]
    by_cases hxg : x ∈ G
    · exact ⟨G, hg, insert_subset hxg (singleton_subset_iff.mpr hyg)⟩
    exact h F hf hrf G hg hrg (fun e => hyf (e.symm ▸ hyg)) x hxf hxg y hyg hyf
  · rw [not_nonempty_iff_eq_empty.mp he]
    exact generated_lower _ (empty_subset _) hr

/-- Lemma 74(v) of arXiv:2607.21166 at a greatest vertex of a pure complex. -/
theorem FacetOrder.star_mid (h : FacetOrder .mid A l) (hk : Uniform A (d + 1))
    (hv : v ∈ vertices A) (ht : ∀ x ∈ vertices A, l x ≤ l v) :
    StarComplete A {v} 2 := by
  obtain ⟨M, hm, hvM⟩ := mem_vertices.mp hv
  refine star_pair ⟨M, hm, singleton_subset_iff.mpr hvM⟩ ?_
  intro F hf hrf G hg hrg hne x hxf hxg y hyg hyf
  have hvF := singleton_subset_iff.mp hrf
  have hvG := singleton_subset_iff.mp hrg
  have hxv : x ≠ v := fun he => hxg (he.symm ▸ hvG)
  have hyv : y ≠ v := fun he => hyf (he.symm ▸ hvF)
  have hxy : x ≠ y := fun he => hyf (he ▸ hxf)
  exact (h.pair hk hf hg hne hvF hvG ht {x, y}
    (insert_subset (mem_erase.mpr ⟨hxv, mem_union_left _ hxf⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨hyv, mem_union_right _ hyg⟩)))
    (card_pair_eq_two_iff.mpr hxy)).1

/-- Lemma 89(a) of arXiv:2607.21166. A ridge through the greatest vertex
remains 1-simplicial as long as all facets avoiding that vertex survive. -/
theorem FacetOrder.star_ridge (h : FacetOrder .veryWeak A l) (hk : Uniform A (d + 1))
    (ht : ∀ x ∈ vertices A, l x ≤ l v) (hba : B ⊆ A) (hab : above A {v} ⊆ B)
    (hr : R ∈ generated B) (hc : #R = d) (hv : v ∈ R) :
    StarComplete B R 2 := by
  apply star_pair hr
  intro F hf hrf G hg hrg hne x hxf hxg y hyg hyf
  have hxv : x ≠ v := fun he => hxg (he.symm ▸ hrg hv)
  have hyv : y ≠ v := fun he => hyf (he.symm ▸ hrf hv)
  have cf := hk _ (hba hf)
  have cg := hk _ (hba hg)
  have hup := card_le_card (subset_inter hrf hrg)
  have hlo : #(F ∪ G) > #F := card_lt_card ⟨subset_union_left, fun hh =>
    hyf (hh (mem_union_right _ hyg))⟩
  have hu : #(F ∪ G) = #F + 1 := by
    have := card_union_add_card_inter F G
    omega
  have hc' : #((F ∪ G).erase v) = d + 1 := by
    rw [card_erase_of_mem (mem_union_left _ (hrf hv)), hu, cf]
    rfl
  have hm := hk.facet (h.pair hk (hba hf) (hba hg) hne (hrf hv) (hrg hv) ht hu) hc'
  exact ⟨_, hab (above_vertex.mpr ⟨hm, notMem_erase _ _⟩),
    insert_subset (mem_erase.mpr ⟨hxv, mem_union_left _ hxf⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨hyv, mem_union_right _ hyg⟩))⟩

theorem FacetOrder.ridges (h : FacetOrder .veryWeak A l) (hk : Uniform A (d + 1))
    (hd : 1 ≤ d) (ht : ∀ x ∈ vertices A, l x ≤ l v) (hba : B ⊆ A)
    (hab : above A {v} ⊆ B) (hend : Reduction d 2 (above A {v})) : Reduction d 2 B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : B ⊆ above A {v}
    · rwa [Subset.antisymm he hab]
    obtain ⟨F, hf, hn⟩ := Finset.not_subset.mp he
    have hv : v ∈ F := by
      by_contra hnv
      exact hn (above_vertex.mpr ⟨hba hf, hnv⟩)
    obtain ⟨R, hvr, hrf, hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hv)
      (by simpa : #({v} : Finset V) ≤ d) (by rw [hk _ (hba hf)]; omega)
    have hr : R ∈ generated B := ⟨F, hf, hrf⟩
    have hv' := singleton_subset_iff.mp hvr
    refine .step R hc hr (h.star_ridge hk ht hba hab hr hc hv')
      (ih _ (above_ssubset hr) (above_subset.trans hba) ?_)
    intro G hg
    exact mem_filter.mpr ⟨hab hg, fun h' => (above_vertex.mp hg).2 (h' hv')⟩

/-- Reduction by greatest vertices. The step may replace a single
vertex deletion by several deletions above faces of larger cardinality. -/
theorem FacetOrder.reduce (h : FacetOrder p A l) (hk : Uniform A (d + 1))
    (hp : p ≠ .clique)
    (step : ∀ B : Finset (Finset V), FacetOrder p B l → Uniform B (d + 1) →
      ∀ v ∈ vertices B, (∀ x ∈ vertices B, l x ≤ l v) →
        Reduction j b (above B {v}) → Reduction j b B) :
    Reduction j b A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨F, hf⟩ := ha
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #F by rw [hk _ hf]; omega)
      obtain ⟨v, hv, ht⟩ := (vertices A).exists_max_image l ⟨x, mem_vertices.mpr ⟨F, hf, hx⟩⟩
      apply step A h hk v hv ht
      obtain ⟨G, hg, hvg⟩ := mem_vertices.mp hv
      exact ih _ (above_ssubset (show ({v} : Finset V) ∈ generated A from
        ⟨G, hg, singleton_subset_iff.mpr hvg⟩))
        (h.delete_vertex hk hp v) fun _ hf' => hk _ (above_subset hf')
    rw [not_nonempty_iff_eq_empty.mp ha]
    exact .empty

/-- Main Theorem IV, the implication of Theorem 88(II) from E-chordality
in arXiv:2607.21166. -/
theorem FacetChordal.vertex (h : FacetChordal .emtander A) (hk : Uniform A (d + 1)) :
    Reduction 1 (d + 1) A := by
  obtain ⟨_, _, h⟩ := h
  refine h.reduce hk (by intro h; cases h) ?_
  intro B hb hB v hv ht hend
  refine .step {v} (card_singleton _) ?_ (hb.star hB hv ht) hend
  obtain ⟨F, hf, hfv⟩ := mem_vertices.mp hv
  exact ⟨F, hf, singleton_subset_iff.mpr hfv⟩

/-- Main Theorem IV, Theorem 91(ii) of arXiv:2607.21166. -/
theorem FacetChordal.weak_vertex (h : FacetChordal .mid A) (hk : Uniform A (d + 1)) :
    Reduction 1 2 A := by
  obtain ⟨_, _, h⟩ := h
  refine h.reduce hk (by intro h; cases h) ?_
  intro B hb hB v hv ht hend
  refine .step {v} (card_singleton _) ?_ (hb.star_mid hB hv ht) hend
  obtain ⟨F, hf, hfv⟩ := mem_vertices.mp hv
  exact ⟨F, hf, singleton_subset_iff.mpr hfv⟩

/-- Main Theorem IV, Theorem 91(i) of arXiv:2607.21166. -/
theorem FacetChordal.weak_ridge (h : FacetChordal .veryWeak A)
    (hk : Uniform A (d + 1)) (hd : 1 ≤ d) : Reduction d 2 A := by
  obtain ⟨_, _, h⟩ := h
  exact h.reduce hk (by intro h; cases h) fun _ hb hB _ _ ht => hb.ridges hB hd ht
    (Subset.refl _) above_subset

end TopComb.SkeletonChordal
