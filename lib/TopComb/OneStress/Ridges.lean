module

public import TopComb.OneStress.Degrees

/-!
# Ridge exchanges in a sphere with one stress

If every facet through a face lies in the same set of n+2 vertices,
all choices of one omitted vertex outside that face occur.
-/

@[expose] public section

noncomputable section

open TopComb.FaceRing TopComb.GTheorem TopComb.GNumbers TopComb.TriangulatedSurfaces
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex Finset Module
open scoped Classical

namespace TopComb.OneStress

variable {ι k : Type*} [Field k] [CharP k 2] [DecidableEq ι] [Fintype ι]
  {K L : PreAbstractSimplicialComplex ι} {n : ℕ}

variable {S T R A B C : Finset ι} {x y : ι}

omit [DecidableEq ι] in
theorem subverts (hs : S ∈ K) : S ⊆ verts K :=
  fun _ hv => vertex.mpr (singleton_mem_of_mem hs hv)

omit [Fintype ι] in
theorem common (hs : S ∈ K) {x y : ι} (hx : x ∈ S) (hy : y ∈ S) :
    {x,y} ∈ K :=
  (K.isRelLowerSet_faces hs).2 (insert_subset hx (singleton_subset_iff.mpr hy))
    (insert_nonempty _ _)

namespace Prime

variable (H : Prime k K n)
include H

omit [CharP k 2] in
theorem two_facets (ha : A ∈ K) (hr : R ⊆ A) (hc : R.card = n) :
    ∃ X Y, X ≠ Y ∧ K.incidentFacets n R = {X,Y} := by
  have hn := H.dim
  exact Set.encard_eq_two.mp (H.sphere.isGorensteinStar.encard_incidentFacets
    (.inr ((K.isRelLowerSet_faces ha).2 hr (card_pos.mp (by omega)))) hc)

omit [CharP k 2] in
theorem third_facet (hc : R.card = n) (ha : A ∈ K.incidentFacets n R)
    (hb : B ∈ K.incidentFacets n R) (he : C ∈ K.incidentFacets n R)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) : False := by
  obtain ⟨X,Y,_,h⟩ := H.two_facets (mem_incidentFacets_iff.mp ha).1
    (mem_incidentFacets_iff.mp ha).2.1 hc
  rw [h] at ha hb he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb he
  grind

omit [CharP k 2] in
/-- Filling all facets supported on one extra vertex. -/
theorem fill (ht : T ∈ K) (hs : S.card = n+2)
    (hall : ∀ A ∈ K, T ⊆ A → A ⊆ S) (hx : x ∈ S) (hxt : x ∉ T) :
    S.erase x ∈ K := by
  obtain ⟨A, ha, htA, hc⟩ := H.sphere.isGorensteinStar.isPure.exists_coface ht
  have finish : ∀ B ∈ K, B.card = n+1 → T ⊆ B → x ∉ B → S.erase x ∈ K := by
    intro B hb hb' htb hxb
    have he : B = S.erase x :=
      eq_of_subset_of_card_le (subset_erase.mpr ⟨hall B hb htb, hxb⟩)
        (by rw [card_erase_of_mem hx, hs]; omega)
    exact he ▸ hb
  by_cases hxa : x ∈ A
  · have hca : (A.erase x).card = n := by rw [card_erase_of_mem hxa, hc]; omega
    obtain ⟨X,Y,hxy,h⟩ := H.two_facets ha (erase_subset x A) hca
    have ex : ∃ B ∈ K.incidentFacets n (A.erase x), B ≠ A := by
      rw [h]
      by_cases he : X = A
      · exact ⟨Y, by simp, he ▸ hxy.symm⟩
      · exact ⟨X, by simp, he⟩
    obtain ⟨B, hb, hne⟩ := ex
    obtain ⟨hB, hsub, hcb⟩ := mem_incidentFacets_iff.mp hb
    refine finish B hB hcb ((subset_erase.mpr ⟨htA,hxt⟩).trans hsub) fun hxb => ?_
    apply hne
    exact (eq_of_subset_of_card_le (show A ⊆ B by
      simpa [insert_erase hxa] using insert_subset hxb hsub) (by omega)).symm
  · exact finish A ha hc htA hxa

/-- The graph contains no proper clique with n+3 vertices. -/
theorem clique_spans (hs : S ⊆ verts K) (hc : S.card = n+3)
    (he : ∀ x ∈ S, ∀ y ∈ S, {x,y} ∈ K) : S = verts K := by
  have hE : edgesIn K S = S.powersetCard 2 := by
    ext T
    rw [mem_edgesIn, mem_powersetCard]
    refine ⟨fun h => ⟨h.1,h.2.1⟩, fun ⟨h,h'⟩ => ⟨h,h',?_⟩⟩
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h'
    exact he x (h (mem_insert_self _ _)) y (h (by simp))
  have hf := faceCount_zero_inducedOn (K := K) (W := S) fun v hv => vertex.mp (hs hv)
  have hr := faceCount_one_add_choose_le (k := k) (L := inducedOn K S) (d := n)
    (by rw [hf, hc]; omega)
  rw [faceCount_one_inducedOn, hf, hE, card_powersetCard, hc] at hr
  have hp : 0 < finrank (GenericField k ι (n+1)) (stressPiece k (inducedOn K S) n 2) := by
    nlinarith [twice_choose n, twice_choose (n+1)]
  exact Subset.antisymm hs fun v hv =>
    singleton_subset_iff.mp (H.spanning inducedOn_le hp (vertex.mp hv)).2

end Prime

end TopComb.OneStress
