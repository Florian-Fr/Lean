module

public import TopComb.OneStress.Edges

/-!
# The universal set is a missing face

Two facets through an outside vertex and a ridge of the universal set
exclude a third. All proper subsets extend over every outside face.
-/

@[expose] public section

noncomputable section

open TopComb.FaceRing TopComb.GTheorem TopComb.GNumbers TopComb.TriangulatedSurfaces
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex Finset Module
open scoped Classical

namespace TopComb.OneStress

variable {ι k : Type*} [Field k] [CharP k 2] [DecidableEq ι] [Fintype ι]
  {K L : PreAbstractSimplicialComplex ι} {n : ℕ}

variable {U R T E : Finset ι} {x y z : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem face_of (ht : T ∈ K) (hs : R ⊆ T) (hne : R.Nonempty) : R ∈ K :=
  (K.isRelLowerSet_faces ht).2 hs hne

namespace Prime

variable (H : Prime k K n)
include H

omit [CharP k 2] in
theorem no_three (hr : R.card = n) (hx : x ∉ R) (hy : y ∉ R) (hz : z ∉ R)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (fx : insert x R ∈ K) (fy : insert y R ∈ K) (fz : insert z R ∈ K) : False := by
  have hr' (a) (ha : a ∉ R) (hf : insert a R ∈ K) :
      insert a R ∈ K.incidentFacets n R :=
    mem_incidentFacets_iff.mpr ⟨hf, subset_insert _ _, by rw [card_insert_of_notMem ha,hr]⟩
  have ne {a b : ι} (ha : a ∉ R) (hne : a ≠ b) : insert a R ≠ insert b R := fun h =>
    ha ((mem_insert.mp (h ▸ mem_insert_self a R : a ∈ insert b R)).resolve_left hne)
  exact H.third_facet hr (hr' _ hx fx) (hr' _ hy fy) (hr' _ hz fz)
    (ne hx hxy) (ne hx hxz) (ne hy hyz)

variable (hu : Core K n U) (hm : n + 3 < (verts K).card)
include hu hm

theorem missing : U ∉ K := by
  intro huK
  obtain ⟨F, hF, hs, hc⟩ := H.sphere.isGorensteinStar.isPure.exists_coface huK
  have hn := H.dim
  have hU := hu.size
  obtain ⟨v,hv,hvu⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < F.card by omega)
  have hw : v ∈ rest K U := mem_sdiff.mpr ⟨subverts hF hv,hvu⟩
  obtain ⟨a,b,hab,hav,hbv,ha,hb,hva,hvb⟩ := H.pair_outside hu hw
  obtain ⟨u,hu'⟩ := card_pos.mp (show 0 < U.card by omega)
  let R := insert v (U.erase u)
  have hr : R.card = n := by
    unfold R
    rw [card_insert_of_notMem (mt mem_of_mem_erase hvu), card_erase_of_mem hu']
    omega
  have h₁ (w) (hw' : w ∈ rest K U) (hwv : w ≠ v) (hf : {v,w} ∈ K) :
      w ∉ R ∧ insert w R ∈ K := by
    have he := H.edge_facet hu hm
      (insert_subset hw (singleton_subset_iff.mpr hw')) (card_pair hwv.symm) hf hu'
    refine ⟨by simp [R,hwv,(outside.mp hw').2], ?_⟩
    rwa [show insert w R = U.erase u ∪ {v,w} by
      ext i; simp only [R, mem_insert, mem_union, mem_singleton]; tauto]
  obtain ⟨ha',fa⟩ := h₁ a ha hav hva
  obtain ⟨hb',fb⟩ := h₁ b hb hbv hvb
  have hvu' := ne_of_mem_of_not_mem hu' hvu
  have hR : insert u R ⊆ F := insert_subset (hs hu')
    (insert_subset hv ((erase_subset u _).trans hs))
  exact H.no_three (z := u) hr ha' hb' (by simp [R,hvu']) hab
    (ne_of_mem_of_not_mem hu' (outside.mp ha).2).symm
    (ne_of_mem_of_not_mem hu' (outside.mp hb).2).symm fa fb
    (face_of hF hR (insert_nonempty _ _))

theorem extend (hx : x ∈ U) (he : E ⊆ rest K U) (hk : E ∈ augFaces K) :
    U.erase x ∪ E ∈ K := by
  have hlarge : ∃ A ⊆ rest K U, A.card = 2 ∧ A ∈ K ∧ E ⊆ A := by
    by_cases hc : E.card ≤ 1
    · have he' : ∃ v ∈ rest K U, E ⊆ {v} := by
        by_cases hn : E.Nonempty
        · obtain ⟨v,hv⟩ := hn
          exact ⟨v, he hv, (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv)
            (by simpa using hc)).symm.subset⟩
        · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (rest K U).card by
            rw [rest, card_sdiff_of_subset hu.sub, hu.size]; omega)
          exact ⟨v, hv, by simp [not_nonempty_iff_eq_empty.mp hn]⟩
      obtain ⟨v, hv, hEv⟩ := he'
      obtain ⟨a,_,_,hav,_,ha,_,hva,_⟩ := H.pair_outside hu hv
      exact ⟨_, insert_subset hv (singleton_subset_iff.mpr ha), card_pair hav.symm,
        hva, hEv.trans (singleton_subset_iff.mpr (mem_insert_self _ _))⟩
    obtain ⟨A,hA,hcA⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ E.card)
    have hk' : E ∈ K := Or.resolve_left hk (fun h => hc (by simp [h]))
    have hs := H.edge_size hu hm (hA.trans he) hcA hk' hA
    exact ⟨A,hA.trans he,hcA,face_of hk' hA (card_pos.mp (by omega)),
      fun v hv => (mem_union.mp (hs hv)).resolve_left (outside.mp (he hv)).2⟩
  obtain ⟨A,ha,hc,hk',hs⟩ := hlarge
  have hn := H.dim
  apply face_of (H.edge_facet hu hm ha hc hk' hx) (union_subset_union (Subset.refl _) hs)
  exact (card_pos.mp (show 0 < (U.erase x).card by
    rw [card_erase_of_mem hx, hu.size]; omega)).mono subset_union_left

end Prime

end TopComb.OneStress
