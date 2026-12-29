module

public import TopComb.Probability.RandomGraph.NewmanFlagClosure

/-! # The star condition and flag closure of links

We establish the deterministic local facts used in Lemmas 4.2 and 4.3 of
Newman (arXiv:2108.04299v2): no missing d-face with full boundary, preservation
of the induced-link condition under vertex links and induced deletion, and
commutation of flag closure with vertex links. The cardinality convention is
that a d-face has d+1 vertices.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α]

/-- Link of a vertex in the face-set model, without that vertex in the link. -/
def newmanVertexLink (H : Set (Finset α)) (v : α) : Set (Finset α) :=
  {s | v ∉ s ∧ insert v s ∈ H}

@[simp] theorem mem_newmanVertexLink {H : Set (Finset α)} {v : α} {s : Finset α} :
    s ∈ newmanVertexLink H v ↔ v ∉ s ∧ insert v s ∈ H := Iff.rfl

theorem newmanVertexLink_downward {H : Set (Finset α)} (hH : DownwardFaces H) (v : α) :
    DownwardFaces (newmanVertexLink H v) := by
  intro s hs t hts
  exact ⟨fun h => hs.1 (hts h), hH _ hs.2 _ (Finset.insert_subset_insert _ hts)⟩

theorem newmanVertexLink_subset {H : Set (Finset α)} (hH : DownwardFaces H) (v : α) :
    newmanVertexLink H v ⊆ H := fun _ h => hH _ h.2 _ (Finset.subset_insert _ _)

/-- The star condition descends to induced vertex subcomplexes. -/
theorem NewmanStarIn.inducedFaces {d : ℕ} {H K : Set (Finset α)} (h : NewmanStarIn d H K)
    (W : Set α) : NewmanStarIn d (inducedFaces H W) (inducedFaces K W) := by
  intro s hs u v hu hv huv hsu hsv huvK
  refine ⟨h s hs u v hu hv huv hsu.1 hsv.1 huvK.1, ?_⟩
  intro x hx
  simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
  rcases hx with rfl | rfl | hx
  · exact hsu.2 (Finset.mem_insert_self _ _)
  · exact hsv.2 (Finset.mem_insert_self _ _)
  · exact hsu.2 (Finset.mem_insert_of_mem hx)

/-- A star-conditioned d-complex has no missing d-face whose complete boundary
is present (Newman Claim 4.3). -/
theorem NewmanStarIn.mem_of_full_boundary {d : ℕ} {H K : Set (Finset α)}
    (hd : 2 ≤ d) (hHK : H ⊆ K) (hstar : NewmanStarIn d H K)
    {t : Finset α} (ht : t.card = d+1) (hboundary : t ∈ newmanFlagClosure d H) : t ∈ H := by
  have htne : t.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := htne
  have hcardu : (t.erase u).card = d := by rw [Finset.card_erase_of_mem hu,ht]; omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (t.erase u).card by omega)
  have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
  let s := (t.erase u).erase v
  have hs : s.card = d-1 := by dsimp [s]; rw [Finset.card_erase_of_mem hv,hcardu]
  have hsu : u ∉ s := fun h => Finset.notMem_erase u t (Finset.mem_of_mem_erase h)
  have hsv : v ∉ s := Finset.notMem_erase _ _
  have hvT : v ∈ t := Finset.mem_of_mem_erase hv
  have hvS : insert v s = t.erase u := Finset.insert_erase hv
  have he : insert u (insert v s) = t := by rw [hvS,Finset.insert_erase hu]
  have huS : insert u s ⊆ t :=
    Finset.insert_subset hu ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hsuH := hboundary _ huS (by rw [Finset.card_insert_of_notMem hsu,hs]; omega)
  have hsvH := hboundary (insert v s) (by rw [hvS]; exact Finset.erase_subset _ _) (by rw [hvS,hcardu])
  have hedgeH := hboundary ({u,v} : Finset α) (Finset.insert_subset hu
    (Finset.singleton_subset_iff.mpr hvT)) (by simpa [huv] using hd)
  rw [← he]
  exact hstar s hs u v hsu hsv huv hsuH hsvH (hHK hedgeH)

/-- The induced-link condition persists under a vertex link when the dimension
parameter is at least three (part of Newman Lemma 4.2). -/
theorem NewmanStarIn.vertexLink {d : ℕ} {H : Set (Finset α)} (hd : 3 ≤ d)
    (hH : DownwardFaces H) (hstar : NewmanStarIn d H H) (v : α) :
    NewmanStarIn (d-1) (newmanVertexLink H v) (newmanVertexLink H v) := by
  intro s hs a b ha hb hab hsa hsb habH
  have hvs : v ∉ s := fun h => hsa.1 (Finset.mem_insert_of_mem h)
  have hav : a ≠ v := fun he => hsa.1 (he ▸ Finset.mem_insert_self a s)
  have hbv : b ≠ v := fun he => hsb.1 (he ▸ Finset.mem_insert_self b s)
  have hcard : (insert v s).card = d-1 := by rw [Finset.card_insert_of_notMem hvs,hs]; omega
  have hat : a ∉ insert v s := by simp [ha,hav]
  have hbt : b ∉ insert v s := by simp [hb,hbv]
  have haH : insert a (insert v s) ∈ H := by simpa only [Finset.insert_comm a v] using hsa.2
  have hbH : insert b (insert v s) ∈ H := by simpa only [Finset.insert_comm b v] using hsb.2
  have hed := newmanVertexLink_subset hH v habH
  refine ⟨by simp [hvs,hav.symm,hbv.symm], ?_⟩
  have h := hstar (insert v s) hcard a b hat hbt hab haH hbH hed
  simpa only [Finset.insert_comm v a, Finset.insert_comm v b] using h

omit [DecidableEq α] in
/-- The `(d-1)`-flag closure commutes with restriction to a vertex subset
provided it includes the vertex skeleton. -/
theorem newmanFlagClosure_inducedFaces {d : ℕ} {H : Set (Finset α)} (hd : 1 ≤ d)
    (W : Set α) : newmanFlagClosure d (inducedFaces H W) =
      inducedFaces (newmanFlagClosure d H) W := by
  ext s
  constructor
  · intro hs
    refine ⟨fun t hts ht => (hs t hts ht).1, ?_⟩
    intro x hx
    have h : ({x} : Finset α) ∈ inducedFaces H W := hs _
      (Finset.singleton_subset_iff.mpr hx) (by simpa using hd)
    exact h.2 (Finset.mem_singleton_self _)
  · rintro ⟨hs,hW⟩ t hts ht
    exact ⟨hs t hts ht, (Finset.coe_subset.2 hts).trans hW⟩

/-- The link of the `(d-1)`-flag closure is the `(d-2)`-flag closure of the
link of the actual d-complex (Newman Lemma 4.2). -/
theorem newmanVertexLink_flagClosure {d : ℕ} {H : Set (Finset α)} (hd : 3 ≤ d)
    (hH : DownwardFaces H) (hstar : NewmanStarIn d H H) (v : α) :
    newmanVertexLink (newmanFlagClosure d H) v =
      newmanFlagClosure (d-1) (newmanVertexLink H v) := by
  ext s
  constructor
  · intro h t hts ht
    have hvt : v ∉ t := fun hv => h.1 (hts hv)
    refine ⟨hvt,h.2 _ (Finset.insert_subset_insert _ hts) ?_⟩
    rw [Finset.card_insert_of_notMem hvt]
    omega
  · intro h
    have hvs : v ∉ s := by
      intro hv
      have h' := h {v} (Finset.singleton_subset_iff.mpr hv) (by simp; omega)
      exact h'.1 (Finset.mem_singleton_self _)
    refine ⟨hvs,?_⟩
    intro t hts ht
    by_cases hvt : v ∈ t
    · have herase : t.erase v ⊆ s := by
        intro a ha
        have hh := hts (Finset.mem_of_mem_erase ha)
        exact (Finset.mem_insert.mp hh).resolve_left (Finset.mem_erase.mp ha).1
      have hcard : (t.erase v).card ≤ d-1 := by rw [Finset.card_erase_of_mem hvt]; omega
      have hh := (h _ herase hcard).2
      rwa [Finset.insert_erase hvt] at hh
    · have hsub : t ⊆ s := fun a ha => (Finset.mem_insert.mp (hts ha)).resolve_left
        (fun he => hvt (he ▸ ha))
      by_cases htd : t.card ≤ d-1
      · exact newmanVertexLink_subset hH v (h t hsub htd)
      · have htd' : t.card = (d-1)+1 := by omega
        have hclosure : t ∈ newmanFlagClosure (d-1) (newmanVertexLink H v) :=
          fun z hz hzc => h z (hz.trans hsub) hzc
        have hlink := hstar.vertexLink hd hH v
        have htlink := NewmanStarIn.mem_of_full_boundary (show 2 ≤ d-1 by omega)
          Subset.rfl hlink htd' hclosure
        exact newmanVertexLink_subset hH v htlink

end TopComb.RandomGraph
