module

public import TopComb.MW.LML.BlockSimplex
public import TopComb.MW.GenPos.PushOffK.Caps

@[expose] public section

/-! # Peeling off one maximal face of a finite base complex -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Geometry TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

def blockSpace (L : Finset (Finset E)) : Set E := ⋃ σ ∈ L, blockCell σ

theorem blockSpace_poly (L : Finset (Finset E)) : IsCompactPolyhedron (blockSpace L) :=
  PushOffK.isCompactPolyhedron_biUnion L (fun _ _ => isCompactPolyhedron_convexHull_finset _)

omit [FiniteDimensional ℝ E] in
theorem blockCell_subset {L : Finset (Finset E)} {σ : Finset E} (hs : σ ∈ L) :
    blockCell σ ⊆ blockSpace L := fun _ h => mem_iUnion₂.2 ⟨σ,hs,h⟩

/-- A finite downwards-closed collection of nonempty faces of K. -/
structure FaceSetIn (K : SimplicialComplex ℝ E) (L : Finset (Finset E)) : Prop where
  mem : ∀ σ ∈ L, σ ∈ K.faces
  down : ∀ σ ∈ L, ∀ τ ∈ K.faces, τ ⊆ σ → τ ∈ L

variable [DecidableEq E] {L : Finset (Finset E)} {σ : Finset E}

omit [FiniteDimensional ℝ E] in
theorem FaceSetIn.erase_max (f : FaceSetIn K L) (hs : σ ∈ L)
    (maximal : ∀ t ∈ L, t.card ≤ σ.card) : FaceSetIn K (L.erase σ) := by
  refine ⟨fun t ht => f.mem t (Finset.mem_of_mem_erase ht),fun t ht a ha at' => ?_⟩
  have htL := Finset.mem_of_mem_erase ht
  refine Finset.mem_erase.2 ⟨?_,f.down t htL a ha at'⟩
  rintro rfl
  exact (Finset.ne_of_mem_erase ht) (Finset.eq_of_subset_of_card_le at' (maximal t htL)).symm

omit [FiniteDimensional ℝ E] in
theorem blockSpace_erase_union (hs : σ ∈ L) : blockSpace (L.erase σ) ∪ blockCell σ = blockSpace L := by
  ext x
  constructor
  · rintro (h|h)
    · obtain ⟨t,ht,hx⟩ := mem_iUnion₂.1 h
      exact blockCell_subset (Finset.mem_of_mem_erase ht) hx
    · exact blockCell_subset hs h
  · intro h
    obtain ⟨t,ht,hx⟩ := mem_iUnion₂.1 h
    by_cases he : t = σ
    · exact Or.inr (he ▸ hx)
    · exact Or.inl (blockCell_subset (Finset.mem_erase.2 ⟨he,ht⟩) hx)

/-- The whole intersection with the remaining complex is precisely the PL boundary. -/
theorem FaceSetIn.erase_inter (f : FaceSetIn K L) (hs : σ ∈ L)
    (maximal : ∀ t ∈ L, t.card ≤ σ.card) :
    blockSpace (L.erase σ) ∩ blockCell σ = plBoundary (σ.card-1) (blockCell σ) := by
  have hσ := f.mem σ hs
  have bd := (blockCell_boundary hσ).2
  ext x
  constructor
  · rintro ⟨hE,hx⟩
    obtain ⟨t,ht,hc⟩ := mem_iUnion₂.1 hE
    have htL := Finset.mem_of_mem_erase ht
    have hin : x ∈ blockCell (t ∩ σ) := by
      simpa only [blockCell,Finset.coe_inter] using K.inter_subset_convexHull (f.mem t htL) hσ ⟨hc,hx⟩
    have hn : (t ∩ σ).Nonempty := by
      by_contra! h
      simp [blockCell,h] at hin
    have ne : t ∩ σ ≠ σ := by
      intro he
      have st : σ ⊆ t := he ▸ Finset.inter_subset_left
      exact Finset.ne_of_mem_erase ht (Finset.eq_of_subset_of_card_le st (maximal t htL)).symm
    exact (bd x).2 ⟨t ∩ σ,K.down_closed hσ Finset.inter_subset_right hn,
      Finset.inter_subset_right.ssubset_of_ne ne,hin⟩
  · intro h
    obtain ⟨t,ht,proper,hx⟩ := (bd x).1 h
    exact ⟨blockCell_subset (Finset.mem_erase.2 ⟨proper.ne,f.down σ hs t ht proper.le⟩) hx,
      plBoundary_subset _ _ h⟩

end TopComb.MW.LinearFrame.LML
