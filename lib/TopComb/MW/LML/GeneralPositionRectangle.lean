module

public import TopComb.MW.LML.GeneralPositionSweep

@[expose] public section

/-!
# Specified top facets of rectangular prism cells

The canonical affine prism map of a simplex preserves the time coordinate.
Its kept part consists of its bottom together with the walls over the proper
faces of the simplex.
-/

noncomputable section

open Set Metric Geometry TauCeti

namespace TopComb.MW.LML

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A rectangular cell has a canonical model prism whose top is at time
one. Both its carrier and its kept part use the same parametrization. -/
theorem exists_rectPrism {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hne : s.Nonempty) :
    ∃ (m : ℕ) (p : Fin (m+1) → E), AffineIndependent ℝ p ∧ range p = s ∧
      prismMap p '' prism (AffineMap.const ℝ _ 0) (AffineMap.const ℝ _ 1) =
        cell (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s ∧
      prismMap p '' prismKept (AffineMap.const ℝ _ 0) (AffineMap.const ℝ _ 1) =
        cellKept (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s := by
  classical
  obtain ⟨m,hm⟩ : ∃ m, s.card = m+1 := ⟨s.card-1,by have := hne.card_pos; omega⟩
  let p := enum hm
  have hp : AffineIndependent ℝ p := affineIndependent_enum hm hs
  let lo := AffineMap.const ℝ E (0:ℝ)
  let hi := AffineMap.const ℝ E (1:ℝ)
  have hcell : geomPrism p lo hi = cell lo hi s := by
    ext q
    rw [mem_geomPrism,range_enum hm]
    rfl
  have hfacet (i : Fin (m+1)) : simplexBaryMap p '' {x ∈ modelSimplex m | x i = 0} =
      convexHull ℝ ((s.erase (p i) : Finset E) : Set E) := by
    rw [← image_enum_erase hm i,convexHull_image_eq]
    congr 1
    ext x
    simp [Finset.mem_erase]
  refine ⟨m,p,hp,range_enum hm,hcell,?_⟩
  change geomKept p lo hi = cellKept lo hi s
  ext q
  rw [mem_geomKept hp,hcell]
  constructor
  · rintro ⟨hq,h|⟨i,hi⟩⟩
    · exact ⟨hq,Or.inl h⟩
    · exact ⟨hq,Or.inr ((not_mem_openFace_iff hq.1).2 ⟨s.erase (p i),
        Finset.erase_ssubset (enum_mem hm i),(hfacet i).subset hi⟩)⟩
  · rintro ⟨hq,h|h⟩
    · exact ⟨hq,Or.inl h⟩
    · obtain ⟨t,ht,hqt⟩ := (not_mem_openFace_iff hq.1).1 h
      obtain ⟨v,hvs,hvt⟩ := Finset.exists_of_ssubset ht
      obtain ⟨i,rfl⟩ := exists_enum_eq hm hvs
      have hsub : (t : Set E) ⊆ ↑(s.erase (p i)) := fun y hy =>
        Finset.mem_erase.2 ⟨fun h => hvt (show p i ∈ t from h ▸ hy),ht.1 hy⟩
      exact ⟨hq,Or.inr ⟨i,(hfacet i).symm.subset (convexHull_mono hsub hqt)⟩⟩

end TopComb.MW.LML
