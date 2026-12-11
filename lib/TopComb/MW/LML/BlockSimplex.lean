module

public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.Lemma23Start

@[expose] public section

/-! # Base simplices and their intrinsic PL boundaries

Removing a maximal simplex from a finite geometric complex meets it in the
union of its proper faces. The intrinsic boundary in the PL category agrees
with this geometric face boundary, also for simplices in a higher-dimensional
ambient space.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry TauCeti Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In its own dimension, the PL boundary of an affine cell is its relative frontier. -/
theorem plBoundary_cell {P : Set E} (hp : IsConvexCell P) (hne : P.Nonempty) :
    plBoundary (finrank ℝ (vectorSpan ℝ P)) P = intrinsicFrontier ℝ P := by
  let n := finrank ℝ (vectorSpan ℝ P)
  obtain ⟨p₀,hp₀⟩ := hne
  obtain ⟨c,r,rc,crange,hinto⟩ := exists_affineChart hp₀
  have range : affineSpan ℝ P ≤ c.toAffineMap.range := affineSpan_le.2 crange
  let e : (Fin n → ℝ) ≃ₜ affineSpan ℝ P := {
    toFun := fun z => ⟨c z,hinto z⟩
    invFun := fun z => r z.val
    left_inv := rc
    right_inv := fun z => Subtype.ext (by
      obtain ⟨w,hw⟩ := (show z.val ∈ Set.range c from range z.2)
      change c (r z.val) = z.val
      rw [← hw,rc])
    continuous_toFun := c.continuous.subtype_mk _
    continuous_invFun := r.continuous.comp continuous_subtype_val }
  let Q := c ⁻¹' P
  have him : r '' P = Q := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := crange hy
      simpa [Q,rc] using hy
    · exact fun hx => ⟨c x,hx,rc x⟩
  have hQ : IsConvexCell Q := ⟨hp.1.preimage c,him ▸ hp.2.image r.continuous⟩
  have inj : Function.Injective c := fun x y h => (rc x).symm.trans ((congrArg r h).trans (rc y))
  have cImage : c '' Q = P := by
    refine Subset.antisymm (fun _ h => ?_) (fun z hz => ?_)
    · obtain ⟨x,hx,rfl⟩ := h
      exact hx
    · obtain ⟨x,rfl⟩ := crange hz
      exact ⟨x,hz,rfl⟩
  let f := PLEquiv.ofInjOn' hQ.isCompactPolyhedron (isPLOn_continuousAffineMap c Q) inj.injOn cImage
  have ff (x : Q) : (f.toHomeomorph x).val = c x := PLEquiv.ofInjOn'_apply _ _ _ _ _
  have hP := isPLBall_of_isCell hp ⟨p₀,hp₀⟩
  have hball := hP.of_plEquiv f.symm
  have bd := plBoundary_eq_frontier_of_finrank (by simp) hball hQ.2.isClosed
  have geom : intrinsicFrontier ℝ P = c '' frontier Q := by
    exact (image_frontier_preimage_comp e e.isHomeomorph Subtype.val P).symm
  rw [geom,← bd]
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu⟩ := f.toHomeomorph.surjective ⟨z,plBoundary_subset _ _ hz⟩
    exact ⟨u,(f.image_plBoundary hball u).1 (hu ▸ hz), (ff u).symm.trans (congrArg Subtype.val hu)⟩
  · rintro ⟨x,hx,rfl⟩
    let u : Q := ⟨x,plBoundary_subset _ _ hx⟩
    exact ff u ▸ (f.image_plBoundary hball u).2 hx

abbrev blockCell (s : Finset E) := convexHull ℝ (s : Set E)

variable {K : SimplicialComplex ℝ E} {σ : Finset E}

/-- A face with d+1 vertices is a PL d-ball. Its entire PL boundary consists of
the lower-dimensional proper faces of that same simplex. -/
theorem blockCell_boundary (hs : σ ∈ K.faces) :
    IsPLBallE (σ.card-1) (blockCell σ) ∧
    ∀ x, x ∈ plBoundary (σ.card-1) (blockCell σ) ↔
      ∃ τ ∈ K.faces, τ ⊂ σ ∧ x ∈ blockCell τ := by
  classical
  have hne := K.nonempty_of_mem_faces hs
  have hc := isCell_convexHull (K.indep hs)
  have hn : (blockCell σ).Nonempty := (Finset.coe_nonempty.2 hne).convexHull
  have fd : finrank ℝ (vectorSpan ℝ (blockCell σ)) = σ.card - 1 := by
    rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
    have hcard : Fintype.card ↥(σ : Set E) = (σ.card-1)+1 := by
      simp only [Finset.coe_sort_coe,Fintype.card_coe]
      have := Finset.card_pos.2 hne
      omega
    have rr : Set.range ((↑) : σ → E) = (σ : Set E) := Subtype.range_coe
    rw [← rr]
    exact (K.indep hs).finrank_vectorSpan hcard
  refine ⟨fd ▸ isPLBall_of_isCell hc hn,fun x => ?_⟩
  rw [← fd,plBoundary_cell hc hn]
  constructor
  · intro hx
    rw [← (σ.finite_toSet.isClosed_convexHull ℝ).sdiff_intrinsicInterior] at hx
    obtain ⟨τ,ht,hts,hxt⟩ := SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hs hx.1
    exact ⟨τ,ht,hts.ssubset_of_ne (fun he => hx.2 (he ▸ hxt)),intrinsicInterior_subset hxt⟩
  · rintro ⟨τ,_,ht,hx⟩
    exact Lemma23Start.convexHull_subset_intrinsicFrontier (K.indep hs) hne ht.le ht.ne hx

end TopComb.MW.LinearFrame.LML
