module

public import TopComb.Polytopes.SchlegelHeights

/-!
# Criteria for Schlegel diagrams

* `TopComb.GeometricPolyhedralComplex.isSchlegel_iff_exists_function`: **a complex is a Schlegel
  diagram if and only if it is finite, nonempty, has a convex underlying set, and has a Schlegel
  function.**
* `TopComb.GeometricPolyhedralComplex.isSchlegel_iff_of_image`: the property is invariant under
  affine maps that are injective on the underlying set. Hence the Schlegel diagram of a polytope in
  any space has the property (`TopComb.Polytopes.isSchlegel_schlegelDiagram`).
* `TopComb.GeometricPolyhedralComplex.IsSchlegel.isDiagram`,
  `TopComb.GeometricPolyhedralComplex.IsSchlegel.isRegular`: Schlegel diagrams are diagrams and
  regular subdivisions.
* `TopComb.GeometricPolyhedralComplex.IsDiagram.isSchlegel_iff_isRegular`: **if the underlying set
  of a diagram is a simplex, then the diagram is a Schlegel diagram if and only if it is regular.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Γ : GeometricPolyhedralComplex E} {Δ : GeometricPolyhedralComplex V} {f : E → ℝ} {d : ℕ}

/-! ### Affine maps -/

/-- An affine map that is injective on a polytope maps the relative interior points, and no other
points, to relative interior points of the image. -/
theorem _root_.TopComb.Polytopes.mem_intrinsicInterior_image_iff {A : E →ᵃ[ℝ] V} {Q : Set E}
    (hQ : IsPolytope Q) (hA : InjOn A Q) {x : E} (hx : x ∈ Q) :
    A x ∈ intrinsicInterior ℝ (A '' Q) ↔ x ∈ intrinsicInterior ℝ Q := by
  have hQ' : IsPolytope (A '' Q) := (affinelyIsomorphic_image hA).isPolytope hQ
  rw [mem_intrinsicInterior_iff hQ' (mem_image_of_mem A hx), mem_intrinsicInterior_iff hQ hx]
  constructor
  · intro h K hK hxK
    have h1 := h _ ((isFace_image_iff_of_injOn (injOn_affineSpan_of_convex hQ.convex hA)
      hK.subset).2 hK) (mem_image_of_mem A hxK)
    exact (hA.image_eq_image_iff hK.subset Subset.rfl).1 h1
  · intro h K hK hxK
    have h1 := h _ (isFace_preimage_of_image hK) ⟨hx, hxK⟩
    refine hK.subset.antisymm ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (h1.symm.subset hz).2

/-- **Schlegel functions under affine maps**: let `A` be an affine map that is injective on the
underlying set of `Γ`, which is a polytope, and let the cells of `Δ` be the images of the cells of
`Γ`. If one of the complexes has a Schlegel function, then so does the other one. -/
theorem exists_isSchlegelFunction_iff_of_image {A : E →ᵃ[ℝ] V} (hQ : IsPolytope (⋃₀ Γ.cells))
    (hA : InjOn A (⋃₀ Γ.cells)) (h : Δ.cells = (A '' ·) '' Γ.cells) :
    (∃ f, Γ.IsSchlegelFunction f) ↔ ∃ g, Δ.IsSchlegelFunction g := by
  have hU : ⋃₀ Δ.cells = A '' ⋃₀ Γ.cells := by
    rw [h, sUnion_image, sUnion_eq_biUnion, image_iUnion₂]
  obtain ⟨B, hB⟩ := exists_affineMap_leftInvOn (injOn_affineSpan_of_convex hQ.convex hA)
  have hB' : ∀ x ∈ ⋃₀ Γ.cells, B (A x) = x := fun x hx => hB (subset_affineSpan ℝ _ hx)
  have hmem : ∀ C ∈ Γ.cells, ∀ x ∈ ⋃₀ Γ.cells, A x ∈ A '' C ↔ x ∈ C := fun C hC x hx =>
    hA.mem_image_iff (subset_sUnion_of_mem hC) hx
  -- the relative interior is mapped to the relative interior
  have hint : ∀ x ∈ ⋃₀ Γ.cells, A x ∈ intrinsicInterior ℝ (⋃₀ Δ.cells) ↔
      x ∈ intrinsicInterior ℝ (⋃₀ Γ.cells) := by
    intro x hx
    rw [hU]
    exact mem_intrinsicInterior_image_iff hQ hA hx
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f ∘ B, ?_, ?_, ?_⟩
    · rw [hU]
      rintro _ ⟨x, hx, rfl⟩
      simpa only [Function.comp_apply, hB' x hx] using hf.nonpos x hx
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := hU.subset hz
      rw [Function.comp_apply, hB' x hx, hf.eq_zero_iff x hx, hint x hx]
    · intro D hD
      rw [hU]
      obtain ⟨C, hC, rfl⟩ := h.subset hD
      obtain ⟨ℓ, hℓ⟩ := hf.exists_affineMap C hC
      refine ⟨ℓ.comp B, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [AffineMap.comp_apply, Function.comp_apply, hB' x hx, hmem C hC x hx]
      exact hℓ x hx
  · rintro ⟨g, hg⟩
    have hAx : ∀ x ∈ ⋃₀ Γ.cells, A x ∈ ⋃₀ Δ.cells := fun x hx => hU ▸ mem_image_of_mem A hx
    refine ⟨g ∘ A, fun x hx => hg.nonpos _ (hAx x hx), fun x hx => ?_, fun C hC => ?_⟩
    · rw [Function.comp_apply, hg.eq_zero_iff _ (hAx x hx), hint x hx]
    · obtain ⟨ℓ, hℓ⟩ := hg.exists_affineMap (A '' C) (h ▸ ⟨C, hC, rfl⟩)
      refine ⟨ℓ.comp A, fun x hx => ?_⟩
      rw [AffineMap.comp_apply, Function.comp_apply, ← hmem C hC x hx]
      exact hℓ _ (hAx x hx)

/-- **Schlegel diagrams in terms of functions**: a complex is a Schlegel diagram if and only if it
is finite and nonempty, its underlying set is convex, and it has a Schlegel function. -/
theorem isSchlegel_iff_exists_function : Γ.IsSchlegel ↔ Γ.cells.Finite ∧ Γ.cells.Nonempty ∧
    Convex ℝ (⋃₀ Γ.cells) ∧ ∃ f, Γ.IsSchlegelFunction f := by
  refine ⟨?_, fun ⟨h1, h2, h3, f, hf⟩ => hf.isSchlegel h1 h2 h3⟩
  rintro ⟨P, F, y, hP, hF, hy, h⟩
  have hinj : Function.Injective (LinearMap.inl ℝ E ℝ).toAffineMap := fun x x' h =>
    congrArg Prod.fst h
  have h' : (schlegelDiagram hP hF hy).cells =
      ((LinearMap.inl ℝ E ℝ).toAffineMap '' ·) '' Γ.cells := h
  have hU : (LinearMap.inl ℝ E ℝ).toAffineMap '' ⋃₀ Γ.cells = F := by
    rw [← sUnion_cells_schlegelDiagram hP hF hy, h', sUnion_image, sUnion_eq_biUnion, image_iUnion₂]
  have hconv : Convex ℝ (⋃₀ Γ.cells) := by
    rw [← preimage_image_eq (⋃₀ Γ.cells) hinj, hU]
    exact (hF.1.convex hP.convex).affine_preimage _
  have hfin : Γ.cells.Finite := Finite.of_finite_image
    (h' ▸ finite_cells_schlegelDiagram hP hF hy) hinj.image_injective.injOn
  exact ⟨hfin, image_nonempty.1 (h' ▸ cells_schlegelDiagram_nonempty hP hF hy), hconv,
    (exists_isSchlegelFunction_iff_of_image (isPolytope_sUnion hfin hconv) hinj.injOn h').2
      (exists_isSchlegelFunction hP hF hy).1⟩

/-- **Schlegel diagrams are invariant under affine maps** that are injective on the underlying
set. -/
theorem isSchlegel_iff_of_image {A : E →ᵃ[ℝ] V} (hA : InjOn A (⋃₀ Γ.cells))
    (hconv : Convex ℝ (⋃₀ Γ.cells)) (h : Δ.cells = (A '' ·) '' Γ.cells) :
    Γ.IsSchlegel ↔ Δ.IsSchlegel := by
  have hU : ⋃₀ Δ.cells = A '' ⋃₀ Γ.cells := by
    rw [h, sUnion_image, sUnion_eq_biUnion, image_iUnion₂]
  have hinj : InjOn (A '' ·) Γ.cells := fun P hP Q hQ hPQ =>
    ((image_subset_image_iff_of_injOn hA hP hQ).1 hPQ.subset).antisymm
      ((image_subset_image_iff_of_injOn hA hQ hP).1 hPQ.symm.subset)
  rw [isSchlegel_iff_exists_function, isSchlegel_iff_exists_function, hU, h, finite_image_iff hinj,
    image_nonempty]
  exact and_congr_right fun hfin => and_congr_right fun _ => and_congr
    (iff_of_true hconv (hconv.affine_image A))
    (exists_isSchlegelFunction_iff_of_image (isPolytope_sUnion hfin hconv) hA h)

end TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P F : Set V} {y : V}

/-- **The Schlegel diagram of a polytope in any space is a Schlegel diagram** in the sense of
`TopComb.GeometricPolyhedralComplex.IsSchlegel`. -/
theorem isSchlegel_schlegelDiagram (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y) :
    (schlegelDiagram hP hF hy).IsSchlegel :=
  GeometricPolyhedralComplex.isSchlegel_iff_exists_function.2
    ⟨finite_cells_schlegelDiagram hP hF hy, cells_schlegelDiagram_nonempty hP hF hy,
      (sUnion_cells_schlegelDiagram hP hF hy).symm ▸ hF.1.convex hP.convex,
      (exists_isSchlegelFunction hP hF hy).1⟩

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : GeometricPolyhedralComplex E} {d : ℕ}

/-- **A Schlegel diagram is a diagram**, of the dimension of its underlying set. -/
theorem IsSchlegel.isDiagram (h : Γ.IsSchlegel) : Γ.IsDiagram (affineDim (⋃₀ Γ.cells)) := by
  obtain ⟨h1, h2, h3, f, hf⟩ := isSchlegel_iff_exists_function.1 h
  exact hf.isDiagram h1 h2 h3

/-- **Every Schlegel diagram is a regular subdivision** of its underlying set (G. M. Ziegler,
*Lectures on Polytopes*, Proposition 5.9). -/
theorem IsSchlegel.isRegular (h : Γ.IsSchlegel) : Γ.IsRegular := by
  obtain ⟨h1, -, h3, f, hf⟩ := isSchlegel_iff_exists_function.1 h
  exact hf.isRegular h1 h3

/-- **A regular diagram that subdivides a simplex is a Schlegel diagram** (G. M. Ziegler, *Lectures
on Polytopes*, Proposition 5.9). An affine function is subtracted from the function of the
subdivision such that the difference vanishes at the vertices of the simplex; it vanishes on every
proper face, since such a face is a cell of the diagram. -/
theorem IsDiagram.isSchlegel_of_isRegular (h : Γ.IsDiagram d) (hr : Γ.IsRegular)
    (hs : IsSimplex (⋃₀ Γ.cells)) : Γ.IsSchlegel := by
  have hconv := h.isPolytope.convex
  refine isSchlegel_iff_exists_function.2 ⟨h.finite, h.nonempty, hconv, ?_⟩
  obtain ⟨f, hf⟩ := (isRegular_iff_exists_function h.finite hconv).1 hr
  set Q := ⋃₀ Γ.cells with hQ
  have hQV : convexHull ℝ (Q.extremePoints ℝ) = Q := h.isPolytope.convexHull_extremePoints.symm
  -- subtract the affine function with the values of `f` at the vertices
  obtain ⟨a, ha⟩ := exists_affineMap_eq (p := ((↑) : Q.extremePoints ℝ → E)) hs.2 fun v => f v
  have hcell : ∀ C ∈ Γ.cells, ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ x ∈ Q,
      ℓ x ≤ f x - a x ∧ (ℓ x = f x - a x ↔ x ∈ C) := fun C hC => by
    obtain ⟨ℓ, hℓ⟩ := hf C hC
    refine ⟨ℓ - a, fun x hx => ?_⟩
    change ℓ x - a x ≤ f x - a x ∧ (ℓ x - a x = f x - a x ↔ x ∈ C)
    rw [sub_le_sub_iff_right, sub_left_inj]
    exact hℓ x hx
  have hle : ∀ ℓ : E →ᵃ[ℝ] ℝ, (∀ x ∈ Q, ℓ x ≤ f x - a x) → ∀ x ∈ Q, ℓ x ≤ 0 := by
    intro ℓ hℓ
    rw [← hQV]
    refine convexHull_min (t := ℓ ⁻¹' Iic 0) (fun v hv => ?_)
      ((convex_Iic (0 : ℝ)).affine_preimage ℓ)
    have h1 := hℓ v (extremePoints_subset hv)
    rwa [ha ⟨v, hv⟩, sub_self] at h1
  have hnonpos : ∀ x ∈ Q, f x - a x ≤ 0 := fun x hx => by
    obtain ⟨C, hC, hxC⟩ := id hx
    obtain ⟨ℓ, hℓ⟩ := hcell C hC
    rw [← (hℓ x hx).2.2 hxC]
    exact hle ℓ (fun x hx => (hℓ x hx).1) x hx
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- the underlying set is a point, without a relative boundary
    have hsub : Q.Subsingleton := by
      have h1 := h.affineDim_eq
      rw [affineDim_def, Submodule.finrank_eq_zero] at h1
      exact (vectorSpan_eq_bot_iff_subsingleton ℝ).1 h1
    have hint : ∀ x ∈ Q, x ∈ intrinsicInterior ℝ Q := fun x hx => by
      obtain ⟨z, hz⟩ := Set.Nonempty.intrinsicInterior (s := Q) hconv ⟨x, hx⟩
      rwa [hsub hx (intrinsicInterior_subset hz)]
    refine ⟨fun _ => -1, fun _ _ => by norm_num, fun x hx => ?_, fun C hC => ?_⟩
    · exact iff_of_false (by norm_num) (not_not.2 (hint x hx))
    · refine ⟨AffineMap.const ℝ E (-1), fun x hx => ⟨le_rfl, iff_of_true rfl ?_⟩⟩
      obtain ⟨z, hz⟩ := Γ.nonempty hC
      rwa [hsub hx ⟨C, hC, hz⟩]
  refine ⟨fun x => f x - a x, hnonpos, fun x hx => ⟨fun h0 hxi => ?_, fun hxi => ?_⟩, hcell⟩
  · -- a zero in the relative interior makes the whole set a cell
    obtain ⟨C, hC, hxC⟩ := id hx
    obtain ⟨ℓ, hℓ⟩ := hcell C hC
    have h1 := hle ℓ fun x hx => (hℓ x hx).1
    have h2 : ℓ x = 0 := ((hℓ x hx).2.2 hxC).trans h0
    have h3 := (mem_intrinsicInterior_iff h.isPolytope hx).1 hxi _
      (isFace_setOf_affineMap_eq_zero ℓ h1) ⟨hx, h2⟩
    refine h.sUnion_notMem hd ?_
    have h4 : C = Q := (subset_sUnion_of_mem hC).antisymm fun z hz =>
      (hℓ z hz).2.1 (((hℓ z hz).1.antisymm ((hnonpos z hz).trans (h3.symm.subset hz).2.symm.le)))
    rwa [← hQ, ← h4]
  · -- the function vanishes on every proper face
    rw [mem_intrinsicInterior_iff h.isPolytope hx] at hxi
    push Not at hxi
    obtain ⟨K, hK, hxK, hKQ⟩ := hxi
    have hKΓ := (h.mem_cells_and_subset_iff.2 ⟨hK, ⟨x, hxK⟩, hKQ⟩).1
    obtain ⟨ℓ, hℓ⟩ := hcell K hKΓ
    have h1 : K ⊆ ℓ ⁻¹' {0} := by
      rw [hK.eq_convexHull_extremePoints h.isPolytope]
      refine convexHull_min (fun v hv => ?_) ((convex_singleton (0 : ℝ)).affine_preimage ℓ)
      have h2 := (hℓ v (hK.subset hv.2)).2.2 hv.2
      rwa [ha ⟨v, hv.1⟩, sub_self] at h2
    rw [← (hℓ x hx).2.2 hxK]
    exact h1 hxK

/-- **A diagram that subdivides a simplex is a Schlegel diagram if and only if it is regular.** -/
theorem IsDiagram.isSchlegel_iff_isRegular (h : Γ.IsDiagram d) (hs : IsSimplex (⋃₀ Γ.cells)) :
    Γ.IsSchlegel ↔ Γ.IsRegular :=
  ⟨IsSchlegel.isRegular, fun hr => h.isSchlegel_of_isRegular hr hs⟩

end TopComb.GeometricPolyhedralComplex
