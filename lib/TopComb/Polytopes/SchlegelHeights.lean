module

public import TopComb.Polytopes.SchlegelDiagrams
public import TopComb.Polytopes.SimplexFaces

/-!
# Schlegel diagrams from functions

* `TopComb.GeometricPolyhedralComplex.IsSchlegel Γ`: **a complex `Γ` in `E` is a Schlegel diagram**
  if `Γ`, placed in the hyperplane `E × {0}`, is the Schlegel diagram of a polytope in `E × ℝ`.
* `TopComb.GeometricPolyhedralComplex.IsCombinatoriallySchlegel`: the complex is combinatorially
  equivalent to a Schlegel diagram.
* `TopComb.GeometricPolyhedralComplex.IsSchlegelFunction.isSchlegel`: **a finite nonempty complex
  with a convex underlying set and with a Schlegel function is a Schlegel diagram.** A Schlegel
  function is a convex piecewise linear function that defines the cells, is zero on the relative
  boundary and is negative in the relative interior. For the proof its graph is mapped by a
  projective transformation that moves the point at infinity to `(0, 1)`.

The converse and further criteria are in `TopComb.Polytopes.SchlegelCriteria`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Bending the height -/

/-- The point of the line through `(0, 1)` and `(x, 0)` with the parameter `1 / (1 + t)`; it is the
image of the point `(x, t)` of `E × ℝ` under the projective transformation that fixes `E × {0}` and
moves the point at infinity of the vertical lines to `(0, 1)`. -/
noncomputable def bendPoint (x : E) (t : ℝ) : E × ℝ := ((1 + t)⁻¹ • x, t / (1 + t))

/-- The value of an affine function at a bent point. -/
theorem affineMap_bendPoint (g : E × ℝ →ᵃ[ℝ] ℝ) (x : E) {t : ℝ} (ht : 1 + t ≠ 0) :
    (1 + t) * g (bendPoint x t) = t * g (0, 1) + g (x, 0) := by
  have h1 : ∀ p : E × ℝ, g p = g.linear p + g 0 := fun p => by
    have := g.map_vadd 0 p
    simpa using this
  have h2 : bendPoint x t = (1 + t)⁻¹ • ((x, 0) + t • ((0 : E), (1 : ℝ))) := by
    refine Prod.ext ?_ ?_
    · simp [bendPoint]
    · simp [bendPoint, div_eq_inv_mul]
  rw [h1, h1 (0, 1), h1 (x, 0), h2, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- The affine function on `E × ℝ` with the values `ℓ x` at `(x, 0)` and `-1` at `(0, 1)`. -/
noncomputable def bendFunction (ℓ : E →ᵃ[ℝ] ℝ) : E × ℝ →ᵃ[ℝ] ℝ :=
  ℓ.comp (LinearMap.fst ℝ E ℝ).toAffineMap - (1 + ℓ 0) • (LinearMap.snd ℝ E ℝ).toAffineMap

@[simp] theorem bendFunction_apply (ℓ : E →ᵃ[ℝ] ℝ) (p : E × ℝ) :
    bendFunction ℓ p = ℓ p.1 - (1 + ℓ 0) * p.2 := rfl

theorem bendFunction_bendPoint (ℓ : E →ᵃ[ℝ] ℝ) (x : E) {t : ℝ} (ht : 1 + t ≠ 0) :
    (1 + t) * bendFunction ℓ (bendPoint x t) = ℓ x - t := by
  rw [affineMap_bendPoint _ _ ht]
  simp only [bendFunction_apply, mul_one, mul_zero, sub_zero]
  ring

/-- The bent point as a point of the line through `(0, 1)` and `(x, 0)`. -/
theorem bendPoint_eq_lineMap (x : E) {t : ℝ} (ht : 1 + t ≠ 0) :
    bendPoint x t = AffineMap.lineMap ((0 : E), (1 : ℝ)) (x, (0 : ℝ)) (1 + t)⁻¹ := by
  rw [AffineMap.lineMap_apply]
  refine Prod.ext ?_ ?_
  · simp [bendPoint]
  · simp only [bendPoint, vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
      smul_eq_mul]
    field_simp
    ring

/-- The point `(0, 1)` lies on the line through `(x, 0)` and a bent point different from it. -/
theorem lineMap_bendPoint (x : E) {t : ℝ} (ht : 1 + t ≠ 0) (h0 : t ≠ 0) :
    AffineMap.lineMap (x, (0 : ℝ)) (bendPoint x t) ((1 + t) / t) = ((0 : E), (1 : ℝ)) := by
  rw [AffineMap.lineMap_apply]
  refine Prod.ext ?_ ?_
  · have h1 : ((1 + t) / t) * (1 + t)⁻¹ - (1 + t) / t + 1 = 0 := by
      field_simp
      ring
    simp only [bendPoint, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
      smul_sub, smul_smul]
    calc _ = (((1 + t) / t) * (1 + t)⁻¹ - (1 + t) / t + 1) • x := by module
      _ = 0 := by rw [h1, zero_smul]
  · simp only [bendPoint, vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
      smul_eq_mul]
    field_simp
    ring

/-- The height as a continuous linear functional. -/
noncomputable def heightFunctional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StrongDual ℝ (E × ℝ) := ContinuousLinearMap.snd ℝ E ℝ

@[simp] theorem heightFunctional_apply (p : E × ℝ) : heightFunctional E p = p.2 := rfl

theorem projectionRatio_bendPoint (x : E) {t : ℝ} (ht : 0 < 1 + t) :
    projectionRatio (heightFunctional E) 0 (0, 1) (bendPoint x t) = 1 + t := by
  have h : t / (1 + t) - 1 = -(1 + t)⁻¹ := by
    field_simp
    ring
  simp only [projectionRatio, heightFunctional_apply, bendPoint, h]
  field_simp
  norm_num

/-- The central projection from `(0, 1)` sends the bent point back to `(x, 0)`. -/
theorem centralProjection_bendPoint (x : E) {t : ℝ} (ht : 0 < 1 + t) :
    centralProjection (heightFunctional E) 0 (0, 1) (bendPoint x t) = (x, 0) := by
  rw [centralProjection, projectionRatio_bendPoint x ht]
  refine Prod.ext ?_ ?_
  · simp [bendPoint, smul_smul, mul_inv_cancel₀ ht.ne']
  · simp only [bendPoint, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    ring

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Γ : GeometricPolyhedralComplex E} {Δ : GeometricPolyhedralComplex V} {f : E → ℝ} {d : ℕ}

/-! ### Schlegel functions and vertices -/

/-- An affine map that is injective on the underlying set of a complex preserves faces. -/
theorem preservesFaces_affineMap {A : E →ᵃ[ℝ] V} (hA : InjOn A (⋃₀ Γ.cells)) :
    Γ.PreservesFaces A :=
  (Γ.isCellwiseAffine_affineMap A).preservesFaces hA

omit [FiniteDimensional ℝ E] in
/-- The scaled Schlegel function is a Schlegel function. -/
theorem IsSchlegelFunction.const_mul (h : Γ.IsSchlegelFunction f) {ε : ℝ} (hε : 0 < ε) :
    Γ.IsSchlegelFunction fun x => ε * f x := by
  refine ⟨fun x hx => mul_nonpos_of_nonneg_of_nonpos hε.le (h.nonpos x hx), fun x hx => ?_,
    fun C hC => ?_⟩
  · rw [mul_eq_zero, or_iff_right hε.ne', h.eq_zero_iff x hx]
  · obtain ⟨ℓ, hℓ⟩ := h.exists_affineMap C hC
    refine ⟨ε • ℓ, fun x hx => ?_⟩
    change ε * ℓ x ≤ ε * f x ∧ (ε * ℓ x = ε * f x ↔ x ∈ C)
    rw [mul_le_mul_iff_right₀ hε, mul_right_inj' hε.ne']
    exact hℓ x hx

omit [FiniteDimensional ℝ E] in
/-- A Schlegel function can be scaled such that its values at finitely many points are larger than
`-1`. -/
theorem IsSchlegelFunction.exists_neg_one_lt (h : Γ.IsSchlegelFunction f) {S : Set E}
    (hS : S.Finite) : ∃ f', Γ.IsSchlegelFunction f' ∧ ∀ x ∈ S, 0 < 1 + f' x := by
  obtain ⟨M, hM⟩ := (hS.image fun x => |f x|).bddAbove
  have hM' : ∀ x ∈ S, |f x| ≤ |M| := fun x hx => (hM ⟨x, hx, rfl⟩).trans (le_abs_self M)
  refine ⟨_, h.const_mul (ε := (|M| + 1)⁻¹) (by positivity), fun x hx => ?_⟩
  have h1 : |(|M| + 1)⁻¹ * f x| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (|M| + 1)⁻¹),
      inv_mul_lt_one₀ (by positivity)]
    linarith [hM' x hx]
  linarith [(abs_lt.1 h1).1]

/-! ### The predicate -/

/-- **A Schlegel diagram** in `E`: the complex `Γ`, placed in the hyperplane `E × {0}` of `E × ℝ`,
is the Schlegel diagram of a polytope in `E × ℝ`. By `isSchlegel_iff_of_image` every space that
contains the polytope could be used instead of `E × ℝ`. -/
def IsSchlegel (Γ : GeometricPolyhedralComplex E) : Prop :=
  ∃ (P F : Set (E × ℝ)) (y : E × ℝ) (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y),
    (schlegelDiagram hP hF hy).cells = ((fun x : E => (x, (0 : ℝ))) '' ·) '' Γ.cells

/-- **A complex is combinatorially a Schlegel diagram** if it is combinatorially equivalent to a
Schlegel diagram in the same space. -/
def IsCombinatoriallySchlegel (Γ : GeometricPolyhedralComplex E) : Prop :=
  ∃ Δ : GeometricPolyhedralComplex E, Δ.IsSchlegel ∧ Γ.CombinatoriallyEquivalent Δ

theorem IsSchlegel.isCombinatoriallySchlegel (h : Γ.IsSchlegel) : Γ.IsCombinatoriallySchlegel :=
  ⟨Γ, h, .refl Γ⟩

/-- **The polytope of a Schlegel function.** If the values of the Schlegel function at the vertices
are larger than `-1`, then the bent graph spans a polytope whose Schlegel diagram, seen from
`(0, 1)`, is the complex. -/
theorem IsSchlegelFunction.isSchlegel (h : Γ.IsSchlegelFunction f) (hfin : Γ.cells.Finite)
    (hne : Γ.cells.Nonempty) (hconv : Convex ℝ (⋃₀ Γ.cells)) : Γ.IsSchlegel := by
  classical
  obtain ⟨f, h, hpos⟩ := h.exists_neg_one_lt (finite_vertices hfin)
  set Q : Set E := ⋃₀ Γ.cells with hQ
  have hQP : IsPolytope Q := isPolytope_sUnion hfin hconv
  have hQne : Q.Nonempty := sUnion_cells_nonempty hne
  have hVQ : Γ.vertices ⊆ Q := vertices_subset_sUnion
  set l := heightFunctional E
  set y : E × ℝ := (0, 1) with hy
  set b : E → E × ℝ := fun v => bendPoint v (f v) with hb
  set ι : E →ₗ[ℝ] E × ℝ := LinearMap.inl ℝ E ℝ with hι
  have hιx : ∀ x, ι x = (x, 0) := fun _ => rfl
  set P : Set (E × ℝ) := convexHull ℝ (b '' Γ.vertices ∪ ι '' Γ.vertices) with hPdef
  have hP : IsPolytope P := by
    rw [hPdef, ← (((finite_vertices hfin).image b).union
      ((finite_vertices hfin).image ι)).coe_toFinset]
    exact isPolytope_convexHull_finset _
  have hbP : ∀ v ∈ Γ.vertices, b v ∈ P := fun v hv => subset_convexHull ℝ _ (.inl ⟨v, hv, rfl⟩)
  have hιP : ι '' Q ⊆ P := by
    rw [hQ, ← convexHull_vertices hconv, LinearMap.image_convexHull]
    refine (convexHull ℝ).monotone fun p hp => ?_
    exact .inr hp
  have hl : ∀ p ∈ P, l p ≤ 0 := by
    refine convexHull_min (t := {p | l p ≤ 0}) ?_ (convex_halfSpace_le l.isLinear 0)
    rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact div_nonpos_of_nonpos_of_nonneg (h.nonpos v (hVQ hv)) (hpos v hv).le
    · exact le_refl (0 : ℝ)
  -- the projection of the polytope from `(0, 1)`
  have hly : (0 : ℝ) < l y := one_pos
  have hproj : ∀ S ⊆ P, centralProjection l 0 y '' convexHull ℝ S =
      convexHull ℝ (centralProjection l 0 y '' S) := by
    intro S hS
    have h1 : convexHull ℝ S ⊆ P := convexHull_min hS (convex_convexHull ℝ _)
    have h2 : EqOn (centralProjection l 0 y) (projectiveMap (centralProjectionLinear l 0 y))
        (convexHull ℝ S) :=
      fun p hp => centralProjection_eq_projectiveMap ((hl p (h1 hp)).trans_lt hly)
    rw [h2.image_eq, image_projectiveMap_convexHull fun p hp =>
      mem_projectiveDomain_centralProjectionLinear.2 ((hl p (hS hp)).trans_lt hly),
      ← (h2.mono (subset_convexHull ℝ _)).image_eq]
  have hbproj : ∀ v ∈ Γ.vertices, centralProjection l 0 y (b v) = ι v := fun v hv =>
    centralProjection_bendPoint v (hpos v hv)
  have hPproj : ∀ p ∈ P, centralProjection l 0 y p ∈ ι '' Q := fun p hp => by
    have h1 := (hproj _ (subset_convexHull ℝ _)).subset (mem_image_of_mem _ hp)
    rw [hQ, ← convexHull_vertices hconv, LinearMap.image_convexHull]
    refine convexHull_mono ?_ h1
    rintro _ ⟨_, ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩, rfl⟩
    · exact ⟨v, hv, (hbproj v hv).symm⟩
    · exact ⟨v, hv, (centralProjection_of_eq hly rfl).symm⟩
  -- the inequalities of the cells
  have hcell : ∀ ℓ : E →ᵃ[ℝ] ℝ, (∀ x ∈ Q, ℓ x ≤ f x) →
      (∀ p ∈ P, bendFunction ℓ p ≤ 0) ∧
        {p ∈ P | bendFunction ℓ p = 0} = convexHull ℝ (b '' {v ∈ Γ.vertices | ℓ v = f v}) := by
    intro ℓ hℓ
    have hval : ∀ v ∈ Γ.vertices, bendFunction ℓ (b v) ≤ 0 ∧
        (bendFunction ℓ (b v) = 0 ↔ ℓ v = f v) := by
      intro v hv
      have h1 : (1 + f v) * bendFunction ℓ (b v) = ℓ v - f v :=
        bendFunction_bendPoint ℓ v (hpos v hv).ne'
      have h2 := hpos v hv
      refine ⟨?_, fun h3 => ?_, fun h3 => ?_⟩
      · by_contra! h3
        linarith [mul_pos h2 h3, hℓ v (hVQ hv)]
      · rw [h3, mul_zero] at h1
        linarith
      · rw [h3, sub_self, mul_eq_zero, or_iff_right h2.ne'] at h1
        exact h1
    have hval' : ∀ v, bendFunction ℓ (ι v) = ℓ v := fun v => by simp [hιx]
    have hle : ∀ p ∈ P, bendFunction ℓ p ≤ 0 := by
      refine convexHull_min (t := bendFunction ℓ ⁻¹' Iic 0) ?_
        ((convex_Iic (0 : ℝ)).affine_preimage (bendFunction ℓ))
      rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact (hval v hv).1
      · rw [mem_preimage, hval']
        exact (hℓ v (hVQ hv)).trans (h.nonpos v (hVQ hv))
    refine ⟨hle, Subset.antisymm ?_ ?_⟩
    · have hF := isFace_setOf_affineMap_eq_zero (bendFunction ℓ) hle
      intro p hp
      rw [hF.eq_convexHull_extremePoints hP] at hp
      refine convexHull_mono ?_ hp
      rintro q ⟨hq, hq'⟩
      obtain ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ := extremePoints_convexHull_subset hq
      · exact ⟨v, ⟨hv, (hval v hv).2.1 hq'.2⟩, rfl⟩
      · have h1 : ℓ v = 0 := (hval' v).symm.trans hq'.2
        have h2 : f v = 0 := (h.nonpos v (hVQ hv)).antisymm (h1 ▸ hℓ v (hVQ hv))
        exact ⟨v, ⟨hv, h1.trans h2.symm⟩, by simp [hb, h2, bendPoint, hιx]⟩
    · refine convexHull_min ?_ ((hP.convex).inter
        ((convex_singleton (0 : ℝ)).affine_preimage (bendFunction ℓ)))
      rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
      exact ⟨hbP v hv, (hval v hv).2.2 hv'⟩
  -- the facet at height zero
  set F : Set (E × ℝ) := {p ∈ P | l p = 0} with hFdef
  have hFface : IsFace P F :=
    isFace_setOf_affineMap_eq_zero (P := P) (l.toLinearMap.toAffineMap) hl
  have hFQ : F = ι '' Q := by
    refine Subset.antisymm (fun p hp => ?_) ?_
    · have h1 := hPproj p hp.1
      rwa [centralProjection_of_eq hly hp.2] at h1
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hιP ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hQne.intrinsicInterior hconv
  have hx₀Q := intrinsicInterior_subset hx₀
  have hf₀ : f x₀ < 0 := (h.nonpos x₀ hx₀Q).lt_of_ne fun h0 => (h.eq_zero_iff x₀ hx₀Q).1 h0 hx₀
  obtain ⟨v₀, hv₀, hfv₀⟩ : ∃ v ∈ Γ.vertices, f v < 0 := by
    by_contra! h0
    obtain ⟨C, hC, hxC⟩ := id hx₀Q
    obtain ⟨ℓ, hℓ⟩ := h.exists_affineMap C hC
    have h1 : C ⊆ ℓ ⁻¹' {0} := by
      rw [← convexHull_vertices_inter hC]
      refine convexHull_min (fun v hv => ?_) ((convex_singleton (0 : ℝ)).affine_preimage ℓ)
      exact ((hℓ v (hVQ hv.1)).2.2 hv.2).trans ((h.nonpos v (hVQ hv.1)).antisymm (h0 v hv.1))
    rw [← (hℓ x₀ hx₀Q).2.2 hxC, show ℓ x₀ = 0 from h1 hxC] at hf₀
    exact hf₀.false
  have hv₀F : b v₀ ∉ F := fun h1 => (div_neg_of_neg_of_pos hfv₀ (hpos v₀ hv₀)).ne h1.2
  have hv₀Q : ι v₀ ∈ F := hFQ ▸ mem_image_of_mem ι (hVQ hv₀)
  have hyF : ∀ S : Set (E × ℝ), b v₀ ∈ affineSpan ℝ S → ι v₀ ∈ affineSpan ℝ S →
      y ∈ affineSpan ℝ S := fun S h1 h2 => by
    rw [hy, ← lineMap_bendPoint v₀ (hpos v₀ hv₀).ne' hfv₀.ne]
    exact AffineMap.lineMap_mem _ h2 h1
  have hFP : F ≠ P := fun h1 => hv₀F (h1.symm ▸ hbP v₀ hv₀)
  have hFne : F.Nonempty := ⟨_, hv₀Q⟩
  have hspan : P ⊆ affineSpan ℝ (insert (b v₀) F) := by
    have h1 : F ⊆ affineSpan ℝ (insert (b v₀) F) :=
      (subset_insert _ _).trans (subset_affineSpan ℝ _)
    have h2 := hyF (insert (b v₀) F) (subset_affineSpan ℝ _ (mem_insert _ _)) (h1 hv₀Q)
    refine convexHull_min ?_ (AffineSubspace.convex _)
    rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · change bendPoint v (f v) ∈ _
      rw [bendPoint_eq_lineMap v (hpos v hv).ne']
      exact AffineMap.lineMap_mem _ h2 (h1 (hFQ ▸ mem_image_of_mem ι (hVQ hv)))
    · exact h1 (hFQ ▸ mem_image_of_mem ι (hVQ hv))
  have hF : IsFacet P F := by
    refine ⟨hFface, hFne, hFP, ?_⟩
    have h1 := affineDim_lt_of_isFace_ne hP.convex hFface hFne hFP
    have h2 : affineDim P ≤ affineDim (insert (b v₀) F) := by
      rw [affineDim_def, affineDim_def, ← direction_affineSpan, ← direction_affineSpan]
      exact Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_le.2 hspan))
    have h3 : affineDim (insert (b v₀) F) ≤ affineDim F + 1 := by
      rw [affineDim_def, affineDim_def]
      exact finrank_vectorSpan_insert_le_set ℝ F (b v₀)
    omega
  have hFl : F = {p ∈ P | l p = 0} := rfl
  have hyP : y ∈ affineSpan ℝ P :=
    hyF P (subset_affineSpan ℝ P (hbP v₀ hv₀)) (subset_affineSpan ℝ P (hF.1.subset hv₀Q))
  -- the ratio of the projection is bounded below by the function
  have hratio : ∀ p ∈ P, ∀ x ∈ Q, centralProjection l 0 y p = ι x →
      1 + f x ≤ projectionRatio l 0 y p := by
    intro p hp x hx hpx
    obtain ⟨C, hC, hxC⟩ := id hx
    obtain ⟨ℓ, hℓ⟩ := h.exists_affineMap C hC
    have h1 := (hcell ℓ fun x hx => (hℓ x hx).1).1 p hp
    have h2 := affineMap_centralProjection (bendFunction ℓ) l 0 y p
    have h3 : bendFunction ℓ (ι x) = ℓ x := by simp [hιx]
    have h4 : bendFunction ℓ y = -1 := by simp [hy]
    rw [hpx, h3, h4, (hℓ x hx).2.2 hxC] at h2
    have h5 := mul_nonpos_of_nonneg_of_nonpos (projectionRatio_pos hly (hl p hp)).le h1
    linarith
  have hyB : IsBeyond P F y := by
    refine ⟨hyP, fun m c hm hH => ⟨fun hmF => ?_, fun hmF => ?_⟩⟩
    · have hHF : F = {p ∈ P | m p = c} :=
        hF.eq_of_subset hP hH.1 hH.2.2.1 fun p hp => ⟨hp.1, hmF p hp⟩
      obtain ⟨t, ht, h1⟩ := eq_smul_of_isFacet hF (h := functionalSub l 0)
        (h' := functionalSub m c) (fun z hz => by simpa using hl z hz)
        (fun z hz => by simpa using hm z hz) (by simpa using hFl)
        (by simpa [sub_eq_zero] using hHF)
      have h2 := h1 y hyP
      rw [functionalSub_apply, functionalSub_apply, sub_zero] at h2
      linarith [mul_pos ht hly]
    · by_contra! hyc
      have hne : F ≠ {p ∈ P | m p = c} := fun h1 => hmF fun p hp => (h1.subset hp).2
      obtain ⟨p, hp⟩ := hH.2.1.intrinsicInterior (hH.1.convex hP.convex)
      have hpH := intrinsicInterior_subset hp
      obtain ⟨x, hx, hpx⟩ := hPproj p hpH.1
      have hr := projectionRatio_pos hly (hl p hpH.1)
      have hr1 := projectionRatio_le_one hly (hl p hpH.1)
      have h1 : m (ι x) = m y + projectionRatio l 0 y p * (m p - m y) := by
        rw [hpx, centralProjection, map_add, map_smul, map_sub, smul_eq_mul]
      have h2 := hm (ι x) (hιP ⟨x, hx, rfl⟩)
      have hmp : m p = c := hpH.2
      rw [hmp] at h1
      have h3 : m (ι x) = c := h2.antisymm (by nlinarith)
      rcases hr1.eq_or_lt with h4 | h4
      · -- the point `p` lies in the facet `F`
        have hpF : p ∈ F := ⟨hpH.1, (projectionRatio_eq_one_iff hly (hl p hpH.1)).1 h4⟩
        have h5 := (mem_intrinsicInterior_iff (hP.of_isFace hH.1) hpH).1 hp _
          (Polytopes.isFace_of_subset (hH.1.inter hF.1) hH.1 inter_subset_left) ⟨hpH, hpF⟩
        exact hne (hH.eq_of_subset hP hF.1 hFP (inter_eq_left.1 h5)).symm
      · -- the projection of `p` is a relative interior point of `F`
        have h5 := hratio p hpH.1 x hx hpx.symm
        have hxi : x ∈ intrinsicInterior ℝ Q := by
          by_contra hxi
          rw [(h.eq_zero_iff x hx).2 hxi] at h5
          linarith
        have h6 := forall_eq_of_mem_intrinsicInterior hQP (isFace_self Q) hxi
          (l := m.comp (ContinuousLinearMap.inl ℝ E ℝ)) (c := c)
          (fun z hz => hm (ι z) (hιP ⟨z, hz, rfl⟩)) h3
        refine hmF ?_
        rw [hFQ]
        rintro _ ⟨z, hz, rfl⟩
        exact h6 z hz
  -- the cells of `Γ` are cells of the Schlegel diagram
  have hinj : InjOn ι.toAffineMap (⋃₀ Γ.cells) := fun x _ x' _ h1 => congrArg Prod.fst h1
  have key : Γ.map ι.toAffineMap (preservesFaces_affineMap hinj) = schlegelDiagram hP hF hyB := by
    refine eq_of_subset_of_sUnion ?_ ?_
    · rintro _ ⟨C, hC, rfl⟩
      obtain ⟨ℓ, hℓ⟩ := h.exists_affineMap C hC
      obtain ⟨h1, h2⟩ := hcell ℓ fun x hx => (hℓ x hx).1
      have h3 : {v ∈ Γ.vertices | ℓ v = f v} = Γ.vertices ∩ C :=
        Set.ext fun v => and_congr_right fun hv => (hℓ v (hVQ hv)).2
      rw [h3] at h2
      have hsub : b '' (Γ.vertices ∩ C) ⊆ P := by
        rintro _ ⟨v, hv, rfl⟩
        exact hbP v hv.1
      have hyne : bendFunction ℓ y ≠ 0 := by simp [hy]
      refine (mem_cells_schlegelDiagram_iff hP hF hyB hl hFl).2 ⟨{p ∈ P | bendFunction ℓ p = 0},
        ⟨isFace_setOf_affineMap_eq_zero _ h1, ?_, fun h4 => ?_, fun h4 => ?_⟩, ?_⟩
      · rw [h2, convexHull_nonempty_iff, image_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ),
          convexHull_vertices_inter hC]
        exact Γ.nonempty hC
      · refine hyne (eq_zero_of_mem_affineSpan
          ⟨bendFunction ℓ, (bendFunction ℓ).continuous_of_finiteDimensional⟩ (S := P)
          (fun p hp => (h4.symm.subset hp).2) hyP)
      · have h5 := (h4.symm.subset (hFQ ▸ mem_image_of_mem ι hx₀Q : ι x₀ ∈ F)).2
        have h6 : bendFunction ℓ (ι x₀) = ℓ x₀ := by simp [hιx]
        rw [h6] at h5
        linarith [(hℓ x₀ hx₀Q).1]
      · have h4 : (fun v => centralProjection l 0 y (b v)) '' (Γ.vertices ∩ C) =
            ι '' (Γ.vertices ∩ C) := image_congr fun v hv => hbproj v hv.1
        rw [h2, hproj _ hsub, image_image, h4, ← LinearMap.image_convexHull,
          convexHull_vertices_inter hC]
        rfl
    · rw [sUnion_cells_schlegelDiagram, sUnion_cells_map, hFQ]
      exact Subset.rfl
  exact ⟨P, F, y, hP, hF, hyB, by rw [← key]; rfl⟩

end TopComb.GeometricPolyhedralComplex
