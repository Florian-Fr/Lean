module

public import TopComb.Polytopes.SquarePyramidDiagrams
public import TopComb.Polytopes.ProjectiveEquivalence

/-!
# A cubical facet whose shape cannot be prescribed

Let `P = [-1, 1] × (square pyramid)`, a polytope of dimension four with seven facets. One facet is a
cube.

* `TopComb.Polytopes.injective_of_injOn_projectiveMap`: a projective map that is injective on a set
  with interior points comes from an injective linear map.
* `TopComb.Polytopes.not_isPencil_projectiveMap`: projective images of four edges of the skew cube,
  which lie in facets as in `TopComb.Polytopes.not_isPencil_skewCube`, do not form a pencil.
* `TopComb.Polytopes.image_projectiveMap_skewCube_ne`: **in no polytope that is combinatorially
  equivalent to `P` the facet that corresponds to the cube is the image of the skew cube under an
  admissible projective map that is injective on it**, although the skew cube is combinatorially
  equivalent to the cube.

A family of lines is a pencil if and only if the planes over the lines in the homogenization have a
common nonzero vector, and this property does not change under projective maps.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 6.22.
-/

@[expose] public section

open Set Convex TopComb.Polytope Module

namespace TopComb.Polytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ### Pencils in the homogenization -/

/-- The linear span of the points `(x, 1)`, `x ∈ S`. -/
def coneSpan (S : Set E) : Submodule ℝ (E × ℝ) := Submodule.span ℝ ((fun x => (x, (1 : ℝ))) '' S)

theorem mem_coneSpan_of_mem_affineSpan {S : Set E} {p : E} (hp : p ∈ affineSpan ℝ S) :
    (p, (1 : ℝ)) ∈ coneSpan S := by
  let f : E →ᵃ[ℝ] E × ℝ := (AffineMap.id ℝ E).prod (AffineMap.const ℝ E 1)
  have h : affineSpan ℝ S ≤ (coneSpan S).toAffineSubspace.comap f :=
    affineSpan_le.2 fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
  exact h hp

/-- **A common vector of a pencil.** If the affine hulls of the sets `S i` form a pencil and the
first of them has positive dimension, then the linear spans of the sets `S i × {1}` have a common
nonzero vector. -/
theorem IsPencil.exists_mem_coneSpan {ι : Type*} {S : ι → Set E} {i₀ : ι}
    (h : IsPencil fun i => affineSpan ℝ (S i)) (h0 : (affineSpan ℝ (S i₀)).direction ≠ ⊥)
    (hne : ∀ i, (S i).Nonempty) : ∃ w : E × ℝ, w ≠ 0 ∧ ∀ i, w ∈ coneSpan (S i) := by
  rcases h with ⟨p, hp⟩ | hpar
  · exact ⟨(p, 1), fun h' => one_ne_zero (congrArg Prod.snd h'), fun i =>
      mem_coneSpan_of_mem_affineSpan (hp i)⟩
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    refine ⟨(v, 0), fun h' => hv0 (congrArg Prod.fst h'), fun i => ?_⟩
    have hvi : v ∈ (affineSpan ℝ (S i)).direction := (hpar i₀ i).direction_eq ▸ hv
    obtain ⟨p, hp⟩ := hne i
    have h1 := mem_coneSpan_of_mem_affineSpan
      (AffineSubspace.vadd_mem_of_mem_direction hvi (subset_affineSpan ℝ _ hp))
    have h2 := mem_coneSpan_of_mem_affineSpan (subset_affineSpan ℝ _ hp)
    simpa using (coneSpan (S i)).sub_mem h1 h2

/-- The spans over the image of a projective map are contained in the images of the spans. -/
theorem coneSpan_image_projectiveMap_le {T : E × ℝ →ₗ[ℝ] F × ℝ} {S : Set E}
    (hT : S ⊆ projectiveDomain T) :
    coneSpan (projectiveMap T '' S) ≤ (coneSpan S).map T := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have h0 : projectiveDenom T x ≠ 0 := (hT hx).ne'
  have h1 := map_prod_one h0
  refine ⟨(projectiveDenom T x)⁻¹ • (x, 1),
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩), ?_⟩
  rw [map_smul, h1, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- **Injective projective maps**: if the projective map of `T` is injective on a set in its domain
that has an interior point, then `T` is injective. -/
theorem injective_of_injOn_projectiveMap {T : E × ℝ →ₗ[ℝ] F × ℝ} {S : Set E}
    (hinj : InjOn (projectiveMap T) S) (hS : (interior S).Nonempty) (hT : S ⊆ projectiveDomain T) :
    Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v, s⟩ hv
  obtain ⟨x, hx⟩ := hS
  -- for small `t` the point `(x + t v) / (1 + t s)` has the same image as `x`
  let c : ℝ → E := fun t => (1 + t * s)⁻¹ • (x + t • v)
  have hc : ContinuousAt c 0 := by
    refine ContinuousAt.smul (ContinuousAt.inv₀ (by fun_prop) (by simp)) (by fun_prop)
  have hc0 : c 0 = x := by simp [c]
  have h1 : ∀ᶠ t in nhds (0 : ℝ), c t ∈ S :=
    hc.eventually (hc0.symm ▸ mem_interior_iff_mem_nhds.1 hx)
  have h2 : ∀ᶠ t in nhds (0 : ℝ), 1 + t * s ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and
    self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, _).exists
  have hxS := interior_subset hx
  have h3 : T (c t, 1) = ((1 + t * s)⁻¹ * projectiveDenom T x) • (projectiveMap T x, (1 : ℝ)) := by
    have h4 : (c t, (1 : ℝ)) = (1 + t * s)⁻¹ • ((x, (1 : ℝ)) + t • (v, s)) := by
      refine Prod.ext rfl ?_
      simp [inv_mul_cancel₀ ht2]
    rw [h4, map_smul, map_add, map_smul, hv, smul_zero, add_zero,
      map_prod_one (hT hxS).ne', smul_smul]
  have h5 : c t = x := hinj ht1 hxS
    (projectiveMap_eq_of_map (mul_ne_zero (inv_ne_zero ht2) (hT hxS).ne') h3)
  have ht0' : t ≠ 0 := ht0
  have h6 : t • v = (t * s) • x := by
    have h7 : x + t • v = (1 + t * s) • x := by
      rw [← h5, smul_smul, mul_inv_cancel₀ ht2, one_smul, h5]
    rw [add_smul, one_smul] at h7
    exact add_left_cancel h7
  have h7 : v = s • x := by
    have := congrArg (t⁻¹ • ·) h6
    simpa [smul_smul, inv_mul_cancel₀ ht0', ← mul_assoc] using this
  have h8 : s = 0 := by
    have h9 : T (v, s) = s • T (x, 1) := by
      rw [← map_smul, h7]
      simp
    rw [hv, map_prod_one (hT hxS).ne', smul_smul] at h9
    have h10 := congrArg Prod.snd h9
    simp only [Prod.snd_zero, Prod.smul_snd, smul_eq_mul, mul_one] at h10
    exact (mul_eq_zero.1 h10.symm).resolve_right (hT hxS).ne'
  rw [h7, h8, zero_smul]
  rfl

/-! ### The skew cube -/

theorem interior_skewCube_nonempty : (interior skewCube).Nonempty := by
  have hne : skewCube.Nonempty := latticeHull_nonempty Finset.univ_nonempty
  refine isPolytope_skewCube.convex.interior_nonempty_iff_affineSpan_eq_top.2 ?_
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hne)]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [← affineDim_eq_finrank_direction_affineSpan, affineDim_skewCube, finrank_euclideanSpace_fin]

/-- **Projective images of edges of the skew cube.** Let `B 0, B 1, B 2, B 3` be facets of the skew
cube such that `B 0` and `B 2` are disjoint, `B 1` and `B 3` are disjoint, and `B 1` differs from
`B 0` and `B 2`, and let `G i` be a nonempty set in `B i`. The affine hulls of the projective images
of the sets `G i` do not form a pencil. -/
theorem not_isPencil_projectiveMap
    {B G : Fin 4 → Set (EuclideanSpace ℝ (Fin 3))} (hB : ∀ i, IsFacet skewCube (B i))
    (h01 : B 0 ≠ B 1) (h12 : B 1 ≠ B 2) (h02 : Disjoint (B 0) (B 2)) (h13 : Disjoint (B 1) (B 3))
    (hG : ∀ i, G i ⊆ B i) (hne : ∀ i, (G i).Nonempty)
    {T : EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] F × ℝ} (hT : skewCube ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) skewCube)
    (hd : affineDim (projectiveMap T '' G 0) ≠ 0) :
    ¬ IsPencil fun i => affineSpan ℝ (projectiveMap T '' G i) := by
  intro h
  have hTinj := injective_of_injOn_projectiveMap hinj interior_skewCube_nonempty hT
  obtain ⟨w, hw0, hw⟩ := h.exists_mem_coneSpan (i₀ := 0)
    (fun h' => hd (by rw [affineDim_eq_finrank_direction_affineSpan, h', finrank_bot]))
    fun i => (hne i).image _
  have hGT : ∀ i, G i ⊆ projectiveDomain T := fun i =>
    ((hG i).trans (hB i).1.subset).trans hT
  choose u hu huw using fun i => coneSpan_image_projectiveMap_le (hGT i) (hw i)
  have hu0 : ∀ i, u i = u 0 := fun i => hTinj ((huw i).trans (huw 0).symm)
  -- the four planes
  choose a ha using fun i => isFacet_skewCube_iff.1 (hB i)
  have hdisj : ∀ {i j}, Disjoint (B i) (B j) →
      Disjoint (cubeFacetIndices (a i)) (cubeFacetIndices (a j)) := by
    intro i j h
    rw [Finset.disjoint_left]
    intro l hl hl'
    rw [ha i, ha j] at h
    exact disjoint_left.1 h (latticePoint_mem hl) (latticePoint_mem hl')
  have hdet := planeDet_skewCubePlane_ne_zero (a 0) (a 1) (a 2) (a 3)
    (fun h => h01 (by rw [ha 0, ha 1, h])) (fun h => h12 (by rw [ha 1, ha 2, h])) (hdisj h02)
    (hdisj h13)
  let v : Fin 4 → ℝ := ![(u 0).1 0, (u 0).1 1, (u 0).1 2, (u 0).2]
  have hv : v = 0 := by
    refine eq_zero_of_planeDet_ne_zero (σ := fun i => skewCubePlane (a i)) hdet fun i => ?_
    let σ := skewCubePlane (a i)
    let φ : EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] ℝ :=
      ((σ.1 : ℝ) • (EuclideanSpace.proj 0 : _ →L[ℝ] ℝ).toLinearMap +
        (σ.2.1 : ℝ) • (EuclideanSpace.proj 1 : _ →L[ℝ] ℝ).toLinearMap +
          (σ.2.2.1 : ℝ) • (EuclideanSpace.proj 2 : _ →L[ℝ] ℝ).toLinearMap) ∘ₗ LinearMap.fst ℝ _ _ +
        (σ.2.2.2 : ℝ) • LinearMap.snd ℝ _ _
    have hφ : ∀ p, φ p = σ.1 * p.1 0 + σ.2.1 * p.1 1 + σ.2.2.1 * p.1 2 + σ.2.2.2 * p.2 :=
      fun p => by simp [φ]
    have h1 : coneSpan (G i) ≤ LinearMap.ker φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ latticeHull skewCubeCoords (cubeFacetIndices (a i)) := ha i ▸ hG i hx
      let f := spaceAffineMap (σ.1 : ℝ) σ.2.1 σ.2.2.1 σ.2.2.2
      have h2 : ∀ l ∈ cubeFacetIndices (a i), f (latticePoint skewCubeCoords l) = 0 := by
        intro l hl
        refine (spaceAffineMap_latticePoint skewCubeCoords σ l).trans ?_
        rw [latticeValue_skewCubePlane (a i) l hl, Int.cast_zero]
      have h3 := nonneg_of_mem_latticeHull f (fun l hl => (h2 l hl).ge) hx'
      have h4 := nonneg_of_mem_latticeHull (-f) (fun l hl => by simp [h2 l hl]) hx'
      have h5 : f x = 0 := le_antisymm (by simpa using h4) h3
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, mul_one, ← h5]
      exact (spaceAffineMap_apply _ _ _ _ x).symm
    have h2 := LinearMap.mem_ker.1 (h1 (hu i))
    rw [hu0 i, hφ] at h2
    simpa [coeffValue, v] using h2
  refine hw0 ?_
  rw [← huw 0]
  have h1 : u 0 = 0 := by
    refine Prod.ext (PiLp.ext fun i => ?_) (congrFun hv 3)
    fin_cases i
    exacts [congrFun hv 0, congrFun hv 1, congrFun hv 2]
  rw [h1, map_zero]

/-! ### The prism over a square pyramid -/

variable [FiniteDimensional ℝ E]

/-- **The shape of a facet cannot be prescribed** (G. M. Ziegler, *Lectures on Polytopes*, Example
6.22): in no polytope `P'` that is combinatorially equivalent to the prism over a square pyramid the
facet that corresponds to the cube is the image of the skew cube under an admissible projective map
that is injective on the skew cube. -/
theorem image_projectiveMap_skewCube_ne {P' : Set E} (hP' : IsPolytope P')
    (e : FaceLattice squarePyramidPrism ≃o FaceLattice P')
    {T : EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E × ℝ} (hT : skewCube ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) skewCube) :
    projectiveMap T '' skewCube ≠ (e squarePyramidPrismCube).1 := by
  intro h
  have hd : 1 ≤ affineDim squarePyramidPrism := by rw [affineDim_squarePyramidPrism]; norm_num
  have hs := facetsRealize_faceLattice hP'
  obtain ⟨h2, ψ, hψ⟩ := hs.exists_orderIso isPolytope_squarePyramidPrism e.symm
    ((isCoatom_iff_isFacet isPolytope_squarePyramidPrism hd).2 isFacet_squarePyramidPrismCube)
  let g : FaceLattice skewCube ≃o FaceLattice (e squarePyramidPrismCube).1 :=
    (projectiveFaceOrderIso isPolytope_skewCube.convex hT hinj).trans (FaceLattice.congr h)
  have hg : ∀ F, (g F).1 = projectiveMap T '' F.1 := fun F => rfl
  -- the isomorphism from the face lattice of the cubical facet to that of the skew cube
  let ψ' : FaceLattice (Icc (-1 : ℝ) 1 ×ˢ pyramidSquare) ≃o FaceLattice skewCube :=
    ψ.trans g.symm
  have hSq : IsPolytope pyramidSquare := isPolytope_latticeHull _
  have hne' : ∀ i j : Fin 4, pyramidEdge i ≠ pyramidEdge j →
      prismFace ψ' (isFace_pyramidEdge i) ≠ prismFace ψ' (isFace_pyramidEdge j) := fun i j h h' =>
    h (Subset.antisymm ((prismFace_subset_iff ψ' interval_nonempty _ _).1 h'.subset)
      ((prismFace_subset_iff ψ' interval_nonempty _ _).1 h'.symm.subset))
  have hvert := fun i => affineDim_prismFace isPolytope_skewCube isPolytope_interval
    interval_nonempty affineDim_interval hSq ψ' (isFace_pyramidVertex_square i)
    (singleton_nonempty _)
  have hline : ∀ i : Fin 4, projectiveMap T '' prismFace ψ' (isFace_pyramidVertex_square i) =
      (e (squarePyramidPrismLine (some i))).1 := by
    intro i
    refine Eq.trans ?_ (hψ (squarePyramidPrismLine (some i))
      (isFace_prod (isFace_self _) (isFace_pyramidVertex_square i)))
    exact congrArg Subtype.val (g.apply_symm_apply _)
  refine not_isPencil_projectiveMap (B := fun i => prismFace ψ' (isFace_pyramidEdge i))
    (G := fun i => prismFace ψ' (isFace_pyramidVertex_square i))
    (fun i => isFacet_prismFace isPolytope_skewCube isPolytope_interval interval_nonempty hSq ψ'
      (isFacet_pyramidEdge i))
    (hne' 0 1 (pyramidEdge_ne_succ 0)) (hne' 1 2 (pyramidEdge_ne_succ 1))
    (disjoint_prismFace ψ' _ _ (disjoint_pyramidEdge 0))
    (disjoint_prismFace ψ' _ _ (disjoint_pyramidEdge 1))
    (fun i => (prismFace_subset_iff ψ' interval_nonempty _ _).2
      (singleton_subset_iff.2 (left_mem_segment ℝ _ _)))
    (fun i => (hvert i).1) hT hinj ?_ ?_
  · rw [affineDim_image_projectiveMap isPolytope_skewCube.convex hT hinj
      (isFace_prismFace ψ' _).subset, (hvert 0).2]
    exact Nat.succ_ne_zero _
  · simp only [hline]
    exact (hs.isPencil e.symm).imp (fun ⟨p, hp⟩ => ⟨p, fun i => hp (some i)⟩)
      fun h i j => h (some i) (some j)

/-- The cubical facet of a polytope that is combinatorially equivalent to the prism over a square
pyramid is not affinely isomorphic to the skew cube. -/
theorem image_affineMap_skewCube_ne {P' : Set E} (hP' : IsPolytope P')
    (e : FaceLattice squarePyramidPrism ≃o FaceLattice P')
    {f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] E} (hinj : InjOn f skewCube) :
    f '' skewCube ≠ (e squarePyramidPrismCube).1 := by
  let T := projectiveBlock f.linear (f 0) 0 1
  have h1 : projectiveMap T = f := funext fun x => by
    rw [projectiveMap_projectiveBlock]
    simpa using (f.map_vadd 0 x).symm
  have h2 : skewCube ⊆ projectiveDomain T := fun x _ => by
    rw [mem_projectiveDomain, projectiveDenom_projectiveBlock]
    simp
  have h3 := image_projectiveMap_skewCube_ne hP' e h2 (by rwa [h1])
  rwa [h1] at h3

end TopComb.Polytopes
