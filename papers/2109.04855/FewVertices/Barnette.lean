module

public import FewVertices.Remark11
public import FewVertices.Remark11Ball
public import FewVertices.SphereMissingEdge
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-! # Barnette's sphere

After Remark 11, arXiv:2109.04855 considers Barnette's sphere `𝓑`, obtained from the complex `Σ`
of Remark 11 by coning off its boundary: with one more vertex `w`, each boundary triangle of `Σ`
together with `w` is a tetrahedron. Here `w` is the label `7`, and the labels of `Σ` keep their
names (`Fin.castSucc`).

* `barnette_sphere`: `𝓑` is a triangulated 3-sphere on eight vertices that contains `Σ`. Place `Σ`
  by its straight realization in the hyperplane `x₄ = 0` and `w` at `(0,0,0,1)`. The realization
  of `𝓑` is the frontier of the pyramid over the hull of `Σ` with apex `w`, a compact convex body
  in `ℝ⁴`, whose frontier is homeomorphic to the unit sphere.
* `barnette_not_strictly_supported`: `𝓑` is not the boundary complex of a convex 4-polytope, in
  the sense of `remark11`: already the tetrahedra of `Σ` admit no strictly supporting hyperplanes.
* `barnette_embedsLinearly`: `𝓑` embeds linearly into `ℝ⁴`, by Corollary 12, since `v` and `w`
  are not joined by an edge.
-/

noncomputable section
namespace FewVertices

open Finset TopComb Metric

/-- The facets of Barnette's sphere `𝓑` on the labels `0, …, 7`, with `0` for `v` and `7` for
`w`: the eleven tetrahedra of `Σ`, and the eight boundary triangles of `Σ`, each with `w`. -/
def barnetteFacets : Finset (Finset (Fin 8)) :=
  remark11Facets.image (·.map Fin.castSuccEmb) ∪
    remark11BoundaryTriangles.image fun t => insert (Fin.last 7) (t.map Fin.castSuccEmb)

/-- Barnette's sphere `𝓑`: the nonempty subsets of its facets. -/
def barnetteSphere : Cx 7 where
  faces := {s | s.Nonempty ∧ ∃ t ∈ barnetteFacets, s ⊆ t}
  nonempty_of_mem _ hs := hs.1
  down_closed _ hs _ hsub hne := by
    obtain ⟨_, t, ht, hs⟩ := hs
    exact ⟨hne, t, ht, hsub.trans hs⟩

/-- The nineteen facets of `𝓑`. -/
theorem barnetteFacets_eq : barnetteFacets =
    {{1,2,3,4}, {3,4,5,6}, {5,6,1,2},
     {0,1,2,3}, {0,2,3,4}, {0,3,4,5}, {0,4,5,6}, {0,5,6,1}, {0,6,1,2},
     {0,1,3,5}, {0,2,4,6},
     {7,1,3,5}, {7,2,4,6}, {7,1,2,4}, {7,1,3,4}, {7,3,4,6}, {7,3,5,6}, {7,2,5,6}, {7,1,2,5}} := by
  decide +kernel

/-- Every label is a vertex of `𝓑`. -/
theorem barnette_vertex : ∀ v : Fin 8, {v} ∈ barnetteSphere.faces := by
  change ∀ v : Fin 8, ({v} : Finset (Fin 8)).Nonempty ∧ ∃ t ∈ barnetteFacets, {v} ⊆ t
  decide +kernel

/-- `Σ` is a subcomplex of `𝓑`. -/
theorem sevenVertexComplex_subset_barnette :
    ∀ s ∈ sevenVertexComplex.faces, s.map Fin.castSuccEmb ∈ barnetteSphere.faces := by
  rintro s ⟨hne, t, ht, hst⟩
  exact ⟨hne.map, t.map Fin.castSuccEmb, mem_union_left _ (mem_image_of_mem _ ht),
    map_subset_map.mpr hst⟩

/-- The vertices `v` (label `0`) and `w` (label `7`) of `𝓑` are not joined by an edge. -/
theorem barnette_missing_edge : ({0, 7} : Finset (Fin 8)) ∉ barnetteSphere.faces := by
  change ¬ (({0, 7} : Finset (Fin 8)).Nonempty ∧ ∃ t ∈ barnetteFacets, {0, 7} ⊆ t)
  decide +kernel

namespace BarnetteSphere

open Polyhedron SevenVertexEmbedding SevenVertexBall

/-- The coordinates of the vertices in `ℝ⁴`: those of `Σ` in the hyperplane `x₄ = 0`, and `w` at
`(0,0,0,1)`. -/
def coords4 : Fin 8 → Fin 4 → ℤ :=
  ![![0, 0, 0, 0], ![3, 0, 1, 0], ![1, -1, -1, 0], ![0, 3, 1, 0], ![1, 2, -1, 0],
    ![-3, -3, 1, 0], ![-2, -1, -1, 0], ![0, 0, 0, 1]]

/-- The facet functionals of the pyramid: `x₄ ≥ 0`, and the facets of the hull of `Σ` coned to
the apex. -/
def pyramidFacet : Fin 9 → Fin 5 → ℤ :=
  ![![0, 0, 0, 0, 1],
    ![1, 0, 0, -1, -1],
    ![1, 0, 0, 1, -1],
    ![2, -1, 0, 1, -2],
    ![3, -1, -1, 0, -3],
    ![2, 1, -1, 1, -2],
    ![3, 2, -1, 0, -3],
    ![2, 0, 1, 1, -2],
    ![3, -1, 2, 0, -3]]

/-- The pyramid over the hull of `Σ` with apex `(0,0,0,1)`. -/
def pyramid : Set (Point 4) := region pyramidFacet

/-- The value of a pyramid functional at a vertex. -/
def height4 (j : Fin 9) (v : Fin 8) : ℤ :=
  pyramidFacet j 0 + ∑ i, pyramidFacet j i.succ * coords4 v i

theorem height4_nonneg : ∀ j v, 0 ≤ height4 j v := by decide +kernel

/-- Each facet of `𝓑` lies on a facet of the pyramid. -/
theorem exists_height4_eq_zero :
    ∀ F ∈ barnetteFacets, ∃ j, ∀ v ∈ F, height4 j v = 0 := by decide +kernel

theorem pyramidFacet_linear : ∀ j, ∃ i : Fin 4, pyramidFacet j i.succ ≠ 0 := by decide

/-- A facet of `𝓑` meets the labels of `Σ` in a subset of a tetrahedron of `Σ`. -/
theorem exists_facet_of_barnetteFacet :
    ∀ F ∈ barnetteFacets, ∃ T ∈ remark11Facets, ∀ v : Fin 7, v.castSucc ∈ F → v ∈ T := by
  decide +kernel

theorem coords4_castSucc : ∀ (v : Fin 7) (i : Fin 3),
    coords4 v.castSucc i.castSucc = coordinates v i := by decide

theorem coords4_last : ∀ v : Fin 8, coords4 v 3 = if v = 7 then 1 else 0 := by decide

/-- The positions of the vertices of `𝓑` in `ℝ⁴`. -/
def position4 (v : Fin 8) : Point 4 := WithLp.toLp 2 fun i => (coords4 v i : ℝ)

/-- The linear realization of `𝓑`. -/
def realize4 (x : Fin 8 → ℝ) : Point 4 := ∑ v, x v • position4 v

theorem continuous_realize4 : Continuous realize4 :=
  continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

/-- The first three coordinates. -/
def drop : Point 4 →ₗ[ℝ] Point 3 where
  toFun p := WithLp.toLp 2 fun i => p i.castSucc
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp

theorem ext4 {p q : Point 4} (h : drop p = drop q) (h3 : p 3 = q 3) : p = q := by
  ext i
  induction i using Fin.lastCases with
  | last => exact h3
  | cast i => exact congrArg (fun y : Point 3 => y i) h

theorem drop_position4_castSucc (v : Fin 7) : drop (position4 v.castSucc) = position v := by
  ext i
  simp [drop, position4, position, coords4_castSucc]

theorem drop_position4_last : drop (position4 7) = 0 := by
  ext i
  fin_cases i <;> simp [drop, position4, coords4]

theorem realize4_three (x : Fin 8 → ℝ) : realize4 x 3 = x 7 := by
  simp [realize4, position4, sum_smul_apply, coords4_last]

theorem drop_realize4 (x : Fin 8 → ℝ) :
    drop (realize4 x) = SevenVertexBall.realize fun v => x v.castSucc := by
  rw [realize4, map_sum, Fin.sum_univ_castSucc]
  simp only [map_smul, drop_position4_castSucc]
  rw [show Fin.last 7 = 7 from rfl, drop_position4_last, smul_zero, add_zero]
  rfl

theorem eval_realize4 {x : Fin 8 → ℝ} (hx : ∑ v, x v = 1) (j : Fin 9) :
    eval (pyramidFacet j) (realize4 x) = ∑ v, x v * height4 j v := by
  rw [realize4, eval_sum _ x position4 hx]
  simp only [position4, eval_toLp_intCast, height4]

theorem eval_pyramidFacet_zero (p : Point 4) : eval (pyramidFacet 0) p = p 3 := by
  simp [eval, pyramidFacet, Fin.sum_univ_four]

theorem eval_pyramidFacet_succ (k : Fin 8) (p : Point 4) :
    eval (pyramidFacet k.succ) p = eval (hullFacet k) (drop p) - hullFacet k 0 * p 3 := by
  fin_cases k <;>
    simp [eval, pyramidFacet, hullFacet, drop, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

theorem frontier_pyramid :
    frontier pyramid = {p | p ∈ pyramid ∧ ∃ j, eval (pyramidFacet j) p = 0} :=
  frontier_region pyramidFacet pyramidFacet_linear

/-- The coordinates of the pyramid lie in `[-3, 3]`, and its height in `[0, 1]`. -/
theorem pyramid_bounds {p : Point 4} (hp : p ∈ pyramid) :
    (∀ i, |p i| ≤ 3) ∧ p 3 ≤ 1 := by
  have h0 : 0 ≤ eval (pyramidFacet 0) p := hp 0
  have h1 : 0 ≤ eval (pyramidFacet 1) p := hp 1
  have h2 : 0 ≤ eval (pyramidFacet 2) p := hp 2
  have h3 : 0 ≤ eval (pyramidFacet 3) p := hp 3
  have h4 : 0 ≤ eval (pyramidFacet 4) p := hp 4
  have h5 : 0 ≤ eval (pyramidFacet 5) p := hp 5
  have h6 : 0 ≤ eval (pyramidFacet 6) p := hp 6
  have h7 : 0 ≤ eval (pyramidFacet 7) p := hp 7
  have h8 : 0 ≤ eval (pyramidFacet 8) p := hp 8
  simp [eval, pyramidFacet, Fin.sum_univ_four] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨fun i => ?_, by linarith⟩
  rw [abs_le]
  fin_cases i <;> simp <;> constructor <;> linarith

theorem isBounded_pyramid : Bornology.IsBounded pyramid :=
  isBounded_of_abs_le (by norm_num) fun _ hp => (pyramid_bounds hp).1

/-- At the apex the drop vanishes. -/
theorem drop_eq_zero_of_mem_pyramid {p : Point 4} (hp : p ∈ pyramid) (h3 : p 3 = 1) :
    drop p = 0 := by
  have h1 : 0 ≤ eval (pyramidFacet 1) p := hp 1
  have h2 : 0 ≤ eval (pyramidFacet 2) p := hp 2
  have h3' : 0 ≤ eval (pyramidFacet 3) p := hp 3
  have h4 : 0 ≤ eval (pyramidFacet 4) p := hp 4
  have h5 : 0 ≤ eval (pyramidFacet 5) p := hp 5
  have h6 : 0 ≤ eval (pyramidFacet 6) p := hp 6
  have h7 : 0 ≤ eval (pyramidFacet 7) p := hp 7
  have h8 : 0 ≤ eval (pyramidFacet 8) p := hp 8
  simp [eval, pyramidFacet, Fin.sum_univ_four, h3] at h1 h2 h3' h4 h5 h6 h7 h8
  ext i
  fin_cases i <;> simp [drop] <;> linarith

theorem interior_pyramid_nonempty : (interior pyramid).Nonempty := by
  refine ⟨WithLp.toLp 2 ![0, 0, 0, 1 / 2], strict_subset_interior pyramidFacet fun j => ?_⟩
  fin_cases j <;> simp [eval, pyramidFacet, Fin.sum_univ_four] <;> norm_num

theorem isCompact_space : IsCompact barnetteSphere.space :=
  (isCompact_Simplex 7).of_isClosed_subset barnetteSphere.isClosed_space
    fun _ hx => ⟨hx.1, hx.2.1⟩

/-- The realization of `𝓑` lies on the frontier of the pyramid. -/
theorem realize4_mem_frontier {x : Fin 8 → ℝ} (hx : x ∈ barnetteSphere.space) :
    realize4 x ∈ frontier pyramid := by
  rw [frontier_pyramid]
  refine ⟨fun j => ?_, ?_⟩
  · rw [eval_realize4 hx.2.1]
    exact sum_nonneg fun v _ => mul_nonneg (hx.1 v) (by exact_mod_cast height4_nonneg j v)
  · obtain ⟨-, F, hF, hsF⟩ := hx.2.2
    obtain ⟨j, hj⟩ := exists_height4_eq_zero F hF
    refine ⟨j, ?_⟩
    rw [eval_realize4 hx.2.1]
    apply sum_eq_zero
    intro v _
    by_cases hv : v ∈ supp x
    · rw [hj v (hsF hv)]
      simp
    · rw [notMem_supp.mp hv, zero_mul]

/-- The realization of `𝓑` is injective: on the points away from `w`, rescaling the weights of
the labels of `Σ` gives points of `Σ` with the same image under its realization. -/
theorem realize4_injOn : Set.InjOn realize4 barnetteSphere.space := by
  intro x hx y hy hxy
  have h7 : x 7 = y 7 := by
    have := congrArg (fun p : Point 4 => p 3) hxy
    simpa only [realize4_three] using this
  have hd : SevenVertexBall.realize (fun v => x v.castSucc) =
      SevenVertexBall.realize (fun v => y v.castSucc) := by
    rw [← drop_realize4, ← drop_realize4, hxy]
  have sum_cast (z : Fin 8 → ℝ) (hz : ∑ v, z v = 1) : ∑ v : Fin 7, z v.castSucc = 1 - z 7 := by
    rw [Fin.sum_univ_castSucc] at hz
    exact eq_sub_of_add_eq hz
  have hsx := sum_cast x hx.2.1
  have hsy := sum_cast y hy.2.1
  suffices hc : (fun v : Fin 7 => x v.castSucc) = fun v => y v.castSucc by
    funext v
    induction v using Fin.lastCases with
    | last => exact h7
    | cast v => exact congrFun hc v
  by_cases hs : x 7 = 1
  · have zero (z : Fin 8 → ℝ) (hz : z ∈ barnetteSphere.space) (hs : ∑ v : Fin 7, z v.castSucc = 0)
        (v : Fin 7) : z v.castSucc = 0 :=
      (sum_eq_zero_iff_of_nonneg fun v _ => hz.1 v.castSucc).mp hs v (mem_univ v)
    funext v
    rw [zero x hx (by rw [hsx, hs, sub_self]) v, zero y hy (by rw [hsy, ← h7, hs, sub_self]) v]
  · have hpos : (1 - x 7) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    -- Rescaled, the weights on the labels of `Σ` give points of `Σ`.
    have scaled (z : Fin 8 → ℝ) (hz : z ∈ barnetteSphere.space)
        (hsz : ∑ v : Fin 7, z v.castSucc = 1 - x 7) :
        (fun v : Fin 7 => (1 - x 7)⁻¹ * z v.castSucc) ∈ sevenVertexComplex.space := by
      have hnn : 0 ≤ 1 - x 7 := hsx ▸ sum_nonneg fun v _ => hx.1 v.castSucc
      refine ⟨fun v => mul_nonneg (inv_nonneg.mpr hnn) (hz.1 _), ?_, ?_⟩
      · rw [← mul_sum, hsz, inv_mul_cancel₀ hpos]
      · obtain ⟨-, F, hF, hsF⟩ := hz.2.2
        obtain ⟨T, hT, hFT⟩ := exists_facet_of_barnetteFacet F hF
        have hsupp : supp (fun v : Fin 7 => (1 - x 7)⁻¹ * z v.castSucc) ⊆ T := by
          intro v hv
          apply hFT v (hsF (mem_supp.mpr ?_))
          intro h0
          exact mem_supp.mp hv (by simp [h0])
        refine ⟨?_, T, hT, hsupp⟩
        obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero
          (by rw [hsz]; exact hpos : ∑ v : Fin 7, z v.castSucc ≠ 0)
        exact ⟨v, mem_supp.mpr (mul_ne_zero (inv_ne_zero hpos) hv)⟩
    have hrx := scaled x hx hsx
    have hry := scaled y hy (by rw [hsy, h7])
    have hreal (z : Fin 8 → ℝ) : SevenVertexBall.realize (fun v => (1 - x 7)⁻¹ * z v.castSucc) =
        (1 - x 7)⁻¹ • SevenVertexBall.realize (fun v => z v.castSucc) := by
      simp [SevenVertexBall.realize, smul_sum, smul_smul]
    have heq := SevenVertexEmbedding.injective_on hrx hry (by
      change SevenVertexBall.realize _ = SevenVertexBall.realize _
      rw [hreal, hreal, hd])
    funext v
    have := congrFun heq v
    exact mul_left_cancel₀ (inv_ne_zero hpos) this

/-- Every point of the frontier of the pyramid is the image of a point of `𝓑`. -/
theorem frontier_subset_image : frontier pyramid ⊆ realize4 '' barnetteSphere.space := by
  intro p hp
  rw [frontier_pyramid] at hp
  obtain ⟨hpP, j, hj⟩ := hp
  have ht0 : 0 ≤ p 3 := by simpa [eval_pyramidFacet_zero] using hpP 0
  have ht1 := (pyramid_bounds hpP).2
  rcases ht1.lt_or_eq with ht | ht
  · -- Below the apex, rescale the drop into the hull and use its covering by `Σ`.
    have hpos : 0 < 1 - p 3 := sub_pos.mpr ht
    set y : Point 3 := (1 - p 3)⁻¹ • drop p
    have hfacet (k : Fin 8) : eval (hullFacet k) y =
        (1 - p 3)⁻¹ * eval (pyramidFacet k.succ) p := by
      rw [eval_smul, eval_pyramidFacet_succ]
      field_simp
      ring
    have hy : y ∈ hull := fun k => by
      rw [hfacet]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) (hpP k.succ)
    rw [← image_realize] at hy
    obtain ⟨x', hx', hxy⟩ := hy
    have hs' : x' ∈ Simplex 6 := ⟨hx'.1, hx'.2.1⟩
    let x : Fin 8 → ℝ := Fin.snoc (α := fun _ => ℝ) (fun v => (1 - p 3) * x' v) (p 3)
    have hxc (v : Fin 7) : x v.castSucc = (1 - p 3) * x' v := by simp [x]
    have hxl' : x (Fin.last 7) = p 3 := Fin.snoc_last (α := fun _ => ℝ) _ _
    have hxl : x 7 = p 3 := hxl'
    have hsum : ∑ v, x v = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp only [hxc, ← mul_sum, hx'.2.1, mul_one]
      rw [show Fin.last 7 = 7 from rfl, hxl]
      ring
    have hsupp : supp x ⊆ insert 7 ((supp x').map Fin.castSuccEmb) := by
      intro v hv
      induction v using Fin.lastCases with
      | last => exact mem_insert_self _ _
      | cast v =>
        apply mem_insert_of_mem
        rw [mem_map]
        refine ⟨v, mem_supp.mpr fun h0 => mem_supp.mp hv ?_, rfl⟩
        rw [hxc, h0, mul_zero]
    have hmem : x ∈ barnetteSphere.space := by
      have hnn : ∀ v, 0 ≤ x v := by
        intro v
        induction v using Fin.lastCases with
        | last => rw [hxl']; exact ht0
        | cast v => rw [hxc]; exact mul_nonneg hpos.le (hx'.1 v)
      refine ⟨hnn, hsum, supp_nonempty_of_mem_Simplex ⟨hnn, hsum⟩, ?_⟩
      induction j using Fin.cases with
      | zero =>
        -- On the base, `x` is supported on the labels of `Σ`.
        have hp3 : p 3 = 0 := by rwa [eval_pyramidFacet_zero] at hj
        obtain ⟨-, -, -, T, hT, hsT⟩ := hx'
        refine ⟨T.map Fin.castSuccEmb, mem_union_left _ (mem_image_of_mem _ hT), ?_⟩
        intro v hv
        rcases mem_insert.mp (hsupp hv) with rfl | hv'
        · exact absurd (by rw [hxl, hp3]) (mem_supp.mp hv)
        · exact map_subset_map.mpr hsT hv'
      | succ k =>
        -- On a side, `x` is supported on `w` and a boundary triangle.
        have hk : eval (hullFacet k) (SevenVertexBall.realize x') = 0 := by
          rw [hxy, hfacet, hj, mul_zero]
        have hsk := supp_subset_of_eval_eq_zero hs' hk
        refine ⟨insert 7 ((boundaryTriangle k).map Fin.castSuccEmb),
          mem_union_right _ (mem_image.mpr ⟨boundaryTriangle k, ?_, rfl⟩), ?_⟩
        · rw [← boundaryTriangle_image]
          exact mem_image_of_mem _ (mem_univ k)
        · exact hsupp.trans (insert_subset_insert _ (map_subset_map.mpr hsk))
    refine ⟨x, hmem, ext4 ?_ ?_⟩
    · rw [drop_realize4]
      have : (fun v : Fin 7 => x v.castSucc) = (1 - p 3) • x' := funext hxc
      rw [this]
      simp only [SevenVertexBall.realize, Pi.smul_apply, smul_eq_mul, ← smul_smul, ← smul_sum]
      change (1 - p 3) • SevenVertexBall.realize x' = _
      rw [hxy, smul_inv_smul₀ hpos.ne']
    · rw [realize4_three, hxl]
  · -- At the apex, `x` is the vertex `w`.
    refine ⟨vertex 7, ⟨(vertex_mem_Simplex 7).1, (vertex_mem_Simplex 7).2, ?_⟩, ext4 ?_ ?_⟩
    · rw [supp_vertex]
      exact barnette_vertex 7
    · rw [drop_realize4, drop_eq_zero_of_mem_pyramid hpP ht]
      have hne (v : Fin 7) : (v.castSucc : Fin 8) ≠ 7 := (Fin.castSucc_lt_last v).ne
      simp [SevenVertexBall.realize, vertex, hne]
    · rw [realize4_three, ht]
      simp [vertex]

theorem image_realize4 : realize4 '' barnetteSphere.space = frontier pyramid :=
  Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hx => realize4_mem_frontier hx)
    frontier_subset_image

end BarnetteSphere

open BarnetteSphere Polyhedron in
/-- **Barnette's sphere, after Remark 11 of arXiv:2109.04855.** The complex `𝓑`, obtained from
`Σ` by coning off its boundary, is homeomorphic to the 3-sphere. -/
theorem barnette_sphere : Nonempty (barnetteSphere.space ≃ₜ sphere (0 : Point 4) 1) := by
  have : CompactSpace barnetteSphere.space := isCompact_iff_compactSpace.mp isCompact_space
  have hbij : Function.Bijective fun x : barnetteSphere.space =>
      (⟨realize4 x, image_realize4 ▸ Set.mem_image_of_mem realize4 x.2⟩ : frontier pyramid) := by
    refine ⟨fun x y hxy => Subtype.ext (realize4_injOn x.2 y.2 (congrArg Subtype.val hxy)),
      fun y => ?_⟩
    have hy : (y : Point 4) ∈ realize4 '' barnetteSphere.space := by
      rw [image_realize4]
      exact y.2
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let φ : barnetteSphere.space ≃ₜ frontier pyramid :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      ((continuous_realize4.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨H, -, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (show Convex ℝ pyramid from convex_region pyramidFacet) interior_pyramid_nonempty
    isBounded_pyramid
  exact ⟨φ.trans ((H.image _).trans (Homeomorph.setCongr hfr))⟩

/-- **Barnette's sphere, after Remark 11 of arXiv:2109.04855.** `𝓑` is not the boundary complex
of a convex 4-polytope, in the sense of `remark11`: no placement of its eight vertices in `ℝ⁴`
gives each of its tetrahedra a hyperplane through its four vertices that is strictly positive on
the other four vertices. Already the tetrahedra of `Σ ⊆ 𝓑` admit no such hyperplanes. -/
theorem barnette_not_strictly_supported (p : Fin 8 → Point 4) :
    ¬ ∀ F ∈ barnetteFacets, ∃ L : Point 4 →ₗ[ℝ] ℝ, ∃ b : ℝ,
      (∀ i ∈ F, L (p i) + b = 0) ∧ ∀ i ∉ F, 0 < L (p i) + b := by
  intro h
  apply remark11_not_strictly_supported (p ∘ Fin.castSucc)
  intro F hF
  obtain ⟨L, b, h0, hpos⟩ := h (F.map Fin.castSuccEmb) (mem_union_left _ (mem_image_of_mem _ hF))
  refine ⟨L, b, fun i hi => h0 _ (mem_map_of_mem _ hi), fun i hi => hpos _ ?_⟩
  rw [mem_map]
  rintro ⟨j, hj, hji⟩
  exact hi (Fin.castSucc_injective _ hji ▸ hj)

/-- **Barnette's sphere, after Corollary 12 of arXiv:2109.04855.** Since `v` and `w` are not
joined by an edge, Corollary 12 gives a linear embedding of `𝓑` into `ℝ⁴`. -/
theorem barnette_embedsLinearly : EmbedsLinearly barnetteSphere 4 :=
  cor12 (d := 3) barnetteSphere barnette_sphere 0 7 (by decide) (barnette_vertex 0)
    (barnette_vertex 7) barnette_missing_edge

end FewVertices
