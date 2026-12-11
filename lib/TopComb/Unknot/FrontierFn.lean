module

public import TopComb.Unknot.NbhdFn
public import TauCeti.Analysis.Convex.Intrinsic

@[expose] public section

/-!
# The frontier of a compact polyhedron is a subcomplex

* `TopComb.mem_interior_of_mem_intrinsicInterior`: whether a point of a finite complex is an
  interior point of `|K|` (in the ambient space) depends only on its open carrier simplex.
* `TopComb.Triangulates.space_subcomplexIn_frontier`: the frontier of a triangulated compact
  polyhedron `P = |K|` is the space of the subcomplex of the simplices it contains.
* `TopComb.exists_isNbhdFn_frontier`: hence `∂P` has a neighbourhood function in `P` (a PL
  `ω ≥ 0` on `P` vanishing exactly on `∂P`).

Used in the proof of C2 (`TopComb.Unknot.ExpansionInv`) to keep the moving region inside `P`.

Proof of the first item: let `x, x'` lie in the open simplex of `t`, with `x` interior. Extend the
segment from `x` to `x'` slightly beyond `x'`, to a point `x''` of the simplex. The homothety with
centre `x''` taking `x` to `x'` maps a small ball around `x` into `|K|`: near `x`, every point lies
in a simplex `σ` containing `x`, hence containing `t` and `x''`, and `σ` is convex.
-/

noncomputable section

open Set Filter Topology Geometry TauCeti

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near a point `x` of a finite complex, every point of `|K|` lies in a simplex containing
`x`. -/
theorem exists_ball_carrier {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (x : E) :
    ∃ ρ > 0, ∀ u ∈ K.space, dist u x < ρ →
      ∃ σ ∈ K.faces, u ∈ convexHull ℝ (σ : Set E) ∧ x ∈ convexHull ℝ (σ : Set E) := by
  set S := {σ ∈ K.faces | x ∉ convexHull ℝ (σ : Set E)}
  have hU : IsOpen (⋃ σ ∈ S, convexHull ℝ (σ : Set E))ᶜ :=
    ((hK.subset fun σ (h : σ ∈ S) => h.1).isClosed_biUnion fun σ _ =>
      (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed).isOpen_compl
  have hxU : x ∈ (⋃ σ ∈ S, convexHull ℝ (σ : Set E))ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun σ hσ hx => hσ.2 hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  refine ⟨ρ, hρ, fun u hu hux => ?_⟩
  obtain ⟨σ, hσ, huσ⟩ := SimplicialComplex.mem_space_iff.1 hu
  refine ⟨σ, hσ, huσ, ?_⟩
  by_contra hxσ
  exact hball (Metric.mem_ball.2 hux) (mem_iUnion₂.2 ⟨σ, ⟨hσ, hxσ⟩, huσ⟩)

/-- **Interior points of `|K|` are constant on open simplices.** -/
theorem mem_interior_of_mem_intrinsicInterior {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {t : Finset E} (ht : t ∈ K.faces) {x x' : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)))
    (hx' : x' ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E))) (hint : x ∈ interior K.space) :
    x' ∈ interior K.space := by
  -- extend the segment beyond `x'`
  have hv : x' - x ∈ (affineSpan ℝ (convexHull ℝ (t : Set E))).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx') (intrinsicInterior_subset hx)
  obtain ⟨μ, hμt, hμpos⟩ := (((eventually_add_smul_mem_of_mem_intrinsicInterior hx' hv).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hμ : (0 : ℝ) < μ := hμpos
  set x'' := x' + μ • (x' - x)
  set l := μ / (1 + μ)
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := (div_lt_one (by linarith)).2 (by linarith)
  -- every simplex containing `x` contains `t`
  have hface : ∀ σ ∈ K.faces, x ∈ convexHull ℝ (σ : Set E) → t ⊆ σ := fun σ hσ hxσ => by
    obtain ⟨t', ht', ht'σ, hxt'⟩ :=
      SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hσ hxσ
    rw [SimplicialComplex.eq_of_mem_intrinsicInterior ht' ht hxt' hx] at ht'σ
    exact ht'σ
  obtain ⟨ρ, hρ, hcar⟩ := exists_ball_carrier hK x
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.isOpen_iff.1 isOpen_interior x hint
  set ρ₂ := min ρ ρ₁
  have hρ₂ : 0 < ρ₂ := lt_min hρ hρ₁
  refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨l * ρ₂, by positivity,
    fun y hy => ?_⟩)
  rw [Metric.mem_ball] at hy
  set u := x + l⁻¹ • (y - x')
  have hux : dist u x < ρ₂ := by
    rw [dist_eq_norm, show u - x = l⁻¹ • (y - x') by simp [u], norm_smul, norm_inv,
      Real.norm_of_nonneg hl0.le, ← dist_eq_norm, inv_mul_lt_iff₀ hl0]
    exact hy
  have huK : u ∈ K.space := interior_subset (hball₁ (Metric.mem_ball.2
    (hux.trans_le (min_le_right _ _))))
  obtain ⟨σ, hσ, huσ, hxσ⟩ := hcar u huK (hux.trans_le (min_le_left _ _))
  have hx''σ : x'' ∈ convexHull ℝ (σ : Set E) :=
    convexHull_mono (by exact_mod_cast hface σ hσ hxσ) hμt
  have e1 : (1 - l) * (1 + μ) = 1 := by simp only [l]; field_simp; ring
  have e2 : (1 - l) * μ = l := by simp only [l]; field_simp; ring
  have hx''eq : x'' = (1 + μ) • x' - μ • x := by simp only [x'']; module
  have hy : y = l • u + (1 - l) • x'' := by
    rw [hx''eq, smul_sub, smul_smul, smul_smul, e1, e2, one_smul]
    simp only [u, smul_add, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
    abel
  rw [hy]
  exact K.convexHull_subset_space hσ ((convex_convexHull ℝ _) huσ hx''σ hl0.le (by linarith)
    (by ring))

/-- **The frontier of a triangulated polyhedron is a subcomplex.** -/
theorem Triangulates.space_subcomplexIn_frontier [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {P : Set E}
    (hK : Triangulates K P) : (subcomplexIn K (frontier P)).space = frontier P := by
  have hPc : IsClosed P := hK.isCompactPolyhedron.isClosed
  refine space_subcomplexIn_eq fun x hxF => ?_
  have hxP : x ∈ K.space := hK.2 ▸ hPc.frontier_subset hxF
  obtain ⟨t, ⟨ht, hxt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxP
  refine ⟨t, ht, intrinsicInterior_subset hxt, fun z hz => ?_⟩
  have hzP : z ∈ P := hK.2 ▸ K.convexHull_subset_space ht hz
  refine ⟨subset_closure hzP, fun hzi => hxF.2 ?_⟩
  -- points of the open segment from `x` to `z` are in the open simplex, and near `z` interior
  have hseg := (convex_convexHull ℝ (t : Set E)).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hxt (subset_intrinsicClosure hz)
  have hcont : Continuous fun θ : ℝ => (1 - θ) • x + θ • z := by fun_prop
  have hev : ∀ᶠ θ in 𝓝 (1 : ℝ), (1 - θ) • x + θ • z ∈ interior P := by
    have := hcont.tendsto 1
    simp only [sub_self, zero_smul, one_smul, zero_add] at this
    exact this (isOpen_interior.mem_nhds hzi)
  obtain ⟨θ, hθ, hθ1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have hw : (1 - θ) • x + θ • z ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) :=
    hseg ⟨1 - θ, θ, by linarith [hθ1.2], hθ1.1, by ring, rfl⟩
  rw [← hK.2] at hθ ⊢
  exact mem_interior_of_mem_intrinsicInterior hK.1 ht hw hxt hθ

/-- **The frontier of a compact polyhedron has a neighbourhood function.** -/
theorem exists_isNbhdFn_frontier [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsCompactPolyhedron P) : ∃ ω : E → ℝ, IsNbhdFn P (frontier P) ω := by
  classical
  obtain ⟨K, hKf, rfl⟩ := hP
  have h := isNbhdFn_derivedNbhdFn hKf (subcomplexIn_le K (frontier K.space))
  rw [Triangulates.space_subcomplexIn_frontier ⟨hKf, rfl⟩] at h
  exact ⟨_, h⟩

end TopComb
