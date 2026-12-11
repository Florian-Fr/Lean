module

public import TopComb.Unknot.RegionCollapse
public import TopComb.Unknot.SigmaRegion
public import TopComb.Unknot.NonverticalSimplex

@[expose] public section

/-!
# One top simplex of steps S3–S4: `Σ ↘ (top of the region)` as a sunny chain

Steps S3–S4 of a stage of Lemma 23, one top simplex `Σ = v * D` at a time. The current polyhedron is
`g |Q|`. The region `R = cl(Σ \ ⋃ Z)` under the blisters collapses onto its topmost points along
`u = v − ŵ`; transported through `g` this is a sunny chain (`TopComb.Stage.sunnyChain_sigma`),
provided no removed point is a double point of `g |Q|`.

Inputs, besides the configuration `(Q, g)`:
* `Q` adapted to `Σ` and to pieces `Δ k` covering the blisters
  (`TopComb.exists_isSubdivision_adapted`);
* the blister properties (H) and (F) and the corresponding property of `Σ`
  (`TopComb.Stage.uInterior_simplex`);
* `hloc`: faces of `Q` through a non-top point of the region lie in `Σ` (from the cone
  structure: such a point has all weights of `D` positive);
* `hnd`: removed points are not double points (they avoid `v * Ḋ ⊇ L`).

The projection along `u` is the projection onto a complement of `ℝ u`
(`TopComb.Stage.exists_proj_along`).
-/

noncomputable section

open Set Geometry

namespace TopComb

namespace Stage

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A linear projection whose fibres are exactly the lines `x + ℝ u`. -/
theorem exists_proj_along (u : E) :
    ∃ (p : Submodule ℝ E) (π : E →ᵃ[ℝ] p), (∀ x (t : ℝ), π (x + t • u) = π x) ∧
      ∀ x y, π x = π y → ∃ t : ℝ, y = x + t • u := by
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl (ℝ ∙ u)
  set P := Submodule.projectionOnto p (ℝ ∙ u) hp.symm
  refine ⟨p, P.toAffineMap, fun x t => ?_, fun x y hxy => ?_⟩
  · simp only [LinearMap.coe_toAffineMap, map_add, map_smul]
    rw [(Submodule.projectionOnto_apply_eq_zero_iff hp.symm).2
      (Submodule.mem_span_singleton_self u), smul_zero, add_zero]
  · simp only [LinearMap.coe_toAffineMap] at hxy
    have : y - x ∈ ℝ ∙ u := by
      rw [← Submodule.projectionOnto_apply_eq_zero_iff hp.symm, map_sub, hxy, sub_self]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨t, by rw [ht]; abel⟩

/-- **One top simplex of steps S3–S4**, transported. -/
theorem sunnyChain_sigma {ι κ : Type*} [Finite ι] [Finite κ] {Q : SimplicialComplex ℝ E}
    (hQ : Q.faces.Finite) {g : E → F × ℝ} (hg : IsPLEmbedding Q g)
    (hfin : ∀ y : F, {q ∈ g '' Q.space | q.1 = y}.Finite) {Qb : Set F}
    (hproj : ∀ q ∈ g '' Q.space, q.1 ∈ Qb)
    {S : Set E} (hSc : Convex ℝ S) (hS : IsClosed S) (hSQ : S ⊆ Q.space)
    {V : Submodule ℝ E} (hV : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ V) {u : E} (hu : u ≠ 0)
    (hSint : UInterior S u V)
    {Z : ι → Set E} (hZc : ∀ i, IsClosed (Z i)) (hZS : ∀ i, Z i ⊆ S)
    (hint : ∀ i, UInterior (Z i) u V) (hup : ∀ i, UpClosed (Z i) S u)
    {Δ : κ → Set E} (hΔZ : ∀ k, ∃ i, Δ k ⊆ Z i) (hZΔ : (⋃ i, Z i) = ⋃ k, Δ k)
    (hadS : ∀ q ∈ Q.faces, (intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ∩ S).Nonempty →
      convexHull ℝ (q : Set E) ⊆ S)
    (hadΔ : ∀ q ∈ Q.faces, ∀ k, (intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ∩ Δ k).Nonempty →
      convexHull ℝ (q : Set E) ⊆ Δ k)
    (hloc : ∀ x ∈ region S Z, x ∉ Cyl.topSet (region S Z) u → ∀ q ∈ Q.faces,
      x ∈ convexHull ℝ (q : Set E) → convexHull ℝ (q : Set E) ⊆ S)
    (hnd : ∀ x ∈ region S Z, x ∉ Cyl.topSet (region S Z) u → g x ∉ doublePts (g '' Q.space)) :
    SunnyChain Qb (g '' Q.space)
        (g '' (Q.space \ (region S Z \ Cyl.topSet (region S Z) u))) ∧
      ∃ Q' : SimplicialComplex ℝ E, Q'.faces.Finite ∧ IsPLEmbedding Q' g ∧
        Q'.space = Q.space \ (region S Z \ Cyl.topSet (region S Z) u) := by
  classical
  set A := subcomplexIn Q (region S Z)
  have hAsp : A.space = region S Z := space_subcomplexIn_region hQ hSQ hZΔ.symm hadS hadΔ
  have hAQ : A ≤ Q := fun s hs => hs.1
  obtain ⟨p, π, hπu, hker⟩ := exists_proj_along u
  have key := sunnyChain_region (G := p) hQ hAQ hg hfin hproj π hu hπu hker ?_ ?_ ?_ ?_
  · rwa [hAsp] at key
  · -- segment fibres
    rw [hAsp]
    intro x hx y hy hxy z hz
    obtain ⟨t, rfl⟩ := hker x y hxy
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hz
    have hz' : AffineMap.lineMap x (x + t • u) r = x + (r * t) • u := by
      simp [AffineMap.lineMap_apply, mul_smul, add_comm]
    rw [hz']
    rcases le_total 0 t with ht | ht
    · exact add_smul_mem_region hSc hV hS hZS hint hup hx ht hy (by positivity)
        (mul_le_of_le_one_left ht hr1)
    · have hyx : x = (x + t • u) + (-t) • u := by rw [neg_smul]; abel
      have hx' : (x + t • u) + (-t) • u ∈ region S Z := hyx ▸ hx
      have := add_smul_mem_region hSc hV hS hZS hint hup hy (by linarith) hx' (s := (1 - r) * -t)
        (by nlinarith) (by nlinarith)
      convert this using 1
      rw [add_assoc, ← add_smul]; congr 2; ring
  · rw [hAsp]
    exact isClosed_topSet_region hSc hS hV hSint hZc hZS hint hup
  · rw [hAsp]
    intro x hx q hq hxq
    refine ⟨hq, ?_⟩
    exact (subset_region_of_not_top hS hV hZS hint hup (fun k => hΔZ k) hZΔ.subset hadΔ
      hloc hx.1 hx.2 hq hxq)
  · rw [hAsp]
    intro q hq hq' p' hp' hpq
    obtain ⟨x, hxQ, rfl⟩ := hq
    have hxR : x ∈ region S Z \ Cyl.topSet (region S Z) u := by
      by_contra h
      exact hq' (mem_image_of_mem g ⟨hxQ, h⟩)
    have := sunny_of_not_mem_doublePts (X := g '' Q.space) subset_rfl (mem_image_of_mem g hxQ)
      (hnd x hxR.1 hxR.2) hp' hpq
    rw [this]

/-- **One blister of step S5**, transported. The blister `Z` (convex, a union of pieces `Δ k` to
which `Q` is adapted) collapses along `u'` onto its topmost points `T`. Freeness comes from the
local hypothesis `hloc`: near each removed point the current polyhedron lies in `Z`. -/
theorem sunnyChain_blister {κ : Type*} {Q : SimplicialComplex ℝ E}
    (hQ : Q.faces.Finite) {g : E → F × ℝ} (hg : IsPLEmbedding Q g)
    (hfin : ∀ y : F, {q ∈ g '' Q.space | q.1 = y}.Finite) {Qb : Set F}
    (hproj : ∀ q ∈ g '' Q.space, q.1 ∈ Qb) {Z : Set E} (hZc : Convex ℝ Z) (hZQ : Z ⊆ Q.space)
    {Δ : κ → Set E} (hΔZ : ∀ k, Δ k ⊆ Z) (hZΔ : Z ⊆ ⋃ k, Δ k)
    (hadΔ : ∀ q ∈ Q.faces, ∀ k, (intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ∩ Δ k).Nonempty →
      convexHull ℝ (q : Set E) ⊆ Δ k)
    {u : E} (hu : u ≠ 0) (htop : IsClosed (Cyl.topSet Z u))
    (hloc : ∀ x ∈ Z \ Cyl.topSet Z u, ∃ ε > (0 : ℝ), Metric.ball x ε ∩ Q.space ⊆ Z)
    (hsunny : SunnyRemoval (g '' Q.space) (g '' (Q.space \ (Z \ Cyl.topSet Z u)))) :
    SunnyChain Qb (g '' Q.space) (g '' (Q.space \ (Z \ Cyl.topSet Z u))) ∧
      ∃ Q' : SimplicialComplex ℝ E, Q'.faces.Finite ∧ IsPLEmbedding Q' g ∧
        Q'.space = Q.space \ (Z \ Cyl.topSet Z u) := by
  classical
  set A := subcomplexIn Q Z
  -- `Z` is a union of faces
  have hAsp : A.space = Z := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨q, hq, hxq⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact hq.2 hxq
    · intro x hx
      obtain ⟨q, ⟨hq, hxq⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior (hZQ hx)
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hZΔ hx)
      exact SimplicialComplex.mem_space_iff.2 ⟨q, ⟨hq, (hadΔ q hq k ⟨x, hxq, hk⟩).trans (hΔZ k)⟩,
        intrinsicInterior_subset hxq⟩
  have hAQ : A ≤ Q := fun s hs => hs.1
  obtain ⟨p, π, hπu, hker⟩ := exists_proj_along u
  have key := sunnyChain_region (G := p) hQ hAQ hg hfin hproj π hu hπu hker ?_ ?_ ?_ ?_
  · rwa [hAsp] at key
  · rw [hAsp]
    exact fun x hx y hy _ => hZc.segment_subset hx hy
  · rwa [hAsp]
  · rw [hAsp]
    intro x hx q hq hxq
    refine ⟨hq, ?_⟩
    obtain ⟨ε, hε, hball⟩ := hloc x hx
    -- a point of the open simplex of `q` near `x` lies in `Z`, hence in a piece
    have hcl := convexHull_subset_closure_intrinsicInterior hq hxq
    obtain ⟨y, hyri, hyb⟩ := Metric.mem_closure_iff.1 hcl ε hε
    have hyQ : y ∈ Q.space :=
      SimplicialComplex.convexHull_subset_space hq (intrinsicInterior_subset hyri)
    have hyZ : y ∈ Z := hball ⟨Metric.mem_ball.2 (by rw [dist_comm]; exact hyb), hyQ⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hZΔ hyZ)
    exact (hadΔ q hq k ⟨y, hyri, hk⟩).trans (hΔZ k)
  · rwa [hAsp]

end Stage

end TopComb
