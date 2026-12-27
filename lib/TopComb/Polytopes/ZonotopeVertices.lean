module

public import TopComb.OrientedMatroid.ShannonTheorem
public import TopComb.Polytopes.FaceFigures
public import TopComb.Polytopes.SimpleVertices
public import TopComb.Polytopes.ZonotopeZones

/-!
# Simple vertices of zonotopes

The vertices of the zonotope of the vectors `v i` correspond to the regions of the arrangement of
the linear forms `φ ↦ φ (v i)` on the dual space. For a family without zero vectors and without
parallel vectors, the neighbors of a vertex correspond to the walls of the region. It follows that
simple vertices correspond to simplicial regions, and Shannon's theorem gives lower bounds for the
number of simple vertices.

* `Polytopes.bijOn_regions_extremePoints`: regions and vertices.
* `Polytopes.neighbors_zonotope_eq`: the neighbors of a vertex.
* `Polytopes.isSimpleVertex_zonotope_iff`: **simple vertices correspond to simplicial regions.**
* `Polytopes.isSimple_zonotope_iff`: a zonotope is simple if and only if the arrangement is
  simplicial.
* `Polytopes.two_mul_card_le_ncard_isSimpleVertex`: a zonotope with `n` zones has at least `2 * n`
  simple vertices.
* `Polytopes.two_mul_affineDim_le_ncard_isSimpleVertex`: at least `2 * d` simple vertices lie on
  edges of a given zone, where `d` is the dimension.
* `Polytopes.two_mul_sub_le_ncard_isSimpleVertex`: if the vector of the zone lies in the span of the
  other ones, then at least `2 * (n - d)` simple vertices lie on no edge of the zone.
* `Polytopes.exists_isEdge_isInZone_of_notMem_span`: otherwise every vertex lies on such an edge.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 7.3.
* R. W. Shannon, *Simplicial cells in arrangements of hyperplanes*, Geom. Dedicata 8 (1979),
  179-187.
-/

@[expose] public section

open Set Module Convex TopComb.AffineArrangement
open scoped TopComb.SignVector Pointwise

namespace TopComb.AffineArrangement

/-! ### Arrangements that are pulled back along a surjective map -/

section Pullback

variable {ι K V W : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {l : ι → W →ₗ[K] K} {P : V →ₗ[K] W} {σ : ι → SignType} {g : ι}

omit [LinearOrder K] in
theorem mem_span_comp_iff (hP : Function.Surjective P) {f h : W →ₗ[K] K} :
    f ∘ₗ P ∈ Submodule.span K {h ∘ₗ P} ↔ f ∈ Submodule.span K {h} := by
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  refine exists_congr fun a => ?_
  rw [← LinearMap.smul_comp, LinearMap.cancel_right hP]

theorem isWall_comp_iff (hP : Function.Surjective P) :
    IsWall (fun i => l i ∘ₗ P) σ g ↔ IsWall l σ g := by
  constructor
  · rintro ⟨y, h0, hy⟩
    exact ⟨P y, h0, fun i hi => hy i fun h => hi ((mem_span_comp_iff hP).1 h)⟩
  · rintro ⟨y, h0, hy⟩
    obtain ⟨y, rfl⟩ := hP y
    exact ⟨y, h0, fun i hi => hy i fun h => hi ((mem_span_comp_iff hP).2 h)⟩

theorem mem_regions_comp_iff (hP : Function.Surjective P) :
    σ ∈ regions (centralForms fun i => l i ∘ₗ P) ↔ σ ∈ regions (centralForms l) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨P x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x, rfl⟩ := hP x
    exact ⟨x, hx, rfl⟩

theorem isSimplicialRegion_comp_iff (hP : Function.Surjective P) :
    IsSimplicialRegion (fun i => l i ∘ₗ P) σ ↔ IsSimplicialRegion l σ := by
  refine and_congr (mem_regions_comp_iff hP) (exists_congr fun J => and_congr ?_ ?_)
  · exact LinearMap.linearIndependent_iff_of_injOn (LinearMap.lcomp K K P)
      fun _ _ _ _ h => (LinearMap.cancel_right hP).1 h
  · constructor
    · intro h y hy
      obtain ⟨y, rfl⟩ := hP y
      exact h y hy
    · exact fun h y hy => h (P y) hy

end Pullback

end TopComb.AffineArrangement

namespace TopComb.Polytopes

section Algebra

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] {v : ι → E} {z : E}
  {σ X : ι → SignType} {g : ι}

theorem linearIndepOn_evalForms_iff {J : Set ι} :
    LinearIndepOn ℝ (evalForms v) J ↔ LinearIndepOn ℝ v J :=
  LinearMap.linearIndependent_iff_of_injOn (Dual.eval ℝ E) (Module.eval_apply_injective ℝ).injOn

theorem evalForms_mem_span_iff {i j : ι} :
    evalForms v j ∈ Submodule.span ℝ {evalForms v i} ↔ v j ∈ Submodule.span ℝ {v i} := by
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  refine exists_congr fun a => ?_
  rw [evalForms, evalForms, ← map_smul, (Module.eval_apply_injective ℝ).eq_iff]

theorem isSimpleFamily_evalForms_iff : IsSimpleFamily ℝ (evalForms v) ↔ IsSimpleFamily ℝ v := by
  refine forall_congr' fun i => and_congr ?_ (forall₂_congr fun j _ => ?_)
  · rw [evalForms, Ne, Ne, ← map_zero (Dual.eval ℝ E), (Module.eval_apply_injective ℝ).eq_iff]
  · rw [evalForms_mem_span_iff]

theorem mem_regions_evalForms_iff [Finite ι] :
    σ ∈ regions (centralForms (evalForms v)) ↔
      σ ∈ (OrientedMatroid.ofVectors ℝ v).covectors ∧ ∀ i, σ i ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, ne_zero_of_mem_regions h⟩
    obtain ⟨φ, -, rfl⟩ := h
    exact signsOf_mem_covectors v φ
  · rintro ⟨h, h0⟩
    obtain ⟨φ, rfl⟩ := exists_signsOf_eq h
    exact ⟨φ, fun i hi => h0 i (sign_eq_zero_iff.2 hi), rfl⟩

/-- For a family without parallel vectors, a wall of a region is given by a covector with a single
zero below the sign vector of the region. -/
theorem isWall_evalForms_iff [Finite ι] (hv : IsSimpleFamily ℝ v)
    (hσ : σ ∈ regions (centralForms (evalForms v))) :
    IsWall (evalForms v) σ g ↔ ∃ X ∈ (OrientedMatroid.ofVectors ℝ v).covectors,
      (∀ i, X i = 0 ↔ i = g) ∧ X ≤ₛ σ := by
  have h0 := ne_zero_of_mem_regions hσ
  constructor
  · rintro ⟨φ, h1, hφ⟩
    have h2 : ∀ i, i ≠ g → signsOf v φ i = σ i := fun i hi =>
      hφ i fun h => (hv g).2 i hi (evalForms_mem_span_iff.1 h)
    have h3 : signsOf v φ g = 0 := sign_eq_zero_iff.2 h1
    refine ⟨_, signsOf_mem_covectors v φ, fun i => ⟨fun h => ?_, fun h => h ▸ h3⟩, fun i hi => ?_⟩
    · by_contra hi
      exact h0 i (h2 i hi ▸ h)
    · exact h2 i fun h => hi (h ▸ h3)
  · rintro ⟨X, hX, h1, h2⟩
    obtain ⟨φ, rfl⟩ := exists_signsOf_eq hX
    refine ⟨φ, sign_eq_zero_iff.1 ((h1 g).2 rfl), fun i hi => h2 i fun h => ?_⟩
    rw [(h1 i).1 h] at hi
    exact hi (Submodule.mem_span_singleton_self _)

/-- The set of forms that determines a simplicial region has as many elements as the rank. -/
theorem ncard_eq_finrank_of_isSimplicialRegion [Finite ι] {J : Set ι}
    (hσ : σ ∈ regions (centralForms (evalForms v))) (hJ : LinearIndepOn ℝ (evalForms v) J)
    (h : ∀ y, (∀ j ∈ J, SignType.sign (evalForms v j y) = σ j) →
      ∀ i, SignType.sign (evalForms v i y) = σ i) :
    J.ncard = finrank ℝ (Submodule.span ℝ (range v)) := by
  have hspan : Submodule.span ℝ (range v) = Submodule.span ℝ (v '' J) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (image_subset_range v J))
    rintro _ ⟨i, rfl⟩
    by_contra hi
    obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_notMem hi
    exact hφ (eq_zero_of_forall hσ h
      (fun j hj => hφ' (Submodule.subset_span ⟨j, hj, rfl⟩)) i)
  have := Fintype.ofFinite J
  rw [hspan, image_eq_range, finrank_span_eq_card (linearIndepOn_evalForms_iff.1 hJ),
    ncard_eq_toFinset_card', toFinset_card]

end Algebra

section Vertices

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {v : ι → E} {z : E} {σ X : ι → SignType} {g : ι}

/-- The point of the zonotope with the coefficients given by a sign vector. For regions these points
are the vertices. -/
def signedSum (v : ι → E) (z : E) (σ : ι → SignType) : E := z + ∑ i, (σ i : ℝ) • v i

omit [FiniteDimensional ℝ E] in
theorem zonotopeCell_of_mem_regions (hσ : σ ∈ regions (centralForms (evalForms v))) :
    zonotopeCell v z σ = {signedSum v z σ} :=
  zonotopeCell_eq_singleton_iff.2 fun i hi => absurd hi (ne_zero_of_mem_regions hσ i)

omit [FiniteDimensional ℝ E] in
/-- A vertex lies in the face of a covector `X` if and only if `X` is below its sign vector. -/
theorem signedSum_mem_zonotopeCell_iff (hσ : σ ∈ regions (centralForms (evalForms v)))
    (hX : X ∈ (OrientedMatroid.ofVectors ℝ v).covectors) :
    signedSum v z σ ∈ zonotopeCell v z X ↔ X ≤ₛ σ := by
  rw [← zonotopeCell_subset_iff (z := z) hX, zonotopeCell_of_mem_regions hσ, singleton_subset_iff]

/-- The regions of the arrangement on the dual space correspond to the vertices of the zonotope. -/
theorem bijOn_regions_extremePoints (h0 : ∀ i, v i ≠ 0) (z : E) :
    BijOn (signedSum v z) (regions (centralForms (evalForms v)))
      ((zonotopeCell v z 0).extremePoints ℝ) := by
  refine ⟨fun σ hσ => ?_, fun σ hσ τ hτ h => ?_, fun x hx => ?_⟩
  · rw [← isFace_singleton_iff (isPolytope_zonotopeCell v z 0), ← zonotopeCell_of_mem_regions hσ]
    exact isFace_zonotopeCell z (mem_regions_evalForms_iff.1 hσ).1
  · refine zonotopeCell_injOn v z (mem_regions_evalForms_iff.1 hσ).1
      (mem_regions_evalForms_iff.1 hτ).1 ?_
    rw [zonotopeCell_of_mem_regions hσ, zonotopeCell_of_mem_regions hτ]
    exact congrArg _ h
  · obtain ⟨X, hX, h⟩ := mem_extremePoints_zonotope_iff.1 hx
    have h1 : X ∈ regions (centralForms (evalForms v)) := by
      refine mem_regions_evalForms_iff.2 ⟨hX.1, fun i hi => h0 i ?_⟩
      have h2 : v i ∈ vectorSpan ℝ (zonotopeCell v z X) := by
        rw [vectorSpan_zonotopeCell]
        exact Submodule.subset_span ⟨i, hi, rfl⟩
      rw [h, vectorSpan_singleton] at h2
      exact (Submodule.mem_bot ℝ).1 h2
    exact ⟨X, h1, singleton_injective ((zonotopeCell_of_mem_regions h1).symm.trans h)⟩

/-- **Edges in a zone and walls.** A vertex lies on an edge in the zone of `v g` if and only if the
hyperplane of `v g` is a wall of its region. -/
theorem exists_isEdge_isInZone_iff (hv : IsSimpleFamily ℝ v)
    (hσ : σ ∈ regions (centralForms (evalForms v))) :
    (∃ F, IsEdge (zonotopeCell v z 0) F ∧ IsInZone v g F ∧ signedSum v z σ ∈ F) ↔
      IsWall (evalForms v) σ g := by
  rw [isWall_evalForms_iff hv hσ]
  constructor
  · rintro ⟨F, hF, hg, h⟩
    obtain ⟨X, hX, h1, rfl⟩ := isEdge_zonotope_iff.1 hF
    obtain ⟨k, hk⟩ := existsUnique_zero_of_rk_eq_one hv h1
    obtain rfl := (hk g).1 ((isInZone_zonotopeCell_iff hX).1 hg)
    exact ⟨X, hX, hk, (signedSum_mem_zonotopeCell_iff hσ hX).1 h⟩
  · rintro ⟨X, hX, h1, h2⟩
    exact ⟨_, isEdge_zonotope_iff.2 ⟨X, hX, rk_zeros_eq_one (hv g).1 h1, rfl⟩,
      (isInZone_zonotopeCell_iff hX).2 ((h1 g).2 rfl), (signedSum_mem_zonotopeCell_iff hσ hX).2 h2⟩

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- The ends of a segment with a center of symmetry. -/
theorem eq_sub_of_segment_symmetric {x w c : E} (hne : w ≠ x)
    (h : ∀ p ∈ segment ℝ x w, (2 : ℝ) • c - p ∈ segment ℝ x w) : w = (2 : ℝ) • c - x := by
  have h1 := h x (left_mem_segment ℝ x w)
  have h2 := h w (right_mem_segment ℝ x w)
  rw [segment_eq_image'] at h1 h2
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨s, hs, h2⟩ := h2
  dsimp only at h1 h2
  have h3 : (t - s - 1) • (w - x) = 0 := by
    have h4 : t • (w - x) - s • (w - x) = w - x := by
      calc t • (w - x) - s • (w - x) = x + t • (w - x) - (x + s • (w - x)) := by abel
        _ = w - x := by rw [h1, h2]; abel
    rw [sub_smul, sub_smul, one_smul, h4, sub_self]
  have h5 : t - s - 1 = 0 := (smul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hne)
  have h6 : t = 1 := by linarith [ht.2, hs.1]
  rw [← h1, h6, one_smul]
  abel

/-- **The neighbors of a vertex of a zonotope** arise by changing the sign of one vector that
belongs to a wall of the region. -/
theorem neighbors_zonotope_eq (hv : IsSimpleFamily ℝ v)
    (hσ : σ ∈ regions (centralForms (evalForms v))) :
    neighbors (zonotopeCell v z 0) (signedSum v z σ) =
      (fun g => signedSum v z σ - (2 * (σ g : ℝ)) • v g) '' {g | IsWall (evalForms v) σ g} := by
  classical
  have hP := isPolytope_zonotopeCell v z 0
  have hx := (bijOn_regions_extremePoints (fun i => (hv i).1) z).mapsTo hσ
  have key : ∀ {X : ι → SignType} {g : ι} {w : E}, (∀ i, X i = 0 ↔ i = g) → X ≤ₛ σ →
      w ≠ signedSum v z σ → zonotopeCell v z X = segment ℝ (signedSum v z σ) w →
      w = signedSum v z σ - (2 * (σ g : ℝ)) • v g := by
    intro X g w h1 h2 hne h
    have h3 := eq_sub_of_segment_symmetric (c := z + ∑ i, (X i : ℝ) • v i) hne (by
      rw [← h]
      exact fun p hp => sub_mem_zonotopeCell hp)
    have h4 : ∑ i, (σ i : ℝ) • v i - ∑ i, (X i : ℝ) • v i = (σ g : ℝ) • v g := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single g (fun i _ hi => by
        rw [h2 i fun h => hi ((h1 i).1 h), sub_self]) fun h => absurd (Finset.mem_univ g) h,
        (h1 g).2 rfl, SignType.coe_zero, zero_smul, sub_zero]
    rw [h3, mul_smul, ← h4, signedSum]
    module
  ext w
  constructor
  · intro hw
    obtain ⟨X, hX, h1, h⟩ := isEdge_zonotope_iff.1 (isEdge_segment hw)
    obtain ⟨g, hg⟩ := existsUnique_zero_of_rk_eq_one hv h1
    have h2 := (signedSum_mem_zonotopeCell_iff hσ hX).1 (h ▸ left_mem_segment ℝ _ _)
    exact ⟨g, (isWall_evalForms_iff hv hσ).2 ⟨X, hX, hg, h2⟩, (key hg h2 hw.2.1 h.symm).symm⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨X, hX, h1, h2⟩ := (isWall_evalForms_iff hv hσ).1 hg
    obtain ⟨w, hw, h⟩ := exists_eq_segment hP hx
      (isEdge_zonotope_iff.2 ⟨X, hX, rk_zeros_eq_one (hv g).1 h1, rfl⟩)
      ((signedSum_mem_zonotopeCell_iff hσ hX).2 h2)
    dsimp only
    rw [← key h1 h2 hw.2.1 h]
    exact hw

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem two_mul_coe_ne_zero (hσ : σ ∈ regions (centralForms (evalForms v))) (i : ι) :
    2 * (σ i : ℝ) ≠ 0 := by
  have := ne_zero_of_mem_regions hσ i
  rcases SignType.trichotomy (σ i) with h | h | h
  · rw [h]
    norm_num
  · exact absurd h this
  · rw [h]
    norm_num

/-- The number of neighbors of a vertex is the number of walls of its region. -/
theorem ncard_neighbors_zonotope (hv : IsSimpleFamily ℝ v)
    (hσ : σ ∈ regions (centralForms (evalForms v))) :
    (neighbors (zonotopeCell v z 0) (signedSum v z σ)).ncard =
      {g | IsWall (evalForms v) σ g}.ncard := by
  rw [neighbors_zonotope_eq hv hσ]
  refine ncard_image_of_injective _ fun g h hgh => ?_
  have h1 : (2 * (σ g : ℝ)) • v g = (2 * (σ h : ℝ)) • v h := sub_right_injective hgh
  refine hv.eq_of_mem_span (Submodule.mem_span_singleton.2
    ⟨(2 * (σ g : ℝ))⁻¹ * (2 * (σ h : ℝ)), ?_⟩)
  rw [mul_smul, ← h1, inv_smul_smul₀ (two_mul_coe_ne_zero hσ g)]

/-- **Simple vertices and simplicial regions.** The vertex of a region of the arrangement is a
simple vertex of the zonotope if and only if the region is simplicial (G. M. Ziegler, *Lectures on
Polytopes*, p. 206). -/
theorem isSimpleVertex_zonotope_iff (hv : IsSimpleFamily ℝ v)
    (hσ : σ ∈ regions (centralForms (evalForms v))) :
    IsSimpleVertex (zonotopeCell v z 0) (signedSum v z σ) ↔
      IsSimplicialRegion (evalForms v) σ := by
  have hP := isPolytope_zonotopeCell v z 0
  have hx := (bijOn_regions_extremePoints (fun i => (hv i).1) z).mapsTo hσ
  have hv' := isSimpleFamily_evalForms_iff.2 hv
  rw [IsSimpleVertex, and_iff_right hx, ncard_neighbors_zonotope hv hσ, affineDim_zonotope,
    OrientedMatroid.rank_ofVectors]
  constructor
  · intro hcard
    have hcone : ∀ i, (-(2 * (σ i : ℝ))) • v i ∈ PointedCone.hull ℝ
        ((fun g => (-(2 * (σ g : ℝ))) • v g) '' {g | IsWall (evalForms v) σ g}) := by
      intro i
      classical
      have h1 : signedSum v z σ - (2 * (σ i : ℝ)) • v i ∈ zonotopeCell v z 0 := by
        refine ⟨fun j => if j = i then -(σ i : ℝ) else σ j, fun j => ?_,
          fun j hj => absurd rfl hj, ?_⟩
        · have h2 := coe_signType_mem (σ i)
          dsimp only
          split_ifs
          · constructor <;> linarith
          · exact coe_signType_mem _
        · have h2 : ∑ j, (σ j : ℝ) • v j - ∑ j, (if j = i then -(σ i : ℝ) else σ j) • v j =
              (2 * (σ i : ℝ)) • v i := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => by
              rw [ite_eq_right hj, sub_self]) fun h => absurd (Finset.mem_univ i) h,
              ite_eq_left rfl]
            module
          rw [← h2, signedSum]
          abel
      have h2 := sub_mem_hull_neighbors hP hx h1
      rw [neighbors_zonotope_eq hv hσ, image_image] at h2
      simpa only [sub_sub_cancel_left, ← neg_smul] using h2
    refine ⟨hσ, {g | IsWall (evalForms v) σ g}, linearIndepOn_evalForms_iff.2 ?_, fun φ hφ i => ?_⟩
    · have := Fintype.ofFinite {g | IsWall (evalForms v) σ g}
      refine linearIndependent_iff_card_eq_finrank_span.2 ?_
      rw [← toFinset_card, ← ncard_eq_toFinset_card', hcard, Set.finrank]
      have hle : PointedCone.hull ℝ
          ((fun g => (-(2 * (σ g : ℝ))) • v g) '' {g | IsWall (evalForms v) σ g}) ≤
          (Submodule.span ℝ (range fun g : {g | IsWall (evalForms v) σ g} => v g)).restrictScalars
            {c : ℝ // 0 ≤ c} := Submodule.span_le.2 (by
        rintro _ ⟨g, hg, rfl⟩
        have h1 : v g ∈ Submodule.span ℝ (range fun g : {g | IsWall (evalForms v) σ g} => v g) :=
          Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
        exact Submodule.smul_mem _ (-(2 * (σ g : ℝ))) h1)
      suffices h : Submodule.span ℝ (range v) =
          Submodule.span ℝ (range fun g : {g | IsWall (evalForms v) σ g} => v g) by rw [h]
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨i, rfl⟩
        have h1 := hle (hcone i)
        exact (Submodule.smul_mem_iff _ (neg_ne_zero.2 (two_mul_coe_ne_zero hσ i))).1 h1
      · rintro _ ⟨g, rfl⟩
        exact ⟨g, rfl⟩
    · have h1 : ∀ y ∈ PointedCone.hull ℝ
          ((fun g => (-(2 * (σ g : ℝ))) • v g) '' {g | IsWall (evalForms v) σ g}),
          y = 0 ∨ φ y < 0 := by
        intro y hy
        refine Submodule.span_induction ?_ (Or.inl rfl) ?_ ?_ hy
        · rintro _ ⟨g, hg, rfl⟩
          right
          have h2 : SignType.sign (φ (v g)) = σ g := hφ g hg
          have h3 := ne_zero_of_mem_regions hσ g
          dsimp only
          rw [map_smul, smul_eq_mul, ← h2]
          rw [← h2] at h3
          rcases lt_or_gt_of_ne fun h => h3 (sign_eq_zero_iff.2 h) with h | h
          · rw [sign_neg h, SignType.coe_neg_one]
            linarith
          · rw [sign_pos h, SignType.coe_one]
            linarith
        · rintro a b _ _ (rfl | ha) hb
          · rwa [zero_add]
          · rcases hb with rfl | hb
            · rw [add_zero]
              exact Or.inr ha
            · exact Or.inr (by rw [map_add]; exact add_neg ha hb)
        · rintro ⟨c, hc⟩ a _ (rfl | ha)
          · exact Or.inl (smul_zero _)
          · rcases (show (0 : ℝ) ≤ c from hc).eq_or_lt with rfl | hc'
            · exact Or.inl (zero_smul ℝ a)
            · right
              change φ (c • a) < 0
              rw [map_smul, smul_eq_mul]
              exact mul_neg_of_pos_of_neg hc' ha
      have h2 := (h1 _ (hcone i)).resolve_left
        (smul_ne_zero (neg_ne_zero.2 (two_mul_coe_ne_zero hσ i)) (hv i).1)
      rw [map_smul, smul_eq_mul] at h2
      have h3 := ne_zero_of_mem_regions hσ i
      rw [evalForms_apply]
      rcases SignType.trichotomy (σ i) with h | h | h
      · rw [h, SignType.coe_neg_one] at h2
        rw [h, sign_neg (by linarith)]
      · exact absurd h h3
      · rw [h, SignType.coe_one] at h2
        rw [h, sign_pos (by linarith)]
  · rintro ⟨-, J, hJ, h⟩
    rw [← ncard_eq_finrank_of_isSimplicialRegion hσ hJ h]
    congr 1
    ext g
    exact (mem_iff_isWall hv' hσ hJ h).symm

/-- **A zonotope is simple if and only if the arrangement is simplicial** (G. M. Ziegler, *Lectures
on Polytopes*, p. 206). -/
theorem isSimple_zonotope_iff (hv : IsSimpleFamily ℝ v) (z : E) :
    IsSimple (zonotopeCell v z 0) ↔ IsSimplicial (evalForms v) := by
  have hbij := bijOn_regions_extremePoints (fun i => (hv i).1) z
  rw [isSimple_iff_isSimpleVertex, isSimplicial_iff]
  constructor
  · exact fun h σ hσ => (isSimpleVertex_zonotope_iff hv hσ).1 (h _ (hbij.mapsTo hσ))
  · intro h x hx
    obtain ⟨σ, hσ, rfl⟩ := hbij.surjOn hx
    exact (isSimpleVertex_zonotope_iff hv hσ).2 (h σ hσ)

/-! ### Numbers of simple vertices -/

/-- The number of simple vertices with a property is the number of simplicial regions with the
corresponding property. -/
private theorem ncard_simple_eq (hv : IsSimpleFamily ℝ v) (z : E) {p : E → Prop}
    {q : (ι → SignType) → Prop}
    (h : ∀ σ ∈ regions (centralForms (evalForms v)), p (signedSum v z σ) ↔ q σ) :
    {x | IsSimpleVertex (zonotopeCell v z 0) x ∧ p x}.ncard =
      {σ | IsSimplicialRegion (evalForms v) σ ∧ q σ}.ncard := by
  have hbij := bijOn_regions_extremePoints (fun i => (hv i).1) z
  have h1 : {x | IsSimpleVertex (zonotopeCell v z 0) x ∧ p x} =
      signedSum v z '' {σ | IsSimplicialRegion (evalForms v) σ ∧ q σ} := by
    ext x
    constructor
    · rintro ⟨hx, hp⟩
      obtain ⟨σ, hσ, rfl⟩ := hbij.surjOn hx.1
      exact ⟨σ, ⟨(isSimpleVertex_zonotope_iff hv hσ).1 hx, (h σ hσ).1 hp⟩, rfl⟩
    · rintro ⟨σ, ⟨hσ, hq⟩, rfl⟩
      exact ⟨(isSimpleVertex_zonotope_iff hv hσ.1).2 hσ, (h σ hσ.1).2 hq⟩
  have h2 : {σ | IsSimplicialRegion (evalForms v) σ ∧ q σ} ⊆
      regions (centralForms (evalForms v)) := fun σ hσ => hσ.1.1
  rw [h1, (hbij.injOn.mono h2).ncard_image]

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- The forms on the dual space of `E` are restrictions of the forms on the dual space of the span
of the vectors. -/
private theorem evalForms_eq_comp (v : ι → E) :
    evalForms v = fun i => evalForms (fun j => (⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩ :
      Submodule.span ℝ (range v))) i ∘ₗ (Submodule.span ℝ (range v)).dualRestrict := rfl

omit [FiniteDimensional ℝ E] in
private theorem span_facts (hv : IsSimpleFamily ℝ v) (z : E) :
    ∃ l : ι → Dual ℝ (Submodule.span ℝ (range v)) →ₗ[ℝ] ℝ,
      IsSimpleFamily ℝ l ∧ HasTrivialKernel l ∧
      finrank ℝ (Dual ℝ (Submodule.span ℝ (range v))) = affineDim (zonotopeCell v z 0) ∧
      (∀ g, v g ∈ Submodule.span ℝ (v '' {i | i ≠ g}) →
        ∀ x, (∀ i, i ≠ g → l i x = 0) → x = 0) ∧
      (∀ σ, IsSimplicialRegion (evalForms v) σ ↔ IsSimplicialRegion l σ) ∧
      ∀ σ g, IsWall (evalForms v) σ g ↔ IsWall l σ g := by
  have hP : Function.Surjective (Submodule.span ℝ (range v)).dualRestrict :=
    Subspace.dualRestrict_surjective
  have hker : ∀ A : Set ι, Submodule.span ℝ (range v) ≤ Submodule.span ℝ (v '' A) →
      ∀ x : Dual ℝ (Submodule.span ℝ (range v)),
        (∀ i ∈ A, x ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ = 0) → x = 0 := by
    intro A hA x hx
    obtain ⟨φ, rfl⟩ := hP x
    refine LinearMap.ext fun y => ?_
    have h1 : Submodule.span ℝ (v '' A) ≤ LinearMap.ker φ := Submodule.span_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      exact hx i hi)
    exact h1 (hA y.2)
  refine ⟨evalForms fun j => ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isSimpleFamily_evalForms_iff.2 fun i => ⟨fun h => (hv i).1 (congrArg Subtype.val h),
      fun j hj h => (hv i).2 j hj ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    exact Submodule.mem_span_singleton.2 ⟨a, congrArg Subtype.val ha⟩
  · exact fun x hx => hker univ (by rw [image_univ]) x fun i _ => hx i
  · rw [Subspace.dual_finrank_eq, affineDim_zonotope, OrientedMatroid.rank_ofVectors]
  · refine fun g hg x hx => hker {i | i ≠ g} (Submodule.span_le.2 ?_) x hx
    rintro _ ⟨i, rfl⟩
    rcases eq_or_ne i g with rfl | hi
    · exact hg
    · exact Submodule.subset_span ⟨i, hi, rfl⟩
  · intro σ
    rw [evalForms_eq_comp v]
    exact isSimplicialRegion_comp_iff hP
  · intro σ g
    rw [evalForms_eq_comp v]
    exact isWall_comp_iff hP

/-- **The number of simple vertices of a zonotope**: a zonotope with `n` zones has at least `2 * n`
simple vertices (G. M. Ziegler, *Lectures on Polytopes*, Theorem 7.20). -/
theorem two_mul_card_le_ncard_isSimpleVertex (hv : IsSimpleFamily ℝ v) (z : E) :
    2 * Fintype.card ι ≤ {x | IsSimpleVertex (zonotopeCell v z 0) x}.ncard := by
  obtain ⟨l, h1, h2, -, -, h5, -⟩ := span_facts hv z
  have h := ncard_simple_eq hv z (p := fun _ => True) (q := fun _ => True) fun _ _ => Iff.rfl
  simp only [and_true, h5] at h
  rw [h]
  exact two_mul_card_le_ncard_isSimplicialRegion h1 h2

/-- **Simple vertices on the edges of a zone**: at least `2 * d` simple vertices of a zonotope of
dimension `d` lie on an edge that belongs to the zone of `v g` (G. M. Ziegler, *Lectures on
Polytopes*, Theorem 7.20). -/
theorem two_mul_affineDim_le_ncard_isSimpleVertex (hv : IsSimpleFamily ℝ v) (z : E) (g : ι) :
    2 * affineDim (zonotopeCell v z 0) ≤ {x | IsSimpleVertex (zonotopeCell v z 0) x ∧
      ∃ F, IsEdge (zonotopeCell v z 0) F ∧ IsInZone v g F ∧ x ∈ F}.ncard := by
  obtain ⟨l, h1, h2, h3, -, h5, h6⟩ := span_facts hv z
  rw [ncard_simple_eq hv z fun σ hσ => exists_isEdge_isInZone_iff (g := g) hv hσ, ← h3]
  simp only [h5, h6]
  exact two_mul_finrank_le_ncard_isWall h2 (fun i => (h1 i).1) g

/-- **Simple vertices off the edges of a zone**: if `v g` lies in the span of the other vectors,
then at least `2 * (n - d)` simple vertices of a zonotope of dimension `d` with `n` zones lie on no
edge that belongs to the zone of `v g` (G. M. Ziegler, *Lectures on Polytopes*, Theorem 7.20). -/
theorem two_mul_sub_le_ncard_isSimpleVertex (hv : IsSimpleFamily ℝ v) (z : E) {g : ι}
    (hg : v g ∈ Submodule.span ℝ (v '' {i | i ≠ g})) :
    2 * (Fintype.card ι - affineDim (zonotopeCell v z 0)) ≤
      {x | IsSimpleVertex (zonotopeCell v z 0) x ∧
        ¬∃ F, IsEdge (zonotopeCell v z 0) F ∧ IsInZone v g F ∧ x ∈ F}.ncard := by
  obtain ⟨l, h1, -, h3, h4, h5, h6⟩ := span_facts hv z
  rw [ncard_simple_eq hv z fun σ hσ => not_congr (exists_isEdge_isInZone_iff (g := g) hv hσ), ← h3]
  simp only [h5, h6]
  exact two_mul_sub_le_ncard_not_isWall h1 (h4 g hg)

/-- If `v g` does not lie in the span of the other vectors, then every vertex lies on an edge of the
zone of `v g`. So the assumption of `two_mul_sub_le_ncard_isSimpleVertex` is needed as soon as there
are more zones than the dimension. -/
theorem exists_isEdge_isInZone_of_notMem_span (hv : IsSimpleFamily ℝ v) {g : ι}
    (hg : v g ∉ Submodule.span ℝ (v '' {i | i ≠ g})) {x : E}
    (hx : x ∈ (zonotopeCell v z 0).extremePoints ℝ) :
    ∃ F, IsEdge (zonotopeCell v z 0) F ∧ IsInZone v g F ∧ x ∈ F := by
  obtain ⟨σ, hσ, rfl⟩ := (bijOn_regions_extremePoints (fun i => (hv i).1) z).surjOn hx
  rw [exists_isEdge_isInZone_iff hv hσ]
  obtain ⟨φ, -, rfl⟩ := hσ
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hg
  refine ⟨φ - (φ (v g) / f (v g)) • f, ?_, fun i hi => ?_⟩
  · change φ (v g) - φ (v g) / f (v g) * f (v g) = 0
    rw [div_mul_cancel₀ _ hf, sub_self]
  · have h1 : i ≠ g := by
      rintro rfl
      exact hi (Submodule.mem_span_singleton_self _)
    have h2 : f (v i) = 0 := hf' (Submodule.subset_span ⟨i, h1, rfl⟩)
    change SignType.sign (φ (v i) - φ (v g) / f (v g) * f (v i)) = SignType.sign (φ (v i))
    rw [h2, mul_zero, sub_zero]

end Vertices

end TopComb.Polytopes
