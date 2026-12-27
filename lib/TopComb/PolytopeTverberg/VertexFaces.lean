module

public import TopComb.Polytopes.Graph

/-!
# Disjoint faces of polytopes and their vertices

Two faces of a polytope are disjoint if and only if they have no common vertex
(`disjoint_iff_of_isFace`). In particular, if the convex hulls of two disjoint sets of vertices are
faces, then these faces are disjoint (`disjoint_convexHull_of_isFace`). The points at which a linear
functional attains its maximum on a finite family span a face of its convex hull
(`isFace_convexHull_image`).
-/

@[expose] public section

open Set

namespace TopComb.PolytopeTverberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G S T : Set E} {x : E}

/-- A vertex of `P` in the convex hull of a subset `S` of `P` belongs to `S`. -/
theorem mem_of_mem_convexHull (hx : x ∈ P.extremePoints ℝ) (hP : Convex ℝ P) (hS : S ⊆ P)
    (h : x ∈ convexHull ℝ S) : x ∈ S :=
  extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset (convexHull_min hS hP) ⟨h, hx⟩)

/-- Two faces of a polytope without a common vertex are disjoint. -/
theorem disjoint_of_isFace (hP : Convex.IsPolytope P) (hF : Convex.IsFace P F)
    (hG : Convex.IsFace P G) (h : ∀ x ∈ P.extremePoints ℝ, x ∈ F → x ∉ G) : Disjoint F G := by
  have hFG := hF.inter hG
  have he : (F ∩ G).extremePoints ℝ = ∅ := by
    rw [Convex.IsFace.extremePoints_eq hFG]
    exact eq_empty_of_forall_notMem fun x hx => h x hx.1 hx.2.1 hx.2.2
  rw [Set.disjoint_iff_inter_eq_empty, (hP.of_isFace hFG).convexHull_extremePoints, he,
    convexHull_empty]

/-- Two faces of a polytope are disjoint if and only if they have no common vertex. -/
theorem disjoint_iff_of_isFace (hP : Convex.IsPolytope P) (hF : Convex.IsFace P F)
    (hG : Convex.IsFace P G) : Disjoint F G ↔ ∀ x ∈ P.extremePoints ℝ, x ∈ F → x ∉ G :=
  ⟨fun h _ _ hF hG => Set.disjoint_left.mp h hF hG, disjoint_of_isFace hP hF hG⟩

/-- If the convex hulls of two disjoint sets of vertices are faces, then they are disjoint. -/
theorem disjoint_convexHull_of_isFace (hP : Convex.IsPolytope P) (hS : S ⊆ P.extremePoints ℝ)
    (hT : T ⊆ P.extremePoints ℝ) (hFS : Convex.IsFace P (convexHull ℝ S))
    (hFT : Convex.IsFace P (convexHull ℝ T)) (h : Disjoint S T) :
    Disjoint (convexHull ℝ S) (convexHull ℝ T) :=
  disjoint_of_isFace hP hFS hFT fun _ hx hxS hxT => Set.disjoint_left.mp h
    (mem_of_mem_convexHull hx hP.convex (hS.trans extremePoints_subset) hxS)
    (mem_of_mem_convexHull hx hP.convex (hT.trans extremePoints_subset) hxT)

/-- If a linear functional `ℓ` has the maximum `c` on the points `p v`, and it is attained exactly
at the points `p v` with `v ∈ σ`, then these points span a face of the convex hull of all points. -/
theorem isFace_convexHull_image {ι : Type*} [Finite ι] {p : ι → E} {σ : Set ι} (hne : σ.Nonempty)
    (ℓ : StrongDual ℝ E) {c : ℝ} (hle : ∀ v, ℓ (p v) ≤ c) (heq : ∀ v, ℓ (p v) = c ↔ v ∈ σ) :
    Convex.IsFace (convexHull ℝ (range p)) (convexHull ℝ (p '' σ)) := by
  set P := convexHull ℝ (range p) with hPdef
  have hP : Convex.IsPolytope P := ⟨(finite_range p).toFinset, by rw [Finite.coe_toFinset]⟩
  have hmax : ∀ x ∈ P, ℓ x ≤ c :=
    convexHull_min (by rintro _ ⟨v, rfl⟩; exact hle v)
      (convex_halfSpace_le (𝕜 := ℝ) ℓ.toLinearMap.isLinear c)
  obtain ⟨v₀, hv₀⟩ := hne
  have hF : Convex.IsFace P {x ∈ P | ℓ x = c} := fun _ => ⟨ℓ, by
    ext x
    refine ⟨fun hx => ⟨hx.1, fun y hy => (hmax y hy).trans_eq hx.2.symm⟩, fun hx => ⟨hx.1, ?_⟩⟩
    refine le_antisymm (hmax x hx.1) ?_
    rw [← (heq v₀).mpr hv₀]
    exact hx.2 _ (subset_convexHull ℝ _ ⟨v₀, rfl⟩)⟩
  suffices h : {x ∈ P | ℓ x = c} = convexHull ℝ (p '' σ) from h ▸ hF
  refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rw [Convex.IsFace.eq_convexHull_extremePoints hP hF]
    refine convexHull_mono ?_
    rintro x ⟨hx, -, hxc⟩
    obtain ⟨v, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨v, (heq v).mp hxc, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨v, rfl⟩, (heq v).mpr hv⟩
  · exact hP.convex.inter (convex_hyperplane ℓ.toLinearMap.isLinear c)

end TopComb.PolytopeTverberg
