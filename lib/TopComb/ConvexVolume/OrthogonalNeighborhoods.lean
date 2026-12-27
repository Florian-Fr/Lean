module

public import TopComb.ConvexVolume.BallAsymptotics
public import Mathlib.Geometry.Euclidean.Volume.Def
import TopComb.ConvexVolume.SimplexGradients
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Orthogonal neighbourhoods of simplices

The orthogonal `ρ`-neighbourhood of a set `F` in a Euclidean space consists of the points `x` with a
point `y ∈ F` such that `x - y` is orthogonal to `F` and `‖x - y‖ ≤ ρ`. For a `j`-dimensional
simplex in an `n`-dimensional space it is the product of the simplex and an `(n - j)`-dimensional
ball.

## Main results

* `TopComb.orthogonalNeighborhood`: the definition.
* `TopComb.mem_orthogonalNeighborhood_convexHull`: for a convex hull it suffices to test the
  orthogonality on the points that span it.
* `TopComb.volume_real_orthogonalNeighborhood_simplex`: the volume for a simplex.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, p. 318
-/

@[expose] public section

open Module Set Metric Affine MeasureTheory
open scoped RealInnerProductSpace
open TopComb.FinslerVolume

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **orthogonal `ρ`-neighbourhood** of a set `F`: all points `x` for which there is a point
`y ∈ F` such that the segment `xy` is orthogonal to `F` and has length at most `ρ`. -/
def orthogonalNeighborhood (F : Set E) (ρ : ℝ) : Set E :=
  {x | ∃ y ∈ F, (∀ a ∈ F, ∀ b ∈ F, ⟪x - y, a - b⟫ = 0) ∧ ‖x - y‖ ≤ ρ}

/-- Membership in the orthogonal neighbourhood. -/
theorem mem_orthogonalNeighborhood {F : Set E} {ρ : ℝ} {x : E} : x ∈ orthogonalNeighborhood F ρ ↔
    ∃ y ∈ F, (∀ a ∈ F, ∀ b ∈ F, ⟪x - y, a - b⟫ = 0) ∧ ‖x - y‖ ≤ ρ := .rfl

/-- The set lies in its orthogonal neighbourhoods. -/
theorem subset_orthogonalNeighborhood (F : Set E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    F ⊆ orthogonalNeighborhood F ρ :=
  fun x hx ↦ ⟨x, hx, by simp, by simpa using hρ⟩

/-- The orthogonal neighbourhood grows with the radius. -/
theorem orthogonalNeighborhood_mono (F : Set E) {ρ σ : ℝ} (h : ρ ≤ σ) :
    orthogonalNeighborhood F ρ ⊆ orthogonalNeighborhood F σ :=
  fun _ ⟨y, hy, h1, h2⟩ ↦ ⟨y, hy, h1, h2.trans h⟩

/-- The orthogonal neighbourhoods of a bounded set are bounded. -/
theorem isBounded_orthogonalNeighborhood {F : Set E} (hF : Bornology.IsBounded F) (ρ : ℝ) :
    Bornology.IsBounded (orthogonalNeighborhood F ρ) := by
  refine hF.cthickening.subset (t := cthickening ρ F) ?_
  rintro x ⟨y, hy, -, h⟩
  exact mem_cthickening_of_dist_le x y ρ F hy (by rwa [dist_eq_norm])

/-- A vector is orthogonal to a convex hull if it is orthogonal to the differences of the points
that span it. -/
theorem forall_inner_sub_convexHull_eq_zero {V : Set E} {z : E}
    (h : ∀ a ∈ V, ∀ b ∈ V, ⟪z, a - b⟫ = 0) :
    ∀ a ∈ convexHull ℝ V, ∀ b ∈ convexHull ℝ V, ⟪z, a - b⟫ = 0 := by
  intro a ha b hb
  have h1 (d : ℝ) : Convex ℝ {x : E | ⟪z, x⟫ = d} :=
    convex_hyperplane (f := fun x ↦ ⟪z, x⟫) (innerₗ E z).isLinear d
  obtain ⟨v, hv⟩ := convexHull_nonempty_iff.1 ⟨a, ha⟩
  have h2 : convexHull ℝ V ⊆ {x : E | ⟪z, x⟫ = ⟪z, v⟫} :=
    convexHull_min (fun w hw ↦ sub_eq_zero.1 (by rw [← inner_sub_right]; exact h w hw v hv)) (h1 _)
  rw [inner_sub_right, h2 ha, h2 hb, sub_self]

/-- The orthogonal neighbourhood of a convex hull in terms of the points that span it. -/
theorem mem_orthogonalNeighborhood_convexHull {V : Set E} {ρ : ℝ} {x : E} :
    x ∈ orthogonalNeighborhood (convexHull ℝ V) ρ ↔
      ∃ y ∈ convexHull ℝ V, (∀ a ∈ V, ∀ b ∈ V, ⟪x - y, a - b⟫ = 0) ∧ ‖x - y‖ ≤ ρ := by
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h a ha b hb ↦ h a (subset_convexHull ℝ _ ha) b (subset_convexHull ℝ _ hb),
    forall_inner_sub_convexHull_eq_zero⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The volume of the orthogonal neighbourhood of a simplex.** The orthogonal `ρ`-neighbourhood of
a `j`-dimensional simplex `F` in an `n`-dimensional space is the product of `F` and an
`(n - j)`-dimensional ball of radius `ρ`, hence its volume is `vol F * (ρ ^ (n - j) * κ)`, where `κ`
is the volume of the `(n - j)`-dimensional unit ball. -/
theorem volume_real_orthogonalNeighborhood_simplex {j : ℕ} (s : Simplex ℝ E j) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : volume.real (orthogonalNeighborhood s.closedInterior ρ) =
      s.volume * (ρ ^ (finrank ℝ E - j) * euclideanBallVolume (finrank ℝ E - j)) := by
  obtain ⟨b, f, hf⟩ := exists_affineBasis_comp_eq (Fintype.card_fin _) s.independent
  let s' : Simplex ℝ (EuclideanSpace ℝ (Fin j)) j := ⟨b, b.ind⟩
  have hs : s = s'.map f.toAffineMap f.injective := by
    ext i
    exact congrFun hf i
  set L := f.linearIsometry with hL
  set W := LinearMap.range L.toLinearMap with hW
  have hfs (u w) : f u - f w = L (u - w) := (f.map_vsub u w).symm
  have hj : finrank ℝ W = j := by
    rw [hW, LinearMap.finrank_range_of_inj L.injective, finrank_euclideanSpace, Fintype.card_fin]
  have hWo : finrank ℝ Wᗮ = finrank ℝ E - j := by
    have := W.finrank_add_finrank_orthogonal
    omega
  have hjn : j ≤ finrank ℝ E := hj ▸ W.finrank_le
  have hort (a : EuclideanSpace ℝ (Fin j)) (w : Wᗮ) : ⟪L a, (w : E)⟫ = 0 :=
    (Submodule.mem_orthogonal W _).1 w.2 _ ⟨a, rfl⟩
  let Ψ₀ : WithLp 2 (EuclideanSpace ℝ (Fin j) × Wᗮ) →ₗᵢ[ℝ] E :=
    { toLinearMap := (L.toLinearMap.coprod Wᗮ.subtype) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin j) × Wᗮ)).toLinearMap
      norm_map' := fun p ↦ by
        rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖L p.fst + (p.snd : E)‖ ^ 2 = _
        rw [norm_add_sq_real, hort, mul_zero, add_zero, L.norm_map, Submodule.norm_coe] }
  let Ψ : WithLp 2 (EuclideanSpace ℝ (Fin j) × Wᗮ) ≃ₗᵢ[ℝ] E :=
    Ψ₀.toLinearIsometryEquiv (by
      rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin j) × Wᗮ)).finrank_eq, finrank_prod, hWo,
        finrank_euclideanSpace, Fintype.card_fin]
      omega)
  have hΨ (p) : Ψ p = L p.fst + (p.snd : E) := rfl
  have hset : orthogonalNeighborhood s.closedInterior ρ = (fun x ↦ x + f 0) ''
      (Ψ '' (WithLp.ofLp ⁻¹' (s'.closedInterior ×ˢ closedBall (0 : Wᗮ) ρ))) := by
    have hrange : s.closedInterior = f '' s'.closedInterior := by
      rw [← s.convexHull_eq_closedInterior, ← s'.convexHull_eq_closedInterior,
        ← f.coe_toAffineMap, f.toAffineMap.image_convexHull, ← range_comp, hs]
      rfl
    have hspan : vectorSpan ℝ (range b) = ⊤ := by
      rw [← direction_affineSpan, b.tot, AffineSubspace.direction_top]
    ext x
    constructor
    · rintro ⟨y, hy, h1, h2⟩
      rw [hrange] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      have hx : x - f a ∈ Wᗮ := by
        rw [Submodule.mem_orthogonal']
        rintro _ ⟨u, rfl⟩
        have hu : u ∈ vectorSpan ℝ (range b) := hspan ▸ Submodule.mem_top
        rw [vectorSpan_def] at hu
        change ⟪x - f a, L u⟫ = 0
        induction hu using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩ := hu
          have h3 (k) : f (b k) ∈ s.closedInterior := by
            rw [← s.convexHull_eq_closedInterior, ← Function.comp_apply (f := f), ← hf]
            exact subset_convexHull ℝ _ (mem_range_self k)
          change ⟪x - f a, L (b k - b l)⟫ = 0
          rw [← hfs]
          exact h1 _ (h3 k) _ (h3 l)
        | zero => rw [map_zero, inner_zero_right]
        | add u w _ _ hu hw => rw [map_add, inner_add_right, hu, hw, add_zero]
        | smul c u _ hu => rw [map_smul, real_inner_smul_right, hu, mul_zero]
      refine ⟨_, ⟨WithLp.toLp 2 (a, ⟨x - f a, hx⟩), ⟨ha, by simpa using h2⟩, rfl⟩, ?_⟩
      have h3 := hfs a 0
      rw [sub_zero] at h3
      change L a + (x - f a) + f 0 = x
      rw [← h3]
      abel
    · rintro ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
      have h3 := hfs p.fst 0
      rw [sub_zero] at h3
      have h4 : Ψ p + f 0 - f p.fst = (p.snd : E) := by
        rw [hΨ, ← h3]
        abel
      refine ⟨f p.fst, hrange ▸ mem_image_of_mem f hp1, ?_, ?_⟩
      · rw [hrange]
        rintro _ ⟨u, _, rfl⟩ _ ⟨w, _, rfl⟩
        rw [h4, hfs, real_inner_comm]
        exact hort _ _
      · rw [h4]
        simpa using hp2
  have hcpt : IsCompact (s'.closedInterior ×ˢ closedBall (0 : Wᗮ) ρ) := by
    rw [← s'.convexHull_eq_closedInterior]
    exact ((finite_range _).isCompact_convexHull ℝ).prod (isCompact_closedBall _ _)
  have hball : volume.real (closedBall (0 : Wᗮ) ρ) =
      ρ ^ (finrank ℝ E - j) * euclideanBallVolume (finrank ℝ E - j) := by
    rw [Measure.addHaar_real_closedBall' _ _ hρ, volume_real_closedBall_eq_euclideanBallVolume, hWo]
  have hm : MeasurableSet ((WithLp.ofLp : WithLp 2 (EuclideanSpace ℝ (Fin j) × Wᗮ) → _) ⁻¹'
      (s'.closedInterior ×ˢ closedBall (0 : Wᗮ) ρ)) :=
    (WithLp.volume_preserving_ofLp _ _).measurable hcpt.measurableSet
  rw [measureReal_def, hset, image_add_right, measure_preimage_add_right,
    Ψ.image_eq_preimage_symm, Ψ.symm.measurePreserving.measure_preimage hm.nullMeasurableSet,
    (WithLp.volume_preserving_ofLp _ _).measure_preimage hcpt.measurableSet.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, hball, ← s'.volume_eq_volume_real_closedInterior (by simp), hs,
    s'.volume_map]

end TopComb
