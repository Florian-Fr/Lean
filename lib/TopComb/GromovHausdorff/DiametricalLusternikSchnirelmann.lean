module

public import TopComb.GromovHausdorff.BorsukNumber
public import TopComb.MetricConvergence.ScaledSpace
public import TopComb.MetricGluing.IntrinsicSpace
public import TopComb.Rips.Critical.GeoSphere
import TopComb.BorsukUlam
import TopComb.MetricConvergence.GromovHausdorffDistance
import TopComb.MetricCurves.SphereMetric

/-!
# Gromov–Hausdorff distances to spheres and to diametrical Lusternik–Schnirelmann spaces

A bounded metric space `Y` is a *diametrical `n`-space of Lusternik and Schnirelmann* if every cover
of `Y` by at most `n` closed sets has a member that contains two points at distance `diam Y`. The
Borsuk number of such a space is greater than `n`, and therefore `2 d_GH(X, Y) = diam Y` for every
finite metric space `X` with at most `n` points and `diam X ≤ diam Y`.

* `TopComb.IsDiametricalLS n Y`: the definition.
* `TopComb.IsDiametricalLS.lt_borsukCardinal`: the Borsuk number is greater than `n`.
* `TopComb.IsDiametricalLS.two_mul_correspondenceEGHDist_eq_diam`: the distance to finite spaces.
* `TopComb.isDiametricalLS_add_one_of_borsukUlam`: a space with a map `A : Y → Y` that moves every
  point to a point at distance `diam Y`, such that every continuous map `f : Y → ℝⁿ` has a point
  with `f (A x) = f x`, is a diametrical `(n + 1)`-space, hence also a diametrical `n`-space.
* `TopComb.correspondenceEGHDist_scaledSpace_geoSphere`, `TopComb.ghDist_scaledSpace_geoSphere`:
  `d_GH(X, Sⁿ(R)) = π R / 2` for finite metric spaces `X` with at most `n + 1` points and
  `diam X ≤ π R`, where `Sⁿ(R)` is the sphere of radius `R` with the intrinsic metric.
* `TopComb.exists_isometryEquiv_intrinsicSpace_sphere`: for `n ≥ 1` the space
  `ScaledSpace R (GeoSphere n)`, whose distance is `R` times the angle, is the sphere of radius `R`
  in `ℝⁿ⁺¹` with the infimum of the lengths of curves as distance.

## References

* A. O. Ivanov, A. A. Tuzhilin, *Calculating Gromov-Hausdorff Distance by means of Borsuk Number*,
  arXiv:2203.04030.
* P. Bacon, *Equivalent formulations of the Borsuk–Ulam theorem*, Canad. J. Math. 18 (1966),
  492–502.
-/

@[expose] public section

open Metric Set Cardinal ENNReal
open TopComb.MetricConvergence TopComb.Rips TopComb.Examples TopComb.MetricGluing
open scoped Real

namespace TopComb

universe u v

section DiametricalLS

/-- A metric space `Y` is a **diametrical `n`-space of Lusternik and Schnirelmann** (a
`dLS_n`-space) if every cover of `Y` by at most `n` closed sets has a member that contains two
points at distance `diam Y` (arXiv:2203.04030, Section 4). -/
def IsDiametricalLS (n : ℕ) (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ 𝒞 : Finset (Set Y), 𝒞.card ≤ n → (∀ C ∈ 𝒞, IsClosed C) → ⋃₀ (𝒞 : Set (Set Y)) = Set.univ →
    ∃ C ∈ 𝒞, ∃ x ∈ C, ∃ x' ∈ C, dist x x' = diam (univ : Set Y)

variable {Y : Type v} [MetricSpace Y] {n : ℕ}

theorem IsDiametricalLS.mono {k : ℕ} (h : IsDiametricalLS n Y) (hk : k ≤ n) :
    IsDiametricalLS k Y :=
  fun 𝒞 h𝒞 ↦ h 𝒞 (h𝒞.trans hk)

/-- A diametrical Lusternik–Schnirelmann space is not empty. -/
theorem IsDiametricalLS.nonempty (h : IsDiametricalLS n Y) : Nonempty Y := by
  by_contra hY
  rw [not_nonempty_iff] at hY
  obtain ⟨C, hC, -⟩ := h ∅ (Nat.zero_le n) (by simp) (Subsingleton.elim _ _)
  simp at hC

/-- **The Borsuk number of a diametrical `n`-space of Lusternik and Schnirelmann is greater than
`n`** (arXiv:2203.04030, Section 4), for spaces with at least two points: the closures of the parts
of a partition have the same diameters as the parts. -/
theorem IsDiametricalLS.lt_borsukCardinal [BoundedSpace Y] [Nontrivial Y]
    (h : IsDiametricalLS n Y) : n < borsukCardinal Y := by
  classical
  by_contra! hle
  rw [← isPartitionedIntoSmaller_univ_iff] at hle
  obtain ⟨P, hP, -, hd⟩ := hle
  obtain ⟨C, hC, x, hx, x', hx', hxx'⟩ := h (Finset.univ.image fun i ↦ closure (P i))
    (Finset.card_image_le.trans_eq (by simp)) (by simp) (by
      refine univ_subset_iff.1 (hP.ge.trans (iUnion_subset fun i ↦ ?_))
      exact subset_closure.trans (subset_sUnion_of_mem (by simp)))
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hC
  have h1 := dist_le_diam_of_mem (Bornology.IsBounded.all _) hx hx'
  rw [diam_closure, hxx'] at h1
  exact h1.not_gt (hd i)

/-- **The distance of a finite metric space to a diametrical Lusternik–Schnirelmann space**
(arXiv:2203.04030, Corollary 4.4): if `Y` is a bounded `dLS_n`-space and `X` is a finite metric
space with at most `n` points and `diam X ≤ diam Y`, then `2 d_GH(X, Y) = diam Y`. -/
theorem IsDiametricalLS.two_mul_correspondenceEGHDist_eq_diam [BoundedSpace Y]
    (h : IsDiametricalLS n Y) {X : Type u} [MetricSpace X] [Finite X] [Nonempty X]
    (hX : Nat.card X ≤ n) (hdiam : diam (univ : Set X) ≤ diam (univ : Set Y)) :
    2 * correspondenceEGHDist X Y = ENNReal.ofReal (diam (univ : Set Y)) := by
  have := h.nonempty
  have : BoundedSpace X := ⟨(finite_univ (α := X)).isBounded⟩
  rcases subsingleton_or_nontrivial Y with hY | hY
  · have h1 := two_mul_correspondenceEGHDist_le_diam hdiam
    rw [diam_subsingleton subsingleton_univ, ENNReal.ofReal_zero] at h1 ⊢
    exact nonpos_iff_eq_zero.1 h1
  · refine two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal ?_ hdiam
    have h1 := lift_lt.{v, u}.2 h.lt_borsukCardinal
    rw [lift_natCast] at h1
    refine lt_of_le_of_lt ?_ h1
    rw [← Nat.cast_card, lift_natCast]
    exact_mod_cast hX

/-- **Diametrical involutions with the Borsuk–Ulam property** (arXiv:2203.04030, Section 4, after
P. Bacon). Let `A : Y → Y` be a map with `dist x (A x) = diam Y` for all `x`, for example a free
continuous diametrical involution. If every continuous map `f : Y → ℝⁿ` has a point `x` with
`f (A x) = f x`, then `Y` is a `dLS_{n+1}`-space, and hence a `dLS_n`-space. The proof takes for `f`
the distances to `n` of the `n + 1` closed sets. -/
theorem isDiametricalLS_add_one_of_borsukUlam (A : Y → Y)
    (hA : ∀ x, dist x (A x) = diam (univ : Set Y))
    (hBU : ∀ f : Y → Fin n → ℝ, Continuous f → ∃ x, f (A x) = f x) :
    IsDiametricalLS (n + 1) Y := by
  classical
  intro 𝒞 h𝒞 hcl hcov
  obtain ⟨y, -⟩ := hBU (fun _ ↦ 0) continuous_const
  have hne : 𝒞.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simpa using hcov.ge (mem_univ y)
  obtain ⟨C₀, hC₀⟩ := hne
  -- The other sets are the values of a map on `Fin n`; empty sets fill up the family.
  have hcard : (𝒞.erase C₀).card ≤ n := by
    rw [Finset.card_erase_of_mem hC₀]
    omega
  let F : Fin n → Set Y := fun i ↦
    if h : (i : ℕ) < (𝒞.erase C₀).card then (𝒞.erase C₀).equivFin.symm ⟨i, h⟩ else ∅
  have hF {C : Set Y} (hC : C ∈ 𝒞) (hne : C ≠ C₀) : ∃ i, F i = C := by
    let j := (𝒞.erase C₀).equivFin ⟨C, Finset.mem_erase.2 ⟨hne, hC⟩⟩
    refine ⟨⟨j, j.2.trans_le hcard⟩, ?_⟩
    simp [F, j]
  obtain ⟨x, hx⟩ := hBU (fun x i ↦ infDist x (F i))
    (continuous_pi fun i ↦ continuous_infDist_pt _)
  have key {C : Set Y} (hC : C ∈ 𝒞) (hne : C ≠ C₀) : x ∈ C ↔ A x ∈ C := by
    obtain ⟨i, rfl⟩ := hF hC hne
    have h := congrFun hx i
    constructor
    · intro hm
      rw [(hcl _ hC).mem_iff_infDist_zero ⟨x, hm⟩, h, infDist_zero_of_mem hm]
    · intro hm
      rw [(hcl _ hC).mem_iff_infDist_zero ⟨_, hm⟩, ← h, infDist_zero_of_mem hm]
  obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 (hcov.ge (mem_univ x))
  obtain ⟨C', hC', hxC'⟩ := mem_sUnion.1 (hcov.ge (mem_univ (A x)))
  by_cases h : C = C₀
  · by_cases h' : C' = C₀
    · exact ⟨C, hC, x, hxC, A x, by rwa [h, ← h'], hA x⟩
    · exact ⟨C', hC', x, (key hC' h').2 hxC', A x, hxC', hA x⟩
  · exact ⟨C, hC, x, hxC, A x, (key hC h).1 hxC, hA x⟩

end DiametricalLS

section Sphere

variable {n : ℕ} {R : ℝ}

theorem diam_scaledSpace_geoSphere (hR : 0 ≤ R) :
    diam (univ : Set (ScaledSpace R (GeoSphere n))) = R * π := by
  rw [diam_scaledSpace, GeoSphere.diam_univ, abs_of_nonneg hR]

/-- **The sphere of dimension `n` with the intrinsic metric is a diametrical `(n + 1)`-space of
Lusternik and Schnirelmann**: the antipodal map satisfies the Borsuk–Ulam theorem. -/
theorem isDiametricalLS_scaledSpace_geoSphere [NeZero R] (hR : 0 ≤ R) :
    IsDiametricalLS (n + 1) (ScaledSpace R (GeoSphere n)) := by
  refine isDiametricalLS_add_one_of_borsukUlam
    (mapScaled R fun x : GeoSphere n ↦ -x) (fun x ↦ ?_) fun f hf ↦ ?_
  · obtain ⟨x, rfl⟩ := (toScaled R).surjective x
    rw [mapScaled_toScaled, dist_toScaled, GeoSphere.dist_self_neg, diam_scaledSpace_geoSphere hR,
      abs_of_nonneg hR]
  · obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq le_rfl
      ((hf.comp (continuous_toScaled R)).comp (GeoSphere.homeomorph n).symm.continuous)
    exact ⟨toScaled R (GeoSphere.ofSphere x), hx.symm⟩

variable {X : Type u} [MetricSpace X] [Nonempty X]

/-- **The distance of a finite metric space to a sphere** (arXiv:2203.04030, Corollary 4.5, with the
value `π R / 2` given by Corollary 4.4): if `X` is a finite metric space with at most `n + 1`
points and `R ≥ diam X / π`, then `d_GH(X, Sⁿ(R)) = π R / 2` for the sphere of radius `R` with the
intrinsic metric. -/
theorem correspondenceEGHDist_scaledSpace_geoSphere [Finite X] [NeZero R]
    (hX : Nat.card X ≤ n + 1) (hR : diam (univ : Set X) / π ≤ R) :
    correspondenceEGHDist X (ScaledSpace R (GeoSphere n)) = ENNReal.ofReal (π * R / 2) := by
  have hR0 : 0 ≤ R := (div_nonneg diam_nonneg Real.pi_pos.le).trans hR
  have hS := isDiametricalLS_scaledSpace_geoSphere (n := n) hR0
  have h := hS.two_mul_correspondenceEGHDist_eq_diam hX
    (by rwa [diam_scaledSpace_geoSphere hR0, ← div_le_iff₀ Real.pi_pos])
  rw [diam_scaledSpace_geoSphere hR0, mul_comm R] at h
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ← h, mul_comm,
    ENNReal.mul_div_cancel_right two_ne_zero ofNat_ne_top]

/-- Corollary 4.5 of arXiv:2203.04030 for Mathlib's Gromov–Hausdorff distance, with the value
`π R / 2`. -/
theorem ghDist_scaledSpace_geoSphere [Finite X] [NeZero R] (hX : Nat.card X ≤ n + 1)
    (hR : diam (univ : Set X) / π ≤ R) :
    GromovHausdorff.ghDist X (ScaledSpace R (GeoSphere n)) = π * R / 2 := by
  have hR0 : 0 ≤ R := (div_nonneg diam_nonneg Real.pi_pos.le).trans hR
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]
  exact (congrArg ENNReal.toReal (correspondenceEGHDist_scaledSpace_geoSphere hX hR)).trans
    (ENNReal.toReal_ofReal (by positivity))

/-- For `n ≥ 1` and `R > 0` the space `ScaledSpace R (GeoSphere n)` is the sphere of radius `R` in
`ℝⁿ⁺¹` with the intrinsic metric, the infimum of the lengths of curves. The isometry is
`x ↦ R x`. -/
theorem exists_isometryEquiv_intrinsicSpace_sphere (hn : 1 ≤ n) (hR : 0 < R) :
    ∃ e : ScaledSpace R (GeoSphere n) ≃ᵢ
        IntrinsicSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R),
      ∀ x : Sphere n, ((toIntrinsicSpace.symm (e (toScaled R (GeoSphere.ofSphere x))) :
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R) : EuclideanSpace ℝ (Fin (n + 1))) =
          R • (x : EuclideanSpace ℝ (Fin (n + 1))) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_of_le hn
  let s : Sphere n ≃ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R :=
    { toFun := fun x ↦ ⟨R • (x : EuclideanSpace ℝ (Fin (n + 1))), by
        simp [norm_smul, abs_of_pos hR]⟩
      invFun := fun y ↦ ⟨R⁻¹ • (y : EuclideanSpace ℝ (Fin (n + 1))), by
        simp [norm_smul, abs_of_pos hR, hR.ne']⟩
      left_inv := fun x ↦ by simp [smul_smul, hR.ne']
      right_inv := fun y ↦ by simp [smul_smul, hR.ne'] }
  set c : NNReal := R.toNNReal
  have hcR : (c : ℝ) = R := Real.coe_toNNReal R hR.le
  have hc : c ≠ 0 := fun h ↦ hR.ne' (by rw [← hcR, h, NNReal.coe_zero])
  -- The map `x ↦ R x` and its inverse are Lipschitz for the intrinsic metrics.
  have h1 : LipschitzWith (c * 1) (s ∘ (toIntrinsicSpace (K := Sphere n)).symm) :=
    LipschitzWith.comp (.of_dist_le_mul fun x y ↦ by
      simp [s, Subtype.dist_eq, dist_smul₀, abs_of_pos hR, hcR]) lipschitzWith_toIntrinsicSpace_symm
  have h2 : LipschitzWith (c⁻¹ * 1) (s.symm ∘ toIntrinsicSpace.symm) :=
    LipschitzWith.comp (.of_dist_le_mul fun x y ↦ by
      simp [s, Subtype.dist_eq, dist_smul₀, abs_of_pos hR, hcR]) lipschitzWith_toIntrinsicSpace_symm
  rw [mul_one] at h1 h2
  have key (x y : Sphere n) : edist (toIntrinsicSpace (s x)) (toIntrinsicSpace (s y)) =
      c * edist (GeoSphere.ofSphere x) (GeoSphere.ofSphere y) := by
    have h3 : edist (toIntrinsicSpace x) (toIntrinsicSpace y) =
        edist (GeoSphere.ofSphere x) (GeoSphere.ofSphere y) := by
      rw [edist_toIntrinsicSpace, MetricCurves.intrinsicEDist_sphere hrank, edist_dist]
      rfl
    have h4 := lipschitzWith_toIntrinsicSpace_comp hc h1 (toIntrinsicSpace x) (toIntrinsicSpace y)
    have h5 := lipschitzWith_toIntrinsicSpace_comp (inv_ne_zero hc) h2
      (toIntrinsicSpace (s x)) (toIntrinsicSpace (s y))
    simp only [Function.comp_apply, Equiv.symm_apply_apply, h3] at h4 h5
    refine h4.antisymm ((mul_le_mul_right h5 _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hc, ENNReal.coe_one, one_mul]
  refine ⟨⟨(toScaled R).symm.trans (s.trans toIntrinsicSpace), fun x y ↦ ?_⟩, fun x ↦ rfl⟩
  refine (key ((toScaled R).symm x).toSphere ((toScaled R).symm y).toSphere).trans ?_
  refine Eq.trans ?_ (edist_toScaled R ((toScaled R).symm x) ((toScaled R).symm y)).symm
  rw [Real.eNorm_of_nonneg hR.le]
  rfl

end Sphere

end TopComb
