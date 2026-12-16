module

public import QuantifyingDiscontinuity.ThickeningAction

@[expose] public section

/-!
# An invariant regular simplex in the sum-zero sphere

For `d = 1` the normalized centred basis vectors `ê_i = (e_i − 𝟙/r) / ‖e_i − 𝟙/r‖` of `W_r` are
the vertices of a regular simplex: any two distinct ones make the angle `arccos(−1/(r − 1))`.
The permutation action of `𝔖_r` permutes them, so their uniform law is a fixed point of the
action on the metric thickening of `S(W_r)` at that angle, and the constant map at this law is
equivariant. This is the upper bound in Lemma 4.8 of arXiv:2511.07636 for `d = 1`.
-/

noncomputable section

open TopComb TopComb.Discontinuity
open scoped BigOperators RealInnerProductSpace

namespace QuantifyingDiscontinuity

/-- The centred basis vector `e_i − 𝟙/r` of `W_r`. -/
def centeredBasis {r : ℕ} (i : Fin r) : SumZero r 1 :=
  ⟨WithLp.toLp 2 (fun ab => (if ab.1 = i then 1 else 0) - (r : ℝ)⁻¹), by
    have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
    rw [mem_SumZero_iff]
    intro j
    simp [Finset.sum_sub_distrib, hr]⟩

@[simp] theorem centeredBasis_apply {r : ℕ} (i a : Fin r) (b : Fin 1) :
    (centeredBasis i : EuclideanSpace ℝ (Fin r × Fin 1)) (a, b) =
      (if a = i then 1 else 0) - (r : ℝ)⁻¹ := rfl

theorem inner_centeredBasis {r : ℕ} (i j : Fin r) :
    ⟪centeredBasis i, centeredBasis j⟫ = (if i = j then 1 else 0) - (r : ℝ)⁻¹ := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [Submodule.coe_inner]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton, centeredBasis_apply]
  simp only [sub_mul, mul_sub, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    field_simp
    ring
  · simp only [hij, ite_false]
    field_simp
    ring

theorem norm_mul_norm_centeredBasis {r : ℕ} (i j : Fin r) :
    ‖centeredBasis i‖ * ‖centeredBasis j‖ = 1 - (r : ℝ)⁻¹ := by
  have hnonneg : 0 ≤ 1 - (r : ℝ)⁻¹ := by
    have h := real_inner_self_nonneg (x := centeredBasis i)
    rwa [inner_centeredBasis, ite_eq_left rfl] at h
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_centeredBasis,
    inner_centeredBasis, ite_eq_left rfl, ite_eq_left rfl, Real.mul_self_sqrt hnonneg]

theorem centeredBasis_ne_zero {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : centeredBasis i ≠ 0 := by
  intro h
  have hin := inner_centeredBasis i i
  rw [h, inner_zero_left, ite_eq_left rfl] at hin
  have hr' : (r : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hr)
  linarith

theorem isometry_centeredBasis {r : ℕ} (π : Equiv.Perm (Fin r)) (i : Fin r) :
    SumZero.isometry π (centeredBasis i) = centeredBasis (π i) := by
  apply Subtype.ext
  ext ab
  rcases ab with ⟨a, b⟩
  simp [Equiv.symm_apply_eq]

/-- The vertex `ê_i` of the regular simplex in the angular sphere of `W_r`. -/
def simplexVertex {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : AngSphere (SumZero r 1) :=
  AngSphere.normalize (centeredBasis i) (centeredBasis_ne_zero hr i)

theorem map_simplexVertex {r : ℕ} (hr : 2 ≤ r) (π : Equiv.Perm (Fin r)) (i : Fin r) :
    AngSphere.map (SumZero.isometry π).toLinearIsometry (simplexVertex hr i) =
      simplexVertex hr (π i) := by
  apply AngSphere.ext
  have hnorm : ‖centeredBasis i‖ = ‖centeredBasis (π i)‖ := by
    rw [← isometry_centeredBasis π i, LinearIsometryEquiv.norm_map]
  simp only [simplexVertex, AngSphere.coe_map, AngSphere.coe_normalize,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.map_smul,
    isometry_centeredBasis, hnorm]

/-- Two distinct vertices `ê_i`, `ê_j` make the regular-simplex angle `arccos(−1/(r − 1))`. -/
theorem dist_simplexVertex {r : ℕ} (hr : 2 ≤ r) {i j : Fin r} (hij : i ≠ j) :
    dist (simplexVertex hr i) (simplexVertex hr j) = Real.arccos (-1 / ((r : ℝ) - 1)) := by
  have hpos (k : Fin r) : 0 < ‖centeredBasis k‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (centeredBasis_ne_zero hr k))
  rw [AngSphere.dist_eq_angle]
  simp only [simplexVertex, AngSphere.coe_normalize]
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (hpos i),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (hpos j), InnerProductGeometry.angle,
    inner_centeredBasis, ite_eq_right hij, norm_mul_norm_centeredBasis]
  congr 1
  have h1 : (1 : ℝ) < r := by exact_mod_cast hr
  have h0 : (r : ℝ) ≠ 0 := by positivity
  have h2 : (r : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The uniform law on the vertices `ê_1, …, ê_r`, a point of the thickening of `S(W_r)` at the
regular-simplex angle. -/
def simplexLaw {r : ℕ} (hr : 2 ≤ r) :
    MetricThickening (AngSphere (SumZero r 1)) (Real.arccos (-1 / ((r : ℝ) - 1))) where
  toFiniteProbability := ⟨{
    weights := ∑ i, Finsupp.single (simplexVertex hr i) (r : ℝ)⁻¹
    nonneg := by
      classical
      intro x
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Finsupp.single_apply]
      split_ifs <;> positivity
    total := by
      have h0 : (r : ℝ) ≠ 0 := by positivity
      rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
      simp only [Finsupp.sum_single_index, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp }⟩
  dist_le := by
    classical
    have hsupp : (∑ i, Finsupp.single (simplexVertex hr i) (r : ℝ)⁻¹).support ⊆
        Finset.univ.image (simplexVertex hr) := by
      refine (Finsupp.support_finsetSum).trans ?_
      refine Finset.biUnion_subset.mpr fun i _ => ?_
      refine (Finsupp.support_single_subset).trans ?_
      simp
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hsupp hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hsupp hy)
    by_cases hij : i = j
    · rw [hij, dist_self]
      exact Real.arccos_nonneg _
    · exact (dist_simplexVertex hr hij).le

@[simp] theorem weights_simplexLaw {r : ℕ} (hr : 2 ≤ r) :
    (simplexLaw hr).weights = ∑ i, Finsupp.single (simplexVertex hr i) (r : ℝ)⁻¹ := rfl

/-- The uniform law on the vertices `ê_i` is fixed by every permutation. -/
theorem thickeningPerm_simplexLaw {r : ℕ} (hr : 2 ≤ r) (π : Equiv.Perm (Fin r)) :
    thickeningPerm π (simplexLaw hr) = simplexLaw hr := by
  apply MetricThickening.ext
  simp only [thickeningPerm, MetricThickening.weights_map, weights_simplexLaw,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, map_simplexVertex]
  exact Equiv.sum_comp π (fun i => Finsupp.single (simplexVertex hr i) (r : ℝ)⁻¹)

/-- The upper bound in Lemma 4.8 of arXiv:2511.07636 for `d = 1`: at the regular-simplex angle
the constant map at the uniform law on the vertices `ê_i` is `𝔖_r`-equivariant. -/
theorem exists_equivariant_thickening_one {r N k : ℕ} (hr : 2 ≤ r) :
    ∃ g : C(X r N k, MetricThickening (AngSphere (SumZero r 1))
        (Real.arccos (-1 / ((r : ℝ) - 1)))),
      ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x) :=
  ⟨ContinuousMap.const _ (simplexLaw hr), fun π _ => (thickeningPerm_simplexLaw hr π).symm⟩

end QuantifyingDiscontinuity
