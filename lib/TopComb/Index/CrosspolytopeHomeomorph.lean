module

public import TopComb.Index.Spaces

@[expose] public section

/-!
# The deleted join of a simplex is an antipodal sphere

The deleted join `(Δ_N)^{*2}_Δ` (`TopComb.Z2.SimplexDeletedJoin N`, the points
`z = (z₀, z₁)` of `J 2 N`) is homeomorphic to the sphere `S^N`, by a homeomorphism that takes the
exchange of the two factors to the antipodal map:

* `Z2.deletedJoinToSphere N`: `z ↦ (z₀ − z₁) / ‖z₀ − z₁‖`. Since `z₀` and `z₁` have disjoint
  supports, `z₀ − z₁` lies on the boundary `∑ |wᵢ| = 1` of the crosspolytope, and `z₀`, `z₁` are
  its positive and negative parts.
* `Z2.deletedJoinHomeomorph N`: this map with the inverse `TopComb.sphereToDeletedJoin`
  (positive and negative parts of `x / ∑ |xᵢ|`), and its equivariance
  `Z2.deletedJoinHomeomorph_smul`.

This is Corollary 5.5.3 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext,
Springer, 2003), p. 113: `(σ^N)^{*2}_Δ ≅ S^N`.
-/

noncomputable section

open Set Topology

namespace TopComb.Z2

open Examples

variable {N : ℕ}

/-- The difference `z₀ − z₁` of the two factors, as a vector of `ℝ^{N+1}`. -/
def joinDiff (z : SimplexDeletedJoin N) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (z.pt 0 - z.pt 1)

theorem continuous_joinDiff (N : ℕ) : Continuous (joinDiff (N := N)) :=
  (PiLp.continuous_toLp 2 _).comp (((continuous_apply 0).comp
    (SimplexDeletedJoin.continuous_pt N)).sub
    ((continuous_apply 1).comp (SimplexDeletedJoin.continuous_pt N)))

theorem sum_abs_joinDiff (z : SimplexDeletedJoin N) : ∑ i, |joinDiff z i| = 1 :=
  sum_sub_abs_of_mem_J z.pt_mem

theorem joinDiff_ne_zero (z : SimplexDeletedJoin N) : joinDiff z ≠ 0 := fun h => by
  have hs := sum_abs_joinDiff z
  simp [h] at hs

theorem joinDiff_neg_one_smul (z : SimplexDeletedJoin N) :
    joinDiff ((-1 : ℤˣ) • z) = -joinDiff z := by
  simp only [joinDiff, z.pt_neg_one_smul, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ext i
  simp

/-- `z ↦ (z₀ − z₁) / ‖z₀ − z₁‖`, from the deleted join `(Δ_N)^{*2}_Δ` to `S^N`. -/
def deletedJoinToSphere (N : ℕ) : C(SimplexDeletedJoin N, Sphere N) :=
  ⟨fun z => ⟨NormedSpace.normalize (joinDiff z), by
      rw [mem_sphere_zero_iff_norm]
      exact NormedSpace.norm_normalize_eq_one_iff.mpr (joinDiff_ne_zero z)⟩,
    ((continuous_norm.comp (continuous_joinDiff N)).inv₀
      fun z => norm_ne_zero_iff.mpr (joinDiff_ne_zero z)).smul (continuous_joinDiff N)
      |>.subtype_mk _⟩

theorem deletedJoinToSphere_neg_one_smul (z : SimplexDeletedJoin N) :
    deletedJoinToSphere N ((-1 : ℤˣ) • z) = -deletedJoinToSphere N z := by
  apply Subtype.ext
  change NormedSpace.normalize (joinDiff ((-1 : ℤˣ) • z)) = -NormedSpace.normalize (joinDiff z)
  rw [joinDiff_neg_one_smul, NormedSpace.normalize_neg]

/-- `crossNormalize` does not see positive scalars. -/
theorem crossNormalize_smul_of_pos {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) (z : ι → ℝ) :
    crossNormalize (c • z) = crossNormalize z := by
  have hs : ∑ i, |(c • z) i| = c * ∑ i, |z i| := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, Finset.mul_sum]
  simp only [crossNormalize, hs, smul_smul]
  by_cases hz : ∑ i, |z i| = 0
  · simp [hz]
  · congr 1
    field_simp

/-- A vector with `∑ |zᵢ| = 1` is its own `crossNormalize`. -/
theorem crossNormalize_of_sum_abs_eq_one {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : ∑ i, |z i| = 1) : crossNormalize z = z := by
  simp [crossNormalize, hz]

/-- `max(a − b, 0) = a` for `a, b ≥ 0` with `a = 0` or `b = 0`. -/
private theorem max_sub_zero_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = 0 ∨ b = 0) :
    max (a - b) 0 = a := by
  rcases h with rfl | rfl
  · simp [hb]
  · simp [ha]

theorem sphereToDeletedJoin_deletedJoinToSphere (z : SimplexDeletedJoin N) :
    (sphereToDeletedJoin N (deletedJoinToSphere N z)).val = z.pt := by
  obtain ⟨h0, -, hd⟩ := z.pt_mem
  have hdis := hd 0 1 (by decide)
  have hor (v : Fin (N + 1)) : z.pt 0 v = 0 ∨ z.pt 1 v = 0 := by
    by_contra h
    push Not at h
    exact Finset.disjoint_left.mp hdis (mem_supp.2 h.1) (mem_supp.2 h.2)
  have hc : (crossNormalize fun i => (deletedJoinToSphere N z).val i) = z.pt 0 - z.pt 1 := by
    have hpos : 0 < ‖joinDiff z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (joinDiff_ne_zero z))
    have : (fun i => (deletedJoinToSphere N z).val i) = ‖joinDiff z‖⁻¹ • (z.pt 0 - z.pt 1) := by
      ext i
      rfl
    rw [this, crossNormalize_smul_of_pos hpos,
      crossNormalize_of_sum_abs_eq_one (z := z.pt 0 - z.pt 1) (sum_sub_abs_of_mem_J z.pt_mem)]
  ext i v
  change sphereSplit (deletedJoinToSphere N z) i v = z.pt i v
  fin_cases i
  · simp only [sphereSplit, hc, Fin.zero_eta, Matrix.cons_val_zero, posCoords, Pi.sub_apply]
    exact max_sub_zero_eq (h0 0 v) (h0 1 v) (hor v)
  · simp only [sphereSplit, hc, Fin.mk_one, Matrix.cons_val_one]
    change max (-(z.pt 0 v - z.pt 1 v)) 0 = z.pt 1 v
    rw [neg_sub]
    exact max_sub_zero_eq (h0 1 v) (h0 0 v) (hor v).symm

theorem deletedJoinToSphere_sphereToDeletedJoin (x : Sphere N) :
    deletedJoinToSphere N (SimplexDeletedJoin.mk (sphereToDeletedJoin N x)) = x := by
  apply Subtype.ext
  set c : Fin (N + 1) → ℝ := crossNormalize fun i => x.val i
  have hdiff : joinDiff (SimplexDeletedJoin.mk (sphereToDeletedJoin N x)) =
      (∑ i, |x.val i|)⁻¹ • x.val := by
    ext i
    change posCoords c i - posCoords (-c) i = _
    simp only [posCoords, Pi.neg_apply]
    rw [max_zero_sub_max_neg_zero_eq_self]
    rfl
  change NormedSpace.normalize (joinDiff (SimplexDeletedJoin.mk (sphereToDeletedJoin N x))) =
    x.val
  have hpos : 0 < (∑ i, |x.val i|)⁻¹ := inv_pos.mpr (sum_abs_pos (sphere_coords_ne_zero x))
  rw [hdiff, NormedSpace.normalize_smul_of_pos hpos,
    NormedSpace.normalize_eq_self_of_norm_eq_one (by simp)]

/-- **The deleted join of a simplex is a sphere**: the homeomorphism
`(Δ_N)^{*2}_Δ ≅ S^N`, `z ↦ (z₀ − z₁) / ‖z₀ − z₁‖`. -/
def deletedJoinHomeomorph (N : ℕ) : SimplexDeletedJoin N ≃ₜ Sphere N where
  toFun := deletedJoinToSphere N
  invFun x := SimplexDeletedJoin.mk (sphereToDeletedJoin N x)
  left_inv z := Subtype.ext (sphereToDeletedJoin_deletedJoinToSphere z)
  right_inv := deletedJoinToSphere_sphereToDeletedJoin
  continuous_toFun := (deletedJoinToSphere N).continuous
  continuous_invFun := (SimplexDeletedJoin.continuous_mk N).comp (sphereToDeletedJoin N).continuous

/-- The homeomorphism `(Δ_N)^{*2}_Δ ≅ S^N` takes the exchange of the two factors to the
antipodal map: it is a `ℤ₂`-homeomorphism. -/
theorem deletedJoinHomeomorph_smul (g : ℤˣ) (z : SimplexDeletedJoin N) :
    deletedJoinHomeomorph N (g • z) = g • deletedJoinHomeomorph N z := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · change deletedJoinToSphere N ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • deletedJoinToSphere N z
    rw [deletedJoinToSphere_neg_one_smul, TauCeti.Sphere.neg_one_smul]

end TopComb.Z2
