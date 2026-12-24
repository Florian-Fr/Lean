module

public import TopComb.CechBorel.CayleyPlane.HopfSpaceSymmetry
public import TopComb.CechBorel.CayleyPlane.IsometryDegrees
public import TopComb.CechBorel.CayleyPlane.SphereAxes
public import TopComb.TransformationGroups.SigmaSpaceBasic

/-!
# The mapping cones `X_n` of the Hopf constructions of reflections

Let `V` be a real inner product space and let `θ_x`, `|x| = 1`, be the reflection of `V` through the
line `ℝx`. The space `X_V` (`TopComb.KTheory.ReflectionCone`) is the mapping cone of the Hopf
construction of `S(V) × S(V) → S(V)`, `(x, y) ↦ θ_x(y)`; for `V = ℝⁿ` this is the space `X_n` of
Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (p. 390).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Metric Module TopComb.Cech
open scoped RealInnerProductSpace

namespace TopComb.KTheory

section Map

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {V} in
theorem reflection_formula (x y : V) : (2 * ⟪x, y⟫ * ‖x‖⁻¹) • x - ‖x‖ • y =
    ‖x‖ • sigmaTheta (‖x‖⁻¹ • x) y := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have hx' := norm_ne_zero_iff.2 hx
  rw [sigmaTheta, smul_sub, real_inner_smul_left, smul_smul, smul_smul]
  congr 2
  field_simp

variable {V} in
theorem norm_reflection_formula (x y : V) :
    ‖(2 * ⟪x, y⟫ * ‖x‖⁻¹) • x - ‖x‖ • y‖ = ‖x‖ * ‖y‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have hx' := norm_ne_zero_iff.2 hx
  rw [reflection_formula, norm_smul, norm_norm, norm_sigmaTheta]
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx']

/-- **The reflections as a homogeneous map**
`(x, y) ↦ |x| θ_{x/|x|}(y) = 2 (x · y) x / |x| - |x| y`, where `θ_x` is the reflection through the
line `ℝx`. -/
def reflectionMap : BiradialMap V where
  toFun p := (2 * ⟪p.1, p.2⟫ * ‖p.1‖⁻¹) • p.1 - ‖p.1‖ • p.2
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.1 = 0
    · have h0 : (2 * ⟪p.1, p.2⟫ * ‖p.1‖⁻¹) • p.1 - ‖p.1‖ • p.2 = 0 := by simp [hp]
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_reflection_formula]
      have h : Continuous fun q : V × V => ‖q.1‖ * ‖q.2‖ := by fun_prop
      convert h.tendsto p using 2
      rw [hp, norm_zero, zero_mul]
    · have h : ContinuousAt (fun q : V × V => ‖q.1‖⁻¹) p :=
        (continuous_fst.norm.continuousAt).inv₀ (norm_ne_zero_iff.2 hp)
      fun_prop
  norm_map' := norm_reflection_formula
  map_smul_left' r hr x y := by
    obtain rfl | hr' := hr.eq_or_lt
    · simp
    dsimp only
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hr, smul_sub, smul_smul, smul_smul,
      smul_smul, mul_inv]
    congr 2
    field_simp
  map_smul_right' r _ x y := by
    dsimp only
    rw [real_inner_smul_right, smul_sub, smul_smul, smul_smul, smul_smul, mul_comm r ‖x‖]
    congr 2
    ring

variable {V} in
theorem reflectionMap_apply {x : V} (hx : ‖x‖ = 1) (y : V) :
    (reflectionMap V).toFun (x, y) = (ℝ ∙ x).reflection y := by
  refine (reflection_formula x y).trans ?_
  rw [hx, inv_one, one_smul, one_smul, sigmaTheta, Submodule.reflection_singleton_apply]
  simp only [hx, RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one, two_smul, add_smul, two_mul]

variable {V} in
/-- Linear isometries are compatible with the reflections: `φ(θ_x(y)) = θ_{φ(x)}(φ(y))`. -/
theorem reflectionMap_isometry {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : V →ₗᵢ[ℝ] W) (x y : V) :
    (reflectionMap W).toFun (φ x, φ y) = φ ((reflectionMap V).toFun (x, y)) := by
  change (2 * ⟪φ x, φ y⟫ * ‖φ x‖⁻¹) • φ x - ‖φ x‖ • φ y = φ (_ • x - _ • y)
  rw [φ.inner_map_map, φ.norm_map, map_sub, map_smul, map_smul]

/-- **The space `X_V`**: the mapping cone of the Hopf construction of `(x, y) ↦ θ_x(y)`, where
`θ_x` is the reflection of `V` through the line `ℝx` (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.4, p. 390, for `V = ℝⁿ`). -/
abbrev ReflectionCone : Type := HopfSpace (reflectionMap V)

end Map

section Cohomology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {R : Type} [CommRing R] {n : ℕ}

/-- The map `y ↦ θ_s(y)` acts on `Ȟⁿ(D, ∂D; R)`, `n = dim V`, as the multiplication by
`(-1)ⁿ⁻¹`. -/
theorem relPull_diskLeft_reflectionMap (hV : finrank ℝ V = n) {s : V} (hs : ‖s‖ = 1)
    (e : RelCohomology R (UnitDisk V) (unitDiskBoundary V) n) :
    relPull R ((reflectionMap V).continuous_diskLeft hs) ((reflectionMap V).diskLeft_boundary hs)
      n e = ((-1) ^ (n - 1) : R) • e := by
  obtain ⟨a, ha, h⟩ := exists_relPull_eq_det_smul (R := R) hV (ℝ ∙ s).reflection
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have hf : finrank ℝ (ℝ ∙ s)ᗮ = n - 1 := by
    have := (ℝ ∙ s).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hs0] at this
    omega
  rw [Submodule.det_reflection, hf] at ha
  have ha' : a = (-1) ^ (n - 1) := by exact_mod_cast ha
  have h2 : (reflectionMap V).diskLeft hs = isometryDisk (ℝ ∙ s).reflection :=
    funext fun b => Subtype.ext (reflectionMap_apply hs _)
  rw [ha', Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  refine Eq.trans ?_ (h e)
  congr 2

/-- The map `x ↦ |x| θ_{x/|x|}(s)` acts on `Ȟⁿ(D, ∂D; R)`, `n = k + 1 ≥ 2`, as the multiplication by
`1 - (-1)ᵏ`: the two degrees add up to `1`, since `θ_x(x) = x`. -/
theorem relPull_diskRight_reflectionMap {k : ℕ} (hk : k ≠ 0)
    {s : EuclideanSpace ℝ (Fin (k + 1))} (hs : ‖s‖ = 1)
    (e : RelCohomology R (UnitDisk (EuclideanSpace ℝ (Fin (k + 1))))
      (unitDiskBoundary (EuclideanSpace ℝ (Fin (k + 1)))) (k + 1)) :
    relPull R ((reflectionMap _).continuous_diskRight hs)
      ((reflectionMap _).diskRight_boundary hs) (k + 1) e = (1 - (-1) ^ k : R) • e := by
  have h1 := relPull_diskRight_add_diskLeft hk (reflectionMap _) (fun x hx => by
    rw [reflectionMap_apply hx]
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self x)) hs e
  rw [relPull_diskLeft_reflectionMap finrank_euclideanSpace_fin hs, Nat.add_sub_cancel] at h1
  rw [sub_smul, one_smul]
  exact eq_sub_of_add_eq h1

/-- **The cohomology ring of `X_n`, `n ≥ 2` even** (Bredon, *Introduction to Compact Transformation
Groups*, Section VII.4, p. 390): the map `S²ⁿ⁻¹ → Sⁿ` has Hopf invariant `-2`, so `Ȟ^*(X_n; R)` is
free with a basis `1, x, y` in the degrees `0, n, 2n`, and `x² = -2 y`. -/
theorem hasHopfRing_reflectionCone_even (hn : Even n) (hn0 : n ≠ 0) :
    HasHopfRing R (ReflectionCone (EuclideanSpace ℝ (Fin n))) n (-2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hk : Odd k := by
    by_contra h
    exact (Nat.not_even_iff_odd.2 (Nat.not_odd_iff_even.1 h).add_one) hn
  have hk0 : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
  obtain ⟨s, hs⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (k + 1))) zero_le_one
  have h := HopfSpace.hasHopfRing (R := R) (reflectionMap _) finrank_euclideanSpace_fin
    (by omega : 2 ≤ k + 1) hs hs (relPull_diskLeft_reflectionMap finrank_euclideanSpace_fin hs)
    (relPull_diskRight_reflectionMap hk0 hs)
  rw [Nat.add_sub_cancel, hk.neg_one_pow] at h
  convert h using 1
  ring

/-- **The cohomology ring of `X_n`, `n ≥ 3` odd** (Bredon, *Introduction to Compact Transformation
Groups*, Section VII.4, p. 390): the map `S²ⁿ⁻¹ → Sⁿ` has Hopf invariant `0`, so `Ȟ^*(X_n; R)` is
free with a basis `1, x, y` in the degrees `0, n, 2n`, and all products of classes of positive
degree vanish, as for the one-point union `Sⁿ ∨ S²ⁿ`. -/
theorem hasHopfRing_reflectionCone_odd (hn : Odd n) (hn1 : n ≠ 1) :
    HasHopfRing R (ReflectionCone (EuclideanSpace ℝ (Fin n))) n 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by rintro rfl; simp at hn)
  have hk : Even k := by
    by_contra h
    exact (Nat.not_odd_iff_even.2 (Nat.not_even_iff_odd.1 h).add_one) hn
  have hk0 : k ≠ 0 := by rintro rfl; exact hn1 rfl
  obtain ⟨s, hs⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (k + 1))) zero_le_one
  have h := HopfSpace.hasHopfRing (R := R) (reflectionMap _) finrank_euclideanSpace_fin
    (by omega : 2 ≤ k + 1) hs hs (relPull_diskLeft_reflectionMap finrank_euclideanSpace_fin hs)
    (relPull_diskRight_reflectionMap hk0 hs)
  rw [Nat.add_sub_cancel, hk.neg_one_pow, sub_self, mul_zero] at h
  exact h

/-- **`X_n ∼_R P²(n)`** for `n ≥ 2` even and a commutative ring `R` in which `2` is a unit; for
`R = ℤ_p`, `p` odd, this is the statement of Bredon, *Introduction to Compact Transformation
Groups*, Section VII.4 (p. 390). -/
theorem isCohomologyProjectiveSpace_reflectionCone (hR : IsUnit (2 : R)) (hn : Even n)
    (hn0 : n ≠ 0) :
    IsCohomologyProjectiveSpace R (ReflectionCone (EuclideanSpace ℝ (Fin n))) 2 n :=
  (hasHopfRing_reflectionCone_even hn hn0).isCohomologyProjectiveSpace hR.neg hn0

/-- `2` is a unit of `ℤ_p` for an odd prime `p`. -/
theorem isUnit_two_zmod {p : ℕ} [hp : Fact p.Prime] (h : p ≠ 2) : IsUnit (2 : ZMod p) := by
  refine IsUnit.mk0 _ fun h0 => ?_
  have h1 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h1)

end Cohomology

end TopComb.KTheory
