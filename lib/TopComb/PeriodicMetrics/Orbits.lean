module

public import TopComb.PeriodicMetrics.BoundedDifference
public import TopComb.QuasiIsometries.CocompactActions
public import TopComb.MetricConvergence.ScaledSpace

/-!
# The stable norm of an isometric action

Let a lattice `L` in a finite-dimensional real vector space `V` act by isometries on a metric space
`X`. For `x : X` the distances `dist x (g +ᵥ x)` are the values of a seminorm `orbitSeminorm L x` on
the group `L`. Its stable norm does not depend on `x` (`stableNorm_orbitSeminorm_eq`): it is the
stable norm of the action.

* If the orbit is a net and the stable norm is a norm, then the vector space `V` with the stable
  norm is the asymptotic cone of `X` (`exists_asymptoticCone`): the scaled spaces `c X` with the
  base point `x` converge to `V` for `c → 0`. The convergence of pointed spaces is written out.
* If `X` is a length space, the orbit is a net and only finitely many elements of `L` move `x` by at
  most `r`, for every `r`, then the stable norm is a norm (`exists_mul_norm_le_stableNorm_orbit`)
  and the distances `dist x (g +ᵥ x)` differ from it by a bounded function
  (`exists_le_stableNorm_orbit_add_const`); `X` is at finite Gromov–Hausdorff distance from `V` with
  the stable norm (`correspondenceEGHDist_ne_top_of_orbit`). This is a theorem of D. Burago.
* The last two hypotheses hold for cocompact properly discontinuous actions
  (`exists_forall_exists_dist_vadd_le`, `finite_dist_vadd_le`).

## References

* D. Burago, *Periodic metrics*, 1992
* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 8.5.1
-/

@[expose] public section

open Filter Module Set Topology Metric TauCeti TopComb.QuasiIsometries TopComb.MetricConvergence

namespace TopComb.PeriodicMetrics

/-! ### Orbit seminorms -/

section OrbitSeminorm

variable {G X : Type*} [AddCommGroup G] [PseudoMetricSpace X] [AddAction G X] [IsIsometricVAdd G X]

theorem dist_vadd_vadd_eq (x : X) (g h : G) : dist (g +ᵥ x) (h +ᵥ x) = dist x ((h - g) +ᵥ x) := by
  rw [← dist_vadd g x, vadd_vadd, add_sub_cancel]

variable (G) in
/-- The seminorm `g ↦ dist x (g +ᵥ x)` of the orbit of a point `x` under an isometric action of an
abelian group. -/
def orbitSeminorm (x : X) : AddGroupSeminorm G where
  toFun g := dist x (g +ᵥ x)
  map_zero' := by simp
  add_le' g h := by
    refine (dist_triangle x (g +ᵥ x) ((g + h) +ᵥ x)).trans_eq ?_
    rw [dist_vadd_vadd_eq, add_sub_cancel_left]
  neg' g := by
    rw [← dist_vadd g x, vadd_vadd, add_neg_cancel, zero_vadd, dist_comm]

@[simp]
theorem orbitSeminorm_apply (x : X) (g : G) : orbitSeminorm G x g = dist x (g +ᵥ x) := rfl

theorem orbitSeminorm_sub (x : X) (g h : G) :
    orbitSeminorm G x (h - g) = dist (g +ᵥ x) (h +ᵥ x) := (dist_vadd_vadd_eq x g h).symm

/-- The seminorms of two orbits differ by a bounded function. -/
theorem abs_orbitSeminorm_sub_le (x y : X) (g : G) :
    |orbitSeminorm G x g - orbitSeminorm G y g| ≤ 2 * dist x y := by
  have h1 := dist_triangle4 x y (g +ᵥ y) (g +ᵥ x)
  have h2 := dist_triangle4 y x (g +ᵥ x) (g +ᵥ y)
  rw [dist_vadd, dist_comm y x] at h1 h2
  rw [orbitSeminorm_apply, orbitSeminorm_apply, abs_le]
  constructor <;> linarith

/-- If `X` is roughly geodesic and the orbit of `x` is a net, then the seminorm of the orbit is
roughly geodesic. -/
theorem isRoughlyGeodesicSeminorm_orbitSeminorm {c D : ℝ} (hX : IsRoughlyGeodesicWith c X) {x : X}
    (hD : ∀ y : X, ∃ g : G, dist (g +ᵥ x) y ≤ D) :
    IsRoughlyGeodesicSeminorm (c + 2 * D + 1) (orbitSeminorm G x) := by
  classical
  have hD0 : 0 ≤ D := let ⟨_, h⟩ := hD x; dist_nonneg.trans h
  have hc := hX.nonneg
  choose r hr using hD
  refine isRoughlyGeodesicSeminorm_iff.2 ⟨by linarith, fun g ↦ ?_⟩
  obtain ⟨N, γ, h0, hN, h⟩ := hX.2 x (g +ᵥ x)
  rcases N.eq_zero_or_pos with rfl | hpos
  · -- the point is fixed by `g`
    have hg : g +ᵥ x = x := hN.symm.trans h0
    have hg' : orbitSeminorm G x g = 0 := by rw [orbitSeminorm_apply, hg, dist_self]
    refine ⟨1, fun i ↦ if i = 0 then 0 else g, by simp, by simp, fun i j hij hj ↦ ?_⟩
    interval_cases j
    · obtain rfl : i = 0 := by omega
      simp only [sub_self, map_zero, abs_zero]
      linarith
    · interval_cases i
      · simp only [one_ne_zero, ite_true, ite_false, sub_zero, hg', Nat.cast_one, Nat.cast_zero,
          abs_one]
        linarith
      · simp only [sub_self, map_zero, abs_zero]
        linarith
  let δ : ℕ → G := fun i ↦ if i = 0 then 0 else if i = N then g else r (γ i)
  have hδ (i : ℕ) : i ≤ N → dist (δ i +ᵥ x) (γ i) ≤ D := fun _ ↦ by
    by_cases hi : i = 0
    · simp [δ, hi, h0, hD0]
    by_cases hi' : i = N
    · simp [δ, hi', hpos.ne', hN, hD0]
    · simpa [δ, hi, hi'] using hr (γ i)
  refine ⟨N, δ, by simp [δ], by simp [δ, hpos.ne'], fun i j hij hj ↦ ?_⟩
  rw [orbitSeminorm_sub]
  have h1 := abs_le.1 (h hij hj)
  have h2 := hδ i (hij.trans hj)
  have h3 := hδ j hj
  have h4 := dist_triangle4 (δ i +ᵥ x) (γ i) (γ j) (δ j +ᵥ x)
  have h5 := dist_triangle4 (γ i) (δ i +ᵥ x) (δ j +ᵥ x) (γ j)
  rw [dist_comm (γ j)] at h4
  rw [dist_comm (γ i) (δ i +ᵥ x)] at h5
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

end OrbitSeminorm

/-! ### Cocompact actions -/

section Cocompact

variable {G X : Type*} [AddCommGroup G] [MetricSpace X] [AddAction G X] [IsIsometricVAdd G X]

omit [IsIsometricVAdd G X] in
private theorem properlyDiscontinuousSMul_multiplicative [ProperlyDiscontinuousVAdd G X] :
    ProperlyDiscontinuousSMul (Multiplicative G) X :=
  ⟨fun hK hL ↦ ProperlyDiscontinuousVAdd.finite_disjoint_inter_image (Γ := G) hK hL⟩

omit [IsIsometricVAdd G X] in
private theorem compactSpace_quotient_multiplicative
    [CompactSpace (AddAction.orbitRel.Quotient G X)] :
    CompactSpace (MulAction.orbitRel.Quotient (Multiplicative G) X) := by
  let f : AddAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient (Multiplicative G) X :=
    Quotient.map' id fun _ _ h ↦ h
  have hf : Continuous f := continuous_quot_lift _ continuous_quotient_mk'
  refine ⟨?_⟩
  rw [← (show Function.Surjective f from fun q ↦ by
    induction q using Quotient.inductionOn' with | h y => exact ⟨Quotient.mk'' y, rfl⟩).range_eq]
  exact isCompact_range hf

/-- The orbits of a cocompact action are nets. -/
theorem exists_forall_exists_dist_vadd_le [CompactSpace (AddAction.orbitRel.Quotient G X)] (x : X) :
    ∃ D : ℝ, ∀ y : X, ∃ g : G, dist (g +ᵥ x) y ≤ D :=
  have := compactSpace_quotient_multiplicative (G := G) (X := X)
  exists_forall_exists_dist_smul_le (G := Multiplicative G) x

/-- For a cocompact properly discontinuous action on a length space only finitely many elements of
the group move `x` by at most `r`. -/
theorem finite_dist_vadd_le [IsLengthSpace X] [CompactSpace (AddAction.orbitRel.Quotient G X)]
    [ProperlyDiscontinuousVAdd G X] (x : X) (r : ℝ) : {g : G | dist x (g +ᵥ x) ≤ r}.Finite :=
  have := compactSpace_quotient_multiplicative (G := G) (X := X)
  have := properlyDiscontinuousSMul_multiplicative (G := G) (X := X)
  finite_displacementSet_of_compactSpace_quotient (G := Multiplicative G)
    exists_pos_forall_le_dist_smul_of_ne finite_stabilizer x r

variable (G X) in
/-- A length space with a cocompact properly discontinuous action of an abelian group is proper. -/
theorem properSpace_of_vadd [IsLengthSpace X] [CompactSpace (AddAction.orbitRel.Quotient G X)]
    [ProperlyDiscontinuousVAdd G X] : ProperSpace X :=
  have := compactSpace_quotient_multiplicative (G := G) (X := X)
  have := properlyDiscontinuousSMul_multiplicative (G := G) (X := X)
  properSpace_of_compactSpace_quotient (G := Multiplicative G)
    exists_pos_forall_le_dist_smul_of_ne finite_stabilizer

end Cocompact

/-! ### The stable norm of an action -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]

section Action

variable {X : Type*} [PseudoMetricSpace X] [AddAction L X] [IsIsometricVAdd L X]

variable (L) in
/-- **The stable norm of the orbits does not depend on the orbit.** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Remark 8.5.5.) -/
theorem stableNorm_orbitSeminorm_eq (x y : X) :
    stableNorm (orbitSeminorm L x) = stableNorm (orbitSeminorm L y) :=
  stableNorm_congr (abs_orbitSeminorm_sub_le x y)

/-- **Asymptotic cones of spaces with an action of a lattice.** Let the orbit of `x` be a net in
`X`, and let the stable norm `N` be a norm. Then there is a map `f : X → V` with `f x = 0` such
that, for all `R > 0` and `ε > 0` and all sufficiently small `c > 0`, the map `c • f` changes the
distances `c * dist y z` in the ball of radius `R` of the scaled space `c X` by at most `ε`, and the
image of this ball meets the `ε`-neighbourhood of every point of the ball of radius `R - ε` of
`(V, N)`. That is, `(V, N)` is the asymptotic cone of `X`. (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 8.5.4 (2) and Remark 8.5.5.) -/
theorem exists_asymptoticCone {x : X} (hD : ∃ D : ℝ, ∀ y : X, ∃ g : L, dist (g +ᵥ x) y ≤ D)
    (hN : ∀ v, stableNorm (orbitSeminorm L x) v = 0 → v = 0) :
    ∃ f : X → V, f x = 0 ∧ (∀ y, f y ∈ L) ∧ ∀ R > 0, ∀ ε > 0, ∀ᶠ c : ℝ in 𝓝[>] 0,
      (∀ y z, c * dist x y ≤ R → c * dist x z ≤ R →
        |stableNorm (orbitSeminorm L x) (c • f y - c • f z) - c * dist y z| ≤ ε) ∧
      ∀ v, stableNorm (orbitSeminorm L x) v ≤ R - ε →
        ∃ y, c * dist x y ≤ R ∧ stableNorm (orbitSeminorm L x) (c • f y - v) ≤ ε := by
  classical
  obtain ⟨D, hD⟩ := hD
  have hD0 : 0 ≤ D := let ⟨_, h⟩ := hD x; dist_nonneg.trans h
  choose r₀ hr₀ using hD
  let r : X → L := fun y ↦ if y = x then 0 else r₀ y
  have hr (y : X) : dist (r y +ᵥ x) y ≤ D := by
    by_cases hy : y = x
    · simp [r, hy, hD0]
    · simpa [r, hy] using hr₀ y
  set p := orbitSeminorm L x with hp
  set N := stableNorm p with hNdef
  obtain ⟨a, ha, haN⟩ := exists_mul_norm_le hN
  obtain ⟨K, hK, hKN⟩ := exists_seminorm_le_mul_norm N
  obtain ⟨ρ, E, hE0, hE, -⟩ := exists_rounding L
  -- the estimate `p ≤ (1 + δ) N + C`
  have hest (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : L, p g ≤ (1 + δ) * N g + C := by
    obtain ⟨C, hC, h⟩ := exists_le_stableNorm_add p (mul_pos hδ ha)
    refine ⟨C, hC, fun g ↦ (h g).trans ?_⟩
    have := mul_le_mul_of_nonneg_left (haN g) hδ.le
    rw [← mul_assoc] at this
    change N g + δ * a * ‖(g : V)‖ + C ≤ _
    linarith
  have hdist (y z : X) : |dist y z - p (r y - r z)| ≤ 2 * D := by
    rw [hp, orbitSeminorm_sub, dist_comm (r z +ᵥ x)]
    have h4 := dist_triangle4 (r y +ᵥ x) y z (r z +ᵥ x)
    have h5 := dist_triangle4 y (r y +ᵥ x) (r z +ᵥ x) z
    have h6 := hr y
    have h7 := hr z
    rw [dist_comm z] at h4
    rw [dist_comm y (r y +ᵥ x)] at h5
    rw [abs_le]
    constructor <;> linarith
  refine ⟨fun y ↦ r y, by simp [r], fun y ↦ (r y).2, fun R hR ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδR⟩ : ∃ δ > 0, δ * (4 * R) ≤ ε / 2 :=
    ⟨ε / 2 / (4 * R), by positivity, by field_simp; rfl⟩
  obtain ⟨C, hC, hCp⟩ := hest δ hδ
  have hsmall (B : ℝ) (η : ℝ) (hη : 0 < η) : ∀ᶠ c : ℝ in 𝓝[>] 0, c * B ≤ η := by
    have h1 : Tendsto (fun c : ℝ ↦ c * B) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const B).tendsto' 0 0 (zero_mul B)).mono_left nhdsWithin_le_nhds
    exact h1.eventually_le_const hη
  filter_upwards [self_mem_nhdsWithin, hsmall (2 * D + C + δ * (2 * D)) (ε / 2) (by positivity),
    hsmall (D + K * E) (ε / 2) (by positivity), hsmall ((1 + δ) * (K * E) + C + D) (ε / 2)
      (by positivity)] with c hc h1 h2 h3
  have hc' : (0 : ℝ) < c := hc
  have hNc (v : V) : N (c • v) = c * N v := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc']
  refine ⟨fun y z hy hz ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← smul_sub, hNc, ← mul_sub, abs_mul, abs_of_pos hc']
    have e1 := abs_le.1 (hdist y z)
    have e2 : N ((r y : V) - r z) ≤ p (r y - r z) := stableNorm_le p (r y - r z)
    have e3 : p (r y - r z) ≤ (1 + δ) * N ((r y : V) - r z) + C := hCp (r y - r z)
    have e4 : c * dist y z ≤ 2 * R := by
      have := mul_le_mul_of_nonneg_left (dist_triangle_left y z x) hc'.le
      linarith
    have e5 : δ * (c * N ((r y : V) - r z)) ≤ δ * (2 * R + c * (2 * D)) := by
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      have := mul_le_mul_of_nonneg_left (show N ((r y : V) - r z) ≤ dist y z + 2 * D by linarith)
        hc'.le
      linarith
    have e6 : |N ((r y : V) - r z) - dist y z| ≤ δ * N ((r y : V) - r z) + C + 2 * D := by
      have := mul_nonneg hδ.le (apply_nonneg N ((r y : V) - r z))
      rw [abs_le]
      constructor <;> linarith
    refine (mul_le_mul_of_nonneg_left e6 hc'.le).trans ?_
    nlinarith
  · let g : L := ρ (c⁻¹ • v)
    have e1 : N ((g : V) - c⁻¹ • v) ≤ K * E :=
      (hKN _).trans (mul_le_mul_of_nonneg_left (hE _) hK.le)
    have e2 : c * N g ≤ N v + c * (K * E) := by
      have h4 : N g ≤ N (c⁻¹ • v) + K * E := by
        linarith [le_abs_self (N g - N (c⁻¹ • v)), abs_sub_map_le_sub N (g : V) (c⁻¹ • v)]
      have h5 : c * N (c⁻¹ • v) = N v := by rw [← hNc, smul_inv_smul₀ hc'.ne']
      have := mul_le_mul_of_nonneg_left h4 hc'.le
      linarith
    refine ⟨g +ᵥ x, ?_, ?_⟩
    · have e3 : c * p g ≤ c * ((1 + δ) * N g + C) := mul_le_mul_of_nonneg_left (hCp g) hc'.le
      have e4 : δ * (c * N g) ≤ δ * (N v + c * (K * E)) := mul_le_mul_of_nonneg_left e2 hδ.le
      have e5 : δ * N v ≤ δ * R := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      have e6 : δ * R ≤ ε / 2 := by nlinarith [mul_pos hδ hR]
      have e7 : 0 ≤ c * D := by positivity
      change c * p g ≤ R
      nlinarith
    · have e3 : N ((r (g +ᵥ x) : V) - g) ≤ D := by
        refine (stableNorm_le p (r (g +ᵥ x) - g)).trans ?_
        rw [hp, orbitSeminorm_sub, dist_comm]
        exact hr _
      have e4 : c • (r (g +ᵥ x) : V) - v = c • ((r (g +ᵥ x) : V) - c⁻¹ • v) := by
        rw [smul_sub, smul_inv_smul₀ hc'.ne']
      rw [e4, hNc]
      have e5 : N ((r (g +ᵥ x) : V) - c⁻¹ • v) ≤ D + K * E := by
        refine le_trans ?_ (add_le_add e3 e1)
        simpa using map_add_le_add N ((r (g +ᵥ x) : V) - g) ((g : V) - c⁻¹ • v)
      exact ((mul_le_mul_of_nonneg_left e5 hc'.le).trans h2).trans (by linarith)

/-! ### Actions on length spaces -/

variable [IsLengthSpace X] {x : X}

/-- **The stable norm is a norm**, for an action of a lattice on a length space such that the orbit
of `x` is a net and only finitely many elements of the lattice move `x` by at most `r`. -/
theorem exists_mul_norm_le_stableNorm_orbit (hD : ∃ D : ℝ, ∀ y : X, ∃ g : L, dist (g +ᵥ x) y ≤ D)
    (hfin : ∀ r, {g : L | dist x (g +ᵥ x) ≤ r}.Finite) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : V, a * ‖v‖ ≤ stableNorm (orbitSeminorm L x) v :=
  let ⟨_, hD⟩ := hD
  exists_mul_norm_le_stableNorm (isRoughlyGeodesicSeminorm_orbitSeminorm
    isRoughlyGeodesicWith_one_of_isLengthSpace hD) hfin

/-- **Theorem of D. Burago**: for an action of a lattice on a length space such that the orbit of
`x` is a net and only finitely many elements of the lattice move `x` by at most `r`, the distances
`dist x (g +ᵥ x)` differ from the stable norm by a bounded function. (D. Burago, *Periodic metrics*,
1992; see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Remark 8.5.9.) -/
theorem exists_le_stableNorm_orbit_add_const
    (hD : ∃ D : ℝ, ∀ y : X, ∃ g : L, dist (g +ᵥ x) y ≤ D)
    (hfin : ∀ r, {g : L | dist x (g +ᵥ x) ≤ r}.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : L, dist x (g +ᵥ x) ≤ stableNorm (orbitSeminorm L x) g + C :=
  let ⟨_, hD⟩ := hD
  exists_le_stableNorm_add_const (isRoughlyGeodesicSeminorm_orbitSeminorm
    isRoughlyGeodesicWith_one_of_isLengthSpace hD) hfin

/-- **Theorem of D. Burago, second form**: a length space with an action of a lattice in `V` as in
`exists_le_stableNorm_orbit_add_const` is at finite Gromov–Hausdorff distance from the vector space
with the stable norm. The latter is given as a normed space `W` with a linear isomorphism `e` from
`V` for which `‖e v‖` is the stable norm of `v`. -/
theorem correspondenceEGHDist_ne_top_of_orbit
    (hD : ∃ D : ℝ, ∀ y : X, ∃ g : L, dist (g +ᵥ x) y ≤ D)
    (hfin : ∀ r, {g : L | dist x (g +ᵥ x) ≤ r}.Finite)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃ₗ[ℝ] W)
    (he : ∀ v, ‖e v‖ = stableNorm (orbitSeminorm L x) v) : correspondenceEGHDist X W ≠ ⊤ := by
  obtain ⟨C, hC, hCp⟩ := exists_le_stableNorm_orbit_add_const hD hfin
  obtain ⟨D, hD⟩ := hD
  have hD0 : 0 ≤ D := let ⟨_, h⟩ := hD x; dist_nonneg.trans h
  choose r hr using hD
  set N := stableNorm (orbitSeminorm L x) with hN
  obtain ⟨ρ, E, hE0, hE, -⟩ := exists_rounding L
  obtain ⟨K, hK, hKN⟩ := exists_seminorm_le_mul_norm N
  have hf : IsApproxIsometry (2 * D + C + K * E) fun y ↦ e (r y) := by
    refine ⟨fun y z ↦ ?_, fun w ↦ ?_⟩
    · have h1 := dist_triangle4 (r y +ᵥ x) y z (r z +ᵥ x)
      have h2 := dist_triangle4 y (r y +ᵥ x) (r z +ᵥ x) z
      rw [dist_comm z] at h1
      rw [dist_comm y (r y +ᵥ x)] at h2
      have h3 : dist (r y +ᵥ x) (r z +ᵥ x) = orbitSeminorm L x (r y - r z) := by
        rw [orbitSeminorm_sub, dist_comm]
      have h4 : N ((r y : V) - r z) ≤ orbitSeminorm L x (r y - r z) := stableNorm_le _ (r y - r z)
      have h5 : orbitSeminorm L x (r y - r z) ≤ N ((r y : V) - r z) + C := hCp (r y - r z)
      have h6 : 0 ≤ K * E := by positivity
      rw [dist_eq_norm, ← map_sub, he, abs_le]
      constructor <;> linarith [hr y, hr z]
    · let g : L := ρ (e.symm w)
      refine ⟨g +ᵥ x, ?_⟩
      have h1 : N ((r (g +ᵥ x) : V) - g) ≤ D := by
        refine (stableNorm_le _ (r (g +ᵥ x) - g)).trans ?_
        rw [orbitSeminorm_sub, dist_comm]
        exact hr _
      have h2 : N ((g : V) - e.symm w) ≤ K * E :=
        (hKN _).trans (mul_le_mul_of_nonneg_left (hE _) hK.le)
      have h3 : e (r (g +ᵥ x)) - w = e (((r (g +ᵥ x) : V) - g) + ((g : V) - e.symm w)) := by simp
      rw [dist_eq_norm, h3, he]
      linarith [map_add_le_add N ((r (g +ᵥ x) : V) - g) ((g : V) - e.symm w)]
  exact ne_top_of_le_ne_top (by simp) hf.correspondenceEGHDist_le

end Action

end TopComb.PeriodicMetrics
