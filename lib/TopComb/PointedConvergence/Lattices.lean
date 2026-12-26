module

public import TopComb.PointedConvergence.Cones
public import TopComb.PeriodicMetrics.PeriodicMetric
public import TopComb.PeriodicMetrics.WordMetrics
public import TopComb.PeriodicMetrics.AsymptoticCone

/-!
# Asymptotic cones of lattices

Let `V` be a vector space of finite dimension, `L` a lattice in `V`, and let `L` act by isometries
on a metric space `X`, such that every point of `X` has bounded distance from the orbit of a point
`x`. If the stable norm of the orbit is a norm, then `V` with the stable norm is the
Gromov–Hausdorff asymptotic cone of `X`. This holds for every lattice with an invariant metric, for
periodic length metrics on `V`, and for free abelian groups with the word metric of a finite set of
generators, where the unit ball of the norm is the convex hull of the generators.

## Main results

* `isAsymptoticCone_of_orbit`: spaces with an action of a lattice.
* `isAsymptoticCone_lattice`: lattices with an invariant metric.
* `isAsymptoticCone_periodicMetric`, `exists_isAsymptoticCone_periodicMetric`: periodic metrics.
* `exists_wordMetric_bounds`, `isAsymptoticCone_wordMetric`: word metrics.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.2.12,
  Theorem 8.5.4 and Remark 8.5.5
-/

@[expose] public section

open Filter Metric Module Set Topology TauCeti TopComb.MetricConvergence TopComb.PeriodicMetrics

open scoped Pointwise

universe u

namespace TopComb.PointedConvergence

/-- A seminorm that vanishes only at `0` is a norm: the vector space with this norm is a normed
space `W`, with an isomorphism from `V` to `W`. -/
theorem exists_normedSpace_of_seminorm {V : Type u} [AddCommGroup V] [Module ℝ V] (N : Seminorm ℝ V)
    (hN : ∀ v, N v = 0 → v = 0) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (e : V ≃ₗ[ℝ] W),
      ∀ v, ‖e v‖ = N v := by
  let _ : Norm V := ⟨N⟩
  have hcore : NormedSpace.Core ℝ V :=
    { norm_nonneg := fun v ↦ apply_nonneg N v
      norm_smul := fun c v ↦ map_smul_eq_mul N c v
      norm_triangle := fun v w ↦ map_add_le_add N v w
      norm_eq_zero_iff := fun v ↦ ⟨hN v, fun hv ↦ by rw [hv]; exact map_zero N⟩ }
  let _ := NormedAddCommGroup.ofCore hcore
  exact ⟨V, _, NormedSpace.ofCore hcore, LinearEquiv.refl ℝ V, fun _ ↦ rfl⟩

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Asymptotic cones of spaces with an action of a lattice.** Let the lattice `L` in `V` act by
isometries on `X`, let every point of `X` have bounded distance from the orbit of `x`, and let the
stable norm `N` of the orbit be a norm. Then the normed space `(V, N)` is the Gromov–Hausdorff
asymptotic cone of `X`. The space `(V, N)` is given as a normed space `W` with an isomorphism
`e : V → W` such that `‖e v‖ = N v` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Theorem 8.5.4 (2) and Remark 8.5.5). -/
theorem isAsymptoticCone_of_orbit {X : Type*} [PseudoMetricSpace X] [AddAction L X]
    [IsIsometricVAdd L X] {x : X} (hD : ∃ D : ℝ, ∀ y : X, ∃ g : L, dist (g +ᵥ x) y ≤ D)
    (e : V ≃ₗ[ℝ] W) (he : ∀ v, ‖e v‖ = stableNorm (orbitSeminorm L x) v) (p : X) :
    IsAsymptoticCone p (0 : W) := by
  refine (isAsymptoticCone_iff_base p x).2 ?_
  obtain ⟨f, hf0, -, hf⟩ := exists_asymptoticCone hD fun v hv ↦ by
    rwa [← he, norm_eq_zero, map_eq_zero_iff e e.injective] at hv
  refine tendstoPointed_of_forall_ge 1 1 fun r hr ε hε _ ↦ ?_
  filter_upwards [hf r (by linarith) ε hε, self_mem_nhdsWithin] with c hc hc0
  have hc0 : 0 < c := hc0
  have hball (y : X) : toScaled c y ∈ closedBall (toScaled c x) r ↔ c * dist x y ≤ r := by
    rw [toScaled_mem_closedBall_iff, abs_of_pos hc0, dist_comm]
  refine ⟨fun y ↦ e (c • f ((toScaled c).symm y)), ?_⟩
  rw [one_mul]
  refine ⟨by simp [hf0], (toScaled c).surjective.forall.2 fun y hy ↦
    (toScaled c).surjective.forall.2 fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, dist_eq_norm, ← map_sub, he, dist_toScaled,
      abs_of_pos hc0]
    exact hc.1 y z ((hball y).1 hy) ((hball z).1 hz)
  · obtain ⟨y, hy, hyw⟩ := hc.2 (e.symm w) (by
      rw [← he, e.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 hw)
    refine ⟨toScaled c y, (hball y).2 hy, ?_⟩
    rw [Equiv.symm_apply_apply, dist_eq_norm]
    rwa [← he, map_sub, e.apply_symm_apply] at hyw

/-- **The asymptotic cone of a lattice with an invariant metric.** Let `X` be the lattice `L` with
an invariant metric, written as a seminorm `p g = d (0, g)`, and let the stable norm of `p` be a
norm. Then `V` with the stable norm is the Gromov–Hausdorff asymptotic cone of `X` (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 8.5.4 (2)). -/
theorem isAsymptoticCone_lattice {p : AddGroupSeminorm L} {X : Type*} [PseudoMetricSpace X]
    (φ : X ≃ L) (hφ : ∀ x y, dist x y = p (φ x - φ y)) (e : V ≃ₗ[ℝ] W)
    (he : ∀ v, ‖e v‖ = stableNorm p v) (x : X) : IsAsymptoticCone x (0 : W) := by
  let _ : AddAction L X :=
    { vadd := fun g y ↦ φ.symm (g + φ y)
      zero_vadd := fun y ↦ by change φ.symm (0 + φ y) = y; simp
      add_vadd := fun g h y ↦ by
        change φ.symm (g + h + φ y) = φ.symm (g + φ (φ.symm (h + φ y)))
        simp [add_assoc] }
  have hvadd (g : L) (y : X) : g +ᵥ y = φ.symm (g + φ y) := rfl
  have : IsIsometricVAdd L X := ⟨fun g ↦ Isometry.of_dist_eq fun y z ↦ by
    simp only [hvadd, hφ, Equiv.apply_symm_apply, add_sub_add_left_eq_sub]⟩
  have horb : orbitSeminorm L x = p := by
    ext g
    rw [orbitSeminorm_apply, hvadd, hφ, Equiv.apply_symm_apply, sub_add_cancel_right,
      map_neg_eq_map]
  refine isAsymptoticCone_of_orbit (x := x) ⟨0, fun y ↦ ⟨φ y - φ x, ?_⟩⟩ e
    (by simpa only [horb] using he) x
  rw [hvadd, sub_add_cancel, Equiv.symm_apply_apply, dist_self]

/-- **The asymptotic cone of a periodic metric.** For a metric on `V` that is invariant under the
lattice `L` and induces the topology of `V`, and whose stable norm is a norm, the space `V` with the
stable norm is the Gromov–Hausdorff asymptotic cone (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Remark 8.5.5). -/
theorem isAsymptoticCone_periodicMetric (d : PeriodicMetric L) (e : V ≃ₗ[ℝ] W)
    (he : ∀ v, ‖e v‖ = d.stableNorm v) (x : d.Space) : IsAsymptoticCone x (0 : W) :=
  isAsymptoticCone_of_orbit (exists_forall_exists_dist_vadd_le (G := L) (d.toSpace 0)) e he x

/-- **Periodic length metrics have an asymptotic cone**: the stable norm of a periodic length metric
is a norm, and `V` with this norm is the Gromov–Hausdorff asymptotic cone (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Remark 8.5.5). -/
theorem exists_isAsymptoticCone_periodicMetric (d : PeriodicMetric L) [IsLengthSpace d.Space] :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (e : V ≃ₗ[ℝ] W),
      (∀ v, ‖e v‖ = d.stableNorm v) ∧ ∀ x : d.Space, IsAsymptoticCone x (0 : W) := by
  obtain ⟨W, _, _, e, he⟩ := exists_normedSpace_of_seminorm d.stableNorm
    fun _ hv ↦ d.eq_zero_of_stableNorm_eq_zero hv
  exact ⟨W, _, _, e, he, isAsymptoticCone_periodicMetric d e he⟩

/-! ### Word metrics -/

section WordMetrics

variable {S : Set L}

private theorem seminorm_le_of_unitBall_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p q : Seminorm ℝ E} (h : ∀ v, q v ≤ 1 → p v ≤ 1) (v : E) : p v ≤ q v := by
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  have ht0 : 0 < t := (apply_nonneg q v).trans_lt ht
  have h1 := h (t⁻¹ • v) (by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ ht0]
    exact ht.le)
  rwa [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ ht0] at h1

/-- Let `S` be a finite symmetric set of generators of the lattice `L`. A norm on `V` whose closed
unit ball is the convex hull of `S` is the stable norm of the word metric of `S`. The norm is given
by an isomorphism `e` to a normed space `W`. -/
theorem norm_eq_stableNorm_wordSeminorm (hS : AddSubgroup.closure S = ⊤) (hfin : S.Finite)
    (hsymm : -S = S) (e : V ≃ₗ[ℝ] W)
    (he : {v : V | ‖e v‖ ≤ 1} = convexHull ℝ ((↑) '' S)) (v : V) :
    ‖e v‖ = stableNorm (wordSeminorm S hS) v := by
  have hne : S.Nonempty := by
    have h0 : (0 : V) ∈ convexHull ℝ ((↑) '' S : Set V) := by
      rw [← he, mem_ofPred_eq, map_zero, norm_zero]
      exact zero_le_one
    exact image_nonempty.1 (convexHull_nonempty_iff.1 ⟨0, h0⟩)
  have h := closedBall_stableNorm_wordSeminorm hS hfin hne
  rw [hsymm, union_self, ← he] at h
  let q : Seminorm ℝ V := (normSeminorm ℝ W).comp e.toLinearMap
  exact le_antisymm
    (seminorm_le_of_unitBall_subset (p := q) (fun v hv ↦ (Set.ext_iff.1 h v).1 hv) v)
    (seminorm_le_of_unitBall_subset (q := q) (fun v hv ↦ (Set.ext_iff.1 h v).2 hv) v)

/-- There is a norm on `V` whose closed unit ball is the convex hull of a given finite symmetric set
of generators of a lattice. -/
theorem exists_normedSpace_unitBall_eq_convexHull (hS : AddSubgroup.closure S = ⊤)
    (hfin : S.Finite) (hne : S.Nonempty) (hsymm : -S = S) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (e : V ≃ₗ[ℝ] W),
      {v : V | ‖e v‖ ≤ 1} = convexHull ℝ ((↑) '' S) := by
  obtain ⟨a, ha, h⟩ := exists_mul_norm_le_stableNorm_wordSeminorm (V := V) hS hfin
  obtain ⟨W, _, _, e, he⟩ := exists_normedSpace_of_seminorm (stableNorm (V := V)
    (wordSeminorm S hS)) fun v hv ↦ norm_le_zero_iff.1 <|
      nonpos_of_mul_nonpos_right ((h v).trans_eq hv) ha
  refine ⟨W, _, _, e, ?_⟩
  simp only [he]
  rw [closedBall_stableNorm_wordSeminorm hS hfin hne, hsymm, union_self]

/-- **Word metrics and norms.** Let `S` be a finite symmetric set of generators of the lattice `L`,
and let the closed unit ball of a norm on `V` be the convex hull of `S`. The norm is given by an
isomorphism `e` to a normed space `W`. Let `X` be the lattice with the word metric `d` of `S`. Then
there is a constant `C` such that `‖x - y‖ ≤ d (x, y) ≤ ‖x - y‖ + C` for all `x` and `y`, and the
Gromov–Hausdorff distance of `X` and `W` is at most `C` (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Exercise 8.2.12). -/
theorem exists_wordMetric_bounds (hS : AddSubgroup.closure S = ⊤) (hfin : S.Finite)
    (hsymm : -S = S) (e : V ≃ₗ[ℝ] W) (he : {v : V | ‖e v‖ ≤ 1} = convexHull ℝ ((↑) '' S))
    {X : Type*} [MetricSpace X] (φ : X ≃ L)
    (hφ : ∀ x y, dist x y = wordSeminorm S hS (φ x - φ y)) :
    ∃ C : ℝ, (∀ x y : X, ‖e (φ x) - e (φ y)‖ ≤ dist x y ∧
      dist x y ≤ ‖e (φ x) - e (φ y)‖ + C) ∧ correspondenceEGHDist X W ≤ ENNReal.ofReal C := by
  have hN := norm_eq_stableNorm_wordSeminorm hS hfin hsymm e he
  obtain ⟨C, hC, h⟩ := exists_wordSeminorm_le_stableNorm_add_const (V := V) hS hfin
  have hfinite := correspondenceEGHDist_ne_top_of_le_stableNorm_add h φ hφ e hN
  refine ⟨max C (correspondenceEGHDist X W).toReal, fun x y ↦ ?_, ?_⟩
  · have h1 := stableNorm_le (wordSeminorm S hS) (φ x - φ y)
    have h2 := h (φ x - φ y)
    rw [← hN, Submodule.coe_sub, map_sub e, ← hφ] at h1 h2
    exact ⟨h1, h2.trans (add_le_add_right (le_max_left _ _) _)⟩
  · exact (ENNReal.ofReal_toReal hfinite).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- **The asymptotic cone of a word metric.** Let `S` be a finite symmetric set of generators of the
lattice `L`, and let the closed unit ball of a norm on `V` be the convex hull of `S`. The norm is
given by an isomorphism `e` to a normed space `W`. Then `W` is the Gromov–Hausdorff asymptotic cone
of `L` with the word metric of `S` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 8.2.12). -/
theorem isAsymptoticCone_wordMetric (hS : AddSubgroup.closure S = ⊤) (hfin : S.Finite)
    (hsymm : -S = S) (e : V ≃ₗ[ℝ] W) (he : {v : V | ‖e v‖ ≤ 1} = convexHull ℝ ((↑) '' S))
    {X : Type*} [PseudoMetricSpace X] (φ : X ≃ L)
    (hφ : ∀ x y, dist x y = wordSeminorm S hS (φ x - φ y)) (x : X) :
    IsAsymptoticCone x (0 : W) :=
  isAsymptoticCone_lattice φ hφ e (norm_eq_stableNorm_wordSeminorm hS hfin hsymm e he) x

end WordMetrics

end TopComb.PointedConvergence
