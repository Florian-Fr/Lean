module

public import TopComb.QuasiIsometries.Growth
public import TopComb.BorsukUlam
public import TopComb.Geometry.HyperbolicSpace
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean and hyperbolic spaces of different dimensions are not quasi-isometric

A map into a normed space, or into hyperbolic space, that changes by at most `δ` near every point is
at distance at most `δ` from a continuous map. For normed spaces this is a partition of unity; for
hyperbolic space the convex combinations are taken in the ambient space of the hyperboloid model and
projected back to the hyperboloid, which does not increase the distances from the points under
consideration beyond `δ`.

Let `f` be a quasi-isometric embedding of a space of dimension `m` into a space of dimension
`n < m`, both normed or hyperbolic. The restriction of `f` to a large sphere is close to a
continuous map, and by the theorem of Borsuk and Ulam this map takes the same value at two antipodal
points, whose distance is large. So there are no such embeddings; in particular `ℝ ^ m` and `ℝ ^ n`,
and the hyperbolic spaces of dimensions `m` and `n`, are not quasi-isometric for `m ≠ n` (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 8.3.6 and Exercise 8.3.7).

A hyperbolic space of dimension at least `2` has no quasi-isometric embedding into a normed space of
any finite dimension, because the number of points of a separated set in a ball can grow
exponentially with the radius.

## Main results

* `exists_continuous_dist_le_normedSpace`, `exists_continuous_dist_le_hyperbolicSpace`
* `not_isQuasiIsometricEmbedding_normedSpace`, `not_isQuasiIsometricEmbedding_hyperbolicSpace`,
  `not_isQuasiIsometricEmbedding_normedSpace_hyperbolicSpace`,
  `not_isQuasiIsometricEmbedding_hyperbolicSpace_normedSpace`
* `finrank_eq_of_isQuasiIsometric_normedSpace`, `finrank_eq_of_isQuasiIsometric_hyperbolicSpace`
* `natCast_le_packingNumber_closedBall_origin`,
  `not_isQuasiIsometricEmbedding_hyperbolicSpace_normedSpace_of_two_le`
-/

@[expose] public section

open Set Metric Module Filter TauCeti Real
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace TopComb.QuasiIsometries

/-! ### Continuous approximation -/

section Approximation

variable {S : Type*} [TopologicalSpace S] [NormalSpace S] [ParacompactSpace S] {δ : ℝ}

/-- A map into a normed space that changes by at most `δ` near every point is at distance at most
`δ` from a continuous map. -/
theorem exists_continuous_dist_le_normedSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : S → F}
    (h : ∀ s, ∀ᶠ s' in 𝓝 s, dist (φ s) (φ s') ≤ δ) :
    ∃ g : S → F, Continuous g ∧ ∀ s, dist (g s) (φ s) ≤ δ := by
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun s ↦ closedBall (φ s) δ) (fun s ↦ convex_closedBall _ _) fun s ↦ ⟨φ s, h s⟩
  exact ⟨g, g.continuous, hg⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The points of `ℝ × E` above the hyperboloid. -/
private def aboveHyperboloid (E : Type*) [NormedAddCommGroup E] :
    Set (ℝ × E) :=
  {v | √(1 + ‖v.2‖ ^ 2) ≤ v.1}

omit [InnerProductSpace ℝ E] in
private theorem norm_toLp_eq (x : E) :
    √(1 + ‖x‖ ^ 2) = ‖(WithLp.toLp 2 ((1 : ℝ), x) : WithLp 2 (ℝ × E))‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp

private theorem convex_aboveHyperboloid : Convex ℝ (aboveHyperboloid E) := by
  intro v hv w hw a b ha hb hab
  change √(1 + ‖a • v.2 + b • w.2‖ ^ 2) ≤ a * v.1 + b * w.1
  have h1 : (WithLp.toLp 2 ((1 : ℝ), a • v.2 + b • w.2) : WithLp 2 (ℝ × E)) =
      a • WithLp.toLp 2 ((1 : ℝ), v.2) + b • WithLp.toLp 2 ((1 : ℝ), w.2) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [hab]
  rw [norm_toLp_eq, h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, ← norm_toLp_eq, ← norm_toLp_eq, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb]
  have hv' : √(1 + ‖v.2‖ ^ 2) ≤ v.1 := hv
  have hw' : √(1 + ‖w.2‖ ^ 2) ≤ w.1 := hw
  gcongr

omit [InnerProductSpace ℝ E] in
private theorem one_le_minkowskiNormSq {v : ℝ × E} (hv : v ∈ aboveHyperboloid E) :
    0 < v.1 ∧ 1 ≤ minkowskiNormSq v := by
  have h1 : √(1 + ‖v.2‖ ^ 2) ≤ v.1 := hv
  have h2 : 0 < √(1 + ‖v.2‖ ^ 2) := by positivity
  refine ⟨h2.trans_le h1, ?_⟩
  have h3 := pow_le_pow_left₀ h2.le h1 2
  rw [sq_sqrt (by positivity)] at h3
  rw [minkowskiNormSq_def]
  linarith

omit [InnerProductSpace ℝ E] in
private theorem mem_aboveHyperboloid {v : ℝ × E} (hv : v ∈ hyperboloid E) :
    v ∈ aboveHyperboloid E := by
  obtain ⟨h1, h2⟩ := mem_hyperboloid.1 hv
  rw [minkowskiNormSq_def] at h2
  change √(1 + ‖v.2‖ ^ 2) ≤ v.1
  rw [show 1 + ‖v.2‖ ^ 2 = v.1 ^ 2 by linarith, sqrt_sq h1.le]

/-- A map into hyperbolic space that changes by at most `δ` near every point is at distance at most
`δ` from a continuous map. -/
theorem exists_continuous_dist_le_hyperbolicSpace {φ : S → HyperbolicSpace E}
    (h : ∀ s, ∀ᶠ s' in 𝓝 s, dist (φ s) (φ s') ≤ δ) :
    ∃ g : S → HyperbolicSpace E, Continuous g ∧ ∀ s, dist (g s) (φ s) ≤ δ := by
  have hδ (s : S) : 0 ≤ δ := by simpa using (h s).self_of_nhds
  obtain ⟨G, hG⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun s ↦ aboveHyperboloid E ∩ {v | -lorentz E (φ s) v ≤ cosh δ})
    (fun s ↦ convex_aboveHyperboloid.inter
      (convex_halfSpace_le (f := fun v ↦ -lorentz E (φ s) v) (-lorentz E (φ s)).isLinear _))
    fun s ↦ ⟨φ s, (h s).mono fun s' hs' ↦ ⟨mem_aboveHyperboloid (φ s).coe_mem, by
      change -lorentz E (φ s') (φ s) ≤ cosh δ
      rw [← HyperbolicSpace.cosh_dist, cosh_le_cosh, abs_of_nonneg dist_nonneg,
        abs_of_nonneg (hδ s),
        dist_comm]
      exact hs'⟩⟩
  have hN (s : S) := one_le_minkowskiNormSq (hG s).1
  have hN0 (s : S) : 0 < √(minkowskiNormSq (G s)) := sqrt_pos.2 (one_pos.trans_le (hN s).2)
  let ν (s : S) : ℝ × E := (√(minkowskiNormSq (G s)))⁻¹ • G s
  have hν (s : S) : ν s ∈ hyperboloid E := by
    refine mem_hyperboloid.2 ⟨mul_pos (inv_pos.2 (hN0 s)) (hN s).1, ?_⟩
    have h1 := sq_sqrt (zero_le_one.trans (hN s).2)
    have h2 : minkowskiNormSq (ν s) = (√(minkowskiNormSq (G s)))⁻¹ ^ 2 * minkowskiNormSq (G s) := by
      simp only [ν, minkowskiNormSq_def, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul,
        norm_inv,
        Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
      ring
    rw [h2, inv_pow, h1, inv_mul_cancel₀ (one_pos.trans_le (hN s).2).ne']
  have hνc : Continuous ν := ((continuous_sqrt.comp
    (continuous_minkowskiNormSq.comp G.continuous)).inv₀ fun s ↦ (hN0 s).ne').smul G.continuous
  refine ⟨fun s ↦ HyperbolicSpace.ofHyperboloid ⟨ν s, hν s⟩,
    HyperbolicSpace.continuous_ofHyperboloid.comp (hνc.subtype_mk hν), fun s ↦ ?_⟩
  rw [dist_comm, ← abs_of_nonneg (dist_nonneg (x := φ s)), ← abs_of_nonneg (hδ s), ← cosh_le_cosh,
    HyperbolicSpace.cosh_dist]
  change -lorentz E (φ s) ((√(minkowskiNormSq (G s)))⁻¹ • G s) ≤ cosh δ
  rw [map_smul, smul_eq_mul, ← mul_neg]
  have h1 : (√(minkowskiNormSq (G s)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 (hN s).2)
  calc _ ≤ (√(minkowskiNormSq (G s)))⁻¹ * cosh δ := by gcongr; exact (hG s).2
    _ ≤ 1 * cosh δ := by gcongr
    _ = cosh δ := one_mul _

end Approximation

/-! ### Large spheres -/

section Spheres

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {k : ℕ}

/-- Let `X` contain continuous images of the `k`-sphere on which antipodal points have arbitrarily
large distances, and let `Y` be a space such that maps of the `k`-sphere to `Y` can be approximated
by continuous ones, and every continuous map identifies two antipodal points. Then there is no
quasi-isometric embedding of `X` into `Y`. -/
theorem not_isQuasiIsometricEmbedding_of_spheres
    (hX : ∀ R : ℝ, ∃ ι : Examples.Sphere k → X, Continuous ι ∧ ∀ s, R ≤ dist (ι s) (ι (-s)))
    (hY : ∀ (δ : ℝ) (φ : Examples.Sphere k → Y), (∀ s, ∀ᶠ s' in 𝓝 s, dist (φ s) (φ s') ≤ δ) →
      ∃ g : Examples.Sphere k → Y, Continuous g ∧ ∀ s, dist (g s) (φ s) ≤ δ)
    (hBU : ∀ g : Examples.Sphere k → Y, Continuous g → ∃ s, g s = g (-s)) {L C : ℝ} (f : X → Y) :
    ¬ IsQuasiIsometricEmbedding L C f := by
  intro hf
  have hL := hf.pos
  obtain ⟨ι, hι, hR⟩ := hX (L * (2 * (L + C) + C) + 1)
  obtain ⟨g, hg, hgf⟩ := hY (L + C) (f ∘ ι) fun s ↦ by
    filter_upwards [hι.continuousAt (closedBall_mem_nhds (ι s) one_pos)] with s' hs'
    refine (hf.dist_le _ _).trans ?_
    have h1 : dist (ι s) (ι s') ≤ 1 := by rw [dist_comm]; exact hs'
    have : L * dist (ι s) (ι s') ≤ L * 1 := by gcongr
    linarith
  obtain ⟨s, hs⟩ := hBU g hg
  have h2 := dist_triangle_left (f (ι s)) (f (ι (-s))) (g s)
  have h3 : dist (g s) (f (ι s)) ≤ L + C := hgf s
  have h4 : dist (g s) (f (ι (-s))) ≤ L + C := hs ▸ hgf (-s)
  have h5 := hf.le_dist (ι s) (ι (-s))
  have h6 : L⁻¹ * dist (ι s) (ι (-s)) ≤ 2 * (L + C) + C := by linarith
  rw [inv_mul_le_iff₀ hL] at h6
  linarith [hR s]

end Spheres

section Spaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private theorem exists_spheres_normedSpace {k : ℕ} (hk : finrank ℝ E = k + 1) (R : ℝ) :
    ∃ ι : Examples.Sphere k → E, Continuous ι ∧ ∀ s, R ≤ dist (ι s) (ι (-s)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let e : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hk])
  let K : ℝ := ‖(e.symm : E →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))‖
  have hK0 : 0 ≤ K := norm_nonneg _
  refine ⟨fun s ↦ (|R| * K) • e s, by fun_prop, fun s ↦ ?_⟩
  have h1 : 1 ≤ K * ‖e s‖ := by
    have h2 := (e.symm : E →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))).le_opNorm (e s)
    rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, mem_sphere_zero_iff_norm.1 s.2] at h2
    exact h2
  have h3 : (|R| * K) • e s - (|R| * K) • e (-s : Examples.Sphere k) = (2 * (|R| * K)) • e s := by
    rw [coe_neg_sphere, map_neg]
    module
  rw [dist_eq_norm, h3, norm_smul, Real.norm_of_nonneg (by positivity)]
  nlinarith [le_abs_self R, abs_nonneg R, mul_le_mul_of_nonneg_left h1 (abs_nonneg R)]

/-- The point of hyperbolic space at distance `r` from the origin in the direction of the unit
vector `u`. -/
private noncomputable def polar (r : ℝ) {u : V} (hu : ‖u‖ = 1) : HyperbolicSpace V :=
  HyperbolicSpace.ofHyperboloid ⟨(cosh r, sinh r • u), by
    refine mem_hyperboloid.2 ⟨cosh_pos r, ?_⟩
    rw [minkowskiNormSq_def, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, cosh_sq]
    ring⟩

private theorem cosh_dist_polar (r : ℝ) {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    cosh (dist (polar r hu) (polar r hv)) = 1 + sinh r ^ 2 * (1 - ⟪u, v⟫) := by
  rw [HyperbolicSpace.cosh_dist]
  change -lorentz V (cosh r, sinh r • u) (cosh r, sinh r • v) = _
  rw [lorentz_apply]
  simp only [real_inner_smul_left, real_inner_smul_right]
  linear_combination cosh_sq r

private theorem dist_origin_polar {r : ℝ} (hr : 0 ≤ r) {u : V} (hu : ‖u‖ = 1) :
    dist (HyperbolicSpace.origin) (polar r hu) = r := by
  have h := HyperbolicSpace.fst_eq_cosh_dist (polar r hu)
  change cosh r = _ at h
  have h1 := cosh_injOn (mem_Ici.2 hr) (mem_Ici.2 dist_nonneg) h
  exact h1.symm

private theorem exists_spheres_hyperbolicSpace {k : ℕ} (hk : finrank ℝ V = k + 1) (R : ℝ) :
    ∃ ι : Examples.Sphere k → HyperbolicSpace V, Continuous ι ∧ ∀ s, R ≤ dist (ι s) (ι (-s)) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let e : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hk)).repr.symm
  have he (s : Examples.Sphere k) : ‖e s‖ = 1 := by
    rw [e.norm_map, mem_sphere_zero_iff_norm.1 s.2]
  refine ⟨fun s ↦ polar |R| (he s), HyperbolicSpace.continuous_ofHyperboloid.comp
    (Continuous.subtype_mk (by fun_prop) _), fun s ↦ ?_⟩
  refine (le_abs_self R).trans ?_
  rw [← abs_of_nonneg (dist_nonneg (x := polar |R| (he s))), ← cosh_le_cosh]
  have h1 : ⟪e s, e (-s : Examples.Sphere k)⟫ = -1 := by
    rw [coe_neg_sphere, map_neg, inner_neg_right, real_inner_self_eq_norm_sq, he]
    norm_num
  rw [cosh_dist_polar, h1, ← cosh_abs R]
  nlinarith [cosh_sq |R|, one_le_cosh |R|]

private theorem exists_antipodal_eq_hyperbolicSpace {k : ℕ} (hk : finrank ℝ W ≤ k)
    {g : Examples.Sphere k → HyperbolicSpace W} (hg : Continuous g) : ∃ s, g s = g (-s) := by
  obtain ⟨s, hs⟩ := BorsukUlam.exists_antipodal_eq_finrank hk
    (continuous_snd.comp (HyperbolicSpace.continuous_coe.comp hg))
  refine ⟨s, HyperbolicSpace.coe_injective (Prod.ext ?_ hs)⟩
  obtain ⟨h1, h2⟩ := mem_hyperboloid.1 (g s).coe_mem
  obtain ⟨h3, h4⟩ := mem_hyperboloid.1 (g (-s)).coe_mem
  have hs' : ((g s : HyperbolicSpace W) : ℝ × W).2 = ((g (-s) : HyperbolicSpace W) : ℝ × W).2 := hs
  rw [minkowskiNormSq_def] at h2 h4
  rw [hs'] at h2
  exact (sq_eq_sq₀ h1.le h3.le).1 (by linarith)

variable {L C : ℝ}

/-- **There is no quasi-isometric embedding of a normed space into a normed space of smaller finite
dimension** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 8.3.6).
-/
theorem not_isQuasiIsometricEmbedding_normedSpace (h : finrank ℝ F < finrank ℝ E) (f : E → F) :
    ¬ IsQuasiIsometricEmbedding L C f := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  exact not_isQuasiIsometricEmbedding_of_spheres (k := finrank ℝ F + k)
    (exists_spheres_normedSpace hk) (fun _ _ ↦ exists_continuous_dist_le_normedSpace)
    (fun _ hg ↦ BorsukUlam.exists_antipodal_eq_finrank (Nat.le_add_right _ _) hg) f

/-- **There is no quasi-isometric embedding of a hyperbolic space into a hyperbolic space of smaller
dimension** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.3.7).
-/
theorem not_isQuasiIsometricEmbedding_hyperbolicSpace (h : finrank ℝ W < finrank ℝ V)
    (f : HyperbolicSpace V → HyperbolicSpace W) : ¬ IsQuasiIsometricEmbedding L C f := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  exact not_isQuasiIsometricEmbedding_of_spheres (k := finrank ℝ W + k)
    (exists_spheres_hyperbolicSpace hk) (fun _ _ ↦ exists_continuous_dist_le_hyperbolicSpace)
    (fun _ hg ↦ exists_antipodal_eq_hyperbolicSpace (Nat.le_add_right _ _) hg) f

/-- There is no quasi-isometric embedding of a normed space into a hyperbolic space of smaller
dimension. -/
theorem not_isQuasiIsometricEmbedding_normedSpace_hyperbolicSpace (h : finrank ℝ W < finrank ℝ E)
    (f : E → HyperbolicSpace W) : ¬ IsQuasiIsometricEmbedding L C f := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  exact not_isQuasiIsometricEmbedding_of_spheres (k := finrank ℝ W + k)
    (exists_spheres_normedSpace hk) (fun _ _ ↦ exists_continuous_dist_le_hyperbolicSpace)
    (fun _ hg ↦ exists_antipodal_eq_hyperbolicSpace (Nat.le_add_right _ _) hg) f

/-- There is no quasi-isometric embedding of a hyperbolic space into a normed space of smaller
finite dimension. For hyperbolic spaces of dimension at least `2` the condition on the dimensions is
not needed, see `not_isQuasiIsometricEmbedding_hyperbolicSpace_normedSpace_of_two_le`. -/
theorem not_isQuasiIsometricEmbedding_hyperbolicSpace_normedSpace (h : finrank ℝ F < finrank ℝ V)
    (f : HyperbolicSpace V → F) : ¬ IsQuasiIsometricEmbedding L C f := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  exact not_isQuasiIsometricEmbedding_of_spheres (k := finrank ℝ F + k)
    (exists_spheres_hyperbolicSpace hk) (fun _ _ ↦ exists_continuous_dist_le_normedSpace)
    (fun _ hg ↦ BorsukUlam.exists_antipodal_eq_finrank (Nat.le_add_right _ _) hg) f

/-- **Quasi-isometric normed spaces of finite dimension have the same dimension.** -/
theorem finrank_eq_of_isQuasiIsometric_normedSpace [FiniteDimensional ℝ E]
    (h : IsQuasiIsometric E F) :
    finrank ℝ E = finrank ℝ F := by
  obtain ⟨_, _, g, hg⟩ := h.symm
  obtain ⟨_, _, f, hf⟩ := h
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) (le_of_not_gt fun h ↦ ?_)
  · exact not_isQuasiIsometricEmbedding_normedSpace h f hf.1
  · exact not_isQuasiIsometricEmbedding_normedSpace h g hg.1

/-- **Quasi-isometric hyperbolic spaces of finite dimension have the same dimension.** -/
theorem finrank_eq_of_isQuasiIsometric_hyperbolicSpace [FiniteDimensional ℝ V]
    (h : IsQuasiIsometric (HyperbolicSpace V) (HyperbolicSpace W)) : finrank ℝ V = finrank ℝ W := by
  obtain ⟨_, _, g, hg⟩ := h.symm
  obtain ⟨_, _, f, hf⟩ := h
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) (le_of_not_gt fun h ↦ ?_)
  · exact not_isQuasiIsometricEmbedding_hyperbolicSpace h f hf.1
  · exact not_isQuasiIsometricEmbedding_hyperbolicSpace h g hg.1

/-! ### Exponential growth of hyperbolic spaces -/

/-- In a hyperbolic space of dimension at least `2`, the ball of radius `R` about the origin
contains `n` points with pairwise distances larger than `ε` if `4 * n * cosh ε ≤ sinh R`. The points
lie on a circle of radius `R`. -/
theorem natCast_le_packingNumber_closedBall_origin (hV : 2 ≤ finrank ℝ V) {ε : ℝ≥0} {R : ℝ}
    (hR : 0 ≤ R)
    {n : ℕ} (hn : n * (4 * cosh ε) ≤ sinh R) :
    (n : ℕ∞) ≤ packingNumber ε (closedBall (HyperbolicSpace.origin : HyperbolicSpace V) R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let b := stdOrthonormalBasis ℝ V
  have hb := b.orthonormal
  let i : Fin (finrank ℝ V) := ⟨0, by omega⟩
  let j : Fin (finrank ℝ V) := ⟨1, by omega⟩
  have hij : ⟪b i, b j⟫ = 0 := hb.2 (by simp [i, j])
  let u (θ : ℝ) : V := cos θ • b i + sin θ • b j
  have huv (θ η : ℝ) : ⟪u θ, u η⟫ = cos (θ - η) := by
    simp only [u, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hij,
      real_inner_comm (b i) (b j), real_inner_self_eq_norm_sq, hb.1, cos_sub]
    ring
  have hu (θ : ℝ) : ‖u θ‖ = 1 := by
    have h1 := real_inner_self_eq_norm_sq (u θ)
    rw [huv, sub_self, cos_zero] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [← h1, one_pow])
  let p (a : Fin n) : HyperbolicSpace V := polar R (hu (a / n))
  have hp {a c : Fin n} (hac : a ≠ c) : (ε : ℝ) < dist (p a) (p c) := by
    rw [← abs_of_nonneg ε.coe_nonneg, ← abs_of_nonneg (dist_nonneg (x := p a)), ← cosh_lt_cosh,
      cosh_dist_polar, huv]
    set φ : ℝ := (a : ℝ) / n - c / n with hφ
    have h1 : 1 / (n : ℝ) ≤ |φ| := by
      rw [hφ, ← sub_div, abs_div, abs_of_pos hn0']
      gcongr
      have h2 : ((a : ℕ) : ℤ) - (c : ℕ) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast fun h ↦ hac (Fin.ext h)
      exact_mod_cast Int.one_le_abs h2
    have h3 : |φ| ≤ 1 := by
      have ha : (a : ℝ) / n ≤ 1 := (div_le_one hn0').2 (by exact_mod_cast a.2.le)
      have hc : (c : ℝ) / n ≤ 1 := (div_le_one hn0').2 (by exact_mod_cast c.2.le)
      have ha' : 0 ≤ (a : ℝ) / n := by positivity
      have hc' : 0 ≤ (c : ℝ) / n := by positivity
      rw [abs_le]
      constructor <;> linarith
    have h4 := cos_le_one_sub_mul_cos_sq (h3.trans (by linarith [two_le_pi]))
    have h5 : 2 / 16 ≤ 2 / π ^ 2 := by
      gcongr
      nlinarith [pi_le_four, pi_pos]
    have h6 : (1 / (n : ℝ)) ^ 2 ≤ φ ^ 2 := by
      rw [← sq_abs φ]
      gcongr
    have h7 : 1 / 8 * (1 / (n : ℝ)) ^ 2 ≤ 1 - cos φ := by
      have : 2 / 16 * (1 / (n : ℝ)) ^ 2 ≤ 2 / π ^ 2 * φ ^ 2 := by gcongr
      linarith
    have h8 : (n * (4 * cosh ε)) ^ 2 ≤ sinh R ^ 2 := by
      have := cosh_pos (ε : ℝ)
      gcongr
    have h9 : (n * (4 * cosh ε)) ^ 2 * (1 / 8 * (1 / (n : ℝ)) ^ 2) ≤ sinh R ^ 2 * (1 - cos φ) := by
      gcongr
    have h10 : (n * (4 * cosh ε)) ^ 2 * (1 / 8 * (1 / (n : ℝ)) ^ 2) = 2 * cosh ε ^ 2 := by
      field_simp
      ring
    nlinarith [one_le_cosh (ε : ℝ)]
  have hinj : Function.Injective p := by
    intro a c hac
    by_contra hne
    have := hp hne
    rw [hac, dist_self] at this
    exact this.not_ge ε.coe_nonneg
  have hcard : (range p).encard = n := by
    rw [← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
  rw [← hcard]
  refine IsSeparated.encard_le_packingNumber ?_ ?_
  · rintro _ ⟨a, rfl⟩
    rw [mem_closedBall', dist_origin_polar hR]
  · rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ hac
    have h11 := hp fun h ↦ hac (congrArg p h)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (ε.coe_nonneg.trans_lt h11)).2 h11

/-- **A hyperbolic space of dimension at least `2` has no quasi-isometric embedding into a normed
space of any finite dimension**: separated sets in balls grow exponentially in the first and
polynomially in the second (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 8.3.7). -/
theorem not_isQuasiIsometricEmbedding_hyperbolicSpace_normedSpace_of_two_le (hV : 2 ≤ finrank ℝ V)
    (f : HyperbolicSpace V → F) : ¬ IsQuasiIsometricEmbedding L C f := by
  intro hf
  have hL := hf.pos
  have hC := hf.nonneg
  set d := finrank ℝ F
  let ε : ℝ≥0 := ⟨L * (1 + C), by positivity⟩
  have hε : 0 < cosh (ε : ℝ) := cosh_pos _
  let A : ℝ := (1 + 2 * (L + C)) ^ d
  have hA : 0 ≤ A := by positivity
  obtain ⟨n, hn⟩ := exists_mul_pow_lt_pow (8 * cosh ε * (A + 1) + 1) d (one_lt_exp_iff.2 one_pos)
  let N := ⌊sinh n / (4 * cosh ε)⌋₊
  have hs : 0 ≤ sinh (n : ℝ) := sinh_nonneg_iff.2 n.cast_nonneg
  have h1 := natCast_le_packingNumber_closedBall_origin hV (ε := ε) (R := n) n.cast_nonneg (n := N)
    ((le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity)))
  have h2 := h1.trans (hf.packingNumber_closedBall_le (ε := 1) (ε' := ε) (by
    rw [NNReal.coe_one]
    exact le_rfl)
    HyperbolicSpace.origin n)
  have hr : 0 ≤ L * n + C := by positivity
  have h3 := (ENat.toENNReal_le.2 h2).trans (TauCeti.packingNumber_le_of_subset_closedBall
    (r := (L * n + C).toNNReal) one_ne_zero (by rw [Real.coe_toNNReal _ hr]))
  have h4 : (N : ℝ) ≤ (1 + 2 * (L * n + C)) ^ d := by
    have h5 := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp [ENNReal.mul_eq_top])) h3
    simpa [ENNReal.toReal_add, ENNReal.mul_eq_top, Real.coe_toNNReal _ hr] using h5
  have hn1 : 1 ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  have h6 : (N : ℝ) ≤ A * (n + 1) ^ d := by
    rw [← mul_pow]
    refine h4.trans ?_
    gcongr
    nlinarith [mul_nonneg hC (n.cast_nonneg (α := ℝ)), n.cast_nonneg (α := ℝ)]
  have h7 : sinh n / (4 * cosh ε) < N + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at h7
  have h8 : 1 ≤ (n + 1 : ℝ) ^ d := one_le_pow₀ hn1
  have h9 : exp 1 ^ n ≤ 2 * sinh n + 1 := by
    rw [← exp_nat_mul, mul_one, sinh_eq]
    have : exp (-(n : ℝ)) ≤ 1 := exp_le_one_iff.2 (by simp)
    linarith
  have h10 : (N + 1 : ℝ) * (4 * cosh ε) ≤ (A * (n + 1) ^ d + (n + 1) ^ d) * (4 * cosh ε) := by
    gcongr
  nlinarith

end Spaces

end TopComb.QuasiIsometries
