module

public import TopComb.Rips.Plateau.Basic
public import TopComb.Index.SphereDegree
public import TopComb.MetricThickening.Continuity
public import TopComb.MetricThickening.Realization
public import TopComb.Rips.Critical.Nets

/-!
# The thresholds `c_{m,n}` for metric thickenings and for Vietoris–Rips complexes

For `m, n ≥ 0`, `threshold m n` is the number `c_{m,n}` of Definition 1.1 of arXiv:2612.10355
(S. Lim, F. Mémoli, Q. Wang): the infimum of the scales `r ≥ 0` for which there is a continuous odd
map `Sⁿ → VR^m(S^m; r)` to the Vietoris–Rips metric thickening of the sphere with its geodesic
metric. The number `Rips.cnk m n` is defined in the same way with the geometric realization of the
Vietoris–Rips complex (Definition 1.1 of arXiv:2301.00246).

* `threshold_eq_cnk`: the two numbers are equal, equation (4) of arXiv:2612.10355.
* `coindexGE_sphereThickening`, `coindexGE_action_of_sphereThickening`: an odd map from `Sⁿ` to the
  complex at the scale `r` gives one to the thickening at the scale `r`, and an odd map to the
  thickening at the scale `r` gives one to the complex at every scale `s > r`. The second map is
  obtained by integrating a symmetric partition of unity on the sphere.
* `threshold_self`, `threshold_zero_target`: `c_{m,m} = 0`, and `c_{0,n} = π` for `n ≥ 1`.
* `threshold_mono`, `threshold_succ_target_le`: monotonicity in the two indices, equation (5).
* `simplexAngle_le_threshold`: `c_{m,n} ≥ ζ_m` for `n > m`.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces TopComb.CriticalSphere Real Set
open TopComb.Examples TopComb.SphereDegree

namespace TopComb.FiniteProbability

variable {X ι : Type*} [Fintype ι] {w : X → ι → ℝ}

omit [Fintype ι] in
theorem linearExt_partition_nonneg (h : ∀ x i, 0 ≤ w x i) (μ : FiniteProbability X) (i : ι) :
    0 ≤ μ.linearExt (w · i) :=
  Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (h x i)

/-- The integrals of the functions of a partition of unity have sum one. -/
theorem sum_linearExt_partition (h : ∀ x, ∑ i, w x i = 1) (μ : FiniteProbability X) :
    ∑ i, μ.linearExt (w · i) = 1 := by
  change ∑ i, ∑ x ∈ μ.weights.support, μ.weights x * w x i = 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h, mul_one]
  exact μ.total

theorem exists_mem_support_of_linearExt_ne_zero {μ : FiniteProbability X} {f : X → ℝ}
    (h : μ.linearExt f ≠ 0) : ∃ x ∈ μ.weights.support, f x ≠ 0 := by
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, hx, right_ne_zero_of_mul hne⟩

/-- Integration against the functions of a partition of unity is continuous. -/
theorem continuous_linearExt_partition [MetricSpace X] (hw : Continuous w)
    (h : ∀ x i, 0 ≤ w x i) (h1 : ∀ x, ∑ i, w x i = 1) (i : ι) :
    Continuous fun μ : FiniteProbability X => μ.linearExt (w · i) :=
  continuous_linearExt ((continuous_apply i).comp hw) ⟨1, fun x => by
    rw [abs_of_nonneg (h _ _), ← h1 x]
    exact Finset.single_le_sum (fun j _ => h x j) (Finset.mem_univ i)⟩

end TopComb.FiniteProbability

namespace TopComb.Rips.Plateau

/-- The number `c_{m,n}` of Definition 1.1 of arXiv:2612.10355: the infimum of the scales `r ≥ 0`
such that there is a continuous odd map from `Sⁿ` to the metric thickening `VR^m(S^m; r)`. -/
def threshold (m n : ℕ) : ℝ := sInf {r | 0 ≤ r ∧ Z2.CoindexGE (SphereThickening m r) n}

theorem threshold_def (m n : ℕ) : threshold m n = sInf {r : ℝ | 0 ≤ r ∧
    ∃ f : C(Sphere n, SphereThickening m r), ∀ x, f (-x) = (-1 : ℤˣ) • f x} := rfl

/-! ### The two comparison maps -/

/-- An odd map from `Sⁿ` to the Vietoris–Rips complex gives an odd map to the metric thickening at
the same scale. -/
theorem coindexGE_sphereThickening {m n : ℕ} {r : ℝ} (h0 : 0 ≤ r) (hr : r < π)
    (h : CoindexGE (action (whole m) hr h0) n) : Z2.CoindexGE (SphereThickening m r) n := by
  obtain ⟨f, hf⟩ := h
  let v : S m → AngSphere (SphereAmbient m) := fun x => AngSphere.ofSphere x
  have hv : ∀ i j, (graph (whole m) hr).R i j → dist (v i) (v j) ≤ r := fun i j h => h
  let T := FlagComplex.toThickening (refl (whole m) hr h0) v hv
  refine ⟨T.comp f, fun x => ?_⟩
  have ht := FlagComplex.toThickening_action (refl (whole m) hr h0) v hv
    (fun x => (-1 : ℤˣ) • x) (fun x y => (dist_smul (-1 : ℤˣ) x y).le)
    (fun i => (neg_one_units_smul (v i)).symm) (f x)
  exact (congrArg T (hf x)).trans ht

/-- An odd map from `Sⁿ` to the metric thickening at the scale `r` gives an odd map to the
Vietoris–Rips complex at every larger scale. -/
theorem coindexGE_action_of_sphereThickening {m n : ℕ} {r s : ℝ} (h0 : 0 ≤ s) (hrs : r < s)
    (hs : s < π) (h : Z2.CoindexGE (SphereThickening m r) n) :
    CoindexGE (action (whole m) hs h0) n := by
  classical
  obtain ⟨g, hg⟩ := h
  have hε : 0 < (s - r) / 2 := by linarith
  obtain ⟨T, hT, W, hW, hnonneg, htotal, hswitch, hnear⟩ := sampleWeights m hε
  let G := graph (sample T hT) hs
  let w (x : AngSphere (SphereAmbient m)) : T → ℝ := W x.toSphere
  have hw : Continuous w := hW.comp AngSphere.homeomorph.continuous
  let F (μ : SphereThickening m r) (i : T) : ℝ := μ.toFiniteProbability.linearExt (w · i)
  have hF : Continuous F := continuous_pi fun i =>
    (FiniteProbability.continuous_linearExt_partition hw (fun _ => hnonneg _) (fun _ => htotal _)
      i).comp MetricThickening.isometry_toFiniteProbability.continuous
  have hmem (μ : SphereThickening m r) : F μ ∈ FlagComplex.points G := by
    refine ⟨⟨fun i => FiniteProbability.linearExt_partition_nonneg (fun _ => hnonneg _) _ i,
      FiniteProbability.sum_linearExt_partition (fun _ => htotal _) _⟩, fun i j hi hj => ?_⟩
    obtain ⟨x, hx, hxi⟩ := FiniteProbability.exists_mem_support_of_linearExt_ne_zero hi
    obtain ⟨y, hy, hyj⟩ := FiniteProbability.exists_mem_support_of_linearExt_ne_zero hj
    have h₁ : θ x.toSphere y.toSphere ≤ r := μ.dist_le x hx y hy
    have h₂ := triangle i.val x.toSphere j.val
    have h₃ := triangle x.toSphere y.toSphere j.val
    have h₄ := hnear _ _ hxi
    have h₅ := hnear _ _ hyj
    rw [comm y.toSphere j.val] at h₃
    change θ i.val j.val ≤ s
    linarith
  have hodd (μ : SphereThickening m r) (i : T) :
      F ((-1 : ℤˣ) • μ) i = F μ ((sample T hT).s i) := by
    change ((-1 : ℤˣ) • μ.toFiniteProbability).linearExt (w · i) = _
    rw [FiniteProbability.linearExt_smul]
    refine congrArg (fun f => μ.toFiniteProbability.linearExt f) (funext fun x => ?_)
    rw [neg_one_units_smul]
    exact hswitch _ _
  have hc : CoindexGE (FlagComplex.flip G) n :=
    ⟨⟨fun x => ⟨F (g x), hmem _⟩, (hF.comp g.continuous).subtype_mk _⟩, fun x =>
      Subtype.ext (funext fun i => (congrArg (fun μ => F μ i) (hg x)).trans (hodd _ i))⟩
  have h₁ : CoindexGE (action (sample T hT) hs h0) n :=
    FlagComplex.coindex_of_map (refl _ hs h0) (refl _ hs h0) id (fun _ _ h => h) (fun _ => rfl) hc
  exact flag_coindex_map (refl (sample T hT) hs h0) (refl (whole m) hs h0) (fun i => i.val)
    (fun _ _ h => h) (fun _ => rfl) h₁

/-! ### Scales -/

/-- The coindex of the metric thickenings is monotone in the scale. -/
theorem coindexGE_mono_scale {m n : ℕ} {r s : ℝ} (hrs : r ≤ s)
    (h : Z2.CoindexGE (SphereThickening m r) n) : Z2.CoindexGE (SphereThickening m s) n := by
  obtain ⟨f, hf⟩ := h
  exact ⟨⟨fun x => MetricThickening.inclusion hrs (f x),
    (MetricThickening.continuous_inclusion hrs).comp f.continuous⟩,
    fun x => congrArg (MetricThickening.inclusion hrs) (hf x)⟩

/-- At the scale `π` the thickening has a fixed point, for example the measure
`(δ_x + δ_{-x}) / 2`. Constant maps to it are odd, so the coindex is infinite. -/
theorem coindexGE_pi (m n : ℕ) : Z2.CoindexGE (SphereThickening m π) n := by
  let x : AngSphere (SphereAmbient m) := referenceSimplexVertex m 0
  let μ : SphereThickening m π := ⟨.mix ⟨1 / 2, by norm_num, by norm_num⟩ (.dirac x) (.dirac (-x)),
    fun _ _ _ _ => AngSphere.dist_le_pi _ _⟩
  refine ⟨ContinuousMap.const _ μ, fun _ => MetricThickening.toFiniteProbability_injective ?_⟩
  apply FiniteProbability.ext
  change _ = (FiniteProbability.map _ _).weights
  simp only [ContinuousMap.const_apply, μ, FiniteProbability.weights_map,
    FiniteProbability.weights_mix, FiniteProbability.weights_dirac, Finsupp.mapDomain_add,
    Finsupp.mapDomain_smul, Finsupp.mapDomain_single, neg_one_units_smul, neg_neg]
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  exact add_comm _ _

private theorem bddBelow_scales (m n : ℕ) :
    BddBelow {r : ℝ | 0 ≤ r ∧ Z2.CoindexGE (SphereThickening m r) n} := ⟨0, fun _ h => h.1⟩

theorem threshold_le {m n : ℕ} {r : ℝ} (h0 : 0 ≤ r) (h : Z2.CoindexGE (SphereThickening m r) n) :
    threshold m n ≤ r :=
  csInf_le (s := {r | 0 ≤ r ∧ Z2.CoindexGE (SphereThickening m r) n}) (bddBelow_scales m n) ⟨h0, h⟩

theorem le_threshold {m n : ℕ} {a : ℝ}
    (h : ∀ r, 0 ≤ r → Z2.CoindexGE (SphereThickening m r) n → a ≤ r) : a ≤ threshold m n :=
  le_csInf ⟨π, pi_pos.le, coindexGE_pi m n⟩ fun r hr => h r hr.1 hr.2

theorem threshold_nonneg (m n : ℕ) : 0 ≤ threshold m n := le_threshold fun _ h _ => h

theorem threshold_le_pi (m n : ℕ) : threshold m n ≤ π := threshold_le pi_pos.le (coindexGE_pi m n)

/-- Above `c_{m,n}` there is an odd map from `Sⁿ` to the thickening. -/
theorem coindexGE_of_threshold_lt {m n : ℕ} {r : ℝ} (h : threshold m n < r) :
    Z2.CoindexGE (SphereThickening m r) n := by
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt
    (s := {r | 0 ≤ r ∧ Z2.CoindexGE (SphereThickening m r) n}) ⟨π, pi_pos.le, coindexGE_pi m n⟩ h
  exact coindexGE_mono_scale hsr.le hs.2

/-- **The thresholds defined with metric thickenings and with Vietoris–Rips complexes agree**
(equation (4) of arXiv:2612.10355). -/
theorem threshold_eq_cnk (m n : ℕ) : threshold m n = cnk m n := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨r, h0, hr, hlt, hc⟩ := exists_coindex_of_cnk_lt h (threshold_le_pi m n)
    exact hlt.not_ge (threshold_le h0 (coindexGE_sphereThickening h0 hr hc))
  · by_contra! h
    obtain ⟨s, hs₁, hs₂⟩ := exists_between h
    obtain ⟨r, hr₁, hr₂⟩ := exists_between hs₁
    have h0 : 0 ≤ s := (threshold_nonneg m n).trans hs₁.le
    have hsπ : s < π := hs₂.trans_le (cnk_le_pi m n)
    exact hs₂.not_ge (cnk_le_of_coindex h0 hsπ
      (coindexGE_action_of_sphereThickening h0 hr₂ hsπ (coindexGE_of_threshold_lt hr₁)))

/-- The thresholds are monotone in the dimension of the source. -/
theorem threshold_mono (m : ℕ) {k n : ℕ} (h : k ≤ n) : threshold m k ≤ threshold m n := by
  rw [threshold_eq_cnk, threshold_eq_cnk]
  exact cnk_mono_degree m h

theorem threshold_eq_zero_of_le {m n : ℕ} (h : n ≤ m) : threshold m n = 0 := by
  rw [threshold_eq_cnk, cnk_eq_zero_of_le h]

/-- `c_{m,m} = 0`. -/
theorem threshold_self (m : ℕ) : threshold m m = 0 := threshold_eq_zero_of_le le_rfl

/-- `c_{m,n} ≥ ζ_m` for `n > m`. -/
theorem simplexAngle_le_threshold {m n : ℕ} (h : m < n) : simplexAngle m ≤ threshold m n := by
  rw [threshold_eq_cnk]
  exact simplexAngle_le_cnk h

/-- `c_{0,n} = π` for `n ≥ 1`. -/
theorem threshold_zero_target {n : ℕ} (h : 1 ≤ n) : threshold 0 n = π := by
  refine le_antisymm (threshold_le_pi 0 n) ((simplexAngle_le_threshold h).trans' (le_of_eq ?_))
  simp [simplexAngle]

private theorem θ_equator {m : ℕ} (x y : S m) : θ (equator m x) (equator m y) = θ x y := by
  have h : inner ℝ (equatorVec x.val) (equatorVec y.val) = inner ℝ x.val y.val := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [equatorVec_apply_castSucc, equatorVec_apply_last]
  change InnerProductGeometry.angle (equatorVec x.val) (equatorVec y.val) = _
  rw [InnerProductGeometry.angle, norm_equatorVec, norm_equatorVec, h]
  rfl

private theorem equator_neg {m : ℕ} (x : S m) : equator m (-x) = -equator m x := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change equatorVec (-x.val) i = -equatorVec x.val i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [equatorVec_apply_last, equatorVec_apply_last, neg_zero]
  · rw [equatorVec_apply_castSucc, equatorVec_apply_castSucc]
    rfl

/-- The thresholds are antitone in the dimension of the target, by the equatorial inclusion
`S^m ⊂ S^{m+1}` (equation (5) of arXiv:2612.10355). -/
theorem threshold_succ_target_le (m n : ℕ) : threshold (m + 1) n ≤ threshold m n := by
  rw [threshold_eq_cnk, threshold_eq_cnk]
  by_contra! h
  obtain ⟨r, h0, hr, hlt, hc⟩ := exists_coindex_of_cnk_lt h (cnk_le_pi _ _)
  exact hlt.not_ge (cnk_le_of_coindex h0 hr (flag_coindex_map (refl (whole m) hr h0)
    (refl (whole (m + 1)) hr h0) (equator m)
    (fun x y hxy => (θ_equator x y).trans_le hxy) equator_neg hc))

end TopComb.Rips.Plateau
