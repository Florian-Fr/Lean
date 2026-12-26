module

public import TopComb.CarnotCaratheodory.ContinuousNorms
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TopComb.LengthStructures.Criteria
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Carnot–Carathéodory distances as limits of Finsler distances

Let `N x` be norms and `S x` seminorms that depend continuously on the point `x` of an open set `Ω`
of a finite-dimensional space, and let the kernels `H x` of `S x` form a distribution of class `C²`.
For `h ≥ 0` consider the norms `√(N² + h S²)` and their distances `d_h`. For large `h` it is costly
to leave the directions of `H`.

* `tendsto_pathEDist_penalizedSeminorm`: if the closed balls of finite radius of `d_0` are compact,
  then `d_h` converges to the Carnot–Carathéodory distance `d_H` of the distribution, for each pair
  of points. The limit may be `∞`.
* `tendsto_pathEDist_quadraticStructure`: the case of Riemannian metrics `g + h Q` with a positive
  semidefinite form `Q` that has the kernel `H`.
* `exists_shortest_horizontal_curve`: under the same hypothesis two points at finite distance `d_H`
  are joined by a Lipschitz curve whose velocity is in `H` at almost all times and whose length is
  `d_H`.

No condition on the brackets is assumed. The proof studies the supremum of the distances `d_h`. It
is the metric of a complete space with midpoints (`exists_curve_of_iSup`), so there are shortest
curves, and such a curve has finite speed for all `d_h`, which forces its velocity to be in `H`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 5.4.1.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures LengthStructure
open scoped Topology ENNReal NNReal

namespace TopComb.CarnotCaratheodory

/-! ### The supremum of an increasing sequence of distances -/

/-- A complete extended metric with midpoints has curves of constant speed. The metric is given as a
function. -/
theorem exists_curve_of_midpoints {X : Type*} {d : X → X → ℝ≥0∞} (hself : ∀ x, d x x = 0)
    (hcomm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hsep : ∀ x y, d x y = 0 → x = y)
    (hcomplete : ∀ u : ℕ → X, (∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, d (u m) (u n) < ε) →
      ∃ x, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, d (u n) x < ε)
    (hmid : ∀ x y, d x y ≠ ∞ → ∃ m, d x m ≤ d x y / 2 ∧ d m y ≤ d x y / 2) {x y : X}
    (hxy : d x y ≠ ∞) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      d (γ s) (γ t) = ENNReal.ofReal |s - t| * d x y := by
  let _ : EMetricSpace X :=
    { edist := d
      edist_self := hself
      edist_comm := hcomm
      edist_triangle := htri
      eq_of_edist_eq_zero := fun {x y} => hsep x y }
  have : CompleteSpace X := EMetric.complete_of_cauchySeq_tendsto fun u hu => by
    obtain ⟨x, hx⟩ := hcomplete u (EMetric.cauchySeq_iff.1 hu)
    exact ⟨x, EMetric.tendsto_atTop.2 hx⟩
  have := isStrictlyIntrinsic_of_exists_midpoint (X := X) hmid
  obtain ⟨γ, hγ, h⟩ := IsStrictlyIntrinsic.exists_constant_speed (x := x) (y := y) hxy
  exact ⟨γ, hγ.source, hγ.target, h⟩

/-- **The supremum of an increasing sequence of length metrics.** Let `d n` be an increasing
sequence of extended metrics that are continuous for the topology of `X`. Suppose that the closed
balls of finite radius of `d 0` are compact, and that each `d n` has approximate midpoints. Then two
points at finite distance for the supremum of the `d n` are joined by a curve of constant speed for
this supremum. -/
theorem exists_curve_of_iSup {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {d : ℕ → X → X → ℝ≥0∞} (hself : ∀ n x, d n x x = 0) (hcomm : ∀ n x y, d n x y = d n y x)
    (htri : ∀ n x y z, d n x z ≤ d n x y + d n y z) (hsep : ∀ x y, d 0 x y = 0 → x = y)
    (hmono : ∀ x y, Monotone fun n => d n x y) (hcont : ∀ n x, Continuous (d n x))
    (hcompact : ∀ x r, r ≠ ∞ → IsCompact {y | d 0 x y ≤ r})
    (hlength : ∀ n x y r s, 0 < r → 0 < s → d n x y < r + s → ∃ z, d n x z < r ∧ d n z y < s)
    {x y : X} (hxy : ⨆ n, d n x y ≠ ∞) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ⨆ n, d n (γ s) (γ t) = ENNReal.ofReal |s - t| * ⨆ n, d n x y := by
  have hcont' (n : ℕ) (x : X) : Continuous fun y => d n y x := by
    simpa only [hcomm n _ x] using hcont n x
  refine exists_curve_of_midpoints (d := fun x y => ⨆ n, d n x y) (fun x => by simp [hself])
    (fun x y => by simp only [hcomm _ x y]) (fun x y z => iSup_le fun n => (htri n x y z).trans
      (add_le_add (le_iSup (fun n => d n x y) n) (le_iSup (fun n => d n y z) n)))
    (fun x y h => hsep x y (le_antisymm ((le_iSup (fun n => d n x y) 0).trans_eq h) zero_le))
    ?_ ?_ hxy
  · -- Completeness.
    intro u hu
    obtain ⟨n₁, h1⟩ := hu 1 one_pos
    obtain ⟨z, -, φ, hφ, hz⟩ := (hcompact (u n₁) 1 ENNReal.one_ne_top).tendsto_subseq
      (x := fun n => u (n₁ + n)) fun n => ((le_iSup (fun k => d k (u n₁) (u (n₁ + n))) 0).trans
        (h1 n₁ le_rfl _ (Nat.le_add_right _ _)).le)
    refine ⟨z, fun ε hε => ?_⟩
    obtain ⟨ε', hε', hε''⟩ := exists_between hε
    obtain ⟨n₀, h2⟩ := hu ε' hε'
    refine ⟨n₀, fun n hn => lt_of_le_of_lt (iSup_le fun k => ?_) hε''⟩
    refine le_of_tendsto (((hcont k (u n)).tendsto z).comp hz) ?_
    filter_upwards [eventually_ge_atTop n₀] with j hj
    exact (le_iSup (fun k => d k (u n) (u (n₁ + φ j))) k).trans
      (h2 n hn _ (hj.trans ((hφ.id_le j).trans (Nat.le_add_left _ _)))).le
  · -- Midpoints.
    intro x y hxy
    set δ := ⨆ n, d n x y
    have hpos (n : ℕ) : 0 < δ / 2 + ((n : ℝ≥0∞) + 1)⁻¹ :=
      (ENNReal.inv_pos.2 (by finiteness)).trans_le le_add_self
    have h1 (n : ℕ) : d n x y <
        (δ / 2 + ((n : ℝ≥0∞) + 1)⁻¹) + (δ / 2 + ((n : ℝ≥0∞) + 1)⁻¹) := by
      rw [add_add_add_comm, ENNReal.add_halves]
      exact (le_iSup (fun n => d n x y) n).trans_lt (ENNReal.lt_add_right hxy (by simp))
    choose z hz hz' using fun n => hlength n x y _ _ (hpos n) (hpos n) (h1 n)
    have hlim : Tendsto (fun n : ℕ => δ / 2 + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (δ / 2)) := by
      have h2 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
      simpa using h2.const_add (δ / 2)
    have hfin : δ / 2 + 1 ≠ ∞ := by
      have := ENNReal.div_ne_top hxy two_ne_zero
      finiteness
    obtain ⟨m, -, φ, hφ, hm⟩ := (hcompact x (δ / 2 + 1) hfin).tendsto_subseq (x := z) fun n =>
      (hmono x (z n) (Nat.zero_le n)).trans ((hz n).le.trans (by
        gcongr
        exact ENNReal.inv_le_one.2 le_add_self))
    refine ⟨m, iSup_le fun k => ?_, iSup_le fun k => ?_⟩
    · refine le_of_tendsto_of_tendsto (((hcont k x).tendsto m).comp hm)
        (hlim.comp hφ.tendsto_atTop) ?_
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop k] with j hj
      exact (hmono x _ hj).trans (hz _).le
    · refine le_of_tendsto_of_tendsto (((hcont' k y).tendsto m).comp hm)
        (hlim.comp hφ.tendsto_atTop) ?_
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop k] with j hj
      exact (hmono _ y hj).trans (hz' _).le

/-! ### The penalized norms -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The seminorm `√(p² + h q²)`. -/
noncomputable def penalizedSeminorm (p q : Seminorm ℝ E) (h : ℝ≥0) : Seminorm ℝ E :=
  Seminorm.of (fun v => √(p v ^ 2 + h * q v ^ 2))
    (fun v w => by
      have h1 := map_add_le_add p v w
      have h2 := map_add_le_add q v w
      have hp := apply_nonneg p
      have hq := apply_nonneg q
      have hh := h.2
      set A := p v ^ 2 + h * q v ^ 2
      set B := p w ^ 2 + h * q w ^ 2
      have hA : 0 ≤ A := by positivity
      have hB : 0 ≤ B := by positivity
      have h3 : p v * p w + h * (q v * q w) ≤ √A * √B := by
        rw [← Real.sqrt_mul hA]
        refine Real.le_sqrt_of_sq_le ?_
        have h4 : 0 ≤ (h : ℝ) * (p v * q w - q v * p w) ^ 2 := by positivity
        simp only [A, B]
        nlinarith
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc p (v + w) ^ 2 + h * q (v + w) ^ 2 ≤ (p v + p w) ^ 2 + h * (q v + q w) ^ 2 := by
            gcongr
        _ = A + B + 2 * (p v * p w + h * (q v * q w)) := by
            simp only [A, B]
            ring
        _ ≤ A + B + 2 * (√A * √B) := by gcongr
        _ = (√A + √B) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
            ring)
    fun k v => by
      rw [map_smul_eq_mul, map_smul_eq_mul, show (‖k‖ * p v) ^ 2 + h * (‖k‖ * q v) ^ 2 =
        ‖k‖ ^ 2 * (p v ^ 2 + h * q v ^ 2) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]

theorem penalizedSeminorm_apply (p q : Seminorm ℝ E) (h : ℝ≥0) (v : E) :
    penalizedSeminorm p q h v = √(p v ^ 2 + h * q v ^ 2) := rfl

theorem penalizedSeminorm_zero (p q : Seminorm ℝ E) : penalizedSeminorm p q 0 = p := by
  ext v
  simp [penalizedSeminorm_apply, Real.sqrt_sq (apply_nonneg p v)]

theorem penalizedSeminorm_of_eq_zero {p q : Seminorm ℝ E} (h : ℝ≥0) {v : E} (hv : q v = 0) :
    penalizedSeminorm p q h v = p v := by
  simp [penalizedSeminorm_apply, hv, Real.sqrt_sq (apply_nonneg p v)]

theorem penalizedSeminorm_mono (p q : Seminorm ℝ E) (v : E) :
    Monotone fun h => penalizedSeminorm p q h v := fun h h' hh => by
  simp only [penalizedSeminorm_apply]
  gcongr

theorem le_penalizedSeminorm (p q : Seminorm ℝ E) (h : ℝ≥0) (v : E) :
    p v ≤ penalizedSeminorm p q h v := by
  have h1 := penalizedSeminorm_mono p q v (zero_le (a := h))
  simpa only [penalizedSeminorm_zero] using h1

/-- If all norms `√(p² + n q²)` of a vector `v` have the bound `D`, then `q(v) = 0`. -/
theorem eq_zero_of_penalizedSeminorm_le {p q : Seminorm ℝ E} {v : E} {D : ℝ}
    (h : ∀ n : ℕ, penalizedSeminorm p q n v ≤ D) : q v = 0 := by
  by_contra hne
  have h1 : 0 < q v ^ 2 := by positivity
  have hD : 0 ≤ D := (apply_nonneg _ _).trans (h 0)
  obtain ⟨n, hn⟩ := exists_nat_gt (D ^ 2 / q v ^ 2)
  rw [div_lt_iff₀ h1] at hn
  have h2 := h n
  rw [penalizedSeminorm_apply, Real.sqrt_le_left hD] at h2
  push_cast at h2
  nlinarith [sq_nonneg (p v)]

/-! ### The limit of the penalized distances -/

section Limit

variable {Ω : Set E} {N S : E → Seminorm ℝ E} {H : E → Submodule ℝ E}

/-- The length structure of the norms `√(N² + h S²)` on `Ω`. -/
noncomputable def penalizedStructure (N S : E → Seminorm ℝ E) (Ω : Set E) (h : ℝ≥0) :
    LengthStructure Ω :=
  finslerOn (seminormCost fun x => penalizedSeminorm (N x) (S x) h) (seminormCost_smul _) Ω

/-- The length structure of the paths tangent to `H`, with the length given by the norms `N`. -/
noncomputable def tangentStructure (H : E → Submodule ℝ E) (N : E → Seminorm ℝ E) (Ω : Set E) :
    LengthStructure Ω :=
  finslerOn (horizontalCost H (seminormCost N)) (horizontalCost_smul (seminormCost_smul N)) Ω

/-- If `N` is the norm of the space, then `tangentStructure H N Ω` has the Carnot–Carathéodory
distance of `H`. -/
theorem pathEDist_tangentStructure_normSeminorm (H : E → Submodule ℝ E) (Ω : Set E) (x y : Ω) :
    (tangentStructure H (fun _ => normSeminorm ℝ E) Ω).pathEDist x y =
      horizontalDistance H Ω x y := by
  have h1 : ∀ x v, horizontalCost H (seminormCost fun _ => normSeminorm ℝ E) x v =
      horizontalNorm H x v := fun x v => by
    rw [← horizontalCost_enorm]
    simp only [horizontalCost, seminormCost, coe_normSeminorm, ofReal_norm]
  exact le_antisymm (pathEDist_finslerOn_mono (fun x _ v => (h1 x v).le) x y)
    (pathEDist_finslerOn_mono (fun x _ v => (h1 x v).ge) x y)

theorem pathEDist_penalizedStructure_mono (N S : E → Seminorm ℝ E) (x y : Ω) :
    Monotone fun h => (penalizedStructure N S Ω h).pathEDist x y := fun _ _ hh =>
  pathEDist_finslerOn_mono (fun z _ v => ENNReal.ofReal_le_ofReal
    (penalizedSeminorm_mono (N z) (S z) v hh)) x y

theorem pathEDist_penalizedStructure_zero (N S : E → Seminorm ℝ E) (x y : Ω) :
    (penalizedStructure N S Ω 0).pathEDist x y =
      (finslerOn (seminormCost N) (seminormCost_smul N) Ω).pathEDist x y := by
  have h1 (z v : E) : seminormCost (fun x => penalizedSeminorm (N x) (S x) 0) z v =
      seminormCost N z v := by simp only [seminormCost, penalizedSeminorm_zero]
  exact le_antisymm (pathEDist_finslerOn_mono (fun z _ v => (h1 z v).le) x y)
    (pathEDist_finslerOn_mono (fun z _ v => (h1 z v).ge) x y)

/-- The penalized distances are at most the Carnot–Carathéodory distance of the kernels of `S`. -/
theorem pathEDist_penalizedStructure_le (hker : ∀ x ∈ Ω, ∀ v ∈ H x, S x v = 0) (h : ℝ≥0) (x y : Ω) :
    (penalizedStructure N S Ω h).pathEDist x y ≤ (tangentStructure H N Ω).pathEDist x y := by
  refine pathEDist_finslerOn_mono (fun z hz v => ?_) x y
  by_cases hv : v ∈ H z
  · rw [horizontalCost_of_mem hv, seminormCost, seminormCost,
      penalizedSeminorm_of_eq_zero h (hker z hz v hv)]
  · rw [horizontalCost_of_notMem hv]
    exact le_top

variable [FiniteDimensional ℝ E]

/-- **Shortest curves for the penalized distances.** Under the hypotheses of
`tendsto_pathEDist_penalizedSeminorm` let the supremum `δ` of the distances `d_h(x, y)` be finite.
Then there is a Lipschitz curve in `Ω` from `x` to `y` whose velocity is in `H` at almost all times
and has the norm `N` at most `δ`. -/
theorem exists_curve_of_iSup_penalized (hΩ : IsOpen Ω)
    (hN : ContinuousOn (fun p : E × E => N p.1 p.2) (Ω ×ˢ univ))
    (hS : ContinuousOn (fun p : E × E => S p.1 p.2) (Ω ×ˢ univ))
    (hpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < N x v) (hker : ∀ x ∈ Ω, ∀ v, S x v = 0 → v ∈ H x)
    (hcompact : ∀ (x : Ω) (r : ℝ≥0∞), r ≠ ∞ →
      IsCompact {y | (finslerOn (seminormCost N) (seminormCost_smul N) Ω).pathEDist x y ≤ r})
    {x y : Ω}
    (hxy : ⨆ n : ℕ, (penalizedStructure N S Ω n).pathEDist x y ≠ ∞) :
    ∃ (σ : ℝ → E) (K : ℝ≥0), LipschitzOnWith K σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) Ω ∧ σ 0 = x ∧
      σ 1 = y ∧ ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → deriv σ t ∈ H (σ t) ∧
        seminormCost N (σ t) (deriv σ t) ≤ ⨆ n : ℕ, (penalizedStructure N S Ω n).pathEDist x y := by
  have hG (h : ℝ≥0) : ContinuousOn (fun p : E × E => penalizedSeminorm (N p.1) (S p.1) h p.2)
      (Ω ×ˢ univ) := by
    simp only [penalizedSeminorm_apply]
    exact ((hN.pow 2).add (continuousOn_const.mul (hS.pow 2))).sqrt
  have hGpos (h : ℝ≥0) : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < penalizedSeminorm (N x) (S x) h v :=
    fun x hx v hv => (hpos x hx v hv).trans_le (le_penalizedSeminorm _ _ _ _)
  have hcomp (h : ℝ≥0) : (penalizedStructure N S Ω h).IsCompatible :=
    isCompatible_seminormCost hΩ (hG h) (hGpos h)
  have hcont (h : ℝ≥0) (x : Ω) : Continuous ((penalizedStructure N S Ω h).pathEDist x) := by
    have h1 : Continuous (penalizedStructure N S Ω h).toSpace :=
      continuous_toSpace_seminormCost hΩ (hG h)
    exact continuous_const.edist h1
  -- A curve of constant speed for the supremum.
  obtain ⟨γ, h0, h1, hγ⟩ := exists_curve_of_iSup
    (d := fun n : ℕ => (penalizedStructure N S Ω n).pathEDist) (fun n => pathEDist_self _)
    (fun n => pathEDist_comm _) (fun n => pathEDist_triangle _)
    (fun x y h => (hcomp _).eq_of_pathEDist_eq_zero h)
    (fun x y => (pathEDist_penalizedStructure_mono N S x y).comp Nat.mono_cast)
    (fun n => hcont n)
    (by simpa only [Nat.cast_zero, pathEDist_penalizedStructure_zero] using hcompact)
    (fun n x y r s hr hs hrs => by
      let _ : EMetricSpace (penalizedStructure N S Ω n).Space :=
        (penalizedStructure N S Ω n).emetricSpace (hcomp n)
      have : TauCeti.IsLengthSpace (penalizedStructure N S Ω n).Space :=
        (penalizedStructure N S Ω n).instIsLengthSpaceSpace
      exact exists_edist_lt_and_edist_lt
        (x := (penalizedStructure N S Ω n).toSpace x) hr hs hrs) hxy
  set δ := ⨆ n : ℕ, (penalizedStructure N S Ω n).pathEDist x y
  have hγn (n : ℕ) : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (penalizedStructure N S Ω n).pathEDist (γ s) (γ t) ≤ ENNReal.ofReal (δ.toReal * |t - s|) := by
    intro s hs t ht
    rw [mul_comm, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal hxy, abs_sub_comm,
      ← hγ s hs t ht]
    exact le_iSup (fun n : ℕ => (penalizedStructure N S Ω n).pathEDist (γ s) (γ t)) n
  let σ : ℝ → E := fun t => γ t
  have hσΩ (t : ℝ) : σ t ∈ Ω := (γ t).2
  -- The curve is Lipschitz.
  have hlip : LocallyLipschitzOn (Icc (0 : ℝ) 1) σ := by
    intro t₀ ht₀
    obtain ⟨C, hC, r, hr, hC'⟩ := exists_enorm_le_mul_seminormCost hΩ (hG 0) (hGpos 0) (hσΩ t₀)
    have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
    have hr2 : 0 < r / 2 := half_pos hr
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (C : ℝ≥0∞) * ENNReal.ofReal (δ.toReal * (2 * ε)) < ENNReal.ofReal (r / 2) := by
      have h2 : Continuous fun ε : ℝ => (C : ℝ) * (δ.toReal * (2 * ε)) := by fun_prop
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), (C : ℝ) * (δ.toReal * (2 * ε)) < r / 2 :=
        h2.continuousAt.eventually_lt_const (by simpa using hr2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3] with ε h4
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff hr2).2 h4
    obtain ⟨ε, hε, hε0⟩ := (hsmall.and self_mem_nhdsWithin).exists
    have hε0 : 0 < ε := hε0
    -- The estimate for a point whose ball is contained in the ball about `σ t₀`.
    have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| ≤ 2 * ε →
        σ s ∈ Metric.closedBall (σ t₀) (r / 2) →
          edist (σ s) (σ t) ≤ C * ENNReal.ofReal (δ.toReal * |t - s|) := by
      intro s hs t ht hst hsb
      have h2 := hγn 0 s hs t ht
      rw [Nat.cast_zero] at h2
      refine le_trans (edist_le_mul_of_pathEDist_lt (F := seminormCost fun x =>
        penalizedSeminorm (N x) (S x) 0) (hF := seminormCost_smul _) (C := C) (r := r / 2)
        ENNReal.coe_ne_top hC0 (fun z hz v => hC' z ?_ v) (lt_of_le_of_lt ?_ hε))
        (by gcongr; exact h2)
      · rw [Metric.mem_closedBall] at hz hsb ⊢
        linarith [dist_triangle z (σ s) (σ t₀)]
      · gcongr
        exact h2.trans (ENNReal.ofReal_le_ofReal (by gcongr))
    refine ⟨C * δ.toNNReal, _, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ hε0), ?_⟩
    rintro s ⟨hs, hsε⟩ t ⟨ht, htε⟩
    rw [Metric.mem_ball, Real.dist_eq] at hsε htε
    have h2 : σ s ∈ Metric.closedBall (σ t₀) (r / 2) := by
      have h3 := key t₀ ht₀ s hs (by linarith) (Metric.mem_closedBall_self hr2.le)
      rw [Metric.mem_closedBall, dist_comm]
      refine (ENNReal.ofReal_le_ofReal_iff hr2.le).1 ?_
      rw [← edist_dist]
      refine h3.trans (le_trans ?_ hε.le)
      gcongr
      linarith
    refine (key s hs t ht ?_ h2).trans_eq ?_
    · rw [abs_lt] at hsε htε
      rw [abs_le]
      constructor <;> linarith
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hxy, ENNReal.coe_mul,
        ENNReal.coe_toNNReal hxy, mul_assoc, abs_sub_comm, edist_dist, Real.dist_eq]
  obtain ⟨K, hK⟩ := hlip.exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨σ, K, hK, fun t _ => hσΩ t, congrArg Subtype.val h0, congrArg Subtype.val h1, ?_⟩
  -- The speed for all the distances is bounded.
  have hac : AbsolutelyContinuousOnInterval σ 0 1 :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le zero_le_one])
  filter_upwards [ae_differentiableAt_of_absolutelyContinuous hac, volume.ae_ne 0, volume.ae_ne 1]
    with t h2 h3 h4 ht
  have h5 : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Icc_mem_nhds (lt_of_le_of_ne ht.1 h3.symm) (lt_of_le_of_ne ht.2 h4)
  have h6 (n : ℕ) : penalizedSeminorm (N (σ t)) (S (σ t)) n (deriv σ t) ≤ δ.toReal :=
    seminorm_le_of_pathEDist_le hΩ (hG n) (hGpos n) ENNReal.toReal_nonneg (hσΩ t)
      (h2 (by rwa [uIcc_of_le zero_le_one])).hasDerivAt
      (mem_of_superset h5 fun s hs => ⟨hσΩ s, hγn n t ht s hs⟩)
  refine ⟨hker _ (hσΩ t) _ (eq_zero_of_penalizedSeminorm_le h6), ?_⟩
  rw [seminormCost, ← ENNReal.ofReal_toReal hxy]
  exact ENNReal.ofReal_le_ofReal ((le_penalizedSeminorm _ _ _ _).trans (h6 0))

/-- **Shortest curves tangent to a distribution.** Let the norms `N x` and the seminorms `S x`
depend continuously on the point `x` of the open set `Ω`, and let the kernels `H x` of `S x` form a
distribution of class `C²`. Suppose that the closed balls of finite radius of the distance given by
`N` are compact. If the Carnot–Carathéodory distance `δ` of `x` and `y` is finite, then there is a
Lipschitz curve in `Ω` from `x` to `y` of length `δ` whose velocity is in `H` at almost all times.
-/
theorem exists_shortest_horizontal_curve (hΩ : IsOpen Ω)
    (hN : ContinuousOn (fun p : E × E => N p.1 p.2) (Ω ×ˢ univ))
    (hS : ContinuousOn (fun p : E × E => S p.1 p.2) (Ω ×ˢ univ))
    (hpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < N x v) (hker : ∀ x ∈ Ω, ∀ v, S x v = 0 ↔ v ∈ H x)
    (hH : HasLocalFrames H Ω) (hcompact : ∀ (x : Ω) (r : ℝ≥0∞), r ≠ ∞ →
      IsCompact {y | (finslerOn (seminormCost N) (seminormCost_smul N) Ω).pathEDist x y ≤ r})
    {x y : Ω}
    (hxy : (tangentStructure H N Ω).pathEDist x y ≠ ∞) :
    ∃ (σ : ℝ → E) (K : ℝ≥0), LipschitzOnWith K σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) Ω ∧ σ 0 = x ∧
      σ 1 = y ∧ (∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → deriv σ t ∈ H (σ t)) ∧
      ∫⁻ t in Ioc 0 1, seminormCost N (σ t) (deriv σ t) =
        (tangentStructure H N Ω).pathEDist x y := by
  set δ := (tangentStructure H N Ω).pathEDist x y
  have hle : ⨆ n : ℕ, (penalizedStructure N S Ω n).pathEDist x y ≤ δ :=
    iSup_le fun n => pathEDist_penalizedStructure_le (fun z hz v => (hker z hz v).2) n x y
  obtain ⟨σ, K, hσ, hσΩ, h0, h1, hd⟩ := exists_curve_of_iSup_penalized hΩ hN hS hpos
    (fun z hz v => (hker z hz v).1) hcompact (ne_top_of_le_ne_top hxy hle)
  have hd' : ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → deriv σ t ∈ H (σ t) := hd.mono fun t h ht => (h ht).1
  refine ⟨σ, K, hσ, hσΩ, h0, h1, hd', le_antisymm ?_ ?_⟩
  · calc ∫⁻ t in Ioc 0 1, seminormCost N (σ t) (deriv σ t) ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, δ :=
          setLIntegral_mono_ae' measurableSet_Ioc
            (hd.mono fun t h ht => (h (Ioc_subset_Icc_self ht)).2.trans hle)
      _ = δ := by simp
  · have h2 := pathEDist_horizontalCost_le_lintegral hH hN zero_le_one hσ hσΩ hd'
    have hx : (⟨σ 0, hσΩ (left_mem_Icc.2 zero_le_one)⟩ : Ω) = x := Subtype.ext h0
    have hy : (⟨σ 1, hσΩ (right_mem_Icc.2 zero_le_one)⟩ : Ω) = y := Subtype.ext h1
    rwa [hx, hy] at h2

/-- **The limit of the penalized distances** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 5.4.1). Let the norms `N x` and the seminorms `S x` depend continuously on
the point `x` of the open set `Ω`, and let the kernels `H x` of `S x` form a distribution of class
`C²`. Suppose that the closed balls of finite radius of the distance given by `N` are compact. Then
the distances of the norms `√(N² + h S²)` converge to the Carnot–Carathéodory distance of `H` as
`h` tends to infinity. The limit is `∞` for points that are not joined by a path tangent to `H`. -/
theorem tendsto_pathEDist_penalizedSeminorm (hΩ : IsOpen Ω)
    (hN : ContinuousOn (fun p : E × E => N p.1 p.2) (Ω ×ˢ univ))
    (hS : ContinuousOn (fun p : E × E => S p.1 p.2) (Ω ×ˢ univ))
    (hpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < N x v) (hker : ∀ x ∈ Ω, ∀ v, S x v = 0 ↔ v ∈ H x)
    (hH : HasLocalFrames H Ω) (hcompact : ∀ (x : Ω) (r : ℝ≥0∞), r ≠ ∞ →
      IsCompact {y | (finslerOn (seminormCost N) (seminormCost_smul N) Ω).pathEDist x y ≤ r})
    (x y : Ω) : Tendsto (fun h => (penalizedStructure N S Ω h).pathEDist x y) atTop
      (𝓝 ((tangentStructure H N Ω).pathEDist x y)) := by
  have hle : ∀ h, (penalizedStructure N S Ω h).pathEDist x y ≤
      (tangentStructure H N Ω).pathEDist x y := fun h =>
    pathEDist_penalizedStructure_le (fun z hz v => (hker z hz v).2) h x y
  have hge : (tangentStructure H N Ω).pathEDist x y ≤
      ⨆ n : ℕ, (penalizedStructure N S Ω n).pathEDist x y := by
    rcases eq_or_ne (⨆ n : ℕ, (penalizedStructure N S Ω n).pathEDist x y) ∞ with hfin | hfin
    · rw [hfin]
      exact le_top
    obtain ⟨σ, K, hσ, hσΩ, h0, h1, hd⟩ := exists_curve_of_iSup_penalized hΩ hN hS hpos
      (fun z hz v => (hker z hz v).1) hcompact hfin
    have h2 := pathEDist_horizontalCost_le_lintegral hH hN zero_le_one hσ hσΩ
      (hd.mono fun t h ht => (h ht).1)
    have hx : (⟨σ 0, hσΩ (left_mem_Icc.2 zero_le_one)⟩ : Ω) = x := Subtype.ext h0
    have hy : (⟨σ 1, hσΩ (right_mem_Icc.2 zero_le_one)⟩ : Ω) = y := Subtype.ext h1
    rw [hx, hy] at h2
    refine h2.trans ((setLIntegral_mono_ae' measurableSet_Ioc
      (hd.mono fun t h ht => (h (Ioc_subset_Icc_self ht)).2)).trans_eq ?_)
    simp
  have hsup : ⨆ h, (penalizedStructure N S Ω h).pathEDist x y =
      (tangentStructure H N Ω).pathEDist x y :=
    le_antisymm (iSup_le hle) (hge.trans (iSup_le fun n => le_iSup
      (fun h => (penalizedStructure N S Ω h).pathEDist x y) (n : ℝ≥0)))
  rw [← hsup]
  exact tendsto_atTop_iSup (pathEDist_penalizedStructure_mono N S x y)

end Limit

/-! ### Quadratic forms -/

/-- The seminorm `√Q` of a positive semidefinite quadratic form; it is defined as `0` for the other
quadratic forms. -/
noncomputable def quadraticSeminorm (Q : QuadraticForm ℝ E) : Seminorm ℝ E := by
  classical
  exact if h : ∀ v, 0 ≤ Q v then
    Seminorm.of (fun v => √(Q v))
      (fun v w => by
        have h1 : Q (v + w) = Q v + Q w + QuadraticMap.polar Q v w := by
          rw [QuadraticMap.polar]
          ring
        have h2 : QuadraticMap.polar Q v w ≤ 2 * (√(Q v) * √(Q w)) := by
          have h3 (x : E) : QuadraticMap.polar Q x x = 2 * Q x := by
            rw [QuadraticMap.polar_self, two_smul, two_mul]
          have h4 := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le
            (QuadraticMap.polarBilin Q)
            (fun x => by
              rw [QuadraticMap.polarBilin_apply_apply, h3]
              linarith [h x]) v w
          simp only [QuadraticMap.polarBilin_apply_apply, h3, QuadraticMap.polar_comm Q w v] at h4
          refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
          rw [mul_pow, mul_pow, Real.sq_sqrt (h v), Real.sq_sqrt (h w)]
          linarith
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [h1, add_sq, Real.sq_sqrt (h v), Real.sq_sqrt (h w)]
        linarith)
      fun k v => by
        rw [QuadraticMap.map_smul, smul_eq_mul, Real.sqrt_mul (mul_self_nonneg k),
          Real.sqrt_mul_self_eq_abs, Real.norm_eq_abs]
  else 0

theorem quadraticSeminorm_apply {Q : QuadraticForm ℝ E} (h : ∀ v, 0 ≤ Q v) (v : E) :
    quadraticSeminorm Q v = √(Q v) := by
  rw [quadraticSeminorm, dite_eq_left h]
  rfl

/-- **The length structure of a family of quadratic forms** `Q x`: the length of a path `γ` in `Ω`
is the integral of `√(Q(γ(t))(γ'(t)))`. If the forms are positive definite, this is the length for
the Riemannian metric `Q`. -/
noncomputable def quadraticStructure (Q : E → QuadraticForm ℝ E) (Ω : Set E) : LengthStructure Ω :=
  finslerOn (fun x v => ENNReal.ofReal √(Q x v)) (fun x k v => by
    rw [QuadraticMap.map_smul, smul_eq_mul, Real.sqrt_mul (mul_self_nonneg k),
      Real.sqrt_mul_self_eq_abs, ENNReal.ofReal_mul (abs_nonneg k), ← Real.norm_eq_abs,
      ofReal_norm]) Ω

/-- **Carnot–Carathéodory distances as limits of Riemannian distances** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 5.4.1). Let `g` be a continuous Riemannian
metric on the open set `Ω` whose closed balls of finite radius are compact, and let `Q x` be
positive semidefinite quadratic forms that depend continuously on `x` and whose kernels `H x` form a
distribution of class `C²`. Then the distances of the Riemannian metrics `g + h Q` converge to the
Carnot–Carathéodory distance of `H`, with lengths measured by `g`. The limit is `∞` for points that
are not joined by a path tangent to `H`. -/
theorem tendsto_pathEDist_quadraticStructure [FiniteDimensional ℝ E] {Ω : Set E}
    {H : E → Submodule ℝ E} {g Q : E → QuadraticForm ℝ E} (hΩ : IsOpen Ω)
    (hg : ContinuousOn (fun p : E × E => g p.1 p.2) (Ω ×ˢ univ))
    (hQ : ContinuousOn (fun p : E × E => Q p.1 p.2) (Ω ×ˢ univ))
    (hgpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < g x v) (hQpos : ∀ x ∈ Ω, ∀ v, 0 ≤ Q x v)
    (hker : ∀ x ∈ Ω, ∀ v, Q x v = 0 ↔ v ∈ H x) (hH : HasLocalFrames H Ω)
    (hcompact : ∀ (x : Ω) (r : ℝ≥0∞), r ≠ ∞ →
      IsCompact {y | (quadraticStructure g Ω).pathEDist x y ≤ r}) (x y : Ω) :
    Tendsto (fun h : ℝ => (quadraticStructure (fun x => g x + h • Q x) Ω).pathEDist x y) atTop
      (𝓝 ((tangentStructure H (fun x => quadraticSeminorm (g x)) Ω).pathEDist x y)) := by
  have hg0 : ∀ x ∈ Ω, ∀ v, 0 ≤ g x v := fun x hx v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hgpos x hx v hv).le
  have hcongr (P : E → QuadraticForm ℝ E) (hP : ∀ x ∈ Ω, ∀ v, 0 ≤ P x v)
      (hPc : ContinuousOn (fun p : E × E => P p.1 p.2) (Ω ×ˢ univ)) :
      ContinuousOn (fun p : E × E => quadraticSeminorm (P p.1) p.2) (Ω ×ˢ univ) :=
    hPc.sqrt.congr fun p hp => quadraticSeminorm_apply (hP p.1 hp.1) p.2
  have hzero (x y : Ω) : (finslerOn (seminormCost fun x => quadraticSeminorm (g x))
      (seminormCost_smul _) Ω).pathEDist x y = (quadraticStructure g Ω).pathEDist x y := by
    have h1 : ∀ z ∈ Ω, ∀ v, seminormCost (fun x => quadraticSeminorm (g x)) z v =
        ENNReal.ofReal √(g z v) := fun z hz v => by
      rw [seminormCost, quadraticSeminorm_apply (hg0 z hz)]
    exact le_antisymm (pathEDist_finslerOn_mono (fun z hz v => (h1 z hz v).le) x y)
      (pathEDist_finslerOn_mono (fun z hz v => (h1 z hz v).ge) x y)
  have key := (tendsto_pathEDist_penalizedSeminorm (N := fun x => quadraticSeminorm (g x))
    (S := fun x => quadraticSeminorm (Q x)) hΩ (hcongr g hg0 hg) (hcongr Q hQpos hQ)
    (fun x hx v hv => by
      rw [quadraticSeminorm_apply (hg0 x hx)]
      exact Real.sqrt_pos.2 (hgpos x hx v hv))
    (fun x hx v => by
      rw [quadraticSeminorm_apply (hQpos x hx), Real.sqrt_eq_zero (hQpos x hx v), hker x hx])
    hH (by simpa only [hzero] using hcompact) x y).comp tendsto_real_toNNReal_atTop
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
  have h1 : ∀ z ∈ Ω, ∀ v, seminormCost (fun x => penalizedSeminorm (quadraticSeminorm (g x))
      (quadraticSeminorm (Q x)) h.toNNReal) z v = ENNReal.ofReal √((g z + h • Q z) v) := by
    intro z hz v
    rw [seminormCost, penalizedSeminorm_apply, quadraticSeminorm_apply (hg0 z hz),
      quadraticSeminorm_apply (hQpos z hz), Real.sq_sqrt (hg0 z hz v), Real.sq_sqrt (hQpos z hz v),
      Real.coe_toNNReal h hh, add_apply, smul_apply, smul_eq_mul]
  exact le_antisymm (pathEDist_finslerOn_mono (fun z hz v => (h1 z hz v).le) x y)
    (pathEDist_finslerOn_mono (fun z hz v => (h1 z hz v).ge) x y)

end TopComb.CarnotCaratheodory
