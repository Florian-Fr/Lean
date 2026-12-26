module

public import TopComb.BallBox.Comparison
public import TopComb.LengthStructures.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distributions that need several brackets

For a natural number `k` let `depthPlane k` be the distribution on `ℝ³` that is spanned by the
fields `V = (1, 0, 0)` and `W = (0, 1, xᵏ)`, that is, the kernel of `dz - xᵏ dy`. The iterated
brackets `[V, [V, …, [V, W]]]` with `k` brackets span the vertical direction, so that the
Carnot–Carathéodory distance is finite (`depthDistance_ne_top`). At the points with `x = 0` no
smaller number of brackets is sufficient, and there the balls are thinner than in the ball-box
theorem for one bracket:

* `abs_sub_le_of_depthDistance_lt`: if the point `q` has distance less than `r` from a point `p`
  with `x = 0`, then their heights differ by at most `r ^ (k + 1)`;
* `not_eventually_box_subset`: for `k ≥ 2` and `c > 0` the box `|x|, |y| ≤ c r`, `|z| ≤ c r²` is not
  contained in the ball of radius `r` for all small `r`;
* `le_dimH_depth`: the Hausdorff dimension is at least `k + 1`. For `k ≥ 4` it is larger than the
  value `4` for contact distributions.

For `k = 1` this is the distribution of the Heisenberg group, for `k = 2` the one of Martinet.
-/

@[expose] public section

open Set Filter VectorField TopComb.LengthStructures TopComb.CarnotCaratheodory LengthStructure
open scoped Topology ENNReal NNReal

namespace TopComb.BallBox

/-- The fields `(1, 0, 0)` and `(0, 1, xᵏ)` on `ℝ³`. -/
noncomputable def depthFields (k : ℕ) :
    Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  ![fun _ => !₂[1, 0, 0], fun p => !₂[0, 1, p 0 ^ k]]

/-- The distribution spanned by the fields `(1, 0, 0)` and `(0, 1, xᵏ)`, the kernel of
`dz - xᵏ dy`. -/
noncomputable def depthPlane (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ (range fun i => depthFields k i p)

theorem mem_depthPlane {k : ℕ} {p v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ depthPlane k p ↔ v 2 = p 0 ^ k * v 1 := by
  rw [depthPlane, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    simp [Fin.sum_univ_two, depthFields, mul_comm]
  · intro h
    refine ⟨![v 0, v 1], ?_⟩
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two, depthFields, h, mul_comm]

private theorem contDiff_coord (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) fun q : EuclideanSpace ℝ (Fin 3) => q i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiff_depthFields (k : ℕ) (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (depthFields k i) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [depthFields, contDiff_const, (contDiff_coord 0).pow]

/-- The bracket of `(1, 0, 0)` and `(0, b, c xʲ⁺¹)` is `(0, 0, c (j + 1) xʲ)`. -/
private theorem lieBracket_depth (b c : ℝ) (j : ℕ) :
    lieBracket ℝ (fun _ => !₂[1, 0, 0]) (fun p : EuclideanSpace ℝ (Fin 3) =>
      (!₂[0, b, c * p 0 ^ (j + 1)] : EuclideanSpace ℝ (Fin 3))) =
      fun p => !₂[0, 0, c * (j + 1) * p 0 ^ j] := by
  funext p
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) =>
      (!₂[0, b, c * p 0 ^ (j + 1)] : EuclideanSpace ℝ (Fin 3)))
      ((c * ((j + 1 : ℕ) * p 0 ^ j)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
        (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) p := by
    refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i =>
      hasFDerivWithinAt_univ.2 ?_)
    fin_cases i
    · refine (hasFDerivAt_const (0 : ℝ) p).congr_fderiv ?_
      ext v
      simp
    · refine (hasFDerivAt_const b p).congr_fderiv ?_
      ext v
      simp
    · refine ((h0.pow (j + 1)).const_mul c).congr_fderiv ?_
      ext v
      simp
      ring
  rw [lieBracket, h1.fderiv]
  ext i
  fin_cases i <;> simp
  ring

/-- **Finitely many brackets span.** The iterated brackets of the fields `(1, 0, 0)` and
`(0, 1, xᵏ)` span the space at each point. -/
theorem isBracketGenerating_depthFields {k : ℕ} (hk : k ≠ 0) :
    IsBracketGenerating (depthFields k) univ := by
  have key (j : ℕ) (hj : j ≤ k) : ∃ b c : ℝ, 0 < c ∧ (j ≠ 0 → b = 0) ∧
      IsIteratedBracket (depthFields k) univ fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[0, b, c * p 0 ^ (k - j)] : EuclideanSpace ℝ (Fin 3)) := by
    induction j with
    | zero =>
      refine ⟨1, 1, one_pos, fun h => (h rfl).elim, ?_⟩
      simpa [depthFields] using IsIteratedBracket.of (V := depthFields k) (U := univ) 1
    | succ j ih =>
      obtain ⟨b, c, hc, -, h1⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, k - j = i + 1 := ⟨k - j - 1, by omega⟩
      refine ⟨0, c * (i + 1), by positivity, fun _ => rfl, ?_⟩
      have h2 := (IsIteratedBracket.of (V := depthFields k) (U := univ) 0).bracket_of_contDiffOn
        isOpen_univ (fun i => (contDiff_depthFields k i).contDiffOn) h1
      rw [hi] at h2
      rw [show k - (j + 1) = i by omega]
      have h3 := lieBracket_depth b c i
      rw [show depthFields k 0 = fun _ => !₂[1, 0, 0] from rfl, h3] at h2
      exact h2
  obtain ⟨b, c, hc, hb, h1⟩ := key k le_rfl
  rw [hb hk] at h1
  intro p _
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = w 0 • depthFields k 0 p + w 1 • depthFields k 1 p +
      ((w 2 - w 1 * p 0 ^ k) / c) • (!₂[0, 0, c * p 0 ^ (k - k)] : EuclideanSpace ℝ (Fin 3)) := by
    ext j
    fin_cases j <;> simp [depthFields]
    field_simp
    ring
  rw [hw]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1, rfl⟩))

/-- The Carnot–Carathéodory distance of the distribution `ker (dz - xᵏ dy)` is finite. -/
theorem depthDistance_ne_top {k : ℕ} (hk : k ≠ 0) (p q : (univ : Set (EuclideanSpace ℝ (Fin 3)))) :
    horizontalDistance (depthPlane k) univ p q ≠ ∞ := by
  refine horizontalDistance_ne_top isOpen_univ isPreconnected_univ (fun x hx => ?_) p q
  refine top_le_iff.1 ((isBracketGenerating_depthFields hk x hx).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨X, hX.of_family fun i => ⟨⟨depthFields k i, (contDiff_depthFields k i).contDiffOn,
    fun y _ => Submodule.subset_span (mem_range_self i)⟩, rfl⟩, rfl⟩

/-- **The height grows slowly.** If the point `q` has distance less than `r` from a point `p` with
`x = 0`, then the heights of `p` and `q` differ by at most `r ^ (k + 1)`. -/
theorem abs_sub_le_of_depthDistance_lt {k : ℕ} {p q : (univ : Set (EuclideanSpace ℝ (Fin 3)))}
    (hp : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0) {r : ℝ} (hr : 0 ≤ r)
    (h : horizontalDistance (depthPlane k) univ p q < .ofReal r) :
    |(q : EuclideanSpace ℝ (Fin 3)) 2 - (p : EuclideanSpace ℝ (Fin 3)) 2| ≤ r ^ (k + 1) := by
  obtain ⟨γ, α, β, hγ, -, hγα, hγβ, hlen⟩ := pathEDist_finslerOn_lt_iff.1 h
  -- The points as elements of the space.
  set p' : EuclideanSpace ℝ (Fin 3) := (p : EuclideanSpace ℝ (Fin 3))
  set q' : EuclideanSpace ℝ (Fin 3) := (q : EuclideanSpace ℝ (Fin 3))
  have h1 := norm_sub_le_of_lintegral_lt (F := horizontalNorm (depthPlane k)) (M := 1)
    (R := r + 1) zero_le_one hr (by linarith)
    (fun x _ v => by simpa using enorm_le_horizontalNorm _ x v) hγ hγα hlen
  rw [one_mul] at h1
  have h2 := enorm_clm_sub_le (F := horizontalNorm (depthPlane k)) (K := .ofReal (r ^ k))
    ENNReal.ofReal_ne_top (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) hγ fun t ht v => by
      by_cases hv : v ∈ depthPlane k (γ t)
      · rw [horizontalNorm_of_mem hv, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : |γ t 0| ≤ r := by
          have h4 := (PiLp.norm_apply_le (γ t - p') 0).trans (h1 t ht)
          simpa [hp] using h4
        have h5 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
        change |v 2| ≤ _
        rw [mem_depthPlane.1 hv, abs_mul, abs_pow]
        gcongr
      · rw [horizontalNorm_of_notMem hv]
        rcases hr.eq_or_lt with rfl | hr'
        · -- A path of length `0` does not exist for `r = 0`.
          simp at hlen
        · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
          exact le_top
  have h6 : ‖EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) (γ β - γ α)‖ₑ ≤ .ofReal (r ^ (k + 1)) := by
    refine h2.trans ?_
    rw [pow_succ, ENNReal.ofReal_mul (by positivity)]
    gcongr
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity), hγα, hγβ] at h6
  simpa using h6

/-- **The box is not contained in the ball.** For `k ≥ 2` and each `c > 0` it is not true that for
all small `r` the ball of radius `r` about the origin contains the box `|x|, |y| ≤ c r`,
`|z| ≤ c r²`. -/
theorem not_eventually_box_subset {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    ¬∀ᶠ r in 𝓝[>] (0 : ℝ), {p : EuclideanSpace ℝ (Fin 3) | |p 0| ≤ c * r ∧ |p 1| ≤ c * r ∧
      |p 2| ≤ c * r ^ 2} ⊆
        Subtype.val ''
          {p | horizontalDistance (depthPlane k) univ ⟨0, mem_univ 0⟩ p < .ofReal r} := by
  intro h
  obtain ⟨r, h1, hr, hr'⟩ := (h.and (Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 c by positivity))).exists
  obtain ⟨p, hp, hpz⟩ := h1 (show !₂[0, 0, c * r ^ 2] ∈ _ from
    ⟨by simp; positivity, by simp; positivity, by simp [abs_of_pos hc]⟩)
  have h2 := abs_sub_le_of_depthDistance_lt (by simp) hr.le hp
  rw [hpz] at h2
  simp only [PiLp.zero_apply, sub_zero, Matrix.cons_val] at h2
  rw [abs_of_pos (by positivity)] at h2
  have h3 : r ^ (k + 1) ≤ r ^ 3 :=
    pow_le_pow_of_le_one hr.le (hr'.le.trans (min_le_left _ _)) (by omega)
  have h4 : c * r ^ 2 ≤ r * r ^ 2 := h2.trans (h3.trans_eq (by ring))
  have h5 : c ≤ r := le_of_mul_le_mul_right h4 (by positivity)
  exact ((hr'.trans_le (min_le_right _ _)).trans_le h5).false

/-- **The Hausdorff dimension** of `ℝ³` with the Carnot–Carathéodory distance of `ker (dz - xᵏ dy)`
is at least `k + 1`: this is a lower bound for the dimension of the plane `x = 0`. -/
theorem le_dimH_depth (k : ℕ) : ((k + 1 : ℕ) : ℝ≥0∞) ≤
    @dimH _ (emetricSpace isCompatible_horizontalStructure)
      (univ : Set (horizontalStructure (depthPlane k) univ).Space) := by
  set L := horizontalStructure (depthPlane k) univ
  let _ : EMetricSpace L.Space := emetricSpace isCompatible_horizontalStructure
  let f : L.Space → ℝ := fun p => (L.toSpace.symm p : EuclideanSpace ℝ (Fin 3)) 2
  let S : Set L.Space := {p | (L.toSpace.symm p : EuclideanSpace ℝ (Fin 3)) 0 = 0}
  have h1 : HolderOnWith 1 ((k + 1 : ℕ) : ℝ≥0) f S := by
    intro p hp q _
    rw [ENNReal.coe_one, one_mul, NNReal.coe_natCast, ENNReal.rpow_natCast]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
    have hd : edist p q ≠ ∞ := fun h => by simp [h] at hfin
    -- The estimate for all radii larger than the distance.
    have h2 (r : ℝ) (hr : (edist p q).toReal < r) : edist (f p) (f q) ≤ .ofReal (r ^ (k + 1)) := by
      have hr0 : 0 ≤ r := ENNReal.toReal_nonneg.trans hr.le
      rw [edist_comm, edist_dist]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le_of_depthDistance_lt hp hr0
        ((ENNReal.lt_ofReal_iff_toReal_lt hd).2 hr))
    have h3 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ (k + 1))) (𝓝[>] (edist p q).toReal)
        (𝓝 (edist p q ^ (k + 1))) := by
      have h4 : Continuous fun r : ℝ => ENNReal.ofReal (r ^ (k + 1)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h5 := (h4.tendsto (edist p q).toReal).mono_left
        (nhdsWithin_le_nhds (s := Ioi (edist p q).toReal))
      rwa [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hd] at h5
    exact (ge_of_tendsto h3 (by
      filter_upwards [self_mem_nhdsWithin] with r hr using h2 r hr)).trans le_self_add
  have h2 : f '' S = univ := by
    refine eq_univ_of_forall fun z => ⟨L.toSpace ⟨!₂[0, 0, z], mem_univ _⟩, ?_, ?_⟩
    · simp [S]
    · simp [f]
  have h3 := h1.dimH_image_le (by positivity)
  rw [h2, Real.dimH_univ, ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul] at h3
  simpa using h3.trans (dimH_mono (subset_univ S))

end TopComb.BallBox
