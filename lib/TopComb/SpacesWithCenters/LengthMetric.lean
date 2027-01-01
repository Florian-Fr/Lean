module

public import TopComb.LengthStructures.FiniteDistance
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
import TopComb.MetricCurves.ShortestPaths
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Analysis.ConstantSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The length metric of a subset

For a subset `A` of a metric space `E` let `d_A^L(x, y)` be the infimum of the lengths of the paths
in `A` from `x` to `y`. Statement numbers refer to R. Komendarczyk, *Homotopy stability and
Vietoris–Rips reconstruction for spaces with centers*, arXiv:2612.46767.

* `lengthEDist A x y` (Definition 3.1): `d_A^L(x, y)`, with values in `[0, ∞]`. It is the intrinsic
  distance of the subspace `A` (`intrinsicEDist_eq_lengthEDist`) and decreases when `A` grows.
* `IsGeodesicSubspace X` (Definition 3.1): `d_X^L` is finite on `X`, and it is the length of a path.
* `LengthSubspace X h`: the set `X` with the metric `d_X^L`, for a proof `h` that it is finite.
* `isGeodesicSubspace_of_isCompact` (Remark 3.2): a compact `X` in which any two points are joined
  by a path of finite length is a geodesic subspace.
* `lengthEDist_triangle`, `lengthEDist_le_sum`: the triangle inequality for `d_A^L`.
* `exists_curve_of_tendsto`: a sequence of paths in a compact set with bounded lengths and
  convergent end points has a subsequence that converges to a path, after reparametrization.
* `LengthSubspace.completeSpace`: `(X, d_X^L)` is complete if `X` is compact in `E`.
* `LengthSubspace.homeomorph`: if `(X, d_X^L)` is compact, it has the topology of `X ⊆ E`.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.SpacesWithCenters

section LengthEDist

variable {E : Type*} [PseudoEMetricSpace E] {A B : Set E} {x y : E}

/-- The **length distance** `d_A^L(x, y)` of a set `A`: the infimum of the lengths of the paths in
`A` from `x` to `y`, and `∞` if there is none (Definition 3.1 of arXiv:2612.46767). -/
def lengthEDist (A : Set E) (x y : E) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → E) (_ : IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) A), eVariationOn γ (Icc 0 1)

theorem lengthEDist_le {γ : ℝ → E} (hγ : IsCurveJoining γ x y) (hA : MapsTo γ (Icc 0 1) A) :
    lengthEDist A x y ≤ eVariationOn γ (Icc 0 1) :=
  iInf₂_le γ ⟨hγ, hA⟩

theorem lengthEDist_lt_iff {r : ℝ≥0∞} : lengthEDist A x y < r ↔
    ∃ γ : ℝ → E, IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) A ∧ eVariationOn γ (Icc 0 1) < r := by
  simp only [lengthEDist, iInf_lt_iff, exists_prop, and_assoc]

/-- The length distance decreases when the set grows. -/
theorem lengthEDist_anti (h : A ⊆ B) (x y : E) : lengthEDist B x y ≤ lengthEDist A x y :=
  le_iInf₂ fun _ hγ => lengthEDist_le hγ.1 (hγ.2.mono_right h)

theorem edist_le_lengthEDist (A : Set E) (x y : E) : edist x y ≤ lengthEDist A x y := by
  refine le_iInf₂ fun γ hγ => ?_
  have := eVariationOn.edist_le γ (left_mem_Icc.2 (zero_le_one' ℝ)) (right_mem_Icc.2 zero_le_one)
  rwa [hγ.1.source, hγ.1.target] at this

/-- `d_A^L` is the intrinsic distance of the subspace `A`. -/
theorem intrinsicEDist_eq_lengthEDist (x y : A) :
    intrinsicEDist x y = lengthEDist A (x : E) y := by
  rw [intrinsicEDist_eq_iInf_isCurveJoining]
  refine le_antisymm (le_iInf₂ fun γ hγ => ?_) (le_iInf₂ fun γ hγ => ?_)
  · obtain ⟨δ, hδ, -, hlen⟩ := LengthStructures.exists_isCurveJoining_subtype hγ.1 hγ.2
    exact (iInf₂_le δ hδ).trans_eq hlen
  · exact lengthEDist_le (γ := fun t => (γ t : E))
      (LengthStructures.isCurveJoining_comp continuous_subtype_val hγ) fun t _ => (γ t).2

theorem mem_of_lengthEDist_ne_top (h : lengthEDist A x y ≠ ∞) : x ∈ A ∧ y ∈ A := by
  obtain ⟨γ, hγ, hA, -⟩ := lengthEDist_lt_iff.1 h.lt_top
  exact ⟨hγ.source ▸ hA (left_mem_Icc.2 zero_le_one), hγ.target ▸ hA (right_mem_Icc.2 zero_le_one)⟩

theorem lengthEDist_self (hx : x ∈ A) : lengthEDist A x x = 0 := by
  rw [← intrinsicEDist_eq_lengthEDist ⟨x, hx⟩ ⟨x, hx⟩, intrinsicEDist_self]

theorem lengthEDist_comm (x y : E) : lengthEDist A x y = lengthEDist A y x := by
  have key : ∀ x y : E, lengthEDist A x y ≤ lengthEDist A y x := fun x y => by
    by_cases h : lengthEDist A y x = ∞
    · simp [h]
    obtain ⟨hy, hx⟩ := mem_of_lengthEDist_ne_top h
    rw [← intrinsicEDist_eq_lengthEDist ⟨x, hx⟩ ⟨y, hy⟩, intrinsicEDist_comm,
      intrinsicEDist_eq_lengthEDist]
  exact le_antisymm (key x y) (key y x)

theorem lengthEDist_triangle (x y z : E) :
    lengthEDist A x z ≤ lengthEDist A x y + lengthEDist A y z := by
  by_cases h1 : lengthEDist A x y = ∞
  · simp [h1]
  by_cases h2 : lengthEDist A y z = ∞
  · simp [h2]
  obtain ⟨hx, hy⟩ := mem_of_lengthEDist_ne_top h1
  obtain ⟨-, hz⟩ := mem_of_lengthEDist_ne_top h2
  have := intrinsicEDist_triangle (⟨x, hx⟩ : A) ⟨y, hy⟩ ⟨z, hz⟩
  simpa only [intrinsicEDist_eq_lengthEDist] using this

/-- The length distance of the ends of a finite sequence of points of `A` is at most the sum of the
length distances of consecutive points. -/
theorem lengthEDist_le_sum {s : ℕ → E} (h0 : s 0 ∈ A) (k : ℕ) :
    lengthEDist A (s 0) (s k) ≤ ∑ i ∈ Finset.range k, lengthEDist A (s i) (s (i + 1)) := by
  induction k with
  | zero => simp [lengthEDist_self h0]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (lengthEDist_triangle _ (s k) _).trans (add_le_add_left ih _)

/-- `X` is a **geodesic subspace**: any two points of `X` are joined by a path in `X` of finite
length `d_X^L` (Definition 3.1 of arXiv:2612.46767). -/
structure IsGeodesicSubspace (X : Set E) : Prop where
  /-- The length distance is finite. -/
  ne_top : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞
  /-- The length distance is the length of a path in `X`. -/
  exists_curve : ∀ x ∈ X, ∀ y ∈ X, ∃ γ : ℝ → E, IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) X ∧
    eVariationOn γ (Icc 0 1) = lengthEDist X x y

end LengthEDist

/-- A path of length at most `C < ∞` has a parametrization on `[0, 1]` that is `C`-Lipschitz. -/
theorem exists_lipschitzOnWith_of_isCurveJoining {E : Type*} [EMetricSpace E] {γ : ℝ → E} {x y : E}
    (hγ : IsCurveJoining γ x y) {C : ℝ≥0} (hC : eVariationOn γ (Icc 0 1) ≤ C) :
    ∃ δ : ℝ → E, IsCurveJoining δ x y ∧ LipschitzOnWith C δ (Icc 0 1) ∧
      MapsTo δ (Icc 0 1) (γ '' Icc 0 1) ∧
      eVariationOn δ (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
  have hfin : eVariationOn γ (Icc 0 1) ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hC
  obtain ⟨δ, -, hδ, h2, h3, h4⟩ :=
    MetricCurves.exists_constantSpeed_unitInterval zero_le_one hγ.continuousOn hfin
  have hL := HasConstantSpeedOnWith.lipschitzOnWith hδ
  have hlen := hδ (left_mem_Icc.2 (zero_le_one' ℝ)) (right_mem_Icc.2 zero_le_one)
  rw [inter_self] at hlen
  refine ⟨δ, ⟨hL.continuousOn, h2.trans hγ.source, h3.trans hγ.target⟩, hL.weaken ?_, ?_, ?_⟩
  · rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
  · rw [← h4]
    exact mapsTo_image δ _
  · rw [hlen]
    simp [ENNReal.coe_toNNReal hfin]

/-- **Limits of paths of bounded length.** Let `γ n` be paths in the compact set `K` with lengths at
most `C < ∞`, whose end points converge to `x` and `y`. Then there are a path `g` from `x` to `y`
and a subsequence `γ (k n)` such that every point of `g` is a limit of points of the paths
`γ (k n)`, and the length of `g` is at most the lower limit of the lengths of `γ (k n)`. -/
theorem exists_curve_of_tendsto {E : Type*} [EMetricSpace E] {K : Set E} (hK : IsCompact K)
    {γ : ℕ → ℝ → E} {p q : ℕ → E} {x y : E} (hγ : ∀ n, IsCurveJoining (γ n) (p n) (q n))
    (hγK : ∀ n, MapsTo (γ n) (Icc 0 1) K) {C : ℝ≥0}
    (hC : ∀ n, eVariationOn (γ n) (Icc 0 1) ≤ C) (hp : Tendsto p atTop (𝓝 x))
    (hq : Tendsto q atTop (𝓝 y)) :
    ∃ (g : ℝ → E) (k : ℕ → ℕ), StrictMono k ∧ IsCurveJoining g x y ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s : ℕ → E, (∀ n, s n ∈ γ (k n) '' Icc 0 1) ∧
        Tendsto s atTop (𝓝 (g t))) ∧
      eVariationOn g (Icc 0 1) ≤ liminf (fun n => eVariationOn (γ (k n)) (Icc 0 1)) atTop := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hex := fun n => exists_lipschitzOnWith_of_isCurveJoining (hγ n) (hC n)
  choose δ hδ hδL hδm hδl using hex
  obtain ⟨g, k, hk, hg, -, hlim⟩ :=
    MetricCurves.exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith hK hδL
      fun n t ht => by
        obtain ⟨s, hs, hst⟩ := hδm n ht
        rw [← hst]
        exact hγK n hs
  refine ⟨g, k, hk, ⟨hg.continuousOn, ?_, ?_⟩, fun t ht => ⟨fun n => δ (k n) t,
    fun n => hδm _ ht, hlim.tendsto_at ht⟩, ?_⟩
  · refine tendsto_nhds_unique (hlim.tendsto_at h0) ?_
    simp only [(hδ _).source]
    exact hp.comp hk.tendsto_atTop
  · refine tendsto_nhds_unique (hlim.tendsto_at h1) ?_
    simp only [(hδ _).target]
    exact hq.comp hk.tendsto_atTop
  · exact eVariationOn_le_liminf_of_eventually_le (.of_forall fun n => (hδl (k n)).le)
      fun t ht => hlim.tendsto_at ht

section Metric

variable {E : Type*} [MetricSpace E] {X : Set E}

/-- **Remark 3.2 of arXiv:2612.46767.** A compact set `X` in which any two points are joined by a
path of finite length is a geodesic subspace. -/
theorem isGeodesicSubspace_of_isCompact (hX : IsCompact X)
    (hfin : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞) : IsGeodesicSubspace X where
  ne_top := hfin
  exists_curve x hx y hy := by
    have : CompactSpace X := isCompact_iff_compactSpace.1 hX
    have h : intrinsicEDist (⟨x, hx⟩ : X) ⟨y, hy⟩ ≠ ∞ := by
      rw [intrinsicEDist_eq_lengthEDist]
      exact hfin x hx y hy
    obtain ⟨γ, h0, h1, hγ, -⟩ := MetricCurves.exists_isShortestPath h
    refine ⟨fun t => (γ t : E), LengthStructures.isCurveJoining_comp continuous_subtype_val
      ⟨hγ.continuousOn, h0, h1⟩, fun t _ => (γ t).2, ?_⟩
    have := hγ.eVariationOn_eq
    rw [h0, h1, intrinsicEDist_eq_lengthEDist] at this
    exact this

/-- The set `X` with the metric `d_X^L`, for a proof that this distance is finite on `X`. -/
@[nolint unusedArguments]
def LengthSubspace (X : Set E) (_h : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞) : Type _ := X

namespace LengthSubspace

variable {h : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞}

/-- The identity from `X` to `X` with the metric `d_X^L`. -/
def of : X ≃ LengthSubspace X h := Equiv.refl X

instance : MetricSpace (LengthSubspace X h) :=
  @EMetricSpace.toMetricSpace X intrinsicEMetricSpace fun x y => by
    rw [intrinsicEMetricSpace_edist, intrinsicEDist_eq_lengthEDist]
    exact h x x.2 y y.2

theorem edist_of (x y : X) :
    edist (of x : LengthSubspace X h) (of y) = lengthEDist X (x : E) y :=
  (intrinsicEMetricSpace_edist x y).trans (intrinsicEDist_eq_lengthEDist x y)

theorem dist_of (x y : X) :
    dist (of x : LengthSubspace X h) (of y) = (lengthEDist X (x : E) y).toReal := by
  rw [dist_edist, edist_of]

theorem dist_le_dist_of (x y : X) :
    dist (x : E) y ≤ dist (of x : LengthSubspace X h) (of y) := by
  rw [dist_of, dist_edist]
  exact ENNReal.toReal_mono (h x x.2 y y.2) (edist_le_lengthEDist X x y)

/-- The identity from `(X, d_X^L)` to the subspace `X` of `E` does not increase distances. -/
theorem lipschitzWith_of_symm : LipschitzWith 1 (of (h := h)).symm :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact dist_le_dist_of (h := h) (of.symm x) (of.symm y)

/-- The identity from `(X, d_X^L)` to the subspace `X` of `E` is continuous. -/
theorem continuous_of_symm : Continuous (of (h := h)).symm :=
  lipschitzWith_of_symm.continuous

/-- If `(X, d_X^L)` is compact, its topology is the one of the subspace `X` of `E`. -/
def homeomorph (h : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞) [CompactSpace (LengthSubspace X h)] :
    LengthSubspace X h ≃ₜ X :=
  continuous_of_symm.homeoOfEquivCompactToT2

/-- If `X` is compact in `E`, then `(X, d_X^L)` is complete. -/
theorem completeSpace (hX : IsCompact X) (h : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞) :
    CompleteSpace (LengthSubspace X h) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- the limit in `E`
  have hu' : CauchySeq fun n => (of (h := h)).symm (u n) :=
    lipschitzWith_of_symm.uniformContinuous.comp_cauchySeq hu
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨of x, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  -- paths from `u n` to `u m`, for `m ≥ N`, of length less than `ε / 2`
  have hpath : ∀ m, ∃ γ : ℝ → E,
      IsCurveJoining γ ((of (h := h)).symm (u n) : E) ((of (h := h)).symm (u (N + m)) : E) ∧
      MapsTo γ (Icc 0 1) X ∧ eVariationOn γ (Icc 0 1) < ENNReal.ofReal (ε / 2) := fun m => by
    rw [← lengthEDist_lt_iff, ← edist_of (h := h), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hε)]
    exact hN n hn _ (Nat.le_add_right _ _)
  choose γ hγ hγX hγl using hpath
  obtain ⟨g, k, hk, hg, hlim, hlen⟩ := exists_curve_of_tendsto hX hγ hγX
    (C := (ε / 2).toNNReal) (fun m => (hγl m).le) (tendsto_const_nhds)
    (((continuous_subtype_val.tendsto x).comp hx).comp (tendsto_add_atTop_nat N |>.congr
      fun m => add_comm m N))
  have hgX : MapsTo g (Icc 0 1) X := fun t ht => by
    obtain ⟨s, hs, hst⟩ := hlim t ht
    refine hX.isClosed.mem_of_tendsto hst (.of_forall fun m => ?_)
    obtain ⟨r, hr, hrs⟩ := hs m
    rw [← hrs]
    exact hγX _ hr
  have hle : lengthEDist X ((of (h := h)).symm (u n) : E) x ≤ ENNReal.ofReal (ε / 2) := by
    refine (lengthEDist_le hg hgX).trans (hlen.trans ?_)
    refine liminf_le_of_frequently_le' (.of_forall fun m => (hγl (k m)).le)
  rw [← edist_of (h := h), Equiv.apply_symm_apply] at hle
  rw [← ENNReal.ofReal_lt_ofReal_iff hε, ← edist_dist]
  exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))

end LengthSubspace

end Metric

end TopComb.SpacesWithCenters
