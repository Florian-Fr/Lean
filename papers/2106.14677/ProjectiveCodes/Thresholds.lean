module

public import ProjectiveCodes.ThickeningIndex
public import ProjectiveCodes.Classical
public import ProjectiveCodes.LogBundle
public import TopComb.MetricThickening.Positive
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Scales given by the cohomological index

Remarks 3.1 and 6.2 of arXiv:2106.14677 phrase Theorems 1, 10 and 12 for the scales `δ` with
`ind(S^d_δ) ≥ n` in place of `δ = π − p_{n+1}(ℝP^d)`. Each such statement follows from Theorem 4
read contrapositively: a continuous odd map from `S^d_δ` to the unit sphere of `ℝⁿ` bounds the
cohomological index below `n` (`TopComb.OddSphereMap.cohomIndex_lt`). Since `S^d` embeds into
`S^d_δ` by Dirac masses, `ind(S^d_0) ≥ d`, so for `n = d` the least such scale is `0`, and the
statements at `δ = 0` are the Borsuk–Ulam theorem and the spherical Ham Sandwich theorem.
-/

noncomputable section

open scoped BigOperators InnerProductSpace ENNReal
open Real TopComb TopComb.Rips TopComb.OddMaps MeasureTheory Set

namespace ProjectiveCodes

/-! ### The sphere inside its thickening -/

/-- Dirac masses give a continuous odd map `S^d → S^d_δ` for `δ ≥ 0`: `S^d` is a subspace of
`S^d_δ` (Section 2.3 and Remark 3.1 of arXiv:2106.14677). -/
theorem coindexGE_sphereThickening (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    CoindexGE (sphereInv d δ) d := by
  refine ⟨⟨fun x => MetricThickening.dirac hδ (GeoSphere.ofSphere x),
    (MetricThickening.isometry_dirac hδ).continuous.comp
      (GeoSphere.homeomorph d).symm.continuous⟩, fun x => ?_⟩
  apply MetricThickening.ext
  simp [sphereInv, MetricThickening.sphereInv, Finsupp.mapDomain_single]

/-- `ind(S^d_δ) ≥ d` for `0 ≤ δ < π` (Remarks 3.1 and 6.2 of arXiv:2106.14677). -/
theorem le_cohomIndex_sphereThickening (d : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (hpi : δ < π) :
    (d : WithBot ℕ∞) ≤ cohomIndex (sphereInv d δ) (sphereInv_involutive d δ) :=
  (coindexGE_sphereThickening d h0).le_cohomIndex _ (continuous_sphereInv d δ)
    (sphereInv_ne_self hpi)

/-- Remark 3.1 of arXiv:2106.14677 (also Remark 6.2): for `n = d`, the least scale `δ` with
`ind(S^d_δ) ≥ n` is `0`. -/
theorem remark_3_1_isLeast (d : ℕ) :
    IsLeast {δ : ℝ | (d : WithBot ℕ∞) ≤ cohomIndex (sphereInv d δ) (sphereInv_involutive d δ)}
      0 := by
  refine ⟨le_cohomIndex_sphereThickening d le_rfl pi_pos, fun δ hδ => ?_⟩
  by_contra hneg
  push Not at hneg
  let := MetricThickening.isEmpty_of_neg (X := GeoSphere d) hneg
  simp only [mem_ofPred_eq, cohomIndex_of_isEmpty] at hδ
  exact absurd hδ (not_le.mpr (WithBot.bot_lt_coe _))

/-! ### Theorem 4 read contrapositively -/

/-- If `ind(S^d_δ) ≥ n`, then for every finite-dimensional space of continuous odd functions on
`S^d` of dimension at most `n`, some nonempty set of diameter at most `δ` carries no strictly
positive function of the space. Otherwise Theorem 4 would give a continuous odd map from `S^d_δ`
to the unit sphere of `ℝ^{dim V}`. -/
theorem exists_small_set_of_le_cohomIndex {d n : ℕ} {δ : ℝ}
    (hind : (n : WithBot ℕ∞) ≤ cohomIndex (sphereInv d δ) (sphereInv_involutive d δ))
    (V : Submodule ℝ C(S d, ℝ)) [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V ≤ n)
    (hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x) :
    ∃ A : Set (S d), A.Nonempty ∧ (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ δ) ∧
      ∀ f ∈ V, ¬ ∀ a ∈ A, 0 < f a := by
  by_contra h
  push Not at h
  let W : Submodule ℝ C(GeoSphere d, ℝ) := V
  let : FiniteDimensional ℝ W := ‹FiniteDimensional ℝ V›
  have hpos : ∀ A : Set (GeoSphere d), (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ δ) →
      ∃ f ∈ W, ∀ a ∈ A, 0 < f a := by
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, W.zero_mem, fun a ha => ha.elim⟩
    · exact h A hne hA
  have hmap : OddSphereMap (sphereInv d δ) (Module.finrank ℝ W) :=
    MetricThickening.oddSphereMap_of_positiveSubmodule GeoSphere.isometry_neg W rfl hodd hpos
  have hlt := hmap.cohomIndex_lt (sphereInv_involutive d δ) (continuous_sphereInv d δ)
  have hle : ((Module.finrank ℝ W : ℕ) : WithBot ℕ∞) ≤ n := by exact_mod_cast hdim
  exact lt_irrefl _ (hind.trans_lt (hlt.trans_le hle))

/-- If `ind(S^d_δ) ≥ n`, the values of a continuous odd map `S^d → ℝⁿ` on some finite set of
diameter at most `δ` contain the origin in their convex hull. Otherwise the linear extension of
the map to `S^d_δ` would not vanish. -/
theorem exists_zero_mem_convexHull_of_le_cohomIndex {d n : ℕ} {δ : ℝ}
    (hind : (n : WithBot ℕ∞) ≤ cohomIndex (sphereInv d δ) (sphereInv_involutive d δ))
    (F : C(S d, EuclideanSpace ℝ (Fin n))) (hF : ∀ x, F (-x) = -F x) :
    ∃ A : Finset (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ δ) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (F '' (A : Set (S d))) := by
  by_contra h
  push Not at h
  let G : C(GeoSphere d, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => F x.toSphere, F.continuous.comp (GeoSphere.homeomorph d).continuous⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn G.continuous.continuousOn
  have hmap : OddSphereMap (sphereInv d δ) n :=
    MetricThickening.oddSphereMap_of_zero_notMem_convexHull GeoSphere.isometry_neg G
      ⟨C, fun x => hC x (mem_univ x)⟩ (fun x => hF x.toSphere) (fun A hA => h A hA)
  exact lt_irrefl _ (hind.trans_lt (hmap.cohomIndex_lt _ (continuous_sphereInv d δ)))

/-! ### Remark 3.1 -/

/-- Remark 3.1 of arXiv:2106.14677: Theorem 1 holds at every scale `δ` with `ind(S^d_δ) ≥ n` in
place of `π − p_{n+1}(ℝP^d)`. For an `n`-dimensional space `V` of continuous odd functions on
`S^d`, some set of diameter at most `δ` carries no strictly positive function of `V`. -/
theorem remark_3_1 {d n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hind : (n : WithBot ℕ∞) ≤ cohomIndex (sphereInv d δ) (sphereInv_involutive d δ))
    (V : Submodule ℝ C(S d, ℝ)) (hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x)
    (hdim : Module.finrank ℝ V = n) :
    ∃ A : Set (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ δ) ∧ ∀ f ∈ V, ¬ ∀ a ∈ A, 0 < f a := by
  let : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨A, -, hA, hf⟩ := exists_small_set_of_le_cohomIndex hind V hdim.le hodd
  exact ⟨A, hA, hf⟩

/-- A finite-dimensional space of continuous odd functions on `S^d` of dimension at most `d` has
a common zero: Remark 3.1 at `δ = 0`, where a set of diameter `0` is a point. -/
theorem exists_common_zero {d : ℕ} (V : Submodule ℝ C(S d, ℝ)) [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V ≤ d) (hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x) :
    ∃ x : S d, ∀ f ∈ V, f x = 0 := by
  obtain ⟨A, ⟨x, hx⟩, hA, hf⟩ := exists_small_set_of_le_cohomIndex
    (le_cohomIndex_sphereThickening d le_rfl pi_pos) V hdim hodd
  have hAx : ∀ a ∈ A, a = x := fun a ha => eq_of_θ_le_zero (hA a ha x hx)
  refine ⟨x, fun f hfV => ?_⟩
  have h1 : ¬ 0 < f x := fun h => hf f hfV fun a ha => hAx a ha ▸ h
  have h2 : ¬ 0 < (-f) x := fun h => hf (-f) (V.neg_mem hfV) fun a ha => hAx a ha ▸ h
  rw [ContinuousMap.neg_apply, Left.neg_pos_iff, not_lt] at h2
  exact le_antisymm (not_lt.mp h1) h2

/-- Remark 3.1 of arXiv:2106.14677 at `n = d` and `δ = 0`: every `d`-dimensional space of
continuous odd functions on `S^d` has a common zero. -/
theorem remark_3_1_zero {d : ℕ} (V : Submodule ℝ C(S d, ℝ)) [FiniteDimensional ℝ V]
    (hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x) (hdim : Module.finrank ℝ V = d) :
    ∃ x : S d, ∀ f ∈ V, f x = 0 :=
  exists_common_zero V hdim.le hodd

/-- Remark 3.1 of arXiv:2106.14677: the space spanned by the `d` coordinate functions of a
continuous odd map `g : S^d → ℝ^d` gives the Borsuk–Ulam theorem, a zero of `g`. -/
theorem remark_3_1_borsuk_ulam {d : ℕ} (g : C(S d, Fin d → ℝ)) (hg : ∀ x, g (-x) = -g x) :
    ∃ x, g x = 0 := by
  let c : Fin d → C(S d, ℝ) := fun i => ⟨fun x => g x i, (continuous_apply i).comp g.continuous⟩
  let V := Submodule.span ℝ (Set.range c)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range c)
  have hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x := by
    intro f hf x
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      simp [c, hg]
    | zero => simp
    | add f f' _ _ hf hf' =>
      simp only [ContinuousMap.add_apply, hf, hf']
      ring
    | smul a f _ hf => simp [hf]
  have hdim : Module.finrank ℝ V ≤ d := (finrank_range_le_card c).trans_eq (Fintype.card_fin d)
  obtain ⟨x, hx⟩ := exists_common_zero V hdim hodd
  exact ⟨x, funext fun i => hx (c i) (Submodule.subset_span ⟨i, rfl⟩)⟩

/-! ### Remark 6.2 -/

theorem posHemisphere_neg {d : ℕ} (a : S d) : posHemisphere (-a) = negHemisphere a := by
  simp only [posHemisphere, negHemisphere, posHalf_neg]

theorem posHemisphere_union_negHemisphere {d : ℕ} (a : S d) :
    posHemisphere a ∪ negHemisphere a = univ := by
  simp only [posHemisphere, negHemisphere, ← preimage_union, halfspaces_union, preimage_univ]

/-- Remark 6.2 of arXiv:2106.14677 for Theorem 12: if `ind(S^d_δ) ≥ n`, then for `n` finite
measures on `S^d` for which every linear hyperplane is null, finitely many oriented hyperplanes
with normals at pairwise angle at most `δ` have, for each measure, at least half of it on the
negative side of one of them and at least half of it on the positive side of one of them. -/
theorem remark_6_2_theorem_12 {d n : ℕ} {δ : ℝ}
    (hind : (n : WithBot ℕ∞) ≤ cohomIndex (sphereInv d δ) (sphereInv_involutive d δ))
    (μ : Fin n → Measure (S d)) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i (a : S d), μ i (Subtype.val ⁻¹' {y : E d | ⟪y, a.val⟫_ℝ = 0}) = 0) :
    ∃ A : Finset (S d), A.Nonempty ∧ (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ δ) ∧
      ∀ i, (∃ a ∈ A, μ i univ ≤ 2 * μ i (negHemisphere a)) ∧
        (∃ b ∈ A, μ i univ ≤ 2 * μ i (posHemisphere b)) := by
  let h : Fin n → S d → ℝ := fun i a => (μ i (posHemisphere a)).toReal
  have hc : ∀ i, Continuous (h i) := fun i =>
    continuous_measure_halfspace continuous_subtype_val (μ i) (hμ i)
  let F : C(S d, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun a => WithLp.toLp 2 fun i => h i a - h i (-a),
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => (hc i).sub ((hc i).comp continuous_neg))⟩
  have hF : ∀ a, F (-a) = -F a := by
    intro a
    ext i
    simp only [F, ContinuousMap.coe_mk, PiLp.toLp_apply, PiLp.neg_apply, neg_neg]
    ring
  obtain ⟨A, hA, h0⟩ := exists_zero_mem_convexHull_of_le_cohomIndex hind F hF
  obtain ⟨ι, _, z, w, hz, -, hw, hs, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hpre : ∀ l, ∃ a ∈ A, F a = z l := fun l => hz ⟨l, rfl⟩
  choose p hpA hpz using hpre
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [he, Finset.sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨l₀, -⟩ := hne
  refine ⟨A, ⟨p l₀, hpA l₀⟩, hA, fun i => ?_⟩
  have hi : ∑ l, w l * (h i (p l) - h i (-p l)) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hsum
    simpa only [← hpz, F, ContinuousMap.coe_mk, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.zero_apply, PiLp.toLp_apply] using this
  obtain ⟨⟨a, -, ha⟩, b, -, hb⟩ := signs_of_weighted_sum_zero Finset.univ w
    (fun l => h i (p l) - h i (-p l)) ⟨l₀, Finset.mem_univ _⟩ (fun l _ => hw l) hi
  have hunion (x : S d) : μ i univ ≤ μ i (posHemisphere x) + μ i (negHemisphere x) := by
    rw [← posHemisphere_union_negHemisphere x]
    exact measure_union_le _ _
  constructor
  · refine ⟨p a, hpA a, ?_⟩
    have hh : μ i (posHemisphere (p a)) ≤ μ i (negHemisphere (p a)) := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      have := sub_nonpos.mp ha
      simpa only [h, posHemisphere_neg] using this
    calc μ i univ ≤ μ i (posHemisphere (p a)) + μ i (negHemisphere (p a)) := hunion _
      _ ≤ 2 * μ i (negHemisphere (p a)) := by rw [two_mul]; exact add_le_add hh le_rfl
  · refine ⟨p b, hpA b, ?_⟩
    have hh : μ i (negHemisphere (p b)) ≤ μ i (posHemisphere (p b)) := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      have := sub_nonneg.mp hb
      simpa only [h, posHemisphere_neg] using this
    calc μ i univ ≤ μ i (posHemisphere (p b)) + μ i (negHemisphere (p b)) := hunion _
      _ ≤ 2 * μ i (posHemisphere (p b)) := by rw [two_mul]; exact add_le_add le_rfl hh

/-- Remark 6.2 of arXiv:2106.14677: at `n = d` and `δ = 0`, the form of Theorem 12 in
`remark_6_2_theorem_12` gives Theorem 11, the Ham Sandwich theorem on `S^d`. -/
theorem remark_6_2_theorem_11 {d : ℕ} (μ : Fin d → Measure (S d)) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i (a : S d), μ i (Subtype.val ⁻¹' {y : E d | ⟪y, a.val⟫_ℝ = 0}) = 0) :
    ∃ a : S d, ∀ i, μ i (posHemisphere a) = μ i univ / 2 := by
  obtain ⟨A, ⟨x, hx⟩, hA, hm⟩ :=
    remark_6_2_theorem_12 (le_cohomIndex_sphereThickening d le_rfl pi_pos) μ hμ
  have hAx : ∀ a ∈ A, a = x := fun a ha => eq_of_θ_le_zero (hA a ha x hx)
  refine ⟨x, fun i => ?_⟩
  obtain ⟨⟨a, ha, hna⟩, b, hb, hpb⟩ := hm i
  rw [hAx a ha] at hna
  rw [hAx b hb] at hpb
  have hN : MeasurableSet (negHemisphere x) :=
    measurable_subtype_coe (isClosed_negHalf x).measurableSet
  have hinter : posHemisphere x ∩ negHemisphere x =
      Subtype.val ⁻¹' {y : E d | ⟪y, x.val⟫_ℝ = 0} := by
    ext y
    simp only [posHemisphere, negHemisphere, posHalf, negHalf, mem_inter_iff, mem_preimage,
      mem_ofPred_eq]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have hsum := measure_union_add_inter (μ := μ i) (posHemisphere x) hN
  rw [posHemisphere_union_negHemisphere, hinter, hμ i x, add_zero] at hsum
  have hfin := measure_ne_top (μ i) (negHemisphere x)
  have hfin' := measure_ne_top (μ i) (posHemisphere x)
  have hPN : μ i (posHemisphere x) ≤ μ i (negHemisphere x) := by
    have : μ i (posHemisphere x) + μ i (negHemisphere x) ≤
        μ i (negHemisphere x) + μ i (negHemisphere x) := by
      rw [← hsum, ← two_mul]
      exact hna
    exact (ENNReal.add_le_add_iff_right hfin).mp this
  have hNP : μ i (negHemisphere x) ≤ μ i (posHemisphere x) := by
    have : μ i (posHemisphere x) + μ i (negHemisphere x) ≤
        μ i (posHemisphere x) + μ i (posHemisphere x) := by
      rw [← hsum, ← two_mul]
      exact hpb
    exact (ENNReal.add_le_add_iff_left hfin').mp this
  rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, two_mul, hsum,
    le_antisymm hPN hNP]

/-- Remark 6.2 of arXiv:2106.14677 for Theorem 10: if `ind(S^d_δ) ≥ n` and `δ < π`, a bundle of
`n` bounded measurable logs admits at most `n` transverse cuts and aligned longitudinal bisections
whose normals are at pairwise angle at most `δ`. -/
theorem remark_6_2_theorem_10 {d n : ℕ} (_hd : 1 ≤ d) (_hn : 1 ≤ n) {δ : ℝ} (hpi : δ < π)
    (hind : (n : WithBot ℕ∞) ≤ cohomIndex (sphereInv d δ) (sphereInv_involutive d δ))
    (A : Fin n → Set (E d)) (_hA : ∀ j, MeasurableSet (A j))
    (hb : ∀ j, A j ⊆ Metric.closedBall 0 1) :
    ∃ k ≤ n, ∃ t : Fin (k + 2) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∃ p : Fin (k + 1) → S d,
        (∀ i j, θ (p i) (p j) ≤ δ) ∧ (∀ i j, p i ≠ -p j) ∧
        ∀ j, ∑ i, volume ((A j ∩ posHalf (p i)) ×ˢ Icc (t i.castSucc) (t i.succ)) =
          ∑ i, volume ((A j ∩ negHalf (p i)) ×ˢ Icc (t i.castSucc) (t i.succ)) := by
  classical
  have hfinite : ∀ j, IsFiniteMeasure (volume.restrict (A j)) := fun j =>
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
      (isCompact_closedBall (0 : E d) 1).measure_ne_top (measure_mono (hb j)))
  have hnull : ∀ j (a : S d), volume.restrict (A j) {x : E d | ⟪id x, a.val⟫_ℝ = 0} = 0 := by
    intro j a
    have hS : volume {x : E d | ⟪x, a.val⟫_ℝ = 0} = 0 := by
      have hker : {x : E d | ⟪x, a.val⟫_ℝ = 0} =
          (LinearMap.ker (innerₛₗ ℝ a.val) : Set (E d)) := by
        ext x
        simp [real_inner_comm]
      rw [hker]
      apply Measure.addHaar_submodule
      intro htop
      have ha : a.val ∈ LinearMap.ker (innerₛₗ ℝ a.val) := htop ▸ Submodule.mem_top
      simp at ha
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hS.le)
  let G : Fin n → S d → ℝ := fun j a => (volume (A j ∩ posHalf a)).toReal
  have hG : ∀ j, Continuous (G j) := by
    intro j
    refine (continuous_measure_halfspace continuous_id _ (hnull j)).congr fun a => ?_
    rw [Measure.restrict_apply (isClosed_le continuous_const (by fun_prop)).measurableSet,
      inter_comm]
    rfl
  let F : C(S d, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun a => WithLp.toLp 2 fun j => G j a - G j (-a),
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun j => (hG j).sub ((hG j).comp continuous_neg))⟩
  have hF : ∀ a, F (-a) = -F a := by
    intro a
    ext j
    simp only [F, ContinuousMap.coe_mk, PiLp.toLp_apply, PiLp.neg_apply, neg_neg]
    ring
  obtain ⟨B, hB, h0⟩ := exists_zero_mem_convexHull_of_le_cohomIndex hind F hF
  obtain ⟨ι, _, z, w, hz, hai, hw, hs, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hpre : ∀ l, ∃ a ∈ B, F a = z l := fun l => hz ⟨l, rfl⟩
  choose q hqB hqz using hpre
  have hcard : Fintype.card ι ≤ n + 1 := by
    refine hai.card_le_finrank_succ.trans (Nat.succ_le_succ ?_)
    exact (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin)
  have hpos : 0 < Fintype.card ι := by
    rw [Fintype.card_pos_iff]
    by_contra he
    rw [not_nonempty_iff] at he
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 := ⟨Fintype.card ι - 1, by omega⟩
  let e : ι ≃ Fin (k + 1) := (Fintype.equivFin ι).trans (finCongr hk)
  let p : Fin (k + 1) → S d := fun i => q (e.symm i)
  let w' : Fin (k + 1) → ℝ := fun i => w (e.symm i)
  have hw' : ∀ i, 0 ≤ w' i := fun i => (hw _).le
  have hs' : ∑ i, w' i = 1 := by
    rw [← hs]
    exact e.symm.sum_comp w
  have hreal : ∀ j, (∑ i, w' i * (volume (A j ∩ posHalf (p i))).toReal) =
      ∑ i, w' i * (volume (A j ∩ negHalf (p i))).toReal := by
    intro j
    have hj : ∑ l, w l * (G j (q l) - G j (-q l)) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) hsum
      simpa only [← hqz, F, ContinuousMap.coe_mk, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.zero_apply, PiLp.toLp_apply]
        using this
    have hj' : ∑ i, w' i * (G j (p i) - G j (-p i)) = 0 := by
      rw [← hj]
      exact e.symm.sum_comp fun l => w l * (G j (q l) - G j (-q l))
    simp only [G, posHalf_neg, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hj'
    exact hj'
  obtain ⟨t, ht, ht₀, ht₁, hm⟩ := log_bundle_of_weights A hb p w' hw' hs' hreal
  have hdiam : ∀ i j, θ (p i) (p j) ≤ δ := fun i j => hB _ (hqB _) _ (hqB _)
  refine ⟨k, by omega, t, ht, ht₀, ht₁, p, hdiam, fun i j hij => ?_, hm⟩
  have h := hdiam i j
  rw [hij, neg_left, self] at h
  linarith

end ProjectiveCodes
