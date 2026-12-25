module

public import TopComb.TransformationGroups.CompactNonprincipalTube.ConicSets
public import TopComb.TransformationGroups.NonprincipalTube.Displacement

/-!
# A direction in which the distance to a conic set increases

Let `R : W → N` be a smooth retraction onto a compact subset of a Euclidean space
(`InvariantRetraction`), and let `Z` be a closed subset of `N` whose preimage `R⁻¹(Z)` is conic at
the points of `N`. For each point `x` of `N` near `Z` there is a tangent vector `DR(x) v` with
`|v| ≤ 1` whose angle with `x - y` is acute, with a uniform bound, for all points `y` of `Z` whose
distance from `x` is almost the least one (`exists_inner_ge`). In this direction the distance to `Z`
increases at a positive rate, uniformly near `x` (`exists_infDist_add_le`).

The proof is by contradiction: for a sequence of points without such vectors the blow-up of `Z` at
the scale of the distance is a cone with some apex `p`, and the vector which points away from `p`
has the required property.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopComb.NonprincipalTube
open scoped ContDiff RealInnerProductSpace

namespace TopComb.CompactNonprincipalTube

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : G →* (V ≃L[ℝ] V)} {N W Z : Set V} {R : V → V}

theorem _root_.TopComb.NonprincipalTube.InvariantRetraction.hasStrictFDerivAt
    (h : InvariantRetraction ρ N W R) {z : V} (hz : z ∈ W) :
    HasStrictFDerivAt R (fderiv ℝ R z) z :=
  (h.smooth.contDiffAt (h.isOpen.mem_nhds hz)).hasStrictFDerivAt_fderiv (by simp)

/-- **The direction of increase.** -/
theorem exists_inner_ge [FiniteDimensional ℝ V] {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (h : InvariantRetraction ρ N W R) (hZN : Z ⊆ N)
    (hc : ∀ t ∈ N, ConicAt U (W ∩ R ⁻¹' Z) t) :
    ∃ c > 0, ∃ ε > 0, ∃ r > 0, ∀ x ∈ N, 0 < infDist x Z → infDist x Z < r →
      ∃ v : V, ‖v‖ ≤ 1 ∧ ∀ y ∈ Z, ‖x - y‖ ≤ (1 + ε) * infDist x Z →
        c * infDist x Z ≤ ⟪fderiv ℝ R x v, x - y⟫ := by
  by_contra! hno
  have he : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  choose x hxN hx0 hxr hxv using fun n : ℕ => hno _ (he n) _ (he n) _ (he n)
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  -- the limit of the points
  obtain ⟨t, htN, ht⟩ := h.isCompact.ultrafilter_le_nhds (U.map x) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' hxN)
  have hxt : Tendsto x U (𝓝 t) := ht
  let l : ℕ → ℝ := fun n => (infDist (x n) Z)⁻¹
  have hl0 : ∀ n, 0 < l n := fun n => inv_pos.mpr (hx0 n)
  have hd0 : Tendsto (fun n => infDist (x n) Z) U (𝓝 0) :=
    squeeze_zero (fun n => (hx0 n).le) (fun n => (hxr n).le) hlim
  have hl : Tendsto l U atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hd0, Eventually.of_forall hx0⟩).inv_tendsto_nhdsGT_zero
  obtain ⟨p₀, hp₀⟩ := hc t htN x l hxt hl
  set Q := fderiv ℝ R t with hQ
  have hQs := h.hasStrictFDerivAt (h.subset htN)
  -- blow-ups of `Z` and of its preimage
  have hB1 : blowUp U Z x l ⊆ blowUp U (W ∩ R ⁻¹' Z) x l := by
    rintro w ⟨y, hy, hyw⟩
    refine ⟨y, hy.mono fun n hn => ⟨h.subset (hZN hn), ?_⟩, hyw⟩
    rwa [mem_preimage, h.fixed _ (hZN hn)]
  have hB2 : ∀ w ∈ blowUp U (W ∩ R ⁻¹' Z) x l, Q w ∈ blowUp U Z x l := by
    rintro w ⟨y, hy, hyw⟩
    refine ⟨R ∘ y, hy.mono fun n hn => hn.2, ?_⟩
    refine (tendsto_smul_sub_of_hasStrictFDerivAt hQs hxt hl hyw).congr fun n => ?_
    rw [Function.comp_apply, h.fixed _ (hxN n)]
  have hB3 : ∀ w ∈ blowUp U Z x l, Q w = w := by
    rintro w ⟨y, hy, hyw⟩
    refine tendsto_nhds_unique (tendsto_smul_sub_of_hasStrictFDerivAt hQs hxt hl hyw)
      (hyw.congr' ?_)
    filter_upwards [hy] with n hn
    rw [h.fixed _ (hZN hn), h.fixed _ (hxN n)]
  set p := Q p₀ with hp
  have hcone : ∀ w ∈ blowUp U Z x l, ∀ s : ℝ, 0 < s → p + s • (w - p) ∈ blowUp U Z x l := by
    intro w hw s hs
    have h1 := hB2 _ (hp₀ w (hB1 hw) s hs)
    rwa [map_add, map_smul, map_sub, hB3 w hw] at h1
  -- the points of the blow-up have norm at least `1`
  have hone : ∀ w ∈ blowUp U Z x l, 1 ≤ ‖w‖ := by
    rintro w ⟨y, hy, hyw⟩
    refine ge_of_tendsto hyw.norm ?_
    filter_upwards [hy] with n hn
    rw [norm_smul, Real.norm_of_nonneg (hl0 n).le, inv_mul_eq_div, one_le_div (hx0 n), norm_sub_rev,
      ← dist_eq_norm]
    exact infDist_le_dist_of_mem hn
  -- the vector that points away from the apex
  set v : V := -((1 + ‖p₀‖)⁻¹ • p₀) with hv
  have hp1 : 0 < 1 + ‖p₀‖ := by positivity
  have hv1 : ‖v‖ ≤ 1 := by
    rw [hv, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hp1.le, inv_mul_le_iff₀ hp1]
    linarith [norm_nonneg p₀]
  choose y hyZ hy1 hy2 using fun n => hxv n v hv1
  -- the limit of the points `y`
  have hb : ∀ n, ‖l n • (y n - x n)‖ ≤ 1 + 1 / ((n : ℝ) + 1) := fun n => by
    rw [norm_smul, Real.norm_of_nonneg (hl0 n).le, inv_mul_le_iff₀ (hx0 n), norm_sub_rev, mul_comm]
    exact hy1 n
  obtain ⟨w, -, hw⟩ := (isCompact_closedBall (0 : V) 2).ultrafilter_le_nhds
    (U.map fun n => l n • (y n - x n)) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      refine univ_mem' fun n => mem_closedBall_zero_iff.mpr ((hb n).trans ?_)
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_left n.cast_nonneg
      linarith)
  have hw' : Tendsto (fun n => l n • (y n - x n)) U (𝓝 w) := hw
  have hwB : w ∈ blowUp U Z x l := ⟨y, Eventually.of_forall hyZ, hw'⟩
  have hw1 : ‖w‖ ≤ 1 := by
    have h1 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) U (𝓝 (1 + 0)) := hlim.const_add 1
    rw [add_zero] at h1
    exact le_of_tendsto_of_tendsto' hw'.norm h1 hb
  have hw2 : ‖w‖ = 1 := hw1.antisymm (hone w hwB)
  -- the inner product of the apex and `w` is not positive
  have hQc : Tendsto (fun n => fderiv ℝ R (x n) v) U (𝓝 (Q v)) := by
    have h1 : ContinuousAt (fderiv ℝ R) t :=
      (h.smooth.continuousOn_fderiv_of_isOpen h.isOpen (by simp)).continuousAt
        (h.isOpen.mem_nhds (h.subset htN))
    exact ((ContinuousLinearMap.apply ℝ V v).continuous.tendsto _).comp (h1.tendsto.comp hxt)
  have hin : ⟪p, w⟫ ≤ 0 := by
    have h1 : 0 ≤ ⟪Q v, w⟫ := by
      have h2 := (hQc.inner hw').add hlim
      rw [add_zero] at h2
      refine ge_of_tendsto' h2 fun n => ?_
      have h3 := mul_le_mul_of_nonneg_left (hy2 n).le (hl0 n).le
      have h4 : l n * (1 / ((n : ℝ) + 1) * infDist (x n) Z) = 1 / ((n : ℝ) + 1) := by
        rw [mul_left_comm, inv_mul_cancel₀ (hx0 n).ne', mul_one]
      rw [h4] at h3
      rw [real_inner_smul_right, ← neg_sub (x n) (y n), inner_neg_right]
      linarith
    rw [hv, map_neg, map_smul, inner_neg_left, real_inner_smul_left] at h1
    have h2 := inv_pos.mpr hp1
    by_contra! h3
    nlinarith [mul_pos h2 h3]
  -- the nearest point of a cone
  set P := ‖p‖ ^ 2 with hP
  have hP0 : 0 ≤ P := sq_nonneg _
  set e : ℝ := (2 + P)⁻¹ with hedef
  have he0 : 0 < e := inv_pos.mpr (by positivity)
  have he1 : e * (2 + P) = 1 := inv_mul_cancel₀ (by positivity)
  have he2 : e < 1 := by nlinarith
  have h1 := pow_le_pow_left₀ zero_le_one
    (hone _ (hcone w hwB (1 - e) (sub_pos.mpr he2))) 2
  have h2 : p + (1 - e) • (w - p) = (1 - e) • w + e • p := by module
  rw [h2, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm, mul_pow, mul_pow, hw2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    ← hP] at h1
  nlinarith [mul_nonneg (mul_nonneg he0.le (sub_pos.mpr he2).le) (neg_nonneg.mpr hin),
    mul_pos he0 he0]

/-- **The distance increases.** Let `x` be a point and `u` a vector with `⟪u, x - y⟫ ≥ c d(x)` for
all points `y` of the compact set `Z` with `|x - y| ≤ (1 + ε) d(x)`, where `d` is the distance to
`Z`. Then `d(w + s u) ≥ d(w) + (c / 8) s` for the points `w` near `x` and small `s ≥ 0`, uniformly
relative to `d(x)`. -/
theorem exists_infDist_add_le (hZ : IsCompact Z) (hne : Z.Nonempty) {c ε q : ℝ} (hc : 0 < c)
    (hε : 0 < ε) (hq : 0 ≤ q) :
    ∃ η > 0, η ≤ 1 ∧ ∀ x u : V, ‖u‖ ≤ q → 0 < infDist x Z →
      (∀ y ∈ Z, ‖x - y‖ ≤ (1 + ε) * infDist x Z → c * infDist x Z ≤ ⟪u, x - y⟫) →
      ∀ w, ‖w - x‖ ≤ η * infDist x Z → ∀ s, 0 ≤ s → s ≤ η * infDist x Z →
        infDist w Z + c / 8 * s ≤ infDist (w + s • u) Z := by
  refine ⟨min 1 (min (ε / (2 + 2 * q)) (min (c / (2 * (q + 1))) (1 / (1 + c)))), by positivity,
    min_le_left _ _, ?_⟩
  set η := min 1 (min (ε / (2 + 2 * q)) (min (c / (2 * (q + 1))) (1 / (1 + c)))) with hη
  have h1 : η ≤ 1 := min_le_left _ _
  have h2 : η * (2 + 2 * q) ≤ ε := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h3 : η * (2 * (q + 1)) ≤ c := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : η * (1 + c) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h0 : 0 < η := by positivity
  clear_value η
  intro x u hu hx hxy w hw s hs hsη
  set D := infDist x Z with hD
  obtain ⟨y, hy, hyd⟩ := hZ.exists_infDist_eq_dist hne (w + s • u)
  rw [hyd, dist_eq_norm]
  have hwD : infDist w Z ≤ (1 + η) * D := by
    have h5 := infDist_le_infDist_add_dist (s := Z) (x := w) (y := x)
    rw [dist_eq_norm] at h5
    linarith
  have hsu : ‖s • u‖ ≤ η * D * q := by
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul hsη hu (norm_nonneg _) (by positivity)
  have hdist : ‖w + s • u - y‖ ≤ (1 + η) * D + η * D * q := by
    rw [← dist_eq_norm, ← hyd]
    have h5 := infDist_le_infDist_add_dist (s := Z) (x := w + s • u) (y := w)
    rw [dist_eq_norm, add_sub_cancel_left] at h5
    linarith
  have hxy' : ‖x - y‖ ≤ (1 + ε) * D := by
    have h5 : x - y = (w + s • u - y) - (w - x) - s • u := by abel
    have h6 : ‖x - y‖ ≤ ‖w + s • u - y‖ + ‖w - x‖ + ‖s • u‖ := by
      rw [h5]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    nlinarith
  have hin := hxy y hy hxy'
  have hin' : c / 2 * D ≤ ⟪u, w - y⟫ := by
    have h5 : ⟪u, w - y⟫ = ⟪u, x - y⟫ + ⟪u, w - x⟫ := by
      rw [← inner_add_right]
      congr 1
      abel
    have h6 := (abs_le.mp ((abs_real_inner_le_norm u (w - x)).trans
      (mul_le_mul hu hw (norm_nonneg _) hq))).1
    rw [h5]
    nlinarith
  have hd0 : 0 ≤ infDist w Z := infDist_nonneg
  have hwy : infDist w Z ≤ ‖w - y‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem hy
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h7 : ‖w + s • u - y‖ ^ 2 = ‖w - y‖ ^ 2 + 2 * (s * ⟪u, w - y⟫) + ‖s • u‖ ^ 2 := by
    rw [show w + s • u - y = (w - y) + s • u by abel, norm_add_sq_real, real_inner_smul_right,
      real_inner_comm]
  rw [h7]
  have h8 := pow_le_pow_left₀ hd0 hwy 2
  have h9 := mul_le_mul_of_nonneg_left hin' hs
  have h10 : s * infDist w Z ≤ s * (2 * D) := mul_le_mul_of_nonneg_left (by nlinarith) hs
  have h11 : c * s ≤ D := by nlinarith
  have h12 : c * s * (c * s) ≤ c * s * D := mul_le_mul_of_nonneg_left h11 (by positivity)
  nlinarith [sq_nonneg ‖s • u‖, mul_le_mul_of_nonneg_left h10 hc.le]

end TopComb.CompactNonprincipalTube
