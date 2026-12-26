module

public import TopComb.LengthSpaces.Geodesics
public import TopComb.LengthSpaces.Midpoints
public import TauCeti.Topology.MetricSpace.Length.Proper
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The theorem of Hopf, Rinow and Cohn-Vossen

For a locally compact length space `X` the following are equivalent: `X` is complete; `X` is proper,
that is, closed balls are compact; every geodesic `[0, a) → X` extends continuously to `[0, a]`; for
one point `p`, every shortest path `[0, a) → X` that starts at `p` extends continuously to `[0, a]`.
This is Theorem 2.5.28 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
Then any two points are joined by a shortest path (Theorem 2.5.23 there). Shortest paths and
geodesics are parametrized by arc length (`IsShortestOn`, `IsLocalGeodesicOn`).

## Main results

* `properSpace_of_shortest_extend`: the implication from the last condition to properness.
* `hopfRinow_cohnVossen`: the four conditions are equivalent.
* `isGeodesicSpace_of_completeSpace`: a complete locally compact length space is geodesic.
* `completeSpace_iff_properSpace`: completeness and properness agree.
-/

@[expose] public section

open Set Filter Metric TauCeti
open scoped Topology

namespace TopComb.LengthSpaces

/-! ### The theorem -/

section HopfRinow

variable {X : Type*} [MetricSpace X] [IsLengthSpace X]

/-- If a closed ball of radius `R` about `p` in a locally compact length space is compact, so is a
larger one. -/
private theorem exists_isCompact_closedBall_add [LocallyCompactSpace X] {p : X} {R : ℝ}
    (hR : 0 < R) (h : IsCompact (closedBall p R)) : ∃ ε > 0, IsCompact (closedBall p (R + ε)) := by
  obtain ⟨K, hK, hsub⟩ := exists_compact_superset h
  obtain ⟨δ, hδ, hδK⟩ := h.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨δ / 2, by positivity, hK.of_isClosed_subset isClosed_closedBall fun x hx => ?_⟩
  rw [mem_closedBall, dist_comm] at hx
  obtain ⟨z, hz, hz'⟩ := exists_dist_lt_dist_lt hR hδ (by linarith : dist p x < R + δ)
  refine interior_subset (hδK (mem_thickening_iff.2 ⟨z, ?_, by rwa [dist_comm]⟩))
  rw [mem_closedBall, dist_comm]
  exact hz.le

/-- If all closed balls of radius `r < R` about `p` are compact and shortest paths that start at `p`
extend, then every sequence in the open ball of radius `R` has a limit along every ultrafilter. -/
private theorem exists_tendsto_ultrafilter {p : X} {R : ℝ} (hR : 0 < R)
    (hc : ∀ r < R, IsCompact (closedBall p r))
    (h : ∀ (a : ℝ) (γ : ℝ → X), 0 < a → γ 0 = p → IsShortestOn γ (Ico 0 a) →
      ∃ y, Tendsto γ (𝓝[<] a) (𝓝 y))
    (𝒰 : Ultrafilter ℕ) (x : ℕ → X) (hx : ∀ n, dist p (x n) < R) :
    ∃ y, Tendsto x 𝒰 (𝓝 y) := by
  by_cases hr : ∃ r < R, ∀ᶠ n in (𝒰 : Filter ℕ), dist p (x n) ≤ r
  · -- The sequence stays in a compact ball.
    obtain ⟨r, hrR, hr⟩ := hr
    obtain ⟨y, -, hy⟩ := (hc r hrR).ultrafilter_le_nhds (𝒰.map x) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact hr.mono fun n hn => by rwa [mem_closedBall, dist_comm])
    exact ⟨y, hy⟩
  push Not at hr
  -- Join `p` with `x n` by shortest paths and take their limit along the ultrafilter.
  have hgeo (n : ℕ) : ∃ γ : ℝ → X, γ 0 = p ∧ γ (dist p (x n)) = x n ∧
      IsShortestOn γ (Icc 0 (dist p (x n))) := by
    obtain ⟨r, hr₁, hr₂⟩ := exists_between (hx n)
    obtain ⟨γ, hγ⟩ := exists_isGeodesicSegment_of_isCompact_closedBall (hc r hr₂) hr₁
    refine ⟨_, ?_, ?_, hγ.isShortestOn⟩
    · simpa using hγ.source
    · rcases eq_or_ne (dist p (x n)) 0 with h0 | h0
      · simp only [h0, div_zero, hγ.source]
        exact dist_eq_zero.1 h0
      · simpa only [div_self h0] using hγ.target
  choose g hg0 hg1 hg using hgeo
  have hlim (t : ℝ) : ∃ y, t ∈ Ico 0 R → Tendsto (fun n => g n t) 𝒰 (𝓝 y) := by
    by_cases ht : t ∈ Ico 0 R
    · obtain ⟨y, -, hy⟩ := (hc t ht.2).ultrafilter_le_nhds (𝒰.map fun n => g n t) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        refine (hr t ht.2).mono fun n hn => ?_
        have := hg n 0 ⟨le_rfl, dist_nonneg⟩ t ⟨ht.1, hn.le⟩
        rw [mem_closedBall, dist_comm, ← hg0 n, this, zero_sub, abs_neg,
          abs_of_nonneg ht.1])
      exact ⟨y, fun _ => hy⟩
    · exact ⟨p, fun h' => (ht h').elim⟩
  choose γ hγ using hlim
  have hγs : IsShortestOn γ (Ico 0 R) := by
    intro u hu v hv
    refine tendsto_nhds_unique ((hγ u hu).dist (hγ v hv)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr u hu.2, hr v hv.2] with n h1 h2
    exact (hg n u ⟨hu.1, h1.le⟩ v ⟨hv.1, h2.le⟩).symm
  have hγ0 : γ 0 = p := by
    refine tendsto_nhds_unique (hγ 0 ⟨le_rfl, hR⟩) ?_
    simp only [hg0]
    exact tendsto_const_nhds
  obtain ⟨y, hy⟩ := h R γ hR hγ0 hγs
  refine ⟨y, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  -- Choose `t < R` close to `R`; then `x n`, `g n t`, `γ t` and `y` are close to each other.
  have hev : ∀ᶠ t in 𝓝[<] R, dist (γ t) y < ε / 3 ∧ t ∈ Ico 0 R ∧ R - ε / 3 < t :=
    (Metric.tendsto_nhds.1 hy (ε / 3) (by positivity)).and
      ((eventually_mem_set.2 (Ico_mem_nhdsLT hR)).and
        (eventually_mem_set.2 (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith)))))
  obtain ⟨t, h1, ht, h2⟩ := hev.exists
  filter_upwards [hr t ht.2, Metric.tendsto_nhds.1 (hγ t ht) (ε / 3) (by positivity)] with n h3 h4
  have h5 := hg n (dist p (x n)) ⟨dist_nonneg, le_rfl⟩ t ⟨ht.1, h3.le⟩
  rw [hg1, abs_of_pos (sub_pos.2 h3)] at h5
  linarith [dist_triangle4 (x n) (g n t) (γ t) y, hx n]

/-- **Properness from the extension of shortest paths** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Theorem 2.5.28, (iv) ⇒ (ii)). Let `X` be a locally compact length space
with a point `p` such that every shortest path `[0, a) → X`, parametrized by arc length, that starts
at `p` has a limit at `a`. Then closed balls in `X` are compact. -/
theorem properSpace_of_shortest_extend [LocallyCompactSpace X] (p : X)
    (h : ∀ (a : ℝ) (γ : ℝ → X), 0 < a → γ 0 = p → IsShortestOn γ (Ico 0 a) →
      ∃ y, Tendsto γ (𝓝[<] a) (𝓝 y)) : ProperSpace X := by
  have hmono {r r' : ℝ} (hr : r ≤ r') (h' : IsCompact (closedBall p r')) :
      IsCompact (closedBall p r) :=
    h'.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hr)
  suffices hall : ∀ r, IsCompact (closedBall p r) from
    ProperSpace.of_isCompact_closedBall_of_le 0 fun x r _ =>
      (hall (r + dist x p)).of_isClosed_subset isClosed_closedBall
        (closedBall_subset_closedBall' le_rfl)
  by_contra! hnot
  obtain ⟨r₁, hr₁⟩ := hnot
  let S := {r : ℝ | IsCompact (closedBall p r)}
  have hbdd : BddAbove S := ⟨r₁, fun r hr => le_of_not_ge fun hle => hr₁ (hmono hle hr)⟩
  obtain ⟨K, hK, hKp⟩ := exists_compact_mem_nhds p
  obtain ⟨r₀, hr₀, hr₀K⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hKp
  have hr₀S : r₀ ∈ S := hK.of_isClosed_subset isClosed_closedBall hr₀K
  set R := sSup S
  have hR : 0 < R := hr₀.trans_le (le_csSup hbdd hr₀S)
  have hc (r : ℝ) (hr : r < R) : IsCompact (closedBall p r) := by
    obtain ⟨r', hr', hlt⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀S⟩ hr
    exact hmono hlt.le hr'
  have hcR : IsCompact (closedBall p R) := by
    refine isCompact_iff_isSeqCompact.2 fun x hx => ?_
    -- Move the points slightly into the open ball.
    have hx' (n : ℕ) : ∃ z, dist p z < R ∧ dist z (x n) < 1 / ((n : ℝ) + 1) := by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine exists_dist_lt_dist_lt hR h1 ?_
      have := hx n
      rw [mem_closedBall, dist_comm] at this
      linarith
    choose z hz hzx using hx'
    let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
    have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
    obtain ⟨y, hy⟩ := exists_tendsto_ultrafilter hR hc h 𝒰 z hz
    have hxy : Tendsto x 𝒰 (𝓝 y) := by
      refine (tendsto_iff_of_dist ?_).1 hy
      exact (squeeze_zero (fun _ => dist_nonneg) (fun n => (hzx n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat).mono_left h𝒰
    refine ⟨y, isClosed_closedBall.mem_of_tendsto hxy (Eventually.of_forall hx), ?_⟩
    have : MapClusterPt y atTop x :=
      (hxy.mapClusterPt).mono h𝒰
    exact this.tendsto_subseq
  obtain ⟨ε, hε, hεc⟩ := exists_isCompact_closedBall_add hR hcR
  exact absurd (le_csSup hbdd (show R + ε ∈ S from hεc)) (by linarith)

/-- In a complete space every geodesic `[0, a) → X`, parametrized by arc length, has a limit at `a`.
Local compactness is not needed. -/
theorem IsLocalGeodesicOn.exists_tendsto {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] {a : ℝ}
    (ha : 0 < a) {γ : ℝ → X} (hγ : IsLocalGeodesicOn γ (Ico 0 a)) :
    ∃ y, Tendsto γ (𝓝[<] a) (𝓝 y) :=
  exists_tendsto_of_dist_le ha fun _ hu _ hv => hγ.dist_le ordConnected_Ico hu hv

/-- **A complete locally compact length space is proper** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Proposition 2.5.22). -/
theorem properSpace_of_completeSpace [LocallyCompactSpace X] [CompleteSpace X] : ProperSpace X := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p⟩⟩
  · exact ⟨fun x => hX.elim x⟩
  · exact properSpace_of_shortest_extend p fun a γ ha _ hγ => hγ.isLocalGeodesicOn.exists_tendsto ha

/-- **Shortest paths in complete locally compact length spaces** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Theorem 2.5.23). -/
theorem isGeodesicSpace_of_completeSpace [LocallyCompactSpace X] [CompleteSpace X] :
    IsGeodesicSpace X :=
  have := properSpace_of_completeSpace (X := X)
  isGeodesicSpace_of_properSpace

/-- **The theorem of Hopf, Rinow and Cohn-Vossen** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 2.5.28). For a nonempty locally compact length space the following
are equivalent.
1. `X` is complete.
2. Closed balls in `X` are compact.
3. Every geodesic `[0, a) → X` extends to a continuous curve on `[0, a]`.
4. There is a point `p` such that every shortest path `[0, a) → X` that starts at `p` extends to a
   continuous curve on `[0, a]`.

Geodesics and shortest paths are parametrized by arc length, and the extension is stated as the
existence of the limit at `a`. -/
theorem hopfRinow_cohnVossen [LocallyCompactSpace X] [Nonempty X] :
    List.TFAE [CompleteSpace X, ProperSpace X,
      ∀ (a : ℝ) (γ : ℝ → X), 0 < a → IsLocalGeodesicOn γ (Ico 0 a) →
        ∃ y, Tendsto γ (𝓝[<] a) (𝓝 y),
      ∃ p : X, ∀ (a : ℝ) (γ : ℝ → X), 0 < a → γ 0 = p → IsShortestOn γ (Ico 0 a) →
        ∃ y, Tendsto γ (𝓝[<] a) (𝓝 y)] := by
  tfae_have 2 → 1 := fun _ => inferInstance
  tfae_have 1 → 3 := fun _ a γ ha hγ => hγ.exists_tendsto ha
  tfae_have 3 → 4 := fun h => ⟨Classical.arbitrary X, fun a γ ha _ hγ =>
    h a γ ha hγ.isLocalGeodesicOn⟩
  tfae_have 4 → 2 := fun ⟨p, hp⟩ => properSpace_of_shortest_extend p hp
  tfae_finish

/-- A locally compact length space is complete if and only if it is proper. -/
theorem completeSpace_iff_properSpace [LocallyCompactSpace X] : CompleteSpace X ↔ ProperSpace X :=
  ⟨fun _ => properSpace_of_completeSpace, fun _ => inferInstance⟩

end HopfRinow

end TopComb.LengthSpaces
