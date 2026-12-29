module

public import TopComb.Connectivity.FullSkeleton
public import TopComb.Hom.InfiniteNeighborhood
public import TopComb.Rips.OpenSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex

/-!
# Connectivity of the Čech complexes of spheres

H. Adams, E. Jauhari, S. Mallick, *Homotopy connectivity of Čech complexes of spheres*,
Discrete Comput. Geom. 76 (2026), 1742–1762, arXiv:2502.00122. The Čech complex `Č(Sⁿ; r)`
(`TopComb.Rips.cechSphere n r`) is the nerve of all open balls of radius `r` in the sphere with the
geodesic metric (`TopComb.Rips.GeoSphere n`). The covering radius `TopComb.Rips.coveringRadius` and
the covering number `TopComb.Rips.closedCovering` are defined with closed balls in
`TopComb.Rips.OpenSphere`.

* `TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq`: **Theorem 1.1**: if
  `conn Č(Sⁿ; π - δ) = k - 1`, then `cov(2k + 2) ≤ δ ≤ 2 cov(k + 1)`. The second inequality is
  strict, and the first one holds with `cov(k + 2)` in place of `cov(2k + 2)`
  (`TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq_sharper`).
* `TopComb.Rips.conn_cechSphere_bounds`: **Corollary 1.2**, the bounds
  `½ C(δ) - 2 ≤ conn Č(Sⁿ; π - δ) ≤ C(δ/2) - 2` for the covering number `C`; the proof gives
  `C(δ) - 3 ≤ conn Č(Sⁿ; π - δ) ≤ C(δ/2) - 3` (`TopComb.Rips.conn_cechSphere_sharper_bounds`).
* `TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv_cechSphere`: **Corollary 1.3**: the
  homotopy type of `Č(Sⁿ; r)` changes infinitely many times as `r` varies over `(0, π)`, in fact
  over `(π - ε, π)` for every `ε > 0`.
* `TopComb.Rips.neighborhoodPre_geoBorsukGraph`: the neighbourhood complex of the Borsuk graph
  `Bor(Sⁿ; δ)` is `Č(Sⁿ; π - δ)`.

**The lower bound.** If `m` closed balls of radius `δ` do not cover `Sⁿ`, any `m` open balls of
radius `π - δ` have a common point, so every set of at most `m` points is a face of
`Č(Sⁿ; π - δ)`. The complex then has the same `(m - 1)`-skeleton as the full simplex on its
vertices, and is `(m - 2)`-connected (`TopComb.isConnBelow_of_forall_card_le`). The paper uses the
conicity theorem of J. A. Barmak for finite dense subsets of the sphere, which gives this for
`m = 2k + 2` with `k` in place of `2k`.

**The upper bound.** A cover of `Sⁿ` by `m` closed balls of radius `δ/2` is a coloring of the
Borsuk graph `Bor(Sⁿ; δ)` with `m` colors. By Lovász's bound for infinite graphs
(`TopComb.add_two_le_chromaticNumber_of_isConnBelow`) its neighbourhood complex is not
`(m - 2)`-connected.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace AbstractSimplicialComplex PreAbstractSimplicialComplex Metric
open scoped ContinuousMap

namespace TopComb

open Nerve

namespace Rips

variable {n : ℕ}

/-- The Čech complex `Č(Sⁿ; r)`: the nerve of all open balls of radius `r > 0` in the sphere `Sⁿ`
with the geodesic metric. -/
def cechSphere (n : ℕ) (r : ℝ) (hr : 0 < r) : AbstractSimplicialComplex (GeoSphere n) :=
  AbstractSimplicialComplex.nerve (fun x : GeoSphere n => ball x r) fun _ => nonempty_ball.2 hr

theorem mem_cechSphere {r : ℝ} {hr : 0 < r} {σ : Finset (GeoSphere n)} :
    σ ∈ cechSphere n r hr ↔ σ.Nonempty ∧ ∃ z, ∀ x ∈ σ, dist z x < r := by
  refine and_congr_right fun _ => ?_
  simp only [Set.Nonempty, mem_iInter, mem_ball]

/-- The Borsuk graph `Bor(Sⁿ; δ)` with the open convention: two points of the sphere are adjacent if
their geodesic distance is greater than `δ ≥ 0`. -/
def geoBorsukGraph (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) : SimpleGraph (GeoSphere n) where
  Adj x y := δ < dist x y
  symm := ⟨fun x y h => by rwa [dist_comm]⟩
  loopless := ⟨fun x h => by rw [dist_self] at h; exact h.not_ge hδ⟩

/-- **The neighbourhood complex of the Borsuk graph** `Bor(Sⁿ; δ)` is the Čech complex
`Č(Sⁿ; π - δ)`: a point at distance more than `δ` from the points of a set is antipodal to a point
at distance less than `π - δ` from them. -/
theorem neighborhoodPre_geoBorsukGraph {δ : ℝ} (hδ : 0 ≤ δ) (hδπ : δ < Real.pi) :
    neighborhoodPre (geoBorsukGraph n δ hδ) =
      (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).toPreAbstractSimplicialComplex := by
  ext σ
  refine mem_neighborhoodPre.trans (Iff.trans ?_ mem_cechSphere.symm)
  refine and_congr_right fun _ => ⟨fun ⟨w, hw⟩ => ⟨-w, fun x hx => ?_⟩,
    fun ⟨z, hz⟩ => ⟨-z, fun x hx => ?_⟩⟩
  · have h : δ < dist x w := hw x hx
    rw [GeoSphere.dist_neg_left, dist_comm]
    linarith
  · have h := hz x hx
    change δ < dist x (-z)
    rw [GeoSphere.dist_neg_right, dist_comm]
    linarith

/-! ### The lower bound -/

/-- If `m + 1` closed balls of radius `δ` do not cover `Sⁿ`, then `Č(Sⁿ; π - δ)` is
`(m - 1)`-connected. -/
theorem isConnBelow_cechSphere {m : ℕ} {δ : ℝ} (hδπ : δ < Real.pi)
    (h : ¬ ∃ f : Fin (m + 1) → GeoSphere n, IsClosedCover dist δ f) :
    IsConnBelow m (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization := by
  refine isConnBelow_of_forall_card_le _ fun σ hσ hc => mem_cechSphere.2 ⟨hσ, ?_⟩
  obtain ⟨x₀, -⟩ := hσ
  -- the points of `σ` in a list of `m + 1` points
  obtain ⟨f, hf⟩ : ∃ f : Fin (m + 1) → GeoSphere n, ∀ x ∈ σ, ∃ i, f i = x := by
    refine ⟨fun i => if hi : i.1 < σ.card then (σ.equivFin.symm ⟨i.1, hi⟩).1 else x₀,
      fun x hx => ⟨⟨(σ.equivFin ⟨x, hx⟩).1, (σ.equivFin ⟨x, hx⟩).2.trans_le hc⟩, ?_⟩⟩
    simp
  obtain ⟨z, hz⟩ := exists_mem_ball_of_not_cover h f
  refine ⟨z, fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := hf x hx
  exact mem_ball.1 (hz i)

/-- If `0 < δ < π` and `δ < cov(m + 1)`, then `conn Č(Sⁿ; π - δ) ≥ m - 1`. -/
theorem sub_one_le_conn_cechSphere {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (h : δ < coveringRadius (X := GeoSphere n) dist (m + 1)) :
    (((m : ℤ) - 1 : ℤ) : WithTop ℤ) ≤
      conn (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization :=
  le_conn_iff.mpr (connGE_sub_one_iff.2 (isConnBelow_cechSphere hδπ fun hc =>
    not_le.2 h ((exists_cover_iff_coveringRadius_le (by omega) hδ.le).1 hc)))

/-- **The lower bound** (arXiv:2502.00122, Proposition 4.1): if `0 < δ < cov(2k + 2)`, then
`conn Č(Sⁿ; π - δ) ≥ k`. The bound here is `2k`. -/
theorem le_conn_cechSphere {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (h : δ < coveringRadius (X := GeoSphere n) dist (2 * k + 2)) :
    ((2 * k : ℤ) : WithTop ℤ) ≤ conn (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization := by
  refine le_trans (WithTop.coe_le_coe.mpr ?_) (sub_one_le_conn_cechSphere (m := 2 * k + 1) hδ hδπ h)
  push_cast
  omega

/-! ### The upper bound -/

/-- A cover of the sphere by `m` closed balls of radius `δ / 2` gives a coloring of the Borsuk graph
`Bor(Sⁿ; δ)` with `m` colors. -/
theorem colorable_geoBorsukGraph {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {f : Fin m → GeoSphere n}
    (hf : IsClosedCover dist (δ / 2) f) : (geoBorsukGraph n δ hδ).Colorable m := by
  choose c hc using hf
  refine ⟨SimpleGraph.Coloring.mk c fun {x y} hxy h => ?_⟩
  have h1 : δ < dist x y := hxy
  have h2 := hc x
  have h3 := hc y
  rw [← h, dist_comm] at h3
  linarith [dist_triangle x (f (c x)) y]

/-- **Lovász's bound for the Čech complexes of spheres**: if `Č(Sⁿ; π - δ)` is
`(m - 1)`-connected, the Borsuk graph `Bor(Sⁿ; δ)` has chromatic number at least `m + 2`. -/
theorem add_two_le_chromaticNumber_geoBorsukGraph {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδπ : δ < Real.pi)
    (h : IsConnBelow m (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization) :
    ((m + 2 : ℕ) : ℕ∞) ≤ (geoBorsukGraph n δ hδ).chromaticNumber := by
  refine add_two_le_chromaticNumber_of_isConnBelow _ ?_
  rw [neighborhoodPre_geoBorsukGraph hδ hδπ]
  exact (IsConnBelow.homeomorph_iff (realizationHomeomorph _) m).1 h

theorem nonempty_realization_cechSphere {r : ℝ} (hr : 0 < r) :
    Nonempty (cechSphere n r hr).Realization :=
  ⟨AbstractSimplicialComplex.vertex _ (Classical.arbitrary _)⟩

/-- If `m` closed balls of radius `δ / 2` cover the sphere, then `Č(Sⁿ; π - δ)` is not
`(m - 2)`-connected. -/
theorem conn_cechSphere_lt_of_cover {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    {f : Fin m → GeoSphere n} (hf : IsClosedCover dist (δ / 2) f) :
    conn (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization <
      (((m : ℤ) - 2 : ℤ) : WithTop ℤ) := by
  refine conn_lt_iff.mpr fun h => ?_
  have hcol := (colorable_geoBorsukGraph hδ.le hf).chromaticNumber_le
  obtain ⟨j, hj⟩ : ∃ j : ℕ, m ≤ j + 1 ∧
      IsConnBelow j (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization := by
    rcases m with _ | m
    · exact ⟨0, by omega, (isConnBelow_zero _).2 (nonempty_realization_cechSphere _)⟩
    · exact ⟨m, le_rfl, connGE_sub_one_iff.1 (h.mono (by push_cast; omega))⟩
  have h2 := (add_two_le_chromaticNumber_geoBorsukGraph hδ.le hδπ hj.2).trans hcol
  have h3 : j + 2 ≤ m := by exact_mod_cast h2
  omega

/-- **The upper bound** (arXiv:2502.00122, Proposition 5.2): if `0 < δ < π` and `δ ≥ 2 cov(k + 1)`,
then `conn Č(Sⁿ; π - δ) ≤ k - 2`. -/
theorem conn_cechSphere_le {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (h : 2 * coveringRadius (X := GeoSphere n) dist (k + 1) ≤ δ) :
    conn (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization ≤
      (((k : ℤ) - 2 : ℤ) : WithTop ℤ) := by
  obtain ⟨f, hf⟩ := (exists_cover_iff_coveringRadius_le (n := n) (k := k + 1) (by omega)
    (half_pos hδ).le).2 (by linarith)
  have h1 := conn_cechSphere_lt_of_cover hδ hδπ hf
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 h1.ne_top
  rw [← hc, WithTop.coe_lt_coe] at h1
  rw [← hc, WithTop.coe_le_coe]
  push_cast at h1
  omega

/-! ### Theorem 1.1 and its corollaries -/

/-- The bounds of Theorem 1.1 of arXiv:2502.00122 in the form that the proof here gives: for
`0 < δ < π`, if `conn Č(Sⁿ; π - δ) = k - 1`, then `cov(k + 2) ≤ δ < 2 cov(k + 1)`. -/
theorem coveringRadius_le_of_conn_cechSphere_eq_sharper {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi)
    (h : conn (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization =
      (((k : ℤ) - 1 : ℤ) : WithTop ℤ)) :
    coveringRadius (X := GeoSphere n) dist (k + 2) ≤ δ ∧
      δ < 2 * coveringRadius (X := GeoSphere n) dist (k + 1) := by
  constructor
  · by_contra hc
    have h1 := sub_one_le_conn_cechSphere (m := k + 1) hδ hδπ (not_le.1 hc)
    rw [h, WithTop.coe_le_coe] at h1
    push_cast at h1
    omega
  · by_contra hc
    have h1 := conn_cechSphere_le hδ hδπ (not_lt.1 hc)
    rw [h, WithTop.coe_le_coe] at h1
    omega

/-- **Theorem 1.1 of arXiv:2502.00122.** For `0 < δ < π`: if `conn Č(Sⁿ; π - δ) = k - 1`, then
`cov(2k + 2) ≤ δ ≤ 2 cov(k + 1)`, where `cov(k)` is the least radius for which `k` closed balls
cover `Sⁿ`. -/
theorem coveringRadius_le_of_conn_cechSphere_eq {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (h : conn (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization =
      (((k : ℤ) - 1 : ℤ) : WithTop ℤ)) :
    coveringRadius (X := GeoSphere n) dist (2 * k + 2) ≤ δ ∧
      δ ≤ 2 * coveringRadius (X := GeoSphere n) dist (k + 1) := by
  refine ⟨?_, (coveringRadius_le_of_conn_cechSphere_eq_sharper hδ hδπ h).2.le⟩
  by_contra hc
  have h1 := le_conn_cechSphere hδ hδπ (not_le.1 hc)
  rw [h, WithTop.coe_le_coe] at h1
  omega

/-- Finitely many closed balls of radius `δ > 0` cover the sphere, with the covering number as the
least number of balls. -/
theorem exists_cover_closedCovering {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Fin (closedCovering (X := GeoSphere n) dist δ) → GeoSphere n, IsClosedCover dist δ f := by
  refine Nat.sInf_mem (s := {k | ∃ f : Fin k → GeoSphere n, IsClosedCover dist δ f}) ?_
  obtain ⟨T, hT⟩ := finite_net n hδ
  refine ⟨T.card, fun i => GeoSphere.ofSphere (T.equivFin.symm i).1, fun x => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hT x.toSphere
  refine ⟨T.equivFin ⟨y, hy⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  rw [dist_comm]
  exact hyx.le

theorem closedCovering_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < closedCovering (X := GeoSphere n) dist δ := by
  obtain ⟨f, hf⟩ := exists_cover_closedCovering (n := n) hδ
  exact (hf (Classical.arbitrary _)).choose.pos

/-- The bounds of Corollary 1.2 of arXiv:2502.00122 in the form that the proof here gives: for
`0 < δ < π` the connectivity of `Č(Sⁿ; π - δ)` is an integer `c` with
`C(δ) - 3 ≤ c ≤ C(δ/2) - 3`. -/
theorem conn_cechSphere_sharper_bounds {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ c : ℤ, conn (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization = c ∧ -1 ≤ c ∧
      (closedCovering (X := GeoSphere n) dist δ : ℤ) - 3 ≤ c ∧
      c ≤ (closedCovering (X := GeoSphere n) dist (δ / 2) : ℤ) - 3 := by
  obtain ⟨g, hg⟩ := exists_cover_closedCovering (n := n) (half_pos hδ)
  have hup := conn_cechSphere_lt_of_cover hδ hδπ hg
  have hlow : (((-1 : ℤ)) : WithTop ℤ) ≤
      conn (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization :=
    le_conn_iff.mpr (connGE_neg_one_iff.2 (nonempty_realization_cechSphere (sub_pos.2 hδπ)))
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hup.ne_top
  rw [← hc, WithTop.coe_lt_coe] at hup
  rw [← hc, WithTop.coe_le_coe] at hlow
  refine ⟨c, hc.symm, hlow, ?_, by omega⟩
  by_contra hlt
  obtain ⟨m, hm⟩ : ∃ m : ℕ, closedCovering (X := GeoSphere n) dist δ = m + 2 :=
    ⟨closedCovering (X := GeoSphere n) dist δ - 2, by omega⟩
  have h1 := le_conn_iff.mpr (connGE_sub_one_iff.2 (isConnBelow_cechSphere (n := n) (m := m) hδπ
    fun ⟨f, hf⟩ => by have := closedCovering_le hf; omega))
  rw [← hc, WithTop.coe_le_coe] at h1
  omega

/-- **Corollary 1.2 of arXiv:2502.00122.** For `0 < δ < π` the connectivity of `Č(Sⁿ; π - δ)` is an
integer `c` with `½ C(δ) - 2 ≤ c ≤ C(δ/2) - 2`, where `C(r)` is the least number of closed balls of
radius `r` that cover `Sⁿ`. -/
theorem conn_cechSphere_bounds {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ c : ℤ, conn (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization = c ∧
      (closedCovering (X := GeoSphere n) dist δ : ℝ) / 2 - 2 ≤ c ∧
      c ≤ (closedCovering (X := GeoSphere n) dist (δ / 2) : ℤ) - 2 := by
  obtain ⟨c, hc, h0, h1, h2⟩ := conn_cechSphere_sharper_bounds (n := n) hδ hδπ
  refine ⟨c, hc, ?_, by omega⟩
  have h : (closedCovering (X := GeoSphere n) dist δ : ℤ) ≤ 2 * c + 4 := by omega
  have h' : (closedCovering (X := GeoSphere n) dist δ : ℝ) ≤ 2 * c + 4 := by exact_mod_cast h
  linarith

private theorem conn_eq_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : conn X = conn Y := by
  refine WithTop.eq_of_forall_coe_le_iff fun k => ?_
  rw [le_conn_iff, le_conn_iff, connGE_congr e]

/-- For `n ≥ 1` and `0 < δ < π` there is `0 < δ' < δ` such that `Č(Sⁿ; π - δ')` has larger
connectivity than `Č(Sⁿ; π - δ)`. -/
theorem exists_conn_lt_conn_cechSphere (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ δ' : ℝ, ∃ h : δ' < δ, 0 < δ' ∧
      conn (cechSphere n (Real.pi - δ) (sub_pos.2 hδπ)).Realization <
        conn (cechSphere n (Real.pi - δ') (sub_pos.2 (h.trans hδπ))).Realization := by
  obtain ⟨g, hg⟩ := exists_cover_closedCovering (n := n) (half_pos hδ)
  set k := closedCovering (X := GeoSphere n) dist (δ / 2)
  obtain ⟨δ₁, hδ₁, hcov⟩ := exists_pos_not_cover hn (k + 1)
  have hlt : min δ₁ (δ / 2) < δ := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨min δ₁ (δ / 2), hlt, lt_min hδ₁ (half_pos hδ), ?_⟩
  refine (conn_cechSphere_lt_of_cover hδ hδπ hg).trans_le (le_trans ?_
    (le_conn_iff.mpr (connGE_sub_one_iff.2 (isConnBelow_cechSphere (m := k) (hlt.trans hδπ) ?_))))
  · exact WithTop.coe_le_coe.mpr (by omega)
  · rintro ⟨f, hf⟩
    obtain ⟨z, hz⟩ := hcov fun i => (f i).toSphere
    obtain ⟨i, hi⟩ := hf (GeoSphere.ofSphere z)
    exact absurd (hi.trans (min_le_left _ _)) (not_le.2 (hz i))

/-- **Corollary 1.3 of arXiv:2502.00122.** For `n ≥ 1` and `ε > 0` there are infinitely many scales
in the interval `(π - ε, π)` such that the complexes `Č(Sⁿ; r)` at these scales are pairwise not
homotopy equivalent; so the homotopy type of `Č(Sⁿ; r)` changes infinitely many times as `r` varies
over `(0, π)`. -/
theorem exists_infinite_pairwise_not_homotopyEquiv_cechSphere (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Set (Ioo (0 : ℝ) Real.pi), s.Infinite ∧ (∀ r ∈ s, Real.pi - ε < r) ∧
      s.Pairwise fun r r' => IsEmpty ((cechSphere n r r.2.1).Realization ≃ₕ
        (cechSphere n r' r'.2.1).Realization) := by
  -- the scales `π - δ` for a decreasing sequence of `δ` with increasing connectivity
  let T := {δ : ℝ // 0 < δ ∧ δ < Real.pi ∧ δ < ε}
  let C : T → WithTop ℤ := fun δ =>
    conn (cechSphere n (Real.pi - δ) (sub_pos.2 δ.2.2.1)).Realization
  have hstep (δ : T) : ∃ δ' : T, C δ < C δ' := by
    obtain ⟨δ', h, h0, hlt⟩ := exists_conn_lt_conn_cechSphere hn δ.2.1 δ.2.2.1
    exact ⟨⟨δ', h0, h.trans δ.2.2.1, h.trans δ.2.2.2⟩, hlt⟩
  have : Nonempty T := ⟨⟨min Real.pi ε / 2, by positivity,
    by linarith [min_le_left Real.pi ε, Real.pi_pos], by linarith [min_le_right Real.pi ε]⟩⟩
  choose next hnext using hstep
  let a : ℕ → T := fun j => next^[j] (Classical.arbitrary T)
  have ha : StrictMono (C ∘ a) := strictMono_nat_of_lt_succ fun j => by
    simp only [Function.comp, a, Function.iterate_succ_apply']
    exact hnext _
  let R : T → Ioo (0 : ℝ) Real.pi := fun δ =>
    ⟨Real.pi - δ, by linarith [δ.2.2.1], by linarith [δ.2.1]⟩
  have hR : Function.Injective R := fun x y h => Subtype.ext (by
    have := congrArg Subtype.val h
    simp only [R] at this
    linarith)
  refine ⟨range (R ∘ a), infinite_range_of_injective (hR.comp ha.injective.of_comp), ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    change Real.pi - ε < Real.pi - (a j : ℝ)
    linarith [(a j).2.2.2]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    refine ⟨fun e => hij ?_⟩
    have hCe : C (a i) = C (a j) := conn_eq_of_homotopyEquiv e
    exact congrArg (R ∘ a) (ha.injective hCe)

end Rips

end TopComb
