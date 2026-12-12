module

public import TopComb.MetricThickening.Support
public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Index.OddSphereMap

@[expose] public section

/-!
# Projective covers and metric thickenings

Theorem 3 of arXiv:2106.14677: a cover of projective space by `n` open balls of
radius `ε` gives an odd map from the sphere thickening at scale `π - 2ε` to
`S^(n-1)`. Closed support tests provide continuous odd coordinates.
-/

noncomputable section

open Set Topology

namespace TopComb.Rips

open MetricThickening Examples

/-- A strict projective cover bounds the index of the sphere metric thickening,
as in Theorem 3 of arXiv:2106.14677. Negative thickening scales give the empty space. -/
theorem thickening_oddSphereMap_of_cover {d n : ℕ} {ε : ℝ} (_hε : 0 < ε)
    (x : Fin n → RP d) (hx : ∀ y, ∃ j, pdist y (x j) < ε) :
    OddSphereMap (MetricThickening.map (δ := Real.pi - 2 * ε)
      (fun z : GeoSphere d => -z) (fun a b => (GeoSphere.dist_neg_neg a b).le)) n := by
  classical
  cases n with
  | zero =>
    obtain ⟨y⟩ := (inferInstance : Nonempty (GeoSphere d))
    obtain ⟨j, _⟩ := hx (projection d y.toSphere)
    exact Fin.elim0 j
  | succ n =>
    let τ : C(MetricThickening (GeoSphere d) (Real.pi - 2 * ε),
        MetricThickening (GeoSphere d) (Real.pi - 2 * ε)) :=
      ⟨MetricThickening.map (fun z => -z) (fun a b => (GeoSphere.dist_neg_neg a b).le),
        MetricThickening.continuous_map _ _⟩
    have hi : Function.Involutive τ := MetricThickening.involutive_map _
      (fun a b => (GeoSphere.dist_neg_neg a b).le) neg_neg
    let c (j : Fin (n + 1)) : GeoSphere d := GeoSphere.ofSphere (rep (x j))
    let T (j : Fin (n + 1)) :=
      {μ : MetricThickening (GeoSphere d) (Real.pi - 2 * ε) |
        ∀ y ∈ μ.weights.support, ε ≤ dist y (c j)}
    apply indexLE_of_closed_tests τ hi T
    · exact fun j => MetricThickening.isClosed_support_avoid_ball (c j) ε
    · intro μ
      have near_excludes (ν : MetricThickening (GeoSphere d) (Real.pi - 2 * ε))
          (j : Fin (n + 1)) {y : GeoSphere d} (hy : y ∈ ν.weights.support)
          (hyc : dist y (c j) < ε) : ν ∉ T j ∧ τ ν ∈ T j := by
        refine ⟨fun h => (not_le_of_gt hyc) (h y hy), ?_⟩
        intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
        have hdiam := ν.dist_le z hz y hy
        have htri := dist_triangle z y (c j)
        rw [GeoSphere.dist_neg_left]
        linarith
      obtain ⟨y, hy⟩ := μ.support_nonempty
      obtain ⟨j, hj⟩ := hx (projection d y.toSphere)
      have hnear : dist y (c j) < ε ∨ dist y (-(c j)) < ε := by
        rw [← rep_proj (x j), pdist_proj] at hj
        exact min_lt_iff.mp hj
      refine ⟨j, ?_⟩
      rcases hnear with hp | hm
      · exact Or.inr (near_excludes μ j hy hp).symm
      · have hny : -y ∈ (τ μ).weights.support := by
          change -y ∈ (μ.weights.mapDomain (fun z : GeoSphere d => -z)).support
          rw [Finsupp.mapDomain_support_of_injective neg_injective]
          exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
        have hn : dist (-y) (c j) < ε := by
          rw [GeoSphere.dist_neg_left, GeoSphere.dist_neg_right] at *
          exact hm
        obtain ⟨hnmem, hmem⟩ := near_excludes (τ μ) j hny hn
        rw [hi μ] at hmem
        exact Or.inl ⟨hmem, hnmem⟩

end TopComb.Rips
