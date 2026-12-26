module

public import MetricGeometry.Chapter4.Section6ModelPlanes
public import TopComb.RiemannianCurvature.Overview
import TopComb.NormalBalls.AngleInequalities

/-!
# Chapter 6, Section 5: the comparison of small triangles

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 6.5, pp. 238–240.

A region with a Riemannian metric is a Riemannian manifold `Ω`; completeness is not assumed. All
statements hold in every dimension. The condition `K ≤ k` is `SectionalCurvatureLE I Ω k`, that is,
the sectional curvatures of all planes are at most `k`, and `K ≥ k` is `SectionalCurvatureGE I Ω k`;
on a surface there is one plane at each point, and its sectional curvature is the Gaussian
curvature.

The map `σ` is `TopComb.CurvatureComparison.polarMap`, and the `k`-plane is
`MetricGeometry.kPlane k` (Definition 4.6.1). A side from `a` to `b` is a shortest path `γ`
parametrized by arc length on `[0, d(a, b)]` with `γ 0 = a` and `γ (d(a, b)) = b`
(`TopComb.RiemannianCurvature.IsSide`). Angles are the angles between shortest paths in a metric
space, which are the Riemannian angles (`TopComb.RiemannianMetrics.hasAngle_of_hasMFDerivWithinAt`).

Theorem 6.5.6 and Exercise 6.5.7 concern triangles with vertices in a small neighbourhood of a given
point.
-/

public section

open Bundle CovariantDerivative Set TauCeti TauCeti.Manifold TopComb.CurvatureComparison
open TopComb (SectionalCurvatureLE)
open TopComb.LengthSpaces TopComb.RiemannianCurvature
open scoped ContDiff InnerProductSpace Manifold Real Topology

noncomputable section

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]
  {k : ℝ}

section Sigma

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {Ωk : Type*} [MetricSpace Ωk] [ChartedSpace H' Ωk] [IsManifold J ∞ Ωk]
  [RiemannianBundle (fun x : Ωk ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : Ωk ↦ TangentSpace J x)] [IsRiemannianManifold J Ωk]

/-- **Theorem 6.5.4** (p. 239): let `Ωk` have constant curvature `k`, let `Φ : T_q Ω → T_p Ωk` be a
linear isometry and `R` a radius for which `exp_q` is a diffeomorphism of the ball of radius `R`
onto its image. If the curvature of `Ω` is at most `k`, then the map `σ = exp_p ∘ Φ ∘ exp_q⁻¹` from
`Ω` to `Ωk` is nonexpanding on a small ball about `q`; if the curvature of `Ω` is at least `k`, then
`σ` is noncontracting on a small ball about `q`. For the inverse map, from `Ωk` to `Ω`, the words
nonexpanding and noncontracting are exchanged. -/
theorem theorem_6_5_4 {q : Ω} {p : Ωk} (hk : ∀ s : Ωk,
      (leviCivitaConnection J Ωk).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection J) s k)
    (Φ : TangentSpace I q ≃ₗᵢ[ℝ] TangentSpace J p) {R : ℝ} (hR : 0 < R)
    (hU : IsNormalDomain I Ω q (Metric.ball 0 R)) :
    (SectionalCurvatureLE I Ω k → ∃ ε > 0, ∀ s₁ ∈ Metric.ball q ε, ∀ s₂ ∈ Metric.ball q ε,
      dist (polarMap R Φ s₁) (polarMap R Φ s₂) ≤ dist s₁ s₂) ∧
    (SectionalCurvatureGE I Ω k → ∃ ε > 0, ∀ s₁ ∈ Metric.ball q ε, ∀ s₂ ∈ Metric.ball q ε,
      dist s₁ s₂ ≤ dist (polarMap R Φ s₁) (polarMap R Φ s₂)) :=
  ⟨fun h ↦ exists_forall_dist_polarMap_le Φ hR hU (.of_forall h)
      (.of_forall fun s u v huv ↦ ((hk s).sectionalCurvature_eq u v huv).ge),
    fun h ↦ exists_forall_le_dist_polarMap Φ hR hU (.of_forall h)
      (.of_forall fun s u v huv ↦ ((hk s).sectionalCurvature_eq u v huv).le)⟩

/-- **The radius in Theorem 6.5.4** (p. 239): if `exp_q` and `exp_p` are diffeomorphisms of the
balls of radius `R` onto their images, and `R ≤ π / √k` in the case `k > 0`, then the inequalities
hold for `ε = R / 2`. -/
theorem theorem_6_5_4_radius {q : Ω} {p : Ωk} (hk : ∀ s : Ωk,
      (leviCivitaConnection J Ωk).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection J) s k)
    (Φ : TangentSpace I q ≃ₗᵢ[ℝ] TangentSpace J p) {R : ℝ} (hR : √k * R ≤ π)
    (hq : IsNormalDomain I Ω q (Metric.ball 0 R)) (hp : IsNormalDomain J Ωk p (Metric.ball 0 R)) :
    (SectionalCurvatureLE I Ω k → ∀ s₁ ∈ Metric.ball q (R / 2), ∀ s₂ ∈ Metric.ball q (R / 2),
      dist (polarMap R Φ s₁) (polarMap R Φ s₂) ≤ dist s₁ s₂) ∧
    (SectionalCurvatureGE I Ω k → ∀ s₁ ∈ Metric.ball q (R / 2), ∀ s₂ ∈ Metric.ball q (R / 2),
      dist s₁ s₂ ≤ dist (polarMap R Φ s₁) (polarMap R Φ s₂)) :=
  ⟨fun h _ h₁ _ h₂ ↦ dist_polarMap_le Φ hq hp hR (fun s _ ↦ h s)
      (fun s _ u v huv ↦ ((hk s).sectionalCurvature_eq u v huv).ge) h₁ h₂,
    fun h _ h₁ _ h₂ ↦ le_dist_polarMap Φ hq hp hR (fun s _ ↦ h s)
      (fun s _ u v huv ↦ ((hk s).sectionalCurvature_eq u v huv).le) h₁ h₂⟩

end Sigma

/-! ### Triangles near a point -/

/-- A hinge in the `k`-plane. -/
private theorem dist_kPlane_eq {a b c : kPlane k} {γ η : ℝ → kPlane k} {θ : ℝ}
    (ha : 0 < dist c a) (hb : 0 < dist c b) (h : √k * (dist c a + dist c b) < π)
    (hγ : IsSide γ c a) (hη : IsSide η c b) (hθ : HasAngle γ η θ) :
    dist a b = TopComb.MetricCones.sideDist k (dist c a) (dist c b) θ := by
  have := dist_eq_sideDist_of_hasAngle ha hb hγ.isShortestOn hη.isShortestOn
    (hγ.source.trans hη.source.symm) h hθ
  rwa [hγ.target, hη.target] at this

/-- **Theorem 6.5.6** (p. 240), curvature at most `k`: every point of `Ω` has a neighbourhood `U`
with the following property. Let `a`, `b`, `c` be points of `U` and `a'`, `b'`, `c'` points of the
`k`-plane with `d(a, c) = d(a', c')` and `d(b, c) = d(b', c')`, and let the angle at `c` of shortest
paths `[c a]`, `[c b]` be equal to the angle at `c'` of shortest paths `[c' a']`, `[c' b']`. Then
`d(a, b) ≥ d(a', b')`. -/
theorem theorem_6_5_6_le (hK : SectionalCurvatureLE I Ω k) (p : Ω) : ∃ U ∈ 𝓝 p,
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, c ≠ a → c ≠ b → ∀ a' b' c' : kPlane k,
      dist c' a' = dist c a → dist c' b' = dist c b →
      ∀ (γ η : ℝ → Ω) (γ' η' : ℝ → kPlane k), IsSide γ c a → IsSide η c b → IsSide γ' c' a' →
        IsSide η' c' b' → ∀ θ, HasAngle γ η θ → HasAngle γ' η' θ → dist a' b' ≤ dist a b := by
  have := (curvatureLE_iff_sectionalCurvatureLE I Ω k).2 hK
  obtain ⟨U, hU, h⟩ := CurvatureLE.exists_mem_nhds_sideDist_le (κ := k) p
  refine ⟨U, hU, fun a ha b hb c hc hca hcb a' b' c' h₁ h₂ γ η γ' η' s₁ s₂ s₃ s₄ θ hθ hθ' ↦ ?_⟩
  have ha' := dist_pos.2 hca
  have hb' := dist_pos.2 hcb
  obtain ⟨hp, h'⟩ := h a ha b hb c hc ha' hb'
  obtain ⟨θ₁, e, -, hle⟩ := h' γ η s₁ s₂
  rw [e.unique hθ] at hle
  rwa [dist_kPlane_eq (h₁ ▸ ha') (h₂ ▸ hb') (by rwa [h₁, h₂]) s₃ s₄ hθ', h₁, h₂]

/-- **Theorem 6.5.6** (p. 240), curvature at least `k`: with the notation of `theorem_6_5_6_le`,
`d(a, b) ≤ d(a', b')`. -/
theorem theorem_6_5_6_ge (hK : SectionalCurvatureGE I Ω k) (p : Ω) : ∃ U ∈ 𝓝 p,
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, c ≠ a → c ≠ b → ∀ a' b' c' : kPlane k,
      dist c' a' = dist c a → dist c' b' = dist c b →
      ∀ (γ η : ℝ → Ω) (γ' η' : ℝ → kPlane k), IsSide γ c a → IsSide η c b → IsSide γ' c' a' →
        IsSide η' c' b' → ∀ θ, HasAngle γ η θ → HasAngle γ' η' θ → dist a b ≤ dist a' b' := by
  have := (curvatureGE_iff_sectionalCurvatureGE I Ω k).2 hK
  obtain ⟨U, hU, h⟩ := CurvatureGE.exists_mem_nhds_le_sideDist (κ := k) p
  refine ⟨U, hU, fun a ha b hb c hc hca hcb a' b' c' h₁ h₂ γ η γ' η' s₁ s₂ s₃ s₄ θ hθ hθ' ↦ ?_⟩
  have ha' := dist_pos.2 hca
  have hb' := dist_pos.2 hcb
  obtain ⟨hp, h'⟩ := h a ha b hb c hc ha' hb'
  obtain ⟨θ₁, e, -, hle⟩ := h' γ η s₁ s₂
  rw [e.unique hθ] at hle
  rwa [dist_kPlane_eq (h₁ ▸ ha') (h₂ ▸ hb') (by rwa [h₁, h₂]) s₃ s₄ hθ', h₁, h₂]

/-- The angles of a Euclidean triangle are the comparison angles. -/
private theorem compAngle_zero_eq {a b c : ℝ} {a' b' c' : EuclideanSpace ℝ (Fin 2)}
    (ha : dist c' a' = a) (hb : dist c' b' = b) (hc : dist a' b' = c) (ha0 : 0 < a) (hb0 : 0 < b) :
    compAngle 0 a b c = EuclideanGeometry.angle a' c' b' := by
  subst ha hb hc
  exact TopComb.NormalBalls.compAngle_zero_eq_angle (dist_pos.1 ha0) (dist_pos.1 hb0)

/-- **Exercise 6.5.7 (i)** (p. 240): every point of `Ω` has a neighbourhood `U` such that for
different points `a`, `b`, `c` of `U` and a Euclidean triangle `a' b' c'` with the same side lengths
any two shortest paths `[c a]`, `[c b]` form an angle `θ`, and `θ ≤ ∠ a' c' b'` if the curvature of
`Ω` is nonpositive, and `θ ≥ ∠ a' c' b'` if it is nonnegative. The vertex `c` is any of the three
vertices of the triangle. -/
theorem exercise_6_5_7_i (p : Ω) :
    (SectionalCurvatureLE I Ω 0 → ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, c ≠ a → c ≠ b →
      ∀ a' b' c' : EuclideanSpace ℝ (Fin 2), dist c' a' = dist c a → dist c' b' = dist c b →
        dist a' b' = dist a b → ∀ γ η : ℝ → Ω, IsSide γ c a → IsSide η c b →
          ∃ θ, HasAngle γ η θ ∧ θ ≤ EuclideanGeometry.angle a' c' b') ∧
    (SectionalCurvatureGE I Ω 0 → ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, c ≠ a → c ≠ b →
      ∀ a' b' c' : EuclideanSpace ℝ (Fin 2), dist c' a' = dist c a → dist c' b' = dist c b →
        dist a' b' = dist a b → ∀ γ η : ℝ → Ω, IsSide γ c a → IsSide η c b →
          ∃ θ, HasAngle γ η θ ∧ EuclideanGeometry.angle a' c' b' ≤ θ) := by
  constructor <;> intro hK
  · have := (curvatureLE_iff_sectionalCurvatureLE I Ω 0).2 hK
    obtain ⟨U, hU, h⟩ := CurvatureLE.exists_mem_nhds_sideDist_le (κ := 0) p
    refine ⟨U, hU, fun a ha b hb c hc hca hcb a' b' c' h₁ h₂ h₃ γ η s₁ s₂ ↦ ?_⟩
    obtain ⟨θ, hθ, hle, -⟩ := (h a ha b hb c hc (dist_pos.2 hca) (dist_pos.2 hcb)).2 γ η s₁ s₂
    exact ⟨θ, hθ, by rwa [compAngle_zero_eq h₁ h₂ h₃ (dist_pos.2 hca) (dist_pos.2 hcb)] at hle⟩
  · have := (curvatureGE_iff_sectionalCurvatureGE I Ω 0).2 hK
    obtain ⟨U, hU, h⟩ := CurvatureGE.exists_mem_nhds_le_sideDist (κ := 0) p
    refine ⟨U, hU, fun a ha b hb c hc hca hcb a' b' c' h₁ h₂ h₃ γ η s₁ s₂ ↦ ?_⟩
    obtain ⟨θ, hθ, hle, -⟩ := (h a ha b hb c hc (dist_pos.2 hca) (dist_pos.2 hcb)).2 γ η s₁ s₂
    exact ⟨θ, hθ, by rwa [compAngle_zero_eq h₁ h₂ h₃ (dist_pos.2 hca) (dist_pos.2 hcb)] at hle⟩

/-- **Exercise 6.5.7 (ii)** (p. 240): every point of `Ω` has a neighbourhood `U` such that the sum
of the angles of every triangle with vertices in `U` is at most `π` if the curvature of `Ω` is
nonpositive, and at least `π` if it is nonnegative. The sides at each vertex are arbitrary shortest
paths. -/
theorem exercise_6_5_7_ii (p : Ω) :
    (SectionalCurvatureLE I Ω 0 → ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → b ≠ c → c ≠ a →
      ∀ γab γac γba γbc γca γcb : ℝ → Ω, IsSide γab a b → IsSide γac a c → IsSide γba b a →
        IsSide γbc b c → IsSide γca c a → IsSide γcb c b →
        upperAngle γab γac + upperAngle γbc γba + upperAngle γca γcb ≤ π) ∧
    (SectionalCurvatureGE I Ω 0 → ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → b ≠ c → c ≠ a →
      ∀ γab γac γba γbc γca γcb : ℝ → Ω, IsSide γab a b → IsSide γac a c → IsSide γba b a →
        IsSide γbc b c → IsSide γca c a → IsSide γcb c b →
        π ≤ upperAngle γab γac + upperAngle γbc γba + upperAngle γca γcb) := by
  constructor <;> intro hK
  · have := (curvatureLE_iff_sectionalCurvatureLE I Ω 0).2 hK
    obtain ⟨U, hU, h⟩ := CurvatureLE.exists_mem_nhds_angle_sum_le p
    exact ⟨U, hU, fun a ha b hb c hc hab hbc hca ↦
      h a ha b hb c hc (dist_pos.2 hab) (dist_pos.2 hbc) (dist_pos.2 hca)⟩
  · have := (curvatureGE_iff_sectionalCurvatureGE I Ω 0).2 hK
    obtain ⟨U, hU, h⟩ := CurvatureGE.exists_mem_nhds_le_angle_sum p
    exact ⟨U, hU, fun a ha b hb c hc hab hbc hca ↦
      h a ha b hb c hc (dist_pos.2 hab) (dist_pos.2 hbc) (dist_pos.2 hca)⟩

end MetricGeometry
