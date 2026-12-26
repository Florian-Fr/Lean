module

public import TopComb.RiemannianCurvature.Overview
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Chapter 9, Section 1: Riemannian manifolds of bounded curvature

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Example 9.1.10, p. 311, and the end
of Section 6.5, p. 240.

A Riemannian manifold of any dimension, not necessarily complete, is a length space. Its curvature
is at most `k` in the sense of comparison triangles (`TopComb.LengthSpaces.CurvatureLE k`) if and
only if the sectional curvatures of all planes are at most `k`. The analogous equivalence holds for
lower bounds.
-/

public section

open Bundle CovariantDerivative TauCeti TauCeti.Manifold TopComb.CurvatureComparison
open TopComb (SectionalCurvatureLE)
open TopComb.LengthSpaces TopComb.RiemannianCurvature
open scoped ContDiff Manifold

noncomputable section

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- **Example 9.1.10** (p. 311), Riemannian manifolds: the manifold `M` is a space of curvature at
most `k` if and only if its sectional curvatures are at most `k` everywhere. -/
theorem example_9_1_10 (k : ℝ) : CurvatureLE k M ↔ SectionalCurvatureLE I M k :=
  curvatureLE_iff_sectionalCurvatureLE I M k

/-- **Lower curvature bounds of Riemannian manifolds** (p. 240, the end of Section 6.5): the
manifold `M` is a space of curvature at least `k` if and only if its sectional curvatures are at
least `k` everywhere. -/
theorem example_9_1_10_ge (k : ℝ) : CurvatureGE k M ↔ SectionalCurvatureGE I M k :=
  curvatureGE_iff_sectionalCurvatureGE I M k

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- **The Gaussian curvature**: at a point of a surface all planes have the same sectional
curvature, because there is only one plane. -/
theorem existsUnique_hasSectionalCurvatureAt (hdim : Module.finrank ℝ E = 2) (x : M) :
    ∃! K : ℝ, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x K := by
  have hx : Module.finrank ℝ (TangentSpace I x) = 2 := hdim
  obtain ⟨K, hK⟩ := (leviCivitaConnection I
    M).exists_curvatureTensor_eq_smul_inner_sub_of_finrank_eq_two
    (isMetricCompatible_leviCivitaConnection I) hx
  have h := hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_inner_sub _
    (isMetricCompatible_leviCivitaConnection I) x K hK
  exact ⟨K, h, fun K' h' ↦ h'.eq_of_one_lt_finrank h (by rw [hx]; exact one_lt_two)⟩

private theorem exists_linearIndependent_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : 1 < Module.finrank ℝ V) : ∃ u v : V, LinearIndependent ℝ ![u, v] := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  obtain ⟨v, huv⟩ := exists_linearIndependent_pair_of_one_lt_finrank hV hu
  exact ⟨u, v, huv⟩

/-- **Example 9.1.10** (p. 311), surfaces: a surface is a space of curvature at most `k` if and only
if its Gaussian curvature is at most `k` everywhere, and a space of curvature at least `k` if and
only if its Gaussian curvature is at least `k` everywhere. The Gaussian curvature at `x` is the
number `K` with `HasSectionalCurvatureAt _ x K`; it exists and is unique by
`existsUnique_hasSectionalCurvatureAt`. -/
theorem example_9_1_10_surface (hdim : Module.finrank ℝ E = 2) (k : ℝ) :
    (CurvatureLE k M ↔ ∀ (x : M) (K : ℝ), (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x K → K ≤ k) ∧
    (CurvatureGE k M ↔ ∀ (x : M) (K : ℝ), (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x K → k ≤ K) := by
  refine ⟨(example_9_1_10 I M k).trans ⟨fun h x K hK ↦ ?_, fun h x u v huv ↦ ?_⟩,
    (example_9_1_10_ge I M k).trans ⟨fun h x K hK ↦ ?_, fun h x u v huv ↦ ?_⟩⟩
  · have hx : 1 < Module.finrank ℝ (TangentSpace I x) := hdim.symm ▸ one_lt_two
    obtain ⟨u, v, huv⟩ := exists_linearIndependent_pair hx
    exact (hK.sectionalCurvature_eq u v huv).ge.trans (h x u v huv)
  · obtain ⟨K, hK, -⟩ := existsUnique_hasSectionalCurvatureAt I M hdim x
    exact (hK.sectionalCurvature_eq u v huv).trans_le (h x K hK)
  · have hx : 1 < Module.finrank ℝ (TangentSpace I x) := hdim.symm ▸ one_lt_two
    obtain ⟨u, v, huv⟩ := exists_linearIndependent_pair hx
    exact (h x u v huv).trans (hK.sectionalCurvature_eq u v huv).le
  · obtain ⟨K, hK, -⟩ := existsUnique_hasSectionalCurvatureAt I M hdim x
    exact (h x K hK).trans_eq (hK.sectionalCurvature_eq u v huv).symm

include I in
/-- **Every Riemannian manifold has curvature bounded above and below** (Definition 4.6.5, p. 129)
in the sense of comparison triangles, by constants that depend on the point. -/
theorem riemannianManifold_curvatureBounded :
    TopComb.NormalBalls.CurvatureBoundedAbove M ∧ TopComb.ModelSpaces.CurvatureBoundedBelow M :=
  ⟨curvatureBoundedAbove I M, curvatureBoundedBelow I M⟩

variable {M}

include I in
/-- **Normal balls in Riemannian manifolds** (Definition 9.1.15, p. 312): for a compact set `K` of a
Riemannian manifold there are a number `k` and a radius `r > 0` such that the balls of radius `r`
about the points of `K` are normal balls for curvature at most `k`; and for a radius `s ≤ r` any two
points of the ball of radius `s` about a point of `K` are joined by exactly one shortest path, which
lies in this ball. -/
theorem riemannianManifold_normalBalls {K : Set M} (hK : IsCompact K) :
    ∃ k : ℝ, ∃ r > 0, ∀ p ∈ K, TopComb.NormalBalls.IsNormalBall k p r ∧
      ∀ s, 0 < s → s ≤ r → TopComb.GeodesicallyConvex (Metric.ball p s) := by
  have := curvatureBoundedAbove I M
  obtain ⟨k, r, hr, h⟩ := exists_forall_isNormalBall_of_isCompact hK
  exact ⟨k, r, hr, fun p hp ↦ ⟨h p hp, fun s hs hsr ↦
    ((h p hp).mono hs hsr).isNormalRegion.geodesicallyConvex⟩⟩

end MetricGeometry
