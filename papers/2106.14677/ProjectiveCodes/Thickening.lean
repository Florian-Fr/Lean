module

public import ProjectiveCodes.Rips
public import TopComb.MetricThickening.Realization
public import TopComb.MetricThickening.SphereCircle

@[expose] public section

/-!
# Sphere metric thickenings and projective codes

The sphere metric thickening consists of finite probability laws with support of bounded
geodesic diameter, equipped with the 1-Wasserstein metric. Theorem 2 of arXiv:2106.14677 gives
its coindex lower bound. Below scale `π`, the proof uses the weak realization comparison;
at scales at least `π`, an antipodal pair with equal weights gives a fixed law.
-/

noncomputable section

open TopComb TopComb.Rips TopComb.OddMaps TopComb.Examples

namespace ProjectiveCodes

/-- The sphere thickening `S^d_δ` of §2.3 of arXiv:2106.14677. -/
abbrev SphereThickening (d : ℕ) (δ : ℝ) := MetricThickening (GeoSphere d) δ

/-- Pushforward of a finite law by the antipodal map, as in §2.3 of arXiv:2106.14677; the
library's `TopComb.MetricThickening.sphereInv`. -/
abbrev sphereInv (d : ℕ) (δ : ℝ) : SphereThickening d δ → SphereThickening d δ :=
  MetricThickening.sphereInv d δ

/-- Antipodal pushforward is an involution. -/
theorem sphereInv_involutive (d : ℕ) (δ : ℝ) : Function.Involutive (sphereInv d δ) :=
  MetricThickening.sphereInv_involutive d δ

private theorem exists_fixed_sphereInv (d : ℕ) {δ : ℝ} (hδ : Real.pi ≤ δ) :
    ∃ μ : SphereThickening d δ, sphereInv d δ μ = μ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (GeoSphere d))
  let μ : SphereThickening d δ :=
    { toFiniteProbability :=
        ⟨Convexity.StdSimplex.duple x (-x) (s := (1 : ℝ) / 2) (t := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num)⟩
      dist_le := fun a _ b _ => (GeoSphere.dist_le_pi a b).trans hδ }
  refine ⟨μ, ?_⟩
  apply MetricThickening.ext
  change Finsupp.mapDomain (fun x : GeoSphere d => -x)
      (Finsupp.single x ((1 : ℝ) / 2) + Finsupp.single (-x) (1 / 2)) =
    Finsupp.single x (1 / 2) + Finsupp.single (-x) (1 / 2)
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, neg_neg]
  exact add_comm _ _

/-- Theorem 2 of arXiv:2106.14677: a projective code of `n+1` lines gives a continuous odd map
from `S^n` into the metric thickening at every scale at least `π - p_{n+1}(ℝP^d)`. -/
theorem theorem_2 {d n : ℕ} (_hd : 1 ≤ d) (hn : 1 ≤ n) {δ : ℝ}
    (hδ : Real.pi - projCode d (n + 1) ≤ δ) : CoindexGE (sphereInv d δ) n := by
  by_cases hpi : δ < Real.pi
  · have h0 : 0 ≤ δ := by
      have hp := projCode_le_pi_div_two d (show 2 ≤ n + 1 by omega)
      linarith [Real.pi_pos]
    exact coindexGE_thickening d hpi h0 (theorem_2_vr hn h0 hpi hδ)
  · obtain ⟨μ, hμ⟩ := exists_fixed_sphereInv d (le_of_not_gt hpi)
    exact ⟨ContinuousMap.const _ μ, fun _ => hμ.symm⟩

/-- The mapping-index lower bound supplied by Theorem 2 of arXiv:2106.14677. -/
theorem theorem_2_index {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {δ : ℝ}
    (hδ : Real.pi - projCode d (n + 1) ≤ δ) :
    ((n : ℝ) : WithTop ℝ) ≤ index (sphereInv d δ) :=
  (theorem_2 hd hn hδ).le_index

end ProjectiveCodes
