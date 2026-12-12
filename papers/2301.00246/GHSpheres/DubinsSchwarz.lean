module

public import TopComb.Rips.Critical.RegularSimplexCritical
public import TopComb.Rips.Critical.ModulusBounds
public import GHSpheres.ModulusSharp

@[expose] public section

/-! # Exact Dubins–Schwarz modulus for odd functions on consecutive spheres -/

namespace GHSpheres

open TopComb.Rips

open Real
open scoped ENNReal

/-- The regular simplex angle bounds the oscillation of every odd function whenever
the source dimension exceeds the target dimension. -/
theorem simplexAngle_le_modDisc {n k : ℕ} (hk : n+1≤k) (f : GeoSphere k → GeoSphere n)
    (hf : ∀ x, f (-x) = -f x) : ENNReal.ofReal (simplexAngle n) ≤ modDisc f :=
  (ENNReal.ofReal_le_ofReal (simplexAngle_le_cnk hk)).trans (cnk_le_modDisc f hf)

/-- Theorem 7.1. For consecutive spheres the Dubins–Schwarz bound is attained. -/
theorem dubinsSchwarz_attained {n : ℕ} (hn : 1≤n) :
    ∃ f : GeoSphere (n+1) → GeoSphere n, (∀ x, f (-x) = -f x) ∧
      modDisc f = ENNReal.ofReal (simplexAngle n) := by
  obtain ⟨f,hf,upper⟩ := exists_odd_modDisc_le_of_coindex
    (arccos_nonneg _) (simplexAngle_lt_pi hn) (coindex_simplexAngle hn)
  exact ⟨f,hf,le_antisymm upper (simplexAngle_le_modDisc le_rfl f hf)⟩

/-- The attained lower bound includes the two-point target sphere, whose simplex angle is π. -/
theorem dubinsSchwarz_attained_all (n : ℕ) :
    ∃ f : GeoSphere (n+1) → GeoSphere n, (∀ x, f (-x) = -f x) ∧
      modDisc f = ENNReal.ofReal (simplexAngle n) := by
  cases n with
  | succ n => exact dubinsSchwarz_attained (by omega)
  | zero =>
    obtain ⟨f,hf,_⟩ := exists_odd_modDisc_le 0 1 (show 0 < (1 : ℝ) by norm_num)
    refine ⟨f,hf,le_antisymm ?_ (simplexAngle_le_modDisc le_rfl f hf)⟩
    rw [show simplexAngle 0 = π by simp [simplexAngle]]
    exact (modDisc_le_ediam_range f).trans
      (Metric.ediam_le_of_forall_dist_le fun x _ y _ => GeoSphere.dist_le_pi x y)

end GHSpheres
