module

public import PaperLib.Combinatorics.Configuration.BorsukUlam
public import TopComb.Index.Sphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Borsuk–Ulam for continuous maps on Euclidean spheres

This is a small interface to the already vendored proof of Borsuk–Ulam in
`PaperLib.Configuration`. The source theorem uses the boundary of a cube and
maps defined on the ambient space. Radial normalization (`CubeBoundary.radial`,
`Index/Sphere.lean`) and Tietze extension give the Euclidean-sphere form needed for lifted
motion planning.
-/

noncomputable section

open Set Metric

namespace TopComb.MotionPlanning

/-- An odd continuous map from the Euclidean `n`-sphere to `ℝⁿ` has a zero. -/
theorem exists_zero_of_continuous_odd_sphere {n : ℕ}
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Fin n → ℝ))
    (hodd : ∀ x, f (-x) = -f x) : ∃ x, f x = 0 := by
  let F : C(CubeBoundary n, Fin n → ℝ) := f.comp (CubeBoundary.radial n)
  obtain ⟨g, hg⟩ := F.exists_restrict_eq (isClosed_eq continuous_norm continuous_const)
  have heq (x : Fin (n + 1) → ℝ) (hx : ‖x‖ = 1) : g x = F ⟨x, hx⟩ :=
    DFunLike.congr_fun hg ⟨x, hx⟩
  obtain ⟨x, hx, hzero⟩ := PaperLib.Configuration.borsuk_ulam g.continuous (by
    intro x hx
    have hn : ‖-x‖ = 1 := by simpa using hx
    rw [heq _ hn, heq _ hx]
    have hr : CubeBoundary.radial n ⟨-x, hn⟩ = -CubeBoundary.radial n ⟨x, hx⟩ :=
      Subtype.ext (NormedSpace.normalize_neg _)
    change f (CubeBoundary.radial n ⟨-x, hn⟩) = -f (CubeBoundary.radial n ⟨x, hx⟩)
    rw [hr, hodd])
  exact ⟨CubeBoundary.radial n ⟨x, hx⟩, (heq x hx).symm.trans hzero⟩

/-- The target can have any dimension at most that of the sphere. -/
theorem exists_zero_of_continuous_odd_sphere_le {n k : ℕ} (hk : k ≤ n)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Fin k → ℝ))
    (hodd : ∀ x, f (-x) = -f x) : ∃ x, f x = 0 := by
  let F : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Fin n → ℝ) :=
    ⟨fun x i => if h : i.val < k then f x ⟨i.val, h⟩ else 0, by
      apply continuous_pi
      intro i
      split_ifs <;> fun_prop⟩
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere F (by
    intro x
    funext i
    simp only [F, ContinuousMap.coe_mk, Pi.neg_apply, hodd]
    split_ifs <;> simp)
  refine ⟨x, ?_⟩
  funext i
  have h := congrFun hx (Fin.castLE hk i)
  simpa [F, i.isLt] using h

/-- The finite-dimensional form, in particular for complex test maps. -/
theorem exists_zero_of_continuous_odd_sphere_finrank {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ n)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, E))
    (hodd : ∀ x, f (-x) = -f x) : ∃ x, f x = 0 := by
  let e := (Module.finBasis ℝ E).equivFunL
  let F : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Fin (Module.finrank ℝ E) → ℝ) := ⟨fun x => e (f x), e.continuous.comp f.continuous⟩
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere_le hdim F (by
    intro x
    change e (f (-x)) = -e (f x)
    rw [hodd, map_neg])
  refine ⟨x, e.injective ?_⟩
  simpa [F] using hx

end TopComb.MotionPlanning
