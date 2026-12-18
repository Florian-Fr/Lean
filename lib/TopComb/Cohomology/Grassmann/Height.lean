module

public import TopComb.Cohomology.Grassmann.Orientation
public import TopComb.Cohomology.Projective.Detection
public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Grassmann.Duality
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Cohomology.ModTwo.CupPowers
public import TopComb.Cohomology.Powers
public import TopComb.Index.Sphere

public section

/-!
# Powers of the orientation class of real Grassmannians

Powers of the orientation double-cover class on finite real Grassmannians,
detected by the projective spaces of planes through a fixed subspace.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannHeight.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti Height.DoubleCover Postnikov

/-- The orientation class of the tautological real plane bundle. -/
@[expose] def grassmannOrientationClass (r : ℕ+) (n : ℕ) : Height.H (RGr r n) 1 :=
  letI := grassmannOrientationSigns r n
  w₁ (grassmann_orientation_principal r n)

/-- The orientation class of the tautological bundle has nonzero powers through the corank. -/
theorem grassmann_orientation_powers (r : ℕ+) (n j : ℕ) (hj : j < n-r.val) :
    Height.power (grassmannOrientationClass r n) j ≠ 0 := by
  rcases r with ⟨r,hr⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  change j < n-(a+1) at hj
  let := grassmannOrientationSigns ⟨a+1,hr⟩ n
  let d := n-(a+1)
  have hn : n = a+(d+1) := by dsimp [d]; omega
  have hc : CoindexGE (VectorBundleOrientationCover.deck :
      finiteOrientedGrassmannian ⟨a+1,hr⟩ n ≃ₜ _) d :=
    (congrArg (fun m => CoindexGE (VectorBundleOrientationCover.deck :
      finiteOrientedGrassmannian ⟨a+1,hr⟩ m ≃ₜ _) d) hn.symm).mp (grassmann_orientation_coindex a d)
  exact cover_power_of_coindex (grassmann_orientation_principal ⟨a+1,hr⟩ n) hc hj

/-- A single degree-one class on each positive-rank, positive-corank real Grassmannian
has nonzero powers through the larger of rank and corank. -/
theorem real_grassmannian_degree_one_powers (k n : ℕ) (hk : 0 < k) (hn : k < n) :
    ∃ w : Height.H (RGr k n) 1, ∀ j, j < max k (n-k) → Height.power w j ≠ 0 := by
  rcases le_total k (n-k) with h | h
  · rw [max_eq_right h]
    exact ⟨grassmannOrientationClass ⟨k,hk⟩ n, fun j hj => grassmann_orientation_powers _ n j hj⟩
  · rw [max_eq_left h]
    let w : Height.H (RGr (n-k) n) 1 := grassmannOrientationClass ⟨n-k, by omega⟩ n
    let e := (grassmannDuality ℝ (show k+(n-k)=n by omega)).toHomotopyEquiv
    refine ⟨pull e.toFun Height.R 1 w, fun j hj => ?_⟩
    rw [← height_map w e.toFun j]
    apply pull_ne e
    exact grassmann_orientation_powers ⟨n-k, by omega⟩ n j (by change j < n-(n-k); omega)

end TopComb.Geometry
