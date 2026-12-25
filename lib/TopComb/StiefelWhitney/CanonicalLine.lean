module

public import TopComb.StiefelWhitney.Classes

/-!
# The canonical line bundle of a real projective space

* `ProjectionBundle.canonicalLine k`: the line bundle `σ` over `ℝP^k` whose fibre over `[s]` is the
  line `ℝ s`; its first Stiefel–Whitney class is the generator of `H¹(ℝP^k; 𝔽₂)`
  (`ProjectionBundle.sw_canonicalLine`);
* `ProjectionBundle.HasRank.totalSW_line`: the total class of a line bundle;
* `ProjectionBundle.HasRank.pullRing_totalSW`: naturality of the total Stiefel–Whitney class.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples _root_.TopComb.Geometry

namespace TopComb.ProjectionBundle

/-- The total class of a line bundle. -/
theorem HasRank.totalSW_line {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {E : ProjectionBundle X V} (h : E.HasRank 1) :
    h.totalSW = 1 + cls 1 (h.sw 1) := by
  rw [totalSW, Finset.sum_range_succ, Finset.sum_range_one, sw_zero, cls_one]

/-- Naturality of the total Stiefel–Whitney class. -/
theorem HasRank.pullRing_totalSW {X Y V W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {E : ProjectionBundle X V}
    {E' : ProjectionBundle Y W} {g : C(X, Y)} {r : ℕ} (hr : E.HasRank r) (hr' : E'.HasRank r)
    (φ : FiberMap g E E') : pullRing g hr'.totalSW = hr.totalSW :=
  DFinsupp.ext fun n => by
    rw [pullRing_apply, totalSW_apply, totalSW_apply, hr.pull_sw hr' φ]

/-- The inclusion of the sphere `S^k` into `ℝ^{k+1}`. -/
def sphereVec (k : ℕ) : C(Sphere k, EuclideanSpace ℝ (Fin (k + 1))) := .subtypeVal _

theorem norm_sphereVec {k : ℕ} (s : Sphere k) : ‖sphereVec k s‖ = 1 :=
  mem_sphere_zero_iff_norm.1 s.2

theorem sphereVec_neg_one_smul {k : ℕ} (s : Sphere k) :
    sphereVec k ((-1 : ℤˣ) • s) = -sphereVec k s :=
  congrArg Subtype.val (TauCeti.Sphere.neg_one_smul s)

/-- The canonical line bundle `σ` over `ℝP^k`; the fibre over `[s]` is the line `ℝ s`. -/
def canonicalLine (k : ℕ) : ProjectionBundle (RP k) (EuclideanSpace ℝ (Fin (k + 1))) :=
  lineBundle (antipodal_principal k) (sphereVec k) norm_sphereVec sphereVec_neg_one_smul

theorem hasRank_canonicalLine (k : ℕ) : (canonicalLine k).HasRank 1 :=
  hasRank_lineBundle _ _ _ _

theorem sw_canonicalLine (k : ℕ) : (hasRank_canonicalLine k).sw 1 = antipodalClass k :=
  sw_lineBundle _ _ _ _

end TopComb.ProjectionBundle
