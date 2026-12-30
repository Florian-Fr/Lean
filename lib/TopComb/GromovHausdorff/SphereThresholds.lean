module

public import TopComb.GromovHausdorff.Codistortion
public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Rips.Critical.Helmet
public import TopComb.Rips.Critical.Nets

/-!
# Gromov–Hausdorff distances of spheres and Vietoris–Rips coindex scales

For spheres with their geodesic metrics, `cnk n k ≤ 2 d_GH(Sⁿ, Sᵏ)` for all `n` and `k`
(`cnk_le_two_mul_ghDist`). This is the lower bound in the Main Theorem of arXiv:2301.00246
(H. Adams et al., *Gromov–Hausdorff distances, Borsuk–Ulam theorems, and Vietoris–Rips complexes*).

A function `Sᵏ → Sⁿ`, not necessarily continuous, of distortion at most `D` gives an odd function of
distortion at most `D` (`helmetOn_distortion_le`). An odd function of distortion at most `D` maps
points at distance at most `α` to points at distance at most `D + α`, hence `cnk n k ≤ D + α`.
-/

@[expose] public section

noncomputable section

open GromovHausdorff Metric
open scoped ENNReal

namespace TopComb.Rips

/-- The scale `cnk n k` is at most the distortion of every function `Sᵏ → Sⁿ`. -/
theorem cnk_le_mapEDistortion {n k : ℕ} (f : GeoSphere k → GeoSphere n) :
    ENNReal.ofReal (cnk n k) ≤ mapEDistortion f := by
  by_cases htop : mapEDistortion f = ⊤
  · exact htop ▸ le_top
  have hfree (x : GeoSphere k) : -x ≠ x := fun h => by
    have h' := GeoSphere.dist_self_neg x
    rw [h, dist_self] at h'
    exact Real.pi_pos.ne h'
  have hflip := flip_mem_fundamentalDomain (τ := fun x : GeoSphere k => -x) neg_neg hfree
  let g := helmetOn (fun x : GeoSphere k => -x) (fun y : GeoSphere n => -y)
    (fundamentalDomain fun x : GeoSphere k => -x) f
  have hodd (x : GeoSphere k) : g (-x) = -g x := helmetOn_equivariant neg_neg neg_neg hflip f x
  have hg : mapEDistortion g ≤ mapEDistortion f :=
    helmetOn_distortion_le hflip GeoSphere.dist_neg_right GeoSphere.dist_neg_right f
      fun x _ y _ => edist_dist_le_mapEDistortion f x y
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine le_of_forall_pos_le_add fun α hα => ?_
  refine cnk_le_of_local (fun x => (g (GeoSphere.ofSphere x)).toSphere)
    (fun x => congrArg GeoSphere.toSphere (hodd (GeoSphere.ofSphere x))) hα
    (add_nonneg ENNReal.toReal_nonneg hα.le) fun x y hxy => ?_
  have h := (edist_dist_le_mapEDistortion g (GeoSphere.ofSphere x) (GeoSphere.ofSphere y)).trans hg
  rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal htop, Real.dist_eq, abs_sub_comm] at h
  have h₁ := (le_abs_self _).trans h
  change dist (g (GeoSphere.ofSphere x)) (g (GeoSphere.ofSphere y)) ≤ _
  change dist (GeoSphere.ofSphere x) (GeoSphere.ofSphere y) ≤ α at hxy
  linarith

/-- **`cnk n k ≤ 2 d_GH(Sⁿ, Sᵏ)`** for the geodesic metrics, the lower bound in the Main Theorem of
arXiv:2301.00246. -/
theorem cnk_le_two_mul_ghDist (n k : ℕ) : cnk n k ≤ 2 * ghDist (GeoSphere n) (GeoSphere k) := by
  have h0 : 0 ≤ ghDist (GeoSphere n) (GeoSphere k) := dist_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_two_mul_ghDist_eq_iInf_codistortion]
  exact le_iInf₂ fun _ h => (cnk_le_mapEDistortion h).trans
    ((le_max_right _ _).trans (le_max_left _ _))

end TopComb.Rips
