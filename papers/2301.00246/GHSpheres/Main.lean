module

public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Rips.Critical.Nets
public import TopComb.Rips.Critical.Helmet
public import GHSpheres.GHBridge

@[expose] public section

/-! # The Main Theorem and its angular helmet construction -/

noncomputable section

namespace GHSpheres

open TopComb.Rips

open Metric TopComb GromovHausdorff
open scoped ENNReal

theorem geo_neg_ne_self {n : ℕ} (x : GeoSphere n) : -x ≠ x := by
  intro h
  have hm := GeoSphere.dist_self_neg x
  rw [h,dist_self] at hm
  exact Real.pi_ne_zero hm.symm

/-- The infimum of distortions of all odd functions between the two spheres. -/
def oddDis (n k : ℕ) : ℝ≥0∞ :=
  ⨅ (f : GeoSphere k → GeoSphere n) (_ : ∀ x, f (-x) = -f x), mapEDistortion f

/-- The distortion of a map into an antipodal model is bounded from below by
its critical Rips scale. The map itself need only be equivariant. -/
theorem criticalScale_le_mapEDistortion {n k : ℕ} {V : Type*} [PseudoMetricSpace V]
    (M : Rips.Model n V) (hM : ∀ v w, Rips.θ (M.v v) (M.v w) = dist v w)
    (f : GeoSphere k → V) (hf : ∀ x, f (-x) = M.s (f x)) :
    ENNReal.ofReal (criticalScale M k) ≤ mapEDistortion f := by
  by_cases htop : mapEDistortion f = ⊤
  · simp [htop]
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
  apply le_of_forall_pos_le_add
  intro ε hε
  let D := (mapEDistortion f).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  refine criticalScale_le_of_local M (f ∘ GeoSphere.ofSphere) (fun x => ?_) hε (by positivity) ?_
  · exact hf (GeoSphere.ofSphere x)
  · intro x y hxy
    have hd := edist_dist_le_mapEDistortion f (GeoSphere.ofSphere x) (GeoSphere.ofSphere y)
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal htop, GeoSphere.dist_eq_theta] at hd
    rw [hM]
    simp only [GeoSphere.toSphere_ofSphere] at hd
    have hx := (abs_le.mp hd).1
    change dist (f (GeoSphere.ofSphere x)) (f (GeoSphere.ofSphere y)) ≤ D + ε
    dsimp [D]
    linarith

/-- The second inequality of the Main Theorem, before taking the infimum. -/
theorem cnk_le_mapEDistortion {n k : ℕ} (f : GeoSphere k → GeoSphere n)
    (hf : ∀ x, f (-x) = -f x) : ENNReal.ofReal (cnk n k) ≤ mapEDistortion f := by
  let M : Rips.Model n (GeoSphere n) :=
    ⟨GeoSphere.toSphere, Equiv.neg _, neg_neg, fun _ => rfl⟩
  have hm : cnk n k = criticalScale M k := rfl
  rw [hm]
  exact criticalScale_le_mapEDistortion M (fun _ _ => rfl) f hf

/-- Angular distances satisfy the distance-complement identity, so making a
sphere map odd by the helmet construction cannot increase its distortion. -/
theorem angular_oddify_distortion_le {n k : ℕ} (f : GeoSphere k → GeoSphere n) :
    mapEDistortion (oddify Neg.neg Neg.neg f) ≤ mapEDistortion f := by
  exact helmetOn_distortion_le (flip_mem_fundamentalDomain neg_neg geo_neg_ne_self)
    GeoSphere.dist_neg_right GeoSphere.dist_neg_right f
    (fun x _ y _ => edist_dist_le_mapEDistortion f x y)

/-- The Main Theorem. Twice the Gromov–Hausdorff distance dominates the
infimal distortion of odd functions, which in turn dominates the Rips scale. -/
theorem main_theorem (n k : ℕ) :
    ENNReal.ofReal (cnk n k) ≤ oddDis n k ∧
      oddDis n k ≤ ENNReal.ofReal (2 * ghDist (GeoSphere n) (GeoSphere k)) := by
  constructor
  · exact le_iInf₂ (cnk_le_mapEDistortion (n := n) (k := k))
  · apply le_ofReal_two_ghDist_of_maps
    intro f
    have ho : ∀ x, oddify Neg.neg Neg.neg f (-x) = -oddify Neg.neg Neg.neg f x :=
      oddify_equivariant neg_neg neg_neg geo_neg_ne_self f
    exact iInf₂_le_of_le (oddify Neg.neg Neg.neg f) ho (angular_oddify_distortion_le f)

theorem cnk_le_two_ghDist (n k : ℕ) :
    cnk n k ≤ 2 * ghDist (GeoSphere n) (GeoSphere k) :=
  (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (show 0 ≤ ghDist _ _ from dist_nonneg))).mp
    ((main_theorem n k).1.trans (main_theorem n k).2)

end GHSpheres
