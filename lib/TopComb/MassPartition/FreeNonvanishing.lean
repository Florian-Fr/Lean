module

public import TopComb.MassPartition.TangentTuples
public import TopComb.MassPartition.FreeHomology
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section

/-!
# A retract detecting the top cohomology of the free configuration space

For `d ≥ 3`, the bundle of `k − 1` unit tangent vectors to `S^d` at a common point is a closed
simply connected manifold of dimension `(d − 1)k + 1`. It is a retract of `Z_{d,k}`. The retraction
takes the first point as base point and normalizes the orthogonal projections of the others.
The section puts the points at distinct positive heights above the equator of the first point,
in the prescribed tangent directions.

The top integral cohomology of the retract is nonzero by Poincaré duality. This gives the lower
bound in the claim on cohomological dimension in Section 6 of arXiv:1502.02975.
-/

noncomputable section

open Set Metric Module CategoryTheory TopologicalSpace
open scoped InnerProductSpace

namespace TopComb.MassPartition

open Examples

attribute [local instance 1500] ModuleCat.instLinear

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

namespace TangentTuples

variable {n l : ℕ}

/-- Removing a second point from the domain of stereographic projection leaves a
path-connected set. -/
theorem isPathConnected_double (hn : 2 ≤ n) (p : Sphere (n + 1)) :
    IsPathConnected ({p}ᶜ ∩ {-p}ᶜ : Set (Sphere (n + 1))) := by
  let q : ↥({p}ᶜ : Set (Sphere (n + 1))) := ⟨-p, (ne_neg_of_mem_unit_sphere ℝ p).symm⟩
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]
    omega
  have hpc : IsPathConnected ({q}ᶜ : Set ↥({p}ᶜ : Set (Sphere (n + 1)))) := by
    rw [← (stereo p).isPathConnected_image, (stereo p).image_compl, image_singleton]
    exact isPathConnected_compl_singleton_of_one_lt_rank hr _
  convert hpc.image continuous_subtype_val using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx.1⟩, fun e => hx.2 (congrArg Subtype.val (eq_of_mem_singleton e)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun e => hy (Subtype.ext (eq_of_mem_singleton e))⟩

/-- The tangent tuple manifold is simply connected for base spheres of dimension at least
three, by the cover by two antipodal punctured charts. -/
theorem simplyConnectedSpace (hn : 2 ≤ n) (l : ℕ) : SimplyConnectedSpace (tangentTuples n l) := by
  have := SphereDegree.simplyConnectedSpace_examplesSphere hn
  have : SimplyConnectedSpace (Fin l → Sphere n) := SphereDegree.simplyConnectedSpace_pi
  let p : Sphere (n + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  let U : Set (tangentTuples n l) := patch p l
  let V : Set (tangentTuples n l) := patch (-p) l
  have hU : IsOpen U := (patch p l).isOpen
  have hV : IsOpen V := (patch (-p) l).isOpen
  have : SimplyConnectedSpace U := (patchHomeomorph p l).toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace V := (patchHomeomorph (-p) l).toHomotopyEquiv.simplyConnectedSpace
  refine TauCeti.simplyConnectedSpace_of_interior_union (A := U) (B := V) ?_ ?_
  · rw [hU.interior_eq, hV.interior_eq]
    exact eq_univ_of_forall fun x =>
      or_iff_not_imp_left.mpr fun h => by
        change ¬x.val.1 ≠ p at h
        change x.val.1 ≠ -p
        exact (not_not.mp h).symm ▸ ne_neg_of_mem_unit_sphere ℝ p
  · have := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_double hn p)
    exact isPathConnected_iff_pathConnectedSpace.mpr
      (trivialization p ({p}ᶜ ∩ {-p}ᶜ) (by simp) l).symm.pathConnectedSpace

/-- Top integral cohomology of the tangent tuple manifold is nontrivial. -/
theorem nontrivial_cohomology (hn : 2 ≤ n) (l : ℕ) :
    Nontrivial ((TopCat.of (tangentTuples n l)).singularCohomology ℤ₀ ℤ (ModuleCat.of ℤ ℤ)
      (n * (l + 1) + 1)) := by
  let model := EuclideanSpace ℝ (Fin (n + 1)) × (Fin l → EuclideanSpace ℝ (Fin n))
  let _ := charts n l
  have hdim : finrank ℝ model = n * (l + 1) + 1 := by
    simp [model, Module.finrank_prod, Module.finrank_pi_fintype]
    ring
  have := simplyConnectedSpace hn l
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := ↥(tangentTuples n l)) hdim
  let e := poincareDualityIso o hdim (ModuleCat.of ℤ ℤ) (n * (l + 1) + 1) 0 rfl
  let e' := asIso ((TopCat.of (tangentTuples n l)).singularHomology₀ε (ModuleCat.of ℤ ℤ))
  exact (e ≪≫ e').toLinearEquiv.toEquiv.nontrivial

/-! ## Tangent directions and a section at fixed heights -/

open NormedSpace

/-- The orthogonal projection of `y` to the tangent hyperplane at `x`. -/
def proj (x y : Sphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1 + 1)) :=
  y.val - ⟪x.val, y.val⟫_ℝ • x.val

theorem proj_ne_zero (x y : Sphere (n + 1)) (h : y ≠ x ∧ y ≠ -x) : proj x y ≠ 0 := by
  intro e
  have hy := sub_eq_zero.mp e
  have hn := congrArg norm hy
  rw [norm_eq_of_mem_sphere, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at hn
  rcases (abs_eq zero_le_one).mp hn.symm with hpos | hneg
  · rw [hpos, one_smul] at hy
    exact h.1 (Subtype.ext hy)
  · rw [hneg, neg_smul, one_smul] at hy
    exact h.2 (Subtype.ext hy)

theorem inner_proj (x y : Sphere (n + 1)) :
    ⟪x.val, normalize (proj x y)⟫_ℝ = 0 := by
  rw [NormedSpace.normalize, real_inner_smul_right, proj, inner_sub_right, real_inner_smul_right,
    inner_self_sphere, mul_one, sub_self, mul_zero]

theorem proj_ne_zero_of_free (z : freeOpens (n + 1) (l + 1)) (i : Fin l) :
    proj (z.val 0) (z.val i.succ) ≠ 0 :=
  proj_ne_zero _ _ (z.property i.succ 0 i.succ_ne_zero)

/-- The retraction keeping the first point and taking the direction towards each other point. -/
def directions (n l : ℕ) : C(freeOpens (n + 1) (l + 1), tangentTuples n l) where
  toFun z := ⟨(z.val 0, fun i => ⟨normalize (proj (z.val 0) (z.val i.succ)), by
    rw [mem_sphere_zero_iff_norm]
    exact norm_normalize (proj_ne_zero_of_free z i)⟩), fun _ => inner_proj _ _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc (j : Fin (l + 1)) : Continuous fun z : freeOpens (n + 1) (l + 1) => z.val j :=
      (continuous_apply j).comp continuous_subtype_val
    refine Continuous.prodMk (hc 0) (continuous_pi fun i => ?_)
    apply Continuous.subtype_mk
    have hp : Continuous fun z : freeOpens (n + 1) (l + 1) =>
        proj (z.val 0) (z.val i.succ) := by
      have hx := continuous_subtype_val.comp (hc 0)
      have hy := continuous_subtype_val.comp (hc i.succ)
      exact hy.sub ((hx.inner (𝕜 := ℝ) hy).smul hx)
    exact (hp.norm.inv₀ fun z => norm_ne_zero_iff.mpr (proj_ne_zero_of_free z i)).smul hp

/-- Heights of the points of the section, with height `1` for the pole. -/
def height (i : Fin (l + 1)) : ℝ := ((i.val : ℝ) + 1)⁻¹

theorem height_pos (i : Fin (l + 1)) : 0 < height i := by
  unfold height
  positivity

theorem height_injective : Function.Injective (@height l) := by
  intro i j hij
  have e := add_right_cancel (inv_injective (by exact hij : ((i.val : ℝ) + 1)⁻¹ =
    ((j.val : ℝ) + 1)⁻¹))
  exact Fin.ext (by exact_mod_cast e)

theorem height_sq_lt (i : Fin l) : height i.succ ^ 2 < 1 := by
  have h : height i.succ < 1 := by
    unfold height
    exact inv_lt_one_of_one_lt₀ (by simp [Fin.val_succ]; positivity)
  nlinarith [height_pos i.succ]

/-- The point at height `1/(i+2)` in the direction of the `i`-th tangent vector. -/
def latitude (t : tangentTuples n l) (i : Fin l) : Sphere (n + 1) :=
  ⟨height i.succ • t.val.1.val + Real.sqrt (1 - height i.succ ^ 2) • (t.val.2 i).val, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real,
      real_inner_smul_left, real_inner_smul_right, t.property i, norm_smul, norm_smul,
      norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr (height_sq_lt i).le)]
    ring⟩

theorem inner_latitude (t : tangentTuples n l) (i : Fin l) :
    ⟪t.val.1.val, (latitude t i).val⟫_ℝ = height i.succ := by
  simp only [latitude, inner_add_right, real_inner_smul_right, inner_self_sphere, t.property i,
    mul_one, mul_zero, add_zero]

theorem normalize_proj_latitude (t : tangentTuples n l) (i : Fin l) :
    normalize (proj t.val.1 (latitude t i)) = (t.val.2 i).val := by
  rw [proj, inner_latitude]
  simp only [latitude, add_sub_cancel_left]
  rw [normalize_smul_of_pos (Real.sqrt_pos_of_pos (sub_pos.mpr (height_sq_lt i))),
    normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)]

def points (t : tangentTuples n l) : Fin (l + 1) → Sphere (n + 1) :=
  Fin.cons t.val.1 (latitude t)

theorem inner_points (t : tangentTuples n l) (i : Fin (l + 1)) :
    ⟪t.val.1.val, (points t i).val⟫_ℝ = height i := by
  cases i using Fin.cases with
  | zero => simp [points, height]
  | succ i => simpa only [points, Fin.cons_succ] using inner_latitude t i

theorem points_mem (t : tangentTuples n l) : points t ∈ freeConfig (n + 1) (l + 1) := by
  intro i j hij
  constructor
  · intro h
    apply hij
    apply height_injective
    rw [← inner_points t i, ← inner_points t j, h]
  · intro h
    have he := inner_points t i
    rw [h] at he
    change ⟪t.val.1.val, -(points t j).val⟫_ℝ = _ at he
    rw [inner_neg_right, inner_points] at he
    linarith [height_pos i, height_pos j]

/-- The configuration at the prescribed heights is a continuous section. -/
def atHeights (n l : ℕ) : C(tangentTuples n l, freeOpens (n + 1) (l + 1)) where
  toFun t := ⟨points t, points_mem t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.finCons (A := fun _ => Sphere (n + 1)) (by fun_prop)
      (continuous_pi fun i => ?_)
    unfold latitude
    fun_prop

theorem directions_atHeights (t : tangentTuples n l) :
    directions n l (atHeights n l t) = t := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext i
    exact Subtype.ext (normalize_proj_latitude t i)

end TangentTuples

/-- **Lower bound in the cohomological dimension claim** of Section 6 of arXiv:1502.02975.
For `d ≥ 3` and `k ≥ 1`, the integral cohomology of `Z_{d,k}` in degree `(d − 1)k + 1`
is nonzero. -/
theorem nontrivial_cohomology_freeOpens {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) :
    Nontrivial ((TopCat.of (freeOpens d k)).singularCohomology ℤ₀ ℤ (ModuleCat.of ℤ ℤ)
      ((d - 1) * k + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have := TangentTuples.nontrivial_cohomology (by omega : 2 ≤ n) l
  let i := TopCat.ofHom (TangentTuples.atHeights n l)
  let r := TopCat.ofHom (TangentTuples.directions n l)
  have hir : i ≫ r = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro t
    exact TangentTuples.directions_atHeights t
  let pull := fun {X Y : TopCat.{0}} (f : X ⟶ Y) =>
    TopCat.singularCohomologyMap (R := ℤ₀) (k := ℤ) (M := ModuleCat.of ℤ ℤ) f (n * (l + 1) + 1)
  have hleft : Function.LeftInverse (pull i) (pull r) := by
    intro x
    unfold pull
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hir,
      TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]
  exact hleft.injective.nontrivial

end TopComb.MassPartition
