module

public import TopComb.TransformationGroups.RegularSphereProduct
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tubes of linear subspheres

Split a unit vector into its projections onto a subspace and its orthogonal
complement. Keeping both directions fixed and varying the length of the second
component gives smooth disjoint arcs across the punctured tube. The arcs
extend to the central sphere by normalized orthogonal projection.
-/

@[expose] public section

noncomputable section

open Metric Set Submodule NormedSpace Topology
open scoped RealInnerProductSpace ContDiff Manifold

namespace TopComb.SphereTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (F : Submodule ℝ E)

local notation "S" => sphere (0 : E) 1

/-- Length of the component normal to the central subspace. -/
def radius (x : E) : ℝ := ‖Fᗮ.starProjection x‖

/-- The central endpoint of a radial arc. -/
def base (x : E) : E := normalize (F.starProjection x)

/-- Radial arc with prescribed normal length `t`. -/
def arc (x : E) (t : ℝ) : E :=
  Real.sqrt (1 - t ^ 2) • base F x + t • normalize (Fᗮ.starProjection x)

/-- Points inside the tube, excluding its axis and including the outer boundary. -/
def punctured (r : ℝ) : Set S := {x | radius F x ∈ Ioc 0 r}

/-- Outer boundary of the tube. -/
def level (r : ℝ) : Set S := {x | radius F x = r}

/-- Open tube of radius `r`. -/
def tube (r : ℝ) : Set S := {x | radius F x < r}

theorem continuous_radius : Continuous (radius F) := Fᗮ.starProjection.continuous.norm

theorem radius_zero_iff (x : E) : radius F x = 0 ↔ x ∈ F := by
  rw [radius, norm_eq_zero, starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    starProjection_eq_self_iff]

theorem base_mem (x : E) : base F x ∈ F :=
  F.smul_mem _ (F.starProjection_apply_mem x)

theorem base_eq_self {x : E} (hx : ‖x‖ = 1) (h : x ∈ F) : base F x = x := by
  rw [base, starProjection_eq_self_iff.mpr h, normalize_eq_self_of_norm_eq_one hx]

theorem pythagoras (x : E) : ‖F.starProjection x‖ ^ 2 + radius F x ^ 2 = ‖x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((F.mem_orthogonal _).mp (Fᗮ.starProjection_apply_mem x) _ (F.starProjection_apply_mem x))
  rw [radius, sq, sq, ← h, starProjection_orthogonal_val, add_sub_cancel, sq]

theorem projection_ne_zero {x : E} (hx : ‖x‖ = 1) (hr : radius F x < 1) :
    F.starProjection x ≠ 0 := by
  intro h
  exact hr.ne (by rw [radius, starProjection_orthogonal_val, h, sub_zero, hx])

theorem base_norm {x : E} (hx : ‖x‖ = 1) (hr : radius F x < 1) : ‖base F x‖ = 1 :=
  norm_normalize (projection_ne_zero F hx hr)

theorem contDiffAt_base {x : E} (hx : ‖x‖ = 1) (hr : radius F x < 1) :
    ContDiffAt ℝ ∞ (base F) x := by
  have h := projection_ne_zero F hx hr
  exact ((F.starProjection.contDiff.contDiffAt.norm ℝ h).inv
    (norm_ne_zero_iff.mpr h)).smul F.starProjection.contDiff.contDiffAt

theorem arc_zero (x : E) : arc F x 0 = base F x := by simp [arc]

theorem arc_self {x : E} (hx : ‖x‖ = 1) : arc F x (radius F x) = x := by
  have h : 1 - radius F x ^ 2 = ‖F.starProjection x‖ ^ 2 := by
    have := pythagoras F x
    rw [hx] at this
    linarith
  rw [arc, h, Real.sqrt_sq (norm_nonneg _), base, norm_smul_normalize, radius,
    norm_smul_normalize, starProjection_orthogonal_val, add_sub_cancel]

theorem arc_fst (x : E) (t : ℝ) :
    F.starProjection (arc F x t) = Real.sqrt (1 - t ^ 2) • base F x := by
  apply eq_starProjection_of_mem_orthogonal (F.smul_mem _ (base_mem F x))
  rw [arc, add_sub_cancel_left]
  exact Fᗮ.smul_mem _ (Fᗮ.smul_mem _ (Fᗮ.starProjection_apply_mem x))

theorem arc_snd (x : E) (t : ℝ) :
    Fᗮ.starProjection (arc F x t) = t • normalize (Fᗮ.starProjection x) := by
  rw [starProjection_orthogonal_val, arc_fst, arc, add_sub_cancel_left]

variable {F} {x : E} {t r : ℝ}

theorem radius_arc (hpos : 0 < radius F x) (ht : 0 ≤ t) :
    radius F (arc F x t) = t := by
  rw [radius, arc_snd, norm_smul, Real.norm_of_nonneg ht,
    norm_normalize (norm_pos_iff.mp hpos), mul_one]

private theorem one_sub_sq_pos (ht : 0 ≤ t) (ht1 : t < 1) : 0 < 1 - t ^ 2 := by
  nlinarith

theorem arc_norm (hx : ‖x‖ = 1) (hp : 0 < radius F x) (hr : radius F x < 1)
    (ht : 0 ≤ t) (ht1 : t < 1) : ‖arc F x t‖ = 1 := by
  have h := pythagoras F (arc F x t)
  rw [radius_arc hp ht, arc_fst, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    base_norm F hx hr, mul_one, Real.sq_sqrt (one_sub_sq_pos ht ht1).le] at h
  nlinarith [norm_nonneg (arc F x t)]

theorem base_arc (F : Submodule ℝ E) (x : E) (ht : 0 ≤ t) (ht1 : t < 1) :
    base F (arc F x t) = base F x := by
  rw [base, arc_fst, normalize_smul_of_pos (Real.sqrt_pos.mpr (one_sub_sq_pos ht ht1))]
  exact normalize_normalize _

theorem arc_arc (F : Submodule ℝ E) (x : E) (ht : 0 < t) (ht1 : t < 1) (u : ℝ) :
    arc F (arc F x t) u = arc F x u := by
  rw [arc, base_arc F x ht.le ht1, arc_snd, normalize_smul_of_pos ht, normalize_normalize]
  rfl

theorem contDiffAt_arc (F : Submodule ℝ E) (x : E) (ht : 0 ≤ t) (ht1 : t < 1) :
    ContDiffAt ℝ ∞ (arc F x) t := by
  exact (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
    (one_sub_sq_pos ht ht1).ne').smul contDiffAt_const).add
    (contDiffAt_id.smul contDiffAt_const)

/-- The point of the arc at normal distance `t`, regarded as a point of the sphere. -/
def point (x : S) (hp : 0 < radius F x) (hr : radius F x < 1)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) : S :=
  ⟨arc F x t, mem_sphere_zero_iff_norm.mpr (arc_norm (norm_eq_of_mem_sphere x) hp hr ht ht1)⟩

theorem continuous_arc {X : Type*} [TopologicalSpace X] {f : X → S} {u : X → ℝ}
    (hf : Continuous f) (hu : Continuous u) (hp : ∀ x, 0 < radius F (f x))
    (hr : ∀ x, radius F (f x) < 1) :
    Continuous (fun x => arc F (f x) (u x)) := by
  have hb : Continuous (fun x => base F (f x)) := continuous_iff_continuousAt.mpr
    fun x => (contDiffAt_base F (norm_eq_of_mem_sphere (f x)) (hr x)).continuousAt.comp
      (f := fun y => (f y : E)) hf.subtype_val.continuousAt
  have hq := Fᗮ.starProjection.continuous.comp hf.subtype_val
  have hq' : Continuous (fun x => normalize (Fᗮ.starProjection (f x))) :=
    (hq.norm.inv₀ fun x => (hp x).ne').smul hq
  exact ((continuous_const.sub (hu.pow 2)).sqrt.smul hb).add (hu.smul hq')

/-- The boundary point and radial coordinate parametrize the whole punctured
closed tube. The inverse follows the same arc back out to the boundary. -/
def collar (F : Submodule ℝ E) (hr : 0 < r) (hr1 : r < 1) :
    (level F r × Ioc (0 : ℝ) r) ≃ₜ punctured F r where
  toFun p := by
    have h : radius F p.1.val = r := p.1.property
    refine ⟨point p.1.val (h.symm ▸ hr) (h.symm ▸ hr1) p.2 p.2.property.1.le
      (p.2.property.2.trans_lt hr1), ?_⟩
    change radius F (arc F p.1.val p.2) ∈ Ioc 0 r
    rw [radius_arc (h.symm ▸ hr) p.2.property.1.le]
    exact p.2.property
  invFun y := by
    have h : radius F y.val ∈ Ioc 0 r := y.property
    refine (⟨point y.val h.1 (h.2.trans_lt hr1) r hr.le hr1, ?_⟩, ⟨_, h⟩)
    exact radius_arc h.1 hr.le
  left_inv p := by
    have h : radius F p.1.val = r := p.1.property
    apply Prod.ext
    · refine Subtype.ext (Subtype.ext ?_)
      change arc F (arc F p.1.val p.2) r = p.1.val.val
      rw [arc_arc F _ p.2.property.1 (p.2.property.2.trans_lt hr1)]
      exact (congrArg (arc F p.1.val) h.symm).trans
        (arc_self F (norm_eq_of_mem_sphere p.1.val))
    · exact Subtype.ext (radius_arc (show 0 < radius F p.1.val from h.symm ▸ hr)
        p.2.property.1.le)
  right_inv y := by
    refine Subtype.ext (Subtype.ext ?_)
    change arc F (arc F y.val r) (radius F y.val) = y.val.val
    rw [arc_arc F _ hr hr1]
    exact arc_self F (norm_eq_of_mem_sphere y.val)
  continuous_toFun := by
    have hf : Continuous (fun p : level F r × Ioc (0 : ℝ) r => p.1.val) :=
      continuous_fst.subtype_val
    have ha := continuous_arc (F := F) hf continuous_snd.subtype_val
      (fun p => hr.trans_eq (show radius F p.1.val = r from p.1.property).symm)
      (fun p => (show radius F p.1.val = r from p.1.property).trans_lt hr1)
    exact (ha.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have ha := continuous_arc (F := F) (f := fun y : punctured F r => y.val)
      continuous_subtype_val (continuous_const (y := r))
      (fun y => y.property.1) (fun y => y.property.2.trans_lt hr1)
    exact ((ha.subtype_mk _).subtype_mk _).prodMk (((continuous_radius F).comp
      continuous_subtype_val.subtype_val).subtype_mk _)


theorem isOpen_tube (F : Submodule ℝ E) (r : ℝ) : IsOpen (tube F r) :=
  isOpen_lt ((continuous_radius F).comp continuous_subtype_val) continuous_const

/-- All points of the outer level are approached by the radial arcs from inside. -/
theorem frontier_tube (F : Submodule ℝ E) (hr : 0 < r) (hr1 : r < 1) :
    frontier (tube F r) = level F r := by
  rw [(isOpen_tube F r).frontier_eq]
  have hsub : closure (tube F r) ⊆ {x : S | radius F x ≤ r} :=
    closure_minimal (fun x (hx : radius F x < r) => show radius F x ≤ r from hx.le)
      (isClosed_le ((continuous_radius F).comp continuous_subtype_val) continuous_const)
  ext x
  constructor
  · exact fun h => le_antisymm (hsub h.1) (le_of_not_gt h.2)
  intro hx
  change radius F x = r at hx
  refine ⟨mem_closure_iff.mpr fun U ho hu => ?_, hx.not_lt⟩
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp ho
  have har : arc F x r = x := by rw [← hx, arc_self F (norm_eq_of_mem_sphere x)]
  have hcl : r ∈ closure (Ioo (0 : ℝ) r) := by rw [closure_Ioo hr.ne]; exact ⟨hr.le, le_rfl⟩
  have hw' : arc F x ⁻¹' W ∈ 𝓝 r :=
    (contDiffAt_arc F x hr.le hr1).continuousAt.preimage_mem_nhds
      (hw.mem_nhds (by rw [har]; exact hu))
  obtain ⟨t, ht, ht0, htr⟩ := mem_closure_iff_nhds.mp hcl _ hw'
  exact ⟨point x (hr.trans_eq hx.symm) (hx.trans_lt hr1) t ht0.le (htr.trans hr1), ht,
    (radius_arc (hr.trans_eq hx.symm) ht0.le).trans_lt htr⟩

/-- Squared normal length is smooth even on the central subsphere. -/
theorem contDiff_radius_sq (F : Submodule ℝ E) :
    ContDiff ℝ ∞ (fun x => radius F x ^ 2) :=
  Fᗮ.starProjection.contDiff.norm_sq ℝ

/-- Projecting the normal component to the tangent hyperplane gives a direction
of strict increase on each intermediate level. -/
theorem exists_fderiv_radius_sq_pos (hx : ‖x‖ = 1) (hp : 0 < radius F x)
    (hr : radius F x < 1) :
    ∃ v : E, ⟪x, v⟫ = 0 ∧ 0 < fderiv ℝ (fun y => radius F y ^ 2) x v := by
  refine ⟨Fᗮ.starProjection x - radius F x ^ 2 • x, ?_, ?_⟩
  · have h : ⟪x, Fᗮ.starProjection x⟫ = radius F x ^ 2 := by
      rw [real_inner_comm]
      exact Fᗮ.re_inner_starProjection_eq_normSq x
    rw [inner_sub_right, h, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
      one_pow, mul_one, sub_self]
  · have he : Fᗮ.starProjection (Fᗮ.starProjection x) = Fᗮ.starProjection x :=
      starProjection_eq_self_iff.mpr (Fᗮ.starProjection_apply_mem _)
    unfold radius
    rw [(Fᗮ.starProjection.hasFDerivAt (x := x)).norm_sq.fderiv, smul_apply, two_smul,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_sub, he, map_smul,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h := mul_pos (one_sub_sq_pos hp.le hr) (sq_pos_of_pos hp)
    unfold radius at h
    linarith

/-- Each intermediate level is regular for the squared normal length on the sphere. -/
theorem mfderiv_radius_sq_ne_zero {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (z : S) (hp : 0 < radius F z) (hr : radius F z < 1) :
    mfderiv (𝓡 n) 𝓘(ℝ) (fun x : S => radius F x ^ 2) z ≠ 0 := by
  obtain ⟨v, hv, hpos⟩ := exists_fderiv_radius_sq_pos (norm_eq_of_mem_sphere z) hp hr
  obtain ⟨w, hw⟩ :=
    exists_mvfderiv_sphere_pos (n := n) (contDiff_radius_sq F) z hv hpos
  change 0 < mvfderiv (𝓡 n) (fun x : S => radius F x ^ 2) z w at hw
  intro hz
  simp [mvfderiv, hz] at hw

/-- The tube frontier is a smoothly embedded hypersurface in the sphere. -/
theorem smoothEmbedding_frontier_tube {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (F : Submodule ℝ E) (hr : 0 < r) (hr1 : r < 1) :
    let A := frontier (tube F r)
    ∃ _ : ChartedSpace (Fin (n - 1) → ℝ) A,
      IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ A ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - 1) → ℝ) (𝓡 n) ∞ ((↑) : A → S) := by
  let f (x : S) := radius F x ^ 2
  have he : tube F r = {x : S | f x < r ^ 2} := by
    ext x
    exact (sq_lt_sq₀ (show 0 ≤ radius F x from norm_nonneg _) hr.le).symm
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f :=
    (contDiff_radius_sq F).contMDiff.comp contMDiff_coe_sphere
  rw [he]
  refine exists_smoothEmbedding_frontier_lt hf (r ^ 2) (fun x hx => ?_) (by simp)
  have hx' : radius F x = r := (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hx
  exact mfderiv_radius_sq_ne_zero x (hr.trans_eq hx'.symm) (hx'.trans_lt hr1)

theorem mem_closure_tube_iff (F : Submodule ℝ E) (hr : 0 < r) (hr1 : r < 1) (z : S) :
    z ∈ closure (tube F r) ↔ radius F z ≤ r := by
  rw [closure_eq_self_union_frontier, frontier_tube F hr hr1]
  change radius F z < r ∨ radius F z = r ↔ radius F z ≤ r
  exact le_iff_lt_or_eq.symm

/-- Extend the collar continuously to parameter zero on the entire family.
At zero all arcs with the same base point meet. -/
def radialFamily (F : Submodule ℝ E) (hr : 0 < r) (hr1 : r < 1) :
    C(level F r × Icc (0 : ℝ) r, ↥(closure (tube F r))) where
  toFun p := by
    have h : radius F p.1.val = r := p.1.property
    refine ⟨point p.1.val (h.symm ▸ hr) (h.symm ▸ hr1) p.2 p.2.property.1
      (p.2.property.2.trans_lt hr1), (mem_closure_tube_iff F hr hr1 _).mpr ?_⟩
    exact (radius_arc (hr.trans_eq h.symm) p.2.property.1).trans_le p.2.property.2
  continuous_toFun := by
    have ha := continuous_arc (F := F)
      (f := fun p : level F r × Icc (0 : ℝ) r => p.1.val)
      continuous_fst.subtype_val continuous_snd.subtype_val
      (fun p => hr.trans_eq (show radius F p.1.val = r from p.1.property).symm)
      (fun p => (show radius F p.1.val = r from p.1.property).trans_lt hr1)
    exact (ha.subtype_mk _).subtype_mk _

theorem radialFamily_apply (F : Submodule ℝ E) (hr : 0 < r) (hr1 : r < 1)
    (p : level F r × Icc (0 : ℝ) r) :
    (radialFamily F hr hr1 p).val.val = arc F p.1.val p.2 := rfl

theorem radialFamily_endpoints (F : Submodule ℝ E) (hr : 0 < r) (hr1 : r < 1)
    (z : level F r) :
    (radialFamily F hr hr1 (z, ⟨0, le_rfl, hr.le⟩)).val.val = base F z.val ∧
    (radialFamily F hr hr1 (z, ⟨r, hr.le, le_rfl⟩)).val = z.val := by
  refine ⟨arc_zero F z.val, Subtype.ext ?_⟩
  exact (congrArg (arc F z.val) (show radius F z.val = r from z.property).symm).trans
    (arc_self F (norm_eq_of_mem_sphere z.val))

/-- Each arc is regular, including at its two endpoints. Projection to the
normal direction has derivative equal to the normal unit vector. -/
theorem deriv_arc_ne_zero (hp : 0 < radius F x) (ht : 0 ≤ t) (ht1 : t < 1) :
    deriv (arc F x) t ≠ 0 := by
  have hd := (contDiffAt_arc F x ht ht1).differentiableAt (by simp)
  have h := Fᗮ.starProjection.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have he : Fᗮ.starProjection ∘ arc F x =
      fun u : ℝ => u • normalize (Fᗮ.starProjection x) :=
    funext (arc_snd F x)
  rw [he] at h
  have h' : HasDerivAt (fun u : ℝ => u • normalize (Fᗮ.starProjection x))
      (normalize (Fᗮ.starProjection x)) t := by
    simpa using (hasDerivAt_id t).smul_const (normalize (Fᗮ.starProjection x))
  intro hn
  have hne := h'.unique h
  rw [hn, map_zero, normalize_eq_zero_iff] at hne
  exact (norm_pos_iff.mp hp) hne

/-- The retraction, read as an ambient vector-valued map, is smooth throughout
the open neighborhood of the closed tube on which the base projection is nonzero. -/
theorem contMDiffOn_base {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (F : Submodule ℝ E) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (fun z : S => base F z) (tube F 1) := by
  intro z hz
  exact (((contDiffAt_base F (norm_eq_of_mem_sphere z) hz).contMDiffAt).comp z
    (contMDiff_coe_sphere z)).contMDiffWithinAt

theorem collar_symm_apply (F : Submodule ℝ E) (hr : 0 < r) (hr1 : r < 1)
    (y : punctured F r) :
    let p := (collar F hr hr1).symm y
    (p.1.val.val, p.2.val) = (arc F y.val r, radius F y.val) := rfl

/-- Joint smoothness in the boundary point and time, including time zero. -/
theorem contDiffAt_arc_prod (hx : ‖x‖ = 1) (hp : 0 < radius F x)
    (hr : radius F x < 1) (ht : 0 ≤ t) (ht1 : t < 1) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => arc F p.1 p.2) (x, t) := by
  have hq : ContDiffAt ℝ ∞ (fun p : E × ℝ => Fᗮ.starProjection p.1) (x, t) :=
    Fᗮ.starProjection.contDiff.contDiffAt.comp _ contDiffAt_fst
  have hu : ContDiffAt ℝ ∞ (fun p : E × ℝ => normalize (Fᗮ.starProjection p.1)) (x, t) :=
    ((hq.norm ℝ (norm_pos_iff.mp hp)).inv hp.ne').smul hq
  have hc : ContDiffAt ℝ ∞ (fun p : E × ℝ => Real.sqrt (1 - p.2 ^ 2)) (x, t) :=
    (contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt (one_sub_sq_pos ht ht1).ne'
  exact (hc.smul ((contDiffAt_base F hx hr).comp _ contDiffAt_fst)).add
    (contDiffAt_snd.smul hu)

/-- The inverse collar coordinates also extend smoothly near every point of
the punctured closed tube. -/
theorem contDiffAt_collar_inverse (hx : ‖x‖ = 1) (hp : 0 < radius F x)
    (hr : radius F x ≤ r) (hr1 : r < 1) :
    ContDiffAt ℝ ∞ (fun y => (arc F y r, radius F y)) x := by
  have ha := contDiffAt_arc_prod hx hp (hr.trans_lt hr1) (hp.le.trans hr) hr1
  exact (ha.comp x (contDiffAt_id.prodMk contDiffAt_const)).prodMk
    (Fᗮ.starProjection.contDiff.contDiffAt.norm ℝ (norm_pos_iff.mp hp))

end TopComb.SphereTube
