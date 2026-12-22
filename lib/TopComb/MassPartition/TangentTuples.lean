module

public import TopComb.BorsukUlam
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# Tuples of unit tangent vectors on a sphere

The space of `l` unit vectors tangent to the sphere `S^{n+1}` at a common point is a compact
manifold of dimension `n(l + 1) + 1`. Reflection in the bisecting hyperplane identifies all tangent
spheres off one pole with the tangent sphere at that pole. Stereographic projection on the base
then gives a chart with values in `ℝ^{n+1} × (Sⁿ)^l`.

This manifold detects the degree of the top nonvanishing cohomology of the free configuration
space in Section 6 of arXiv:1502.02975.
-/

noncomputable section

open Set Metric Module TopologicalSpace
open scoped InnerProductSpace

namespace TopComb.MassPartition

open Examples

/-- The space of a point of `S^{n+1}` and an ordered family of `l` unit tangent vectors at it. -/
def tangentTuples (n l : ℕ) : Set (Sphere (n + 1) × (Fin l → Sphere (n + 1))) :=
  {t | ∀ i, ⟪t.1.val, (t.2 i).val⟫_ℝ = 0}

namespace TangentTuples

variable {n l : ℕ}

/-- Compactness follows from the closed orthogonality conditions. -/
instance (n l : ℕ) : CompactSpace (tangentTuples n l) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  unfold tangentTuples
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

local notation "E" => EuclideanSpace ℝ (Fin (n + 1 + 1))
local notation "B" => EuclideanSpace ℝ (Fin (n + 1))

/-- The reflection interchanging the pole `p` and the base point `x`. -/
def swap (p x : Sphere (n + 1)) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ (x.val - p.val))ᗮ.reflection

theorem swap_x (p x : Sphere (n + 1)) : swap p x x.val = p.val :=
  Submodule.reflection_sub ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere p).symm)

theorem swap_swap (p x : Sphere (n + 1)) (v : E) : swap p x (swap p x v) = v :=
  Submodule.reflection_reflection _ _

theorem swap_p (p x : Sphere (n + 1)) : swap p x p.val = x.val := by
  simpa only [swap_x] using swap_swap p x x.val

theorem continuous_swap {X : Type} [TopologicalSpace X] (p : Sphere (n + 1))
    {x : X → Sphere (n + 1)} {v : X → E} (hx : Continuous x) (hv : Continuous v)
    (hne : ∀ z, x z ≠ p) : Continuous fun z => swap p (x z) (v z) := by
  simp only [swap, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    RCLike.ofReal_real_eq_id, id_eq]
  have hn : ∀ z, ‖(x z).val - p.val‖ ^ 2 ≠ 0 :=
    fun z => pow_ne_zero _
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Subtype.val_injective.ne (hne z))))
  fun_prop (disch := exact hn)

/-- Coordinates in the hyperplane perpendicular to `p`. -/
def frame (p : Sphere (n + 1)) : (ℝ ∙ p.val)ᗮ ≃ₗᵢ[ℝ] B :=
  have : Fact (finrank ℝ E = n + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  (OrthonormalBasis.fromOrthogonalSpanSingleton (n + 1) (ne_zero_of_mem_unit_sphere p)).repr

/-- The unit tangent vector `v` at `x` in the coordinates with pole `p`. -/
def coord (p x v : Sphere (n + 1)) (hv : ⟪x.val, v.val⟫_ℝ = 0) : Sphere n :=
  ⟨frame p ⟨swap p x v.val, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by simpa only [swap_x] using ((swap p x).inner_map_map x.val v.val).trans hv)⟩, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact ((swap p x).norm_map _).trans (norm_eq_of_mem_sphere v)⟩

/-- The inverse coordinate map. -/
def vec (p x : Sphere (n + 1)) (v : Sphere n) : Sphere (n + 1) :=
  ⟨swap p x ((frame p).symm v.val), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Submodule.norm_coe,
      LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩

theorem inner_vec (p x : Sphere (n + 1)) (v : Sphere n) : ⟪x.val, (vec p x v).val⟫_ℝ = 0 := by
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp ((frame p).symm v.val).property
  simpa only [swap_p, vec] using ((swap p x).inner_map_map p.val ((frame p).symm v.val)).trans hv

theorem vec_coord (p x v : Sphere (n + 1)) (hv : ⟪x.val, v.val⟫_ℝ = 0) :
    vec p x (coord p x v hv) = v := by
  apply Subtype.ext
  simp only [vec, coord, LinearIsometryEquiv.symm_apply_apply, swap_swap]

theorem coord_vec (p x : Sphere (n + 1)) (v : Sphere n) :
    coord p x (vec p x v) (inner_vec p x v) = v := by
  apply Subtype.ext
  apply (frame p).symm.injective
  apply Subtype.ext
  simp only [coord, vec, LinearIsometryEquiv.symm_apply_apply, swap_swap]

/-- Trivializing the bundle of tangent tuples over an arbitrary set avoiding the pole. -/
def trivialization (p : Sphere (n + 1)) (S : Set (Sphere (n + 1))) (h : p ∉ S) (l : ℕ) :
    {t : tangentTuples n l | t.val.1 ∈ S} ≃ₜ S × (Fin l → Sphere n) where
  toFun t := (⟨t.val.val.1, t.property⟩,
    fun i => coord p t.val.val.1 (t.val.val.2 i) (t.val.property i))
  invFun z := ⟨⟨(z.1.val, fun i => vec p z.1.val (z.2 i)), fun i => inner_vec _ _ _⟩, z.1.property⟩
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (funext fun i => vec_coord p _ _ (t.val.property i))
  right_inv z := Prod.ext rfl (funext fun i => coord_vec p z.1.val (z.2 i))
  continuous_toFun := by
    refine Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_)
    unfold coord
    apply Continuous.subtype_mk
    refine (frame p).continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_swap p (by fun_prop) (by fun_prop)
      (fun t e => h (e ▸ t.property))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_)
    apply Continuous.subtype_mk
    exact continuous_swap p (by fun_prop) (by fun_prop)
      (fun z e => h (e ▸ z.1.property))

/-- A chart on the base sphere with one point removed. -/
def stereo (p : Sphere (n + 1)) : ↥({p}ᶜ : Set (Sphere (n + 1))) ≃ₜ B :=
  have : Fact (finrank ℝ E = n + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  (Homeomorph.setCongr (stereographic'_source (n := n + 1) p).symm).trans
    ((stereographic' (n + 1) p).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ _)))

/-- The open set above the punctured base sphere. -/
def patch (p : Sphere (n + 1)) (l : ℕ) : Opens (tangentTuples n l) :=
  ⟨{t | t.val.1 ∈ ({p}ᶜ : Set _)},
    isOpen_compl_singleton.preimage (continuous_fst.comp continuous_subtype_val)⟩

/-- Coordinates for the open set of tuples based away from `p`. -/
def patchHomeomorph (p : Sphere (n + 1)) (l : ℕ) :
    patch p l ≃ₜ B × (Fin l → Sphere n) :=
  (trivialization p {p}ᶜ (by simp) l).trans ((stereo p).prodCongr (.refl _))

/-- At each point use the chart with pole antipodal to its base point. -/
def coordinates (t : tangentTuples n l) :
    OpenPartialHomeomorph (tangentTuples n l) (B × (Fin l → Sphere n)) :=
  ((patch (-t.val.1) l).openPartialHomeomorphSubtypeCoe
    ⟨⟨t, ne_neg_of_mem_unit_sphere ℝ t.val.1⟩⟩).symm.transHomeomorph (patchHomeomorph _ _)

@[instance_reducible]
def patchCharts (n l : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1)) × (Fin l → Sphere n)) (tangentTuples n l) where
  atlas := Set.range coordinates
  chartAt := coordinates
  mem_chart_source t := by
    simp only [coordinates, OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]
    exact ne_neg_of_mem_unit_sphere ℝ t.val.1
  chart_mem_atlas t := ⟨t, rfl⟩

/-- Euclidean chart structure on the tangent tuples. -/
@[instance_reducible]
def charts (n l : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1)) × (Fin l → EuclideanSpace ℝ (Fin n)))
      (tangentTuples n l) :=
  letI := patchCharts n l
  letI : ChartedSpace (Fin l → EuclideanSpace ℝ (Fin n)) (Fin l → Sphere n) :=
    piChartedSpace (fun _ : Fin l => EuclideanSpace ℝ (Fin n)) (fun _ : Fin l => Sphere n)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1)) × (Fin l → EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin (n + 1)) × (Fin l → Sphere n)) :=
    prodChartedSpace _ _ _ _
  ChartedSpace.comp _ (EuclideanSpace ℝ (Fin (n + 1)) × (Fin l → Sphere n)) _

end TangentTuples

end TopComb.MassPartition
