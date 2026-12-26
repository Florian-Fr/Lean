module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.Circle.Normalize

/-!
# Boundary points of surfaces and punctured neighbourhoods

Let `S` be a topological surface with boundary, that is, a space with charts in the closed
half-plane. A point `p` is a boundary point if and only if every neighbourhood of `p` contains a
neighbourhood `V` such that `V \ {p}` is contractible
(`isBoundaryPoint_iff_exists_contractibleSpace_diff`). For the proof a punctured half disc around a
boundary point is star-shaped, and a small circle around an interior point is not contractible in
the complement of the point.

It is necessary to ask for small neighbourhoods: a sphere has no boundary points, but the complement
of a point is contractible.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 9.1.27 (1).
-/

@[expose] public section

open Real Set Filter Metric
open scoped Topology Manifold

namespace TopComb.NormalBalls

/-- A space `Y` is not contractible if the identity of the circle factors through `Y`. -/
theorem not_contractibleSpace_of_circle {Y : Type*} [TopologicalSpace Y] (f : C(Circle, Y))
    (g : C(Y, Circle)) (h : ∀ z, g (f z) = z) : ¬ContractibleSpace Y := by
  intro hY
  refine _root_.Circle.not_contractibleSpace ((contractible_iff_id_nullhomotopic _).2 ?_)
  have h1 := ((id_nullhomotopic Y).comp_left f).comp_right g
  have h2 : g.comp ((ContinuousMap.id Y).comp f) = ContinuousMap.id Circle :=
    ContinuousMap.ext h
  rwa [h2] at h1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {p : S}

/-- A boundary point has arbitrarily small neighbourhoods `V` such that `V \ {p}` is contractible:
half discs in a chart. -/
theorem exists_contractibleSpace_diff_of_isBoundaryPoint (hp : (𝓡∂ 2).IsBoundaryPoint p) {W : Set S}
    (hW : W ∈ 𝓝 p) : ∃ V ∈ 𝓝 p, V ⊆ W ∧ ContractibleSpace (V \ {p} : Set S) := by
  set e := extChartAt (𝓡∂ 2) p with he
  have hpe : p ∈ e.source := mem_extChartAt_source p
  have hp0 : (e p) 0 = 0 := by
    have h := hp
    rw [ModelWithCorners.isBoundaryPoint_iff,
      frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact (show 0 = (e p) 0 from h).symm
  -- a small half disc in the target of the chart
  have h1 : e.target ∈ 𝓝[range (𝓡∂ 2)] e p := extChartAt_target_mem_nhdsWithin p
  have h2 : e.symm ⁻¹' W ∈ 𝓝 (e p) :=
    (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).preimage_mem_nhds (by
      rw [extChartAt_to_inv]; exact hW)
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem h1 (mem_nhdsWithin_of_mem_nhds h2))
  set D := ball (e p) ε ∩ range (𝓡∂ 2) with hD
  have hDt : D ⊆ e.target := fun y hy => (h3 hy).1
  have hpD : e p ∈ D := ⟨mem_ball_self hε, extChartAt_target_subset_range p (e.map_source hpe)⟩
  have hV : e.source ∩ e ⁻¹' ball (e p) ε ∈ 𝓝 p := inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds (ball_mem_nhds _ hε))
  have hVD {x : S} (hx : x ∈ e.source ∩ e ⁻¹' ball (e p) ε) : e x ∈ D :=
    ⟨hx.2, extChartAt_target_subset_range p (e.map_source hx.1)⟩
  refine ⟨_, hV, fun x hx => ?_, ?_⟩
  · have := (h3 (hVD hx)).2
    rwa [mem_preimage, e.left_inv hx.1] at this
  -- the chart is a homeomorphism from the punctured neighbourhood to the punctured half disc
  let φ : ((e.source ∩ e ⁻¹' ball (e p) ε) \ {p} : Set S) ≃ₜ
      (D \ {e p} : Set (EuclideanSpace ℝ (Fin 2))) :=
    { toFun := fun x => ⟨e x, hVD x.2.1, fun h => x.2.2 (e.injOn x.2.1.1 hpe h)⟩
      invFun := fun y => ⟨e.symm y, ⟨e.map_target (hDt y.2.1), by
        rw [mem_preimage, e.right_inv (hDt y.2.1)]; exact y.2.1.1⟩, fun h => y.2.2 (by
          exact (e.right_inv (hDt y.2.1)).symm.trans (congrArg e (mem_singleton_iff.1 h)))⟩
      left_inv := fun x => Subtype.ext (e.left_inv x.2.1.1)
      right_inv := fun y => Subtype.ext (e.right_inv (hDt y.2.1))
      continuous_toFun := ((continuousOn_extChartAt p).comp_continuous continuous_subtype_val
        fun x => x.2.1.1).subtype_mk _
      continuous_invFun := ((continuousOn_extChartAt_symm p).comp_continuous continuous_subtype_val
        fun y => hDt y.2.1).subtype_mk _ }
  -- the punctured half disc is star-shaped
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (ε / 2)
  have hv0 : v 0 = ε / 2 := by simp [v]
  have hv : ‖v‖ = ε / 2 := by simp [v, abs_of_pos hε]
  have hq : e p + v ∈ D \ {e p} := by
    refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv]; exact half_lt_self hε
    · rw [range_modelWithCornersEuclideanHalfSpace]
      change 0 ≤ (e p + v) 0
      rw [PiLp.add_apply, hp0, hv0]; positivity
    · have : v = 0 := by simpa using h
      rw [this, norm_zero] at hv
      linarith
  have hconv : Convex ℝ D := (convex_ball _ _).inter (by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact convex_halfSpace_ge (f := fun y : EuclideanSpace ℝ (Fin 2) => y 0)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
  have hstar : StarConvex ℝ (e p + v) (D \ {e p}) := by
    intro y hy a b ha hb hab
    refine ⟨hconv hq.1 hy.1 ha hb hab, fun h => ?_⟩
    have hy0 : 0 ≤ y 0 := by
      have := hy.1.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at this
    have h4 : a * (ε / 2) + b * y 0 = 0 := by
      have h5 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (mem_singleton_iff.1 h)
      simpa [PiLp.add_apply, PiLp.smul_apply, hp0, hv0] using h5
    have ha0 : a = 0 := by
      have : a * (ε / 2) ≤ 0 := by nlinarith [mul_nonneg hb hy0]
      nlinarith
    rw [ha0, zero_add] at hab
    refine hy.2 ?_
    rw [mem_singleton_iff, ha0, hab, zero_smul, one_smul, zero_add] at h
    exact h
  have := hstar.contractibleSpace ⟨_, hq⟩
  exact φ.contractibleSpace

/-- The plane as the complex plane. -/
private def planeToComplex : C(EuclideanSpace ℝ (Fin 2), ℂ) where
  toFun y := ⟨y 0, y 1⟩
  continuous_toFun := by
    have h : Continuous fun y : EuclideanSpace ℝ (Fin 2) =>
        ((y 0 : ℝ) : ℂ) + (y 1 : ℝ) * Complex.I := by fun_prop
    exact h.congr fun y => (Complex.mk_eq_add_mul_I _ _).symm

/-- A small punctured neighbourhood of an interior point is not contractible. -/
theorem not_contractibleSpace_diff_of_isInteriorPoint (hp : (𝓡∂ 2).IsInteriorPoint p) {V : Set S}
    (hV : V ∈ 𝓝 p) (hVs : V ⊆ (extChartAt (𝓡∂ 2) p).source) :
    ¬ContractibleSpace (V \ {p} : Set S) := by
  set e := extChartAt (𝓡∂ 2) p with he
  have hpe : p ∈ e.source := mem_extChartAt_source p
  -- a small disc in the target of the chart
  have h1 : e.target ∈ 𝓝 (e p) := by
    have h := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hp)] at h
  have h2 : e.symm ⁻¹' V ∈ 𝓝 (e p) :=
    (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).preimage_mem_nhds (by
      rw [extChartAt_to_inv]; exact hV)
  obtain ⟨ρ, hρ, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem h1 h2)
  -- the circle of radius `ρ`
  let w : Circle → EuclideanSpace ℝ (Fin 2) := fun z => !₂[ρ * (z : ℂ).re, ρ * (z : ℂ).im]
  have hw (z : Circle) : ‖w z‖ = ρ := by
    have h4 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      linarith
    refine (sq_eq_sq₀ (norm_nonneg _) hρ.le).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [w, norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ρ ^ 2 * h4
  have hwc : Continuous w := by fun_prop
  have hwm (z : Circle) : e p + w z ∈ e.target ∩ e.symm ⁻¹' V := h3 (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hw])
  have hcm (z : Circle) : e.symm (e p + w z) ∈ V \ {p} := ⟨(hwm z).2, fun h => by
    have h4 := e.right_inv (hwm z).1
    rw [mem_singleton_iff.1 h] at h4
    have h5 : w z = 0 := by simpa using h4.symm
    have := hw z
    rw [h5, norm_zero] at this
    exact hρ.ne this⟩
  have hfc : Continuous fun z => e.symm (e p + w z) :=
    (continuousOn_extChartAt_symm p).comp_continuous (continuous_const.add hwc) fun z => (hwm z).1
  let f : C(Circle, (V \ {p} : Set S)) := ⟨fun z => ⟨e.symm (e p + w z), hcm z⟩, hfc.subtype_mk _⟩
  -- the direction of a point as seen from `p`
  have hec : Continuous fun x : (V \ {p} : Set S) => e x :=
    (continuousOn_extChartAt p).comp_continuous continuous_subtype_val fun x => hVs x.2.1
  let g : C((V \ {p} : Set S), ℂ) :=
    planeToComplex.comp ⟨fun x => e x - e p, hec.sub continuous_const⟩
  have hg (x : (V \ {p} : Set S)) : g x ≠ 0 := fun h => x.2.2 (e.injOn (hVs x.2.1) hpe (by
    have a0 : (e x - e p) 0 = 0 := congrArg Complex.re h
    have a1 : (e x - e p) 1 = 0 := congrArg Complex.im h
    rw [← sub_eq_zero]
    ext i
    fin_cases i
    · exact a0
    · exact a1))
  refine not_contractibleSpace_of_circle f (g.normalizeToCircle hg) fun z => Circle.ext ?_
  rw [ContinuousMap.coe_normalizeToCircle_apply]
  have hgf : g (f z) = (ρ : ℂ) * z := by
    have h4 : e (f z) - e p = w z := by
      change e (e.symm (e p + w z)) - e p = _
      rw [e.right_inv (hwm z).1, add_sub_cancel_left]
    change planeToComplex (e (f z) - e p) = _
    rw [h4]
    apply Complex.ext <;> simp [w, planeToComplex]
  rw [hgf, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_eq_abs, abs_of_pos hρ]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hρ.ne')

/-- **Boundary points of surfaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 9.1.27 (1)): a point `p` of a surface with boundary is a boundary point if and only
if it has arbitrarily small neighbourhoods `V` such that `V \ {p}` is contractible. -/
theorem isBoundaryPoint_iff_exists_contractibleSpace_diff : (𝓡∂ 2).IsBoundaryPoint p ↔
    ∀ W ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ W ∧ ContractibleSpace (V \ {p} : Set S) := by
  refine ⟨fun h W hW => exists_contractibleSpace_diff_of_isBoundaryPoint h hW, fun h => ?_⟩
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  intro hp
  obtain ⟨V, hV, hVs, hc⟩ := h _ (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p)
  exact not_contractibleSpace_diff_of_isInteriorPoint hp hV hVs hc

end TopComb.NormalBalls
