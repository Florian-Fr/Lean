module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Topology.MetricSpace.Length
public import TopComb.RiemannianMetrics.Coordinates
public import TopComb.RiemannianMetrics.IsometryRegularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distance

/-!
# Chapter 5, Section 1: metric coefficients and isometries

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Sections 5.1.3 and 5.1.4,
pp. 141–143.

A region with a Riemannian metric is a smooth manifold with a Riemannian metric, of dimension two
where coordinates `(x, y)` occur. A coordinate system is a map `φ` from an open set of `ℝ × ℝ`,
and `coeffE I φ`, `coeffF I φ`, `coeffG I φ` are its metric coefficients. The distance of a
Riemannian region is the infimum of the lengths of the curves (`IsRiemannianManifold`).
-/

public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold TopologicalSpace
open TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

namespace MetricGeometry

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace H Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]

/-- **Exercise 5.1.3** (p. 142): the metric coefficients in the coordinates `(u, v)` with
`x = x(u, v)`, `y = y(u, v)`. The coordinate system `(u, v)` is the map `φ ∘ (x, y)`. -/
theorem exercise_5_1_3 {φ : ℝ × ℝ → Ω} {x y : ℝ × ℝ → ℝ} {w : ℝ × ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ (x w, y w)) (hx : DifferentiableAt ℝ x w)
    (hy : DifferentiableAt ℝ y w) :
    let E' := coeffE I φ (x w, y w)
    let F' := coeffF I φ (x w, y w)
    let G' := coeffG I φ (x w, y w)
    let xu := fderiv ℝ x w (1, 0)
    let xv := fderiv ℝ x w (0, 1)
    let yu := fderiv ℝ y w (1, 0)
    let yv := fderiv ℝ y w (0, 1)
    coeffE I (fun w ↦ φ (x w, y w)) w = E' * xu ^ 2 + 2 * F' * (xu * yu) + G' * yu ^ 2 ∧
      coeffF I (fun w ↦ φ (x w, y w)) w =
        E' * (xu * xv) + F' * (xu * yv + yu * xv) + G' * (yu * yv) ∧
      coeffG I (fun w ↦ φ (x w, y w)) w = E' * xv ^ 2 + 2 * F' * (xv * yv) + G' * yv ^ 2 := by
  intro E' F' G' xu xv yu yv
  have h (a b : ℝ × ℝ) : coordMetric I (fun w ↦ φ (x w, y w)) w a b =
      E' * fderiv ℝ x w a * fderiv ℝ x w b + F' * fderiv ℝ x w a * fderiv ℝ y w b +
        F' * fderiv ℝ y w a * fderiv ℝ x w b + G' * fderiv ℝ y w a * fderiv ℝ y w b := by
    refine (coordMetric_comp (ψ := fun w ↦ (x w, y w)) hφ (hx.prodMk hy)).trans ?_
    rw [hx.fderiv_prodMk hy, coordMetric_prod]
    rfl
  refine ⟨(h _ _).trans ?_, (h _ _).trans ?_, (h _ _).trans ?_⟩ <;> ring

/-- **Formula (5.3)** (p. 142): the length of the curve `γ(t) = (x(t), y(t))` in coordinates. -/
theorem formula_5_3 {φ : ℝ × ℝ → Ω} {x y : ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ t ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ (x t, y t))
    (hx : ∀ t ∈ Ioo a b, DifferentiableAt ℝ x t) (hy : ∀ t ∈ Ioo a b, DifferentiableAt ℝ y t) :
    pathELength I (fun t ↦ φ (x t, y t)) a b = ∫⁻ t in Ioo a b, ENNReal.ofReal
      √(coeffE I φ (x t, y t) * deriv x t ^ 2 + 2 * coeffF I φ (x t, y t) * deriv x t * deriv y t +
        coeffG I φ (x t, y t) * deriv y t ^ 2) := by
  refine (pathELength_comp (c := fun t ↦ (x t, y t)) hφ
    fun t ht ↦ (hx t ht).prodMk (hy t ht)).trans ?_
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h : deriv (fun t ↦ (x t, y t)) t = (deriv x t, deriv y t) :=
    ((hx t ht).hasDerivAt.prodMk (hy t ht).hasDerivAt).deriv
  simp only [h, coordMetric_prod]
  congr 2
  ring

end Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

section Isometries

variable {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace H Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  {Ω' : Type*} [TopologicalSpace Ω'] [ChartedSpace H' Ω']
  [RiemannianBundle (fun x : Ω' ↦ TangentSpace J x)]

/-- **Definition 5.1.4** (p. 142): two regions are isometric if there is a diffeomorphism `ϕ` that
satisfies `⟪dϕ V, dϕ V⟫ = ⟪V, V⟫` for all tangent vectors `V`. A `RiemannianIsometry` is a
diffeomorphism that preserves the scalar products `⟪V, W⟫`. -/
theorem definition_5_1_4 : Nonempty (RiemannianIsometry I J Ω Ω') ↔
    ∃ ϕ : Diffeomorph I J Ω Ω' ∞, ∀ (x : Ω) (V : TangentSpace I x),
      (inner ℝ (mfderiv I J ϕ x V) (mfderiv I J ϕ x V) : ℝ) = inner ℝ V V := by
  refine ⟨fun ⟨ϕ⟩ ↦ ⟨ϕ.toDiffeomorph, fun x V ↦ ϕ.inner_mfderiv x V V⟩, fun ⟨ϕ, h⟩ ↦
    ⟨⟨ϕ, fun x V W ↦ ?_⟩⟩⟩
  have h1 := h x (V + W)
  rw [map_add, inner_add_add_self, inner_add_add_self, h, h, real_inner_comm V W,
    real_inner_comm (mfderiv I J ϕ x V)] at h1
  linarith

private theorem coordMetric_congr {φ ψ : ℝ × ℝ → Ω} {z : ℝ × ℝ} (h : φ =ᶠ[𝓝 z] ψ) (u w : ℝ × ℝ) :
    coordMetric I φ z u w = coordMetric I ψ z u w := by
  have h1 (a : ℝ × ℝ) : (coordVector I φ z a : E) = coordVector I ψ z a := by
    rw [coordVector_apply, coordVector_apply, h.mfderiv_eq]
    rfl
  exact inner_congr_point h.eq_of_nhds (h1 u) (h1 w)

omit [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : Ω' ↦ TangentSpace J x)] in
private theorem coordVector_mfderiv {φ : ℝ × ℝ → Ω} {f : Ω → Ω'} {z : ℝ × ℝ}
    (hf : MDifferentiableAt I J f (φ z)) (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ z) (u : ℝ × ℝ) :
    (coordVector J (f ∘ φ) z u : TangentSpace J (f (φ z))) =
      mfderiv I J f (φ z) (coordVector I φ z u) := by
  rw [coordVector_apply, mfderiv_comp z hf hφ]
  rfl

/-- **Definition 5.1.4**, in coordinates (p. 142): let `φ` and `ψ` be coordinate systems of two
surfaces with the same domain `D`. The map that sends each point to the point with the same
coordinates is an isometry if and only if the metric coefficients agree at all points of `D`. -/
theorem definition_5_1_4_coordinates [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold I ∞ Ω] [IsManifold J ∞ Ω'] (hE : Module.finrank ℝ E = 2)
    (hE' : Module.finrank ℝ E' = 2) {D : Set (ℝ × ℝ)} (hD : IsOpen D) {φ : ℝ × ℝ → Ω}
    {ψ : ℝ × ℝ → Ω'} (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ φ D) (hφD : BijOn φ D univ)
    (hφ' : ∀ z ∈ D, Function.Injective (coordVector I φ z))
    (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ ψ D) (hψD : BijOn ψ D univ)
    (hψ' : ∀ z ∈ D, Function.Injective (coordVector J ψ z)) :
    (∃ ϕ : RiemannianIsometry I J Ω Ω', ∀ z ∈ D, ϕ (φ z) = ψ z) ↔
      ∀ z ∈ D, coeffE J ψ z = coeffE I φ z ∧ coeffF J ψ z = coeffF I φ z ∧
        coeffG J ψ z = coeffG I φ z := by
  have hφd {z : ℝ × ℝ} (hz : z ∈ D) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ z :=
    (hφ.contMDiffAt (hD.mem_nhds hz)).mdifferentiableAt (by simp)
  constructor
  · rintro ⟨ϕ, hϕ⟩ z hz
    have h (u w : ℝ × ℝ) : coordMetric J ψ z u w = coordMetric I φ z u w := by
      have h1 : ψ =ᶠ[𝓝 z] ϕ ∘ φ := by
        filter_upwards [hD.mem_nhds hz] with y hy using (hϕ y hy).symm
      have hd : MDifferentiableAt I J ϕ (φ z) :=
        ϕ.toDiffeomorph.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      rw [coordMetric_congr h1]
      refine (congrArg₂ (fun a b : TangentSpace J (ϕ (φ z)) ↦ (inner ℝ a b : ℝ))
        (coordVector_mfderiv hd (hφd hz) u) (coordVector_mfderiv hd (hφd hz) w)).trans ?_
      exact ϕ.inner_mfderiv _ _ _
    exact ⟨h _ _, h _ _, h _ _⟩
  · intro h
    let g : Ω → ℝ × ℝ := Function.invFunOn φ D
    have hg (p : Ω) : g p ∈ D ∧ φ (g p) = p :=
      ⟨Function.invFunOn_mem (hφD.surjOn (mem_univ p)),
        Function.invFunOn_eq (hφD.surjOn (mem_univ p))⟩
    have hgφ {z : ℝ × ℝ} (hz : z ∈ D) : g (φ z) = z :=
      hφD.injOn (hg _).1 hz (hg _).2
    let f : Ω → Ω' := ψ ∘ g
    have hf : EqOn (f ∘ φ) ψ D := fun z hz ↦ congrArg ψ (hgφ hz)
    have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    have hloc : IsLocalDiffeomorph I J ∞ f := fun p ↦ by
      obtain ⟨hz, hp⟩ := hg p
      rw [← hp]
      exact isLocalDiffeomorphAt_of_eqOn_comp hD hz BoundarylessManifold.isInteriorPoint
        (by exact_mod_cast le_top) hf hψ (hψ' _ hz) (hfin.trans hE'.symm)
        (isLocalDiffeomorphAt_of_injective_mfderiv hφ hD hz BoundarylessManifold.isInteriorPoint
          (by exact_mod_cast le_top) (hφ' _ hz) (hfin.trans hE.symm))
    have hbij : Function.Bijective f := by
      refine ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩
      · rw [← (hg p).2, ← (hg q).2, hψD.injOn (hg p).1 (hg q).1 hpq]
      · obtain ⟨z, hz, rfl⟩ := hψD.surjOn (mem_univ q)
        exact ⟨φ z, hf hz⟩
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Diffeomorph I J Ω Ω' ∞, ⇑Φ = f :=
      ⟨_, hloc.coe_diffeomorphOfBijective hbij⟩
    refine ⟨⟨Φ, fun p V W ↦ ?_⟩, fun z hz ↦ (congrFun hΦ _).trans (hf hz)⟩
    rw [hΦ]
    obtain ⟨hz, hp⟩ := hg p
    generalize g p = z at hz hp
    subst hp
    have hsurj : Function.Surjective (coordVector I φ z) :=
      have : FiniteDimensional ℝ (TangentSpace I (φ z)) := inferInstanceAs (FiniteDimensional ℝ E)
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin.trans hE.symm)).1 (hφ' z hz)
    obtain ⟨u, rfl⟩ := hsurj V
    obtain ⟨w, rfl⟩ := hsurj W
    have hd : MDifferentiableAt I J f (φ z) := (hloc _).mdifferentiableAt (by simp)
    refine (congrArg₂ (fun a b : TangentSpace J (f (φ z)) ↦ (inner ℝ a b : ℝ))
      (coordVector_mfderiv hd (hφd hz) u) (coordVector_mfderiv hd (hφd hz) w)).symm.trans ?_
    change coordMetric J (f ∘ φ) z u w = coordMetric I φ z u w
    rw [coordMetric_congr (hf.eventuallyEq_of_mem (hD.mem_nhds hz)), coordMetric_prod,
      coordMetric_prod, (h z hz).1, (h z hz).2.1, (h z hz).2.2]

end Isometries

section Distance

variable [FiniteDimensional ℝ E] [I.Boundaryless] {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω]
  [IsManifold I ∞ Ω] [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]

section

variable [FiniteDimensional ℝ E'] [J.Boundaryless] {Ω' : Type*} [MetricSpace Ω']
  [ChartedSpace H' Ω'] [IsManifold J ∞ Ω'] [RiemannianBundle (fun x : Ω' ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : Ω' ↦ TangentSpace J x)]
  [IsRiemannianManifold J Ω']

/-- **Remark 5.1.5** (p. 142): a bijection between Riemannian regions preserves the distances if and
only if it is an isometry in the sense of Definition 5.1.4. In particular every isometry of the
length spaces is smooth. Completeness is not assumed. -/
theorem remark_5_1_5 (f : Ω ≃ Ω') :
    Isometry f ↔ ∃ ϕ : RiemannianIsometry I J Ω Ω', ⇑ϕ = f := by
  constructor
  · intro h
    exact ⟨riemannianIsometryOfIsometryEquiv I J ⟨f, h⟩, rfl⟩
  · rintro ⟨ϕ, hϕ⟩ x y
    rw [← hϕ, IsRiemannianManifold.out (I := J), IsRiemannianManifold.out (I := I)]
    exact ϕ.riemannianEDist_eq x y

/-- **Remark 5.1.5** (p. 142): Riemannian regions are isometric as length spaces if and only if they
are isometric in the sense of Definition 5.1.4. -/
theorem remark_5_1_5_isometric :
    Nonempty (Ω ≃ᵢ Ω') ↔ Nonempty (RiemannianIsometry I J Ω Ω') := by
  refine ⟨fun ⟨e⟩ ↦ ⟨riemannianIsometryOfIsometryEquiv I J e⟩, fun ⟨ϕ⟩ ↦ ?_⟩
  exact ⟨⟨ϕ.toDiffeomorph.toEquiv, (remark_5_1_5 (I := I) (J := J) _).2 ⟨ϕ, rfl⟩⟩⟩

end

open scoped TauCeti in
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] in
variable (I) in
/-- **Definition 5.1.6** (p. 143): a Riemannian manifold in the sense of the library is a length
space, and every point has an open neighbourhood `U` that is diffeomorphic by `Φ` to a region of
the model vector space, such that the given distance coincides near the point with the distance
of the Riemannian metric on `U` (that is, on the region, if the metric is carried over by `Φ`). -/
theorem definition_5_1_6 : IsLengthSpace Ω ∧
    ∀ p : Ω, ∃ (U : Opens Ω) (Φ : PartialDiffeomorph I 𝓘(ℝ, E) Ω E ∞), p ∈ U ∧ Φ.source = U ∧
      ∃ r > 0, ∀ x y : U, edist (x : Ω) p < r → edist (y : Ω) p < r →
        riemannianEDist I x y = edist (x : Ω) y := by
  refine ⟨isLengthSpace I, fun p ↦ ?_⟩
  let e := chartAt H p
  let U : Opens Ω := ⟨(chartAt H p).source, (chartAt H p).open_source⟩
  have hp : p ∈ U := mem_chart_source H p
  refine ⟨U, ⟨extChartAt I p, isOpen_extChartAt_source p, isOpen_extChartAt_target p, ?_, ?_⟩, hp,
    extChartAt_source I p, U.exists_eball_riemannianEDist_open_eq_edist ⟨p, hp⟩⟩
  · rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  · exact contMDiffOn_extChartAt_symm p

end Distance

end MetricGeometry
