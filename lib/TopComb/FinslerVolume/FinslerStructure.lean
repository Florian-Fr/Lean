module

public import TopComb.FinslerVolume.NormVolume
public import TopComb.MetricCurves.FinslerLength
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finsler structures on manifolds

A Finsler structure on a manifold `M` without boundary is a norm on every tangent space that depends
continuously on the tangent vector (`FinslerStructure`). The length of a continuously differentiable
path is the integral of the norms of its velocity vectors (`FinslerStructure.length`), and the
distance is the infimum of the lengths of paths (`FinslerStructure.edist`).

## Main results

* `FinslerStructure.comap`: the Finsler structure induced by a continuously differentiable map with
  injective differentials, for example on an open subset.
* `FinslerStructure.isFinsler_read`: in a local parametrization a Finsler structure is a
  continuous function `G(x, v)` that is a norm in `v`.
* `FinslerStructure.eventually_norm_le_edist`: near a point `q` the distance from `q` is at least
  the distance in the tangent space, up to a factor close to one.
* `FinslerStructure.edist_le_of_norm_mfderiv_le`, `FinslerStructure.norm_mfderiv_le`: a
  continuously differentiable map does not increase distances if and only if its differentials do
  not increase norms.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Sections 5.1.1 and 5.5.3
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Filter
open scoped ENNReal NNReal Manifold Topology ContDiff

namespace TopComb.FinslerVolume

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]

/-- A **Finsler structure** on a manifold `M` modelled on the normed space `E`: a norm on every
tangent space, which is a continuous function on the tangent bundle. -/
structure FinslerStructure [IsManifold 𝓘(ℝ, E) 1 M] where
  /-- The norm on the tangent space at a point. -/
  norm (x : M) : Seminorm ℝ (TangentSpace 𝓘(ℝ, E) x)
  definite (x : M) : IsDefinite (norm x)
  continuous : Continuous fun v : TangentBundle 𝓘(ℝ, E) M ↦ norm v.proj v.snd

namespace FinslerStructure

variable {E M} [IsManifold 𝓘(ℝ, E) 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]

/-! ### Length and distance -/

/-- The length of the path `γ` on `[a, b]`. -/
noncomputable def length (Φ : FinslerStructure E M) (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  letI : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨fun v ↦ ENNReal.ofReal (Φ.norm x v)⟩
  pathELength 𝓘(ℝ, E) γ a b

/-- The distance of a Finsler structure: the infimum of the lengths of the continuously
differentiable paths that join two points. -/
noncomputable def edist (Φ : FinslerStructure E M) (x y : M) : ℝ≥0∞ :=
  letI : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨fun v ↦ ENNReal.ofReal (Φ.norm x v)⟩
  riemannianEDist 𝓘(ℝ, E) x y

/-- The norms of a Finsler structure, as extended norms of the tangent spaces, are homogeneous. -/
theorem ofReal_norm_smul (Φ : FinslerStructure E M) (x : M) (c : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    ENNReal.ofReal (Φ.norm x (c • v)) = ‖c‖ₑ * ENNReal.ofReal (Φ.norm x v) := by
  rw [map_smul_eq_mul, ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]

theorem length_eq (Φ : FinslerStructure E M) (γ : ℝ → M) (a b : ℝ) :
    Φ.length γ a b =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (Φ.norm (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ))) := by
  let : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨fun v ↦ ENNReal.ofReal (Φ.norm x v)⟩
  exact pathELength_eq_lintegral_mfderiv_Ioo

theorem length_mono (Φ : FinslerStructure E M) (γ : ℝ → M) {a b a' b' : ℝ} (h : a' ≤ a)
    (h' : b ≤ b') : Φ.length γ a b ≤ Φ.length γ a' b' := by
  let : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨fun v ↦ ENNReal.ofReal (Φ.norm x v)⟩
  exact pathELength_mono h h'

theorem edist_le_length (Φ : FinslerStructure E M) {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) (hab : a ≤ b) :
    Φ.edist (γ a) (γ b) ≤ Φ.length γ a b := by
  let : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨fun v ↦ ENNReal.ofReal (Φ.norm x v)⟩
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨Φ.ofReal_norm_smul x⟩
  exact riemannianEDist_le_pathELength hγ rfl rfl hab

theorem exists_length_lt (Φ : FinslerStructure E M) {x y : M} {r : ℝ≥0∞} (hr : Φ.edist x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) ∧
      Φ.length γ 0 1 < r := by
  let : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨fun v ↦ ENNReal.ofReal (Φ.norm x v)⟩
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨Φ.ofReal_norm_smul x⟩
  exact exists_lt_of_riemannianEDist_lt hr

@[simp]
theorem edist_self (Φ : FinslerStructure E M) (x : M) : Φ.edist x x = 0 := by
  let : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨fun v ↦ ENNReal.ofReal (Φ.norm x v)⟩
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨Φ.ofReal_norm_smul x⟩
  exact riemannianEDist_self

theorem edist_comm (Φ : FinslerStructure E M) (x y : M) : Φ.edist x y = Φ.edist y x := by
  let : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨fun v ↦ ENNReal.ofReal (Φ.norm x v)⟩
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨Φ.ofReal_norm_smul x⟩
  exact riemannianEDist_comm

theorem edist_triangle (Φ : FinslerStructure E M) (x y z : M) :
    Φ.edist x z ≤ Φ.edist x y + Φ.edist y z := by
  let : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨fun v ↦ ENNReal.ofReal (Φ.norm x v)⟩
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ ⟨Φ.ofReal_norm_smul x⟩
  exact riemannianEDist_triangle

/-- A continuously differentiable map does not increase distances if its differentials do not
increase norms. -/
theorem edist_le_of_norm_mfderiv_le (Φ : FinslerStructure E M) (Ψ : FinslerStructure E N)
    {θ : M → N} (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 θ)
    (h : ∀ x v, Ψ.norm (θ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ x v) ≤ Φ.norm x v) (x y : M) :
    Ψ.edist (θ x) (θ y) ≤ Φ.edist x y := by
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨γ, rfl, rfl, hγ, hlt⟩ := Φ.exists_length_lt hr
  refine (Ψ.edist_le_length (hθ.comp_contMDiffOn hγ) zero_le_one).trans_lt (lt_of_le_of_lt ?_ hlt)
  rw [length_eq, length_eq]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t :=
    (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp t (hθ.mdifferentiableAt one_ne_zero) h1]
  exact h (γ t) _

/-! ### Induced structures -/

/-- The Finsler structure induced by a continuously differentiable map with injective
differentials. -/
noncomputable def comap (Φ : FinslerStructure E N) (θ : M → N) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 θ)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ x)) : FinslerStructure E M where
  norm x := (Φ.norm (θ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ x).toLinearMap
  definite x := (Φ.definite (θ x)).comp (hinj x)
  continuous := Φ.continuous.comp (hθ.continuous_tangentMap le_rfl)

theorem comap_norm_apply (Φ : FinslerStructure E N) (θ : M → N)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 θ)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ x)) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (Φ.comap θ hθ hinj).norm x v = Φ.norm (θ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ x v) := rfl

/-- A Finsler structure read in a parametrization `φ : E → M`: the seminorm
`v ↦ Φ(dφ_x v)` on `E`. -/
noncomputable def read (Φ : FinslerStructure E M) (φ : E → M) (x : E) : Seminorm ℝ E :=
  Seminorm.comp (E := E) (Φ.norm (φ x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x).toLinearMap

theorem read_apply (Φ : FinslerStructure E M) (φ : E → M) (x v : E) :
    Φ.read φ x v = Φ.norm (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v) := rfl

theorem isDefinite_read (Φ : FinslerStructure E M) {φ : E → M} {x : E}
    (h : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x)) : IsDefinite (Φ.read φ x) :=
  IsDefinite.comp (V := E) (Φ.definite (φ x)) h

/-- In a local parametrization a Finsler structure is a continuous function that is a norm in the
second variable. -/
theorem isFinsler_read (Φ : FinslerStructure E M) {φ : E → M} {Ω : Set E} (hΩ : IsOpen Ω)
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ Ω)
    (hinj : ∀ x ∈ Ω, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x)) :
    MetricCurves.IsFinsler (fun x v ↦ Φ.read φ x v) Ω where
  continuousOn := by
    have h1 := hφ.continuousOn_tangentMapWithin le_rfl hΩ.uniqueMDiffOn
    have h2 : ContinuousOn (fun z : E × E ↦ (TotalSpace.mk z.1 z.2 : TangentBundle 𝓘(ℝ, E) E))
        (Ω ×ˢ univ) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.continuousOn
    refine (Φ.continuous.comp_continuousOn (h1.comp h2 fun z hz ↦ hz.1)).congr fun z hz ↦ ?_
    change _ = Φ.norm (φ z.1) (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ Ω z.1 z.2)
    rw [mfderivWithin_of_isOpen hΩ hz.1]
    rfl
  smul x k v := map_smul_eq_mul (Φ.read φ x) k v
  pos x hx v hv := (Φ.isDefinite_read (hinj x hx)).pos hv

/-- The chart at a point `q` and its inverse: the inverse is a local parametrization with injective
differentials. -/
theorem injective_mfderiv_chartAt_symm (q : M) {x : E} (hx : x ∈ (chartAt E q).target) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E q).symm x) :=
  LinearMap.ker_eq_bot.1 ((mdifferentiable_chart q).symm.ker_mfderiv_eq_bot hx)

theorem isFinsler_read_chartAt_symm (Φ : FinslerStructure E M) (q : M) :
    MetricCurves.IsFinsler (fun x v ↦ Φ.read (chartAt E q).symm x v) (chartAt E q).target :=
  Φ.isFinsler_read (chartAt E q).open_target (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)))
    fun _ hx ↦ injective_mfderiv_chartAt_symm q hx

/-! ### Distances near a point -/

/-- The norm of the velocity vector of a curve, read in a parametrization. -/
theorem norm_mfderiv_curve (Φ : FinslerStructure E M) {φ : E → M} {γ : ℝ → M} {η : ℝ → E} {s : ℝ}
    (h : γ =ᶠ[𝓝 s] φ ∘ η) (hη : DifferentiableAt ℝ η s)
    (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (η s)) :
    Φ.norm (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s (1 : ℝ)) = Φ.read φ (η s) (deriv η s) := by
  have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s (1 : ℝ) : E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (η s) (deriv η s) : E) := by
    refine (DFunLike.congr_fun h.mfderiv_eq (1 : ℝ)).trans ?_
    refine (DFunLike.congr_fun (mfderiv_comp s hφ hη.mdifferentiableAt) (1 : ℝ)).trans ?_
    refine congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (η s)) ?_
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η s = fderiv ℝ η s := mfderiv_eq_fderiv
    exact (DFunLike.congr_fun h2 (1 : ℝ)).trans
      (fderiv_apply_one_eq_deriv : fderiv ℝ η s 1 = deriv η s)
  exact congrArg₂ (fun (x : M) (v : E) ↦ Φ.norm x v) h.self_of_nhds h1

/-- The length of a path that stays in the domain of a chart, in which the norms are at least
`C⁻¹` times the norm `p`. -/
theorem ofReal_sub_le_mul_length [FiniteDimensional ℝ E] (Φ : FinslerStructure E M) (q : M)
    {p : Seminorm ℝ E} (hp : IsDefinite p) {C : ℝ} (hC : 0 ≤ C) {W : Set M}
    (hWs : W ⊆ (chartAt E q).source)
    (hW : ∀ y ∈ W, ∀ v, p v ≤ C * Φ.read (chartAt E q).symm (chartAt E q y) v) {γ : ℝ → M} {t : ℝ}
    (ht : 0 ≤ t) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 t)) (hγW : MapsTo γ (Icc 0 t) W) :
    ENNReal.ofReal (p (chartAt E q (γ t) - chartAt E q (γ 0))) ≤
      ENNReal.ofReal C * Φ.length γ 0 t := by
  obtain ⟨E', _, _, e, he⟩ := hp.exists_continuousLinearEquiv
  let ψ := chartAt E q
  let η : ℝ → E := ψ ∘ γ
  have hη : ContDiffOn ℝ 1 η (Icc 0 t) := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (I := 𝓘(ℝ, E))).comp hγ fun s hs ↦ hWs (hγW hs))
  have h1 := eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
    (e.contDiff.comp_contDiffOn hη) ht
  have h2 : ‖(e ∘ η) t - (e ∘ η) 0‖ₑ = ENNReal.ofReal (p (ψ (γ t) - ψ (γ 0))) := by
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, ← ofReal_norm, he]
    rfl
  rw [h2] at h1
  refine h1.trans ?_
  rw [length_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    restrict_Ioo_eq_restrict_Icc.symm]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  have hsI : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
  have hnhds : Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hηd : DifferentiableAt ℝ η s :=
    ((hη s hsI).contDiffAt hnhds).differentiableAt one_ne_zero
  have h3 : derivWithin (e ∘ η) (Icc 0 t) s = e (deriv η s) := by
    rw [derivWithin_of_mem_nhds hnhds]
    exact (e.hasFDerivAt.comp_hasDerivAt s hηd.hasDerivAt).deriv
  have h4 : γ =ᶠ[𝓝 s] ψ.symm ∘ η := by
    filter_upwards [hnhds] with u hu using (ψ.left_inv (hWs (hγW hu))).symm
  have hs' : η s ∈ ψ.target := ψ.map_source (hWs (hγW hsI))
  rw [h3, ← ofReal_norm, he, ← ENNReal.ofReal_mul hC,
    Φ.norm_mfderiv_curve h4 hηd (mdifferentiableAt_atlas_symm (chart_mem_atlas E q) hs')]
  exact ENNReal.ofReal_le_ofReal (hW (γ s) (hγW hsI) _)

/-- **Lower bound of the distance.** Near a point `q` the distance from `q` is at least the
distance `Φ_q(y - q)`, measured in a chart, up to a factor close to one. -/
theorem eventually_norm_le_edist [FiniteDimensional ℝ E] [T2Space M] (Φ : FinslerStructure E M)
    (q : M) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ y in 𝓝 q, ENNReal.ofReal
      (Φ.read (chartAt E q).symm (chartAt E q q) (chartAt E q y - chartAt E q q)) ≤
        ENNReal.ofReal C * Φ.edist q y := by
  have := FiniteDimensional.proper ℝ E
  set ψ := chartAt E q with hψ
  have hq : q ∈ ψ.source := mem_chart_source E q
  have hqt : ψ q ∈ ψ.target := ψ.map_source hq
  set p := Φ.read ψ.symm (ψ q) with hpdef
  have hp : IsDefinite p := Φ.isDefinite_read (injective_mfderiv_chartAt_symm q hqt)
  have hpc : Continuous p := hp.continuous
  obtain ⟨c, hc, C', -, hb⟩ := hp.exists_bounds
  -- A `p`-ball of radius `r` around `ψ q` in which the norms are comparable.
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (ψ.open_target.mem_nhds hqt)
    ((Φ.isFinsler_read_chartAt_symm q).eventually_le_mul ψ.open_target hqt hC))
  set r := c * ρ
  have hr : 0 < r := by positivity
  have hsub {z : E} (hz : p (z - ψ q) < r) : z ∈ ψ.target ∧
      ∀ v, p v ≤ C * Φ.read ψ.symm z v := by
    have h1 : z ∈ Metric.ball (ψ q) ρ := by
      rw [mem_ball_iff_norm]
      exact lt_of_mul_lt_mul_left ((hb _).1.trans_lt hz) hc.le
    exact ⟨(hball h1).1, fun v ↦ ((hball h1).2 v).2⟩
  let W : Set M := ψ.source ∩ ψ ⁻¹' {z | p (z - ψ q) < r}
  have hWo : IsOpen W := ψ.isOpen_inter_preimage
    (isOpen_lt (hpc.comp (continuous_id.sub continuous_const)) continuous_const)
  have hqW : q ∈ W := ⟨hq, by simpa using hr⟩
  filter_upwards [hWo.mem_nhds hqW] with y hy
  by_contra! hcon
  -- A path from `q` to `y` that is too short.
  have hC0 : 0 < C := one_pos.trans hC
  have hlt : Φ.edist q y < ENNReal.ofReal (p (ψ y - ψ q)) / ENNReal.ofReal C := by
    rw [ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.ofReal_pos.2 hC0).ne')
      (.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact hcon
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Φ.exists_length_lt hlt
  rw [ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.ofReal_pos.2 hC0).ne')
      (.inl ENNReal.ofReal_ne_top),
    mul_comm] at hlen
  have key {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hW : MapsTo γ (Icc 0 t) W) :
      p (ψ (γ t) - ψ q) < p (ψ y - ψ q) := by
    have h2 := Φ.ofReal_sub_le_mul_length q hp hC0.le (W := W) inter_subset_left
      (fun y hy ↦ (hsub hy.2).2) ht.1 (hγ.mono (Icc_subset_Icc_right ht.2)) hW
    rw [h0] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (apply_nonneg p _)).1
      ((h2.trans (mul_le_mul_right (Φ.length_mono γ le_rfl ht.2) _)).trans_lt hlen)
  -- The path does not leave `W`.
  have hmaps : MapsTo γ (Icc 0 1) W := by
    by_contra hnot
    let Z : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Wᶜ
    have hZc : IsCompact Z :=
      isCompact_Icc.of_isClosed_subset
        (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hWo.isClosed_compl)
        inter_subset_left
    have hZne : Z.Nonempty := by
      simp only [MapsTo, not_forall] at hnot
      obtain ⟨t, ht, htW⟩ := hnot
      exact ⟨t, ht, htW⟩
    have hT := hZc.sInf_mem hZne
    set T := sInf Z
    have hT0 : 0 < T := by
      refine hT.1.1.lt_of_ne fun h ↦ hT.2 ?_
      rw [← h, h0]
      exact hqW
    have hbefore {t : ℝ} (ht : t ∈ Ico 0 T) : γ t ∈ W := by
      by_contra h
      exact (csInf_le hZc.bddBelow ⟨⟨ht.1, ht.2.le.trans hT.1.2⟩, h⟩).not_gt ht.2
    -- The compact set of points of `W` that are at most as far from `q` as `y`.
    let K : Set M := ψ.symm '' {z | p (z - ψ q) ≤ p (ψ y - ψ q)}
    have hsub' : {z | p (z - ψ q) ≤ p (ψ y - ψ q)} ⊆ {z | p (z - ψ q) < r} :=
      fun _ hz ↦ (show _ ≤ _ from hz).trans_lt hy.2
    have hK : IsCompact K := by
      refine IsCompact.image_of_continuousOn ?_ (ψ.continuousOn_symm.mono
        fun z hz ↦ (hsub (hsub' hz)).1)
      refine (isCompact_closedBall (ψ q) ρ).of_isClosed_subset
        (isClosed_le (hpc.comp (continuous_id.sub continuous_const)) continuous_const)
        fun z hz ↦ ?_
      rw [mem_closedBall_iff_norm]
      exact le_of_mul_le_mul_left ((hb _).1.trans (hsub' hz).le) hc
    have hKW : K ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩
      have hzt := (hsub (hsub' hz)).1
      refine ⟨ψ.map_target hzt, ?_⟩
      rw [mem_preimage, ψ.right_inv hzt]
      exact hsub' hz
    have hmem : T ∈ closure (Ico 0 T) := by
      rw [closure_Ico hT0.ne]
      exact right_mem_Icc.2 hT0.le
    refine hT.2 (hKW ?_)
    rw [← hK.isClosed.closure_eq]
    have hcT : ContinuousWithinAt γ (Ico 0 T) T :=
      (hγ.continuousOn T hT.1).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hT.1.2⟩
    refine hcT.mem_closure hmem fun t ht ↦ ?_
    refine ⟨ψ (γ t), (key ⟨ht.1, ht.2.le.trans hT.1.2⟩ fun s hs ↦
      hbefore ⟨hs.1, hs.2.trans_lt ht.2⟩).le, ψ.left_inv (hbefore ht).1⟩
  have h2 := key (right_mem_Icc.2 zero_le_one) hmaps
  rw [h1] at h2
  exact h2.false

/-- **Upper bound of the distance.** The distance from `x` to the point `x + t w`, taken in a
chart, is at most `t Φ_x(w)` for small `t > 0`, up to a factor close to one. -/
theorem eventually_edist_le [FiniteDimensional ℝ E] (Φ : FinslerStructure E M) (x : M) (w : E)
    {C : ℝ} (hC : 1 < C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Φ.edist x ((chartAt E x).symm (chartAt E x x + t • w)) ≤
      ENNReal.ofReal (t * (C * Φ.read (chartAt E x).symm (chartAt E x x) w)) := by
  set ψ := chartAt E x
  have hx : x ∈ ψ.source := mem_chart_source E x
  have hxt : ψ x ∈ ψ.target := ψ.map_source hx
  let η : ℝ → E := fun s ↦ ψ x + s • w
  have hη : Continuous η := by fun_prop
  have hη0 : η 0 = ψ x := by simp [η]
  have hgood : ∀ᶠ s in 𝓝 (0 : ℝ), η s ∈ ψ.target ∧
      Φ.read ψ.symm (η s) w ≤ C * Φ.read ψ.symm (ψ x) w := by
    have h1 := inter_mem (ψ.open_target.mem_nhds hxt)
      ((Φ.isFinsler_read_chartAt_symm x).eventually_le_mul ψ.open_target hxt hC)
    rw [← hη0] at h1
    filter_upwards [hη.continuousAt.preimage_mem_nhds h1] with s hs
    exact ⟨hs.1, by simpa [hη0] using (hs.2 w).1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  have hIcc {s : ℝ} (hs : s ∈ Icc 0 t) := hball s (by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]
    exact hs.2.trans_lt ht.2)
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (ψ.symm ∘ η) (Icc 0 t) := by
    refine (contMDiffOn_chart_symm (I := 𝓘(ℝ, E))).comp ?_ fun s hs ↦ (hIcc hs).1
    exact contMDiffOn_iff_contDiffOn.2 (by fun_prop)
  have h2 := Φ.edist_le_length hγ ht.1.le
  rw [Function.comp_apply, Function.comp_apply, hη0, ψ.left_inv hx] at h2
  refine h2.trans ?_
  rw [length_eq]
  calc _ ≤ ∫⁻ _ in Ioo 0 t, ENNReal.ofReal (C * Φ.read ψ.symm (ψ x) w) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
        have hs' := hIcc (Ioo_subset_Icc_self hs)
        have hd : HasDerivAt η w s := by
          have h3 := ((hasDerivAt_id s).smul_const w).const_add (ψ x)
          rwa [one_smul] at h3
        rw [Φ.norm_mfderiv_curve (φ := ψ.symm) (η := η) .rfl hd.differentiableAt
          (mdifferentiableAt_atlas_symm (chart_mem_atlas E x) hs'.1), hd.deriv]
        exact hs'.2
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm, ENNReal.ofReal_mul ht.1.le]

/-- The norm of a tangent vector, read in a chart. -/
theorem read_chartAt_symm_mfderiv (Φ : FinslerStructure E M) {q y : M}
    (hy : y ∈ (chartAt E q).source) (v : TangentSpace 𝓘(ℝ, E) y) :
    Φ.read (chartAt E q).symm (chartAt E q y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E q) y v) =
      Φ.norm y v :=
  congrArg₂ (fun (x : M) (v : E) ↦ Φ.norm x v) ((chartAt E q).left_inv hy)
    (DFunLike.congr_fun ((mdifferentiable_chart q).symm_comp_deriv hy) v)

/-- If a map `f` is differentiable at `x` and does not increase the distances from `x`, then its
differential at `x` does not increase norms. -/
theorem norm_mfderiv_le [FiniteDimensional ℝ E] [T2Space N] (Φ : FinslerStructure E M)
    (Ψ : FinslerStructure E N) {f : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f x)
    (h : ∀ y, Ψ.edist (f x) (f y) ≤ Φ.edist x y) (v : TangentSpace 𝓘(ℝ, E) x) :
    Ψ.norm (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) ≤ Φ.norm x v := by
  set ψ := chartAt E x
  set χ := chartAt E (f x)
  have hx : x ∈ ψ.source := mem_chart_source E x
  have hxt : ψ x ∈ ψ.target := ψ.map_source hx
  have hy : f x ∈ χ.source := mem_chart_source E (f x)
  have hψ := mdifferentiable_chart (I := 𝓘(ℝ, E)) x
  have hχ := mdifferentiable_chart (I := 𝓘(ℝ, E)) (f x)
  have hxe : ψ.symm (ψ x) = x := ψ.left_inv hx
  -- The curve `t ↦ x + t w` in the chart has the velocity `v`.
  let w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x v
  let F : E → E := χ ∘ f ∘ ψ.symm
  let w' : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v)
  have hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ.symm (ψ x)) := hxe.symm ▸ hf
  have hy' : f (ψ.symm (ψ x)) ∈ χ.source := hxe.symm ▸ hy
  have hfψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ ψ.symm) (ψ x) :=
    hf'.comp (ψ x) (hψ.mdifferentiableAt_symm hxt)
  have hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) F (ψ x) :=
    (hχ.mdifferentiableAt hy').comp (ψ x) hfψ
  have hFw : fderiv ℝ F (ψ x) w = w' := by
    have h1 : F ∘ ψ =ᶠ[𝓝 x] χ ∘ f := by
      filter_upwards [ψ.open_source.mem_nhds hx] with y hy
      exact congrArg (fun y ↦ χ (f y)) (ψ.left_inv hy)
    have h2 := DFunLike.congr_fun (mfderiv_comp x hF (hψ.mdifferentiableAt hx)) v
    have h3 := DFunLike.congr_fun (mfderiv_comp x (hχ.mdifferentiableAt hy) hf) v
    have h4 := DFunLike.congr_fun (h1.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))) v
    refine Eq.trans ?_ (h2.symm.trans (h4.trans h3))
    have h5 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (ψ x) = fderiv ℝ F (ψ x) := mfderiv_eq_fderiv
    exact (DFunLike.congr_fun h5 w).symm
  let g : ℝ → E := fun t ↦ F (ψ x + t • w)
  have hg0 : g 0 = χ (f x) := by
    simp only [g, F, zero_smul, add_zero, Function.comp_apply, hxe]
  have hη : HasDerivAt (fun t : ℝ ↦ ψ x + t • w) w 0 := by
    have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (ψ x)
    rwa [one_smul] at h3
  have hg : HasDerivAt g w' 0 := by
    rw [← hFw]
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := F) ?_ hη
    rw [zero_smul, add_zero]
    exact hF.differentiableAt.hasFDerivAt
  set p := Ψ.read χ.symm (χ (f x))
  have hp : IsDefinite p := Ψ.isDefinite_read (injective_mfderiv_chartAt_symm (f x)
    (χ.map_source hy))
  have hpw : p w' = Ψ.norm (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) :=
    Ψ.read_chartAt_symm_mfderiv hy _
  have hpv : Φ.read ψ.symm (ψ x) w = Φ.norm x v := Φ.read_chartAt_symm_mfderiv hx v
  rw [← hpw]
  -- Comparison of the distances for small times.
  have key {C : ℝ} (hC : 1 < C) : p w' ≤ C * (C * Φ.norm x v) := by
    have hC0 : 0 < C := one_pos.trans hC
    have hcont : ContinuousAt (fun t : ℝ ↦ f (ψ.symm (ψ x + t • w))) 0 := by
      refine ContinuousAt.comp (g := f ∘ ψ.symm) ?_ hη.continuousAt
      rw [zero_smul, add_zero]
      exact hfψ.continuousAt
    have h1 := Ψ.eventually_norm_le_edist (f x) hC
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ENNReal.ofReal (p (g t - g 0)) ≤
        ENNReal.ofReal C * Ψ.edist (f x) (f (ψ.symm (ψ x + t • w))) := by
      have h3 : 𝓝 (f x) = 𝓝 (f (ψ.symm (ψ x + (0 : ℝ) • w))) := by
        rw [zero_smul, add_zero, hxe]
      rw [h3] at h1
      filter_upwards [hcont.eventually h1] with t ht
      rw [hg0]
      exact ht
    refine le_of_tendsto ((hp.continuous.tendsto w').comp hg.tendsto_slope_zero_right) ?_
    filter_upwards [nhdsWithin_le_nhds h2, Φ.eventually_edist_le x w hC, self_mem_nhdsWithin]
      with t h3 h4 ht
    have ht : 0 < t := ht
    have h0 : 0 ≤ Φ.norm x v := apply_nonneg _ _
    have h5 := h3.trans (mul_le_mul_right ((h _).trans h4) _)
    rw [hpv, ← ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    rw [Function.comp_apply, zero_add, map_smul_eq_mul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ ht]
    exact h5.trans_eq (by ring)
  have hlim : Tendsto (fun C : ℝ ↦ C * (C * Φ.norm x v)) (𝓝[>] 1) (𝓝 (Φ.norm x v)) := by
    have h1 : Tendsto (fun C : ℝ ↦ C * (C * Φ.norm x v)) (𝓝 1)
        (𝓝 (1 * (1 * Φ.norm x v))) := Continuous.tendsto (by fun_prop) 1
    rw [one_mul, one_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with C hC using key hC

end FinslerStructure

end TopComb.FinslerVolume
