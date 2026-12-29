module

public import SymRestr.FlagCount.Stiefel
public import SymRestr.Lib.SignedCount.Degree
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Extension of equivariant maps from the Stiefel manifold

Let `F : (ℂⁿ)ˢ → ℂ^ι` be continuously differentiable near the Stiefel manifold and equivariant on
it. The average of `t^{-w_l} χ(t z) F_l(t z)` over the torus, where `χ` is a smooth function with
support near the Stiefel manifold, is a differentiable equivariant map on `(ℂⁿ)ˢ` which agrees with
`F` on the Stiefel manifold.

* `SymRestr.IsStiefelEquivariant w F`: equivariance on the Stiefel manifold;
* `SymRestr.exists_equivariant_extension`: the extension.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace SymRestr

variable {s n : ℕ} {ι : Type*}

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-- `F_l (t z) = t^{w_l} F_l (z)` for `t` in the torus `(S¹)ˢ` and `z` in the Stiefel manifold
`V_{2s}(ℝⁿ)`. -/
def IsStiefelEquivariant (w : ι → Fin s → ℤ) (F : (Fin s → EuclideanSpace ℂ (Fin n)) → ι → ℂ) :
    Prop :=
  ∀ (t : Fin s → Circle), ∀ z ∈ stiefelFrames s n, ∀ l,
    F (t • z) l = (∏ j, (t j : ℂ) ^ w l j) * F z l

/-- A map that is continuously differentiable near a closed set agrees on this set with a map that
is continuously differentiable everywhere. -/
theorem exists_contDiff_eqOn {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set E} (hK : IsClosed K)
    {F : E → Y} (hF : ∀ z ∈ K, ContDiffAt ℝ 1 F z) :
    ∃ G : E → Y, ContDiff ℝ 1 G ∧ ∀ z ∈ K, G z = F z := by
  let U : Set E := {z | ContDiffAt ℝ 1 F z}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz ↦ ContDiffAt.eventually hz (by simp)
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK hU hF
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) hV hK hKV
  refine ⟨fun z ↦ χ z • F z, contDiff_iff_contDiffAt.2 fun z ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hz : z ∈ closure V
    · exact hχ.contDiffAt.smul (hVU hz)
    · refine (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with y hy
      have h : χ y = 0 := by
        by_contra h
        exact hy (subset_closure (hχs ▸ h))
      rw [h, zero_smul]
  · change χ z • F z = F z
    rw [(hχ1 z).1 hz, one_smul]

/-- The character `t ↦ ∏_j t_j^{k_j}` of the torus. -/
def torusCharacter (k : Fin s → ℤ) (t : Fin s → Circle) : ℂ := ∏ j, (t j : ℂ) ^ k j

theorem torusCharacter_mul (k : Fin s → ℤ) (t u : Fin s → Circle) :
    torusCharacter k (t * u) = torusCharacter k t * torusCharacter k u := by
  simp only [torusCharacter, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Pi.mul_apply, Circle.coe_mul, mul_zpow]

theorem torusCharacter_ne_zero (k : Fin s → ℤ) (t : Fin s → Circle) : torusCharacter k t ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ ↦ zpow_ne_zero _ (Circle.coe_ne_zero _)

theorem continuous_torusCharacter (k : Fin s → ℤ) : Continuous (torusCharacter k) :=
  continuous_finsetProd _ fun j _ ↦ Continuous.zpow₀
    (continuous_subtype_val.comp (continuous_apply j)) _ fun _ ↦ .inl (Circle.coe_ne_zero _)

/-- The scalar multiplication by a point of the torus as a continuous linear map. -/
def torusSmul (t : Fin s → Circle) : (Fin s → 𝔼 n) →L[ℝ] (Fin s → 𝔼 n) :=
  .pi fun j ↦ ((t j : ℂ) • ContinuousLinearMap.id ℝ (𝔼 n)) ∘L .proj j

theorem torusSmul_apply (t : Fin s → Circle) (z : Fin s → 𝔼 n) : torusSmul t z = t • z := rfl

theorem continuous_torusSmul :
    Continuous (torusSmul : (Fin s → Circle) → (Fin s → 𝔼 n) →L[ℝ] (Fin s → 𝔼 n)) :=
  continuous_clm_apply.2 fun z ↦ continuous_pi fun j ↦ by
    have h : Continuous fun t : Fin s → Circle ↦ (t j : ℂ) :=
      continuous_subtype_val.comp (continuous_apply j)
    exact h.smul continuous_const

/-- **Equivariant extension.** Let `F` be continuously differentiable at the points of the Stiefel
manifold and equivariant on it. Then there is a differentiable map which is equivariant on the
product of the unit spheres and agrees with `F` on the Stiefel manifold. -/
theorem exists_equivariant_extension [Fintype ι] {w : ι → Fin s → ℤ} {F : (Fin s → 𝔼 n) → ι → ℂ}
    (hF : IsStiefelEquivariant w F) (hd : ∀ z ∈ stiefelFrames s n, ContDiffAt ℝ 1 F z) :
    ∃ G : (Fin s → 𝔼 n) → ι → ℂ, IsTorusEquivariant w G ∧ Differentiable ℝ G ∧
      ∀ z ∈ stiefelFrames s n, G z = F z := by
  obtain ⟨H, hH, hHF⟩ := exists_contDiff_eqOn isClosed_stiefelFrames hd
  let _ : MeasurableSpace (Fin s → Circle) := borel _
  have : BorelSpace (Fin s → Circle) := ⟨rfl⟩
  let μ : Measure (Fin s → Circle) := Measure.haarMeasure ⊤
  have hμ : μ univ = 1 := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts _))
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  let f (l : ι) (z : Fin s → 𝔼 n) (t : Fin s → Circle) : ℂ :=
    (torusCharacter (w l) t)⁻¹ * H (t • z) l
  have hHl (l : ι) : ContDiff ℝ 1 fun z ↦ H z l := contDiff_pi.1 hH l
  have hdiff (l t z) : HasFDerivAt (fun y ↦ f l y t)
      ((torusCharacter (w l) t)⁻¹ • (fderiv ℝ (fun y ↦ H y l) (torusSmul t z) ∘L torusSmul t)) z :=
    ((((hHl l).differentiable one_ne_zero (torusSmul t z)).hasFDerivAt.comp z
      (torusSmul t).hasFDerivAt)).const_mul _
  have hs : Continuous fun p : (Fin s → 𝔼 n) × (Fin s → Circle) ↦ torusSmul p.2 p.1 :=
    (continuous_torusSmul.comp continuous_snd).clm_apply continuous_fst
  have hc (l : ι) : Continuous fun p : (Fin s → 𝔼 n) × (Fin s → Circle) ↦
      (torusCharacter (w l) p.2)⁻¹ :=
    ((continuous_torusCharacter _).comp continuous_snd).inv₀ fun _ ↦ torusCharacter_ne_zero _ _
  refine ⟨fun z l ↦ ∫ t, f l z t ∂μ, fun t z _ l ↦ ?_, differentiable_pi.2 fun l z ↦ ?_,
    fun z hz ↦ funext fun l ↦ ?_⟩
  · have h (u : Fin s → Circle) : f l (t • z) u = torusCharacter (w l) t * f l z (t * u) := by
      change _ * H (u • t • z) l = _ * (_ * H ((t * u) • z) l)
      rw [torusCharacter_mul, mul_inv, mul_assoc, mul_inv_cancel_left₀ (torusCharacter_ne_zero _ _),
        smul_smul, mul_comm u t]
    simp only [h, integral_const_mul]
    exact congrArg _ (integral_mul_left_eq_self (f l z) t)
  · have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := μ) (F := f l) (x₀ := z)
      (u := univ) (k := univ) (s := univ) Filter.univ_mem isCompact_univ MeasurableSet.univ
      (by simp) subset_rfl
      ((hc l).mul ((hHl l).continuous.comp hs)).continuousOn
      (fun t _ y _ ↦ (hdiff l t y).differentiableAt.differentiableWithinAt)
      (by
        simp only [(hdiff l _ _).fderiv]
        exact ((hc l).smul ((((hHl l).continuous_fderiv one_ne_zero).comp hs).clm_comp
          (continuous_torusSmul.comp continuous_snd))).continuousOn)
    simpa using h.differentiableAt
  · have h (t : Fin s → Circle) : f l z t = F z l := by
      change _ * H (t • z) l = _
      rw [hHF _ (smul_mem_stiefelFrames t hz), hF t z hz l]
      exact inv_mul_cancel_left₀ (torusCharacter_ne_zero _ _) _
    simp [h]

end SymRestr
