module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TopComb.ConvexVolume.ExponentialPairs

/-!
# The functional Santaló inequality

Let `f` be a nonnegative integrable function on a Euclidean space of dimension `n` with centre of
gravity `0`, and let `g` be a nonnegative function with `f x * g y ≤ exp (-⟪x, y⟫)`. Then
`∫ f * ∫ g ≤ (2 π) ^ n`.

The proof is by induction on `n`, following J. Lehec. For `n ≥ 2` there is a hyperplane through the
origin that halves the integral of `f`. The centres of gravity of the two halves are opposite to
each other; let `b` be one of them. In coordinates `x = s b + v` with `v` in the hyperplane, the
functions `F v = ∫_{s > 0} f (s, v)` and `G w = ∫_{t > 0} g (t, w)` satisfy
`F v * G w ≤ (π / 2) exp (-⟪v, w⟫)` by the inequality on the half-line, and `F` has centre of
gravity `0`. The same holds for the other half. The case `n = 1` is
`TopComb.ofReal_integral_mul_lintegral_le_two_pi`.

## Main result

* `TopComb.ofReal_integral_mul_lintegral_le_two_pi_pow`: the inequality.

## References

* S. Artstein-Avidan, B. Klartag, V. Milman, *The Santaló point of a function, and a functional form
  of the Santaló inequality*, Mathematika 51 (2004), 33–48.
* J. Lehec, *A direct proof of the functional Santaló inequality*, C. R. Math. Acad. Sci. Paris 347
  (2009), 55–58.
-/

public section

open MeasureTheory Set Real Module Matrix
open scoped ENNReal RealInnerProductSpace

namespace TopComb

/-- The inequality for functions of `n` real variables. -/
private def SantaloProperty (n : ℕ) : Prop :=
  ∀ (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ≥0∞), (∀ x, 0 ≤ f x) → Integrable f →
    (∀ i, Integrable fun x ↦ x i * f x) → (∀ i, ∫ x, x i * f x = 0) → Measurable g →
    (∀ x y, ENNReal.ofReal (f x) * g y ≤ ENNReal.ofReal (exp (-(x ⬝ᵥ y)))) →
    ENNReal.ofReal (∫ x, f x) * ∫⁻ y, g y ≤ ENNReal.ofReal ((2 * π) ^ n)

variable {n : ℕ}

private theorem santaloProperty_zero : SantaloProperty 0 := by
  intro f g hf _ _ _ _ h
  have h1 := h 0 0
  simpa [volume_pi, Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume : Measure ℝ)) 0,
    lintegral_dirac] using h1

private theorem santaloProperty_one : SantaloProperty 1 := by
  intro f g hf hfi hxi hx hg h
  have he := (volume_preserving_funUnique (Fin 1) ℝ).symm
  set e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm with hedef
  have hex (t : ℝ) : e t 0 = t := rfl
  have h1 := ofReal_integral_mul_lintegral_le_two_pi (f := f ∘ e) (g := g ∘ e) (fun t ↦ hf _)
    ((he.integrable_comp_emb e.measurableEmbedding).2 hfi)
    ((he.integrable_comp_emb e.measurableEmbedding).2 (hxi 0))
    ((he.integral_comp e.measurableEmbedding fun x ↦ x 0 * f x).trans (hx 0)) fun s t ↦ by
      have h2 := h (e s) (e t)
      rwa [show e s ⬝ᵥ e t = s * t by simp [dotProduct, hex]] at h2
  rw [pow_one]
  have h3 : ∫ t, (f ∘ e) t = ∫ x, f x := he.integral_comp e.measurableEmbedding f
  have h4 : ∫⁻ t, (g ∘ e) t = ∫⁻ x, g x := he.lintegral_comp hg
  rwa [h3, h4] at h1

/-- The induction step for one half, in product form. -/
private theorem half_prod (ih : SantaloProperty n) {f : ℝ × (Fin n → ℝ) → ℝ}
    {g : ℝ × (Fin n → ℝ) → ℝ≥0∞} (hf : ∀ p, 0 ≤ f p) (hfi : Integrable f)
    (hxi : ∀ i, Integrable fun p : ℝ × (Fin n → ℝ) ↦ p.2 i * f p)
    (hx : ∀ i, ∫ p : ℝ × (Fin n → ℝ) in Ioi 0 ×ˢ univ, p.2 i * f p = 0) (hg : Measurable g)
    (h : ∀ p q, ENNReal.ofReal (f p) * g q ≤
      ENNReal.ofReal (exp (-(p.1 * q.1 + p.2 ⬝ᵥ q.2)))) :
    ENNReal.ofReal (∫ p in Ioi 0 ×ˢ univ, f p) * ∫⁻ q in Ioi 0 ×ˢ univ, g q ≤
      ENNReal.ofReal (π / 2 * (2 * π) ^ n) := by
  set ν := (volume : Measure ℝ).restrict (Ioi 0) with hν
  have hμ : (volume : Measure (ℝ × (Fin n → ℝ))).restrict (Ioi 0 ×ˢ univ) = ν.prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hle : ν.prod volume ≤ (volume : Measure (ℝ × (Fin n → ℝ))) := hμ ▸ Measure.restrict_le_self
  rw [hμ]
  simp only [hμ] at hx
  have hfi' := hfi.mono_measure hle
  have hxi' (i : Fin n) := (hxi i).mono_measure hle
  set F : (Fin n → ℝ) → ℝ := fun v ↦ ∫ s, f (s, v) ∂ν with hF
  set G : (Fin n → ℝ) → ℝ≥0∞ := fun w ↦ ∫⁻ t, g (t, w) ∂ν with hG
  have hGm : Measurable G := hg.lintegral_prod_left'
  have hxF (i : Fin n) (v : Fin n → ℝ) : ∫ s, v i * f (s, v) ∂ν = v i * F v :=
    integral_const_mul _ _
  have hc : (0 : ℝ) < 2 / π := by positivity
  have key := ih F (fun w ↦ ENNReal.ofReal (2 / π) * G w) (fun v ↦ integral_nonneg fun s ↦ hf _)
    hfi'.integral_prod_right
    (fun i ↦ by simpa only [hxF] using (hxi' i).integral_prod_right)
    (fun i ↦ by
      have h1 := integral_prod_symm _ (hxi' i)
      rw [hx i] at h1
      simpa only [hxF] using h1.symm) (hGm.const_mul _) fun v w ↦ by
      have h1 := setLIntegral_Ioi_mul_setLIntegral_Ioi_le (φ := fun s ↦ ENNReal.ofReal (f (s, v)))
        (ψ := fun t ↦ g (t, w)) (exp_pos (-(v ⬝ᵥ w))).le fun s t _ _ ↦ by
          refine (h (s, v) (t, w)).trans (le_of_eq ?_)
          rw [← exp_add]
          congr 2
          ring
      calc ENNReal.ofReal (F v) * (ENNReal.ofReal (2 / π) * G w)
          = ENNReal.ofReal (2 / π) * (ENNReal.ofReal (F v) * G w) := by ring
        _ ≤ ENNReal.ofReal (2 / π) * ENNReal.ofReal (exp (-(v ⬝ᵥ w)) * (π / 2)) := by
          refine mul_le_mul' le_rfl (le_trans ?_ h1)
          exact mul_le_mul' (ofReal_integral_le_lintegral_ofReal fun s ↦ hf _) le_rfl
        _ = ENNReal.ofReal (exp (-(v ⬝ᵥ w))) := by
          rw [← ENNReal.ofReal_mul hc.le]
          congr 1
          field_simp
  rw [integral_prod_symm _ hfi', lintegral_prod_symm' _ hg]
  rw [lintegral_const_mul _ hGm] at key
  calc ENNReal.ofReal (∫ v, F v) * ∫⁻ w, G w
      = ENNReal.ofReal (π / 2) * (ENNReal.ofReal (∫ v, F v) *
          (ENNReal.ofReal (2 / π) * ∫⁻ w, G w)) := by
        have h1 : ENNReal.ofReal (π / 2) * ENNReal.ofReal (2 / π) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
          congr 1
          field_simp
        calc _ = ENNReal.ofReal (π / 2) * ENNReal.ofReal (2 / π) *
              (ENNReal.ofReal (∫ v, F v) * ∫⁻ w, G w) := by rw [h1, one_mul]
          _ = _ := by ring
    _ ≤ ENNReal.ofReal (π / 2) * ENNReal.ofReal ((2 * π) ^ n) := mul_le_mul' le_rfl key
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- The induction step for one half of `ℝ ^ (n + 1)`. -/
private theorem half_pi (ih : SantaloProperty n) {f : (Fin (n + 1) → ℝ) → ℝ}
    {g : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hxi : ∀ i, Integrable fun x ↦ x i * f x)
    (hx : ∀ i : Fin n, ∫ x in {x | 0 < x 0}, x i.succ * f x = 0) (hg : Measurable g)
    (h : ∀ x y, ENNReal.ofReal (f x) * g y ≤ ENNReal.ofReal (exp (-(x ⬝ᵥ y)))) :
    ENNReal.ofReal (∫ x in {x | 0 < x 0}, f x) * ∫⁻ y in {y | 0 < y 0}, g y ≤
      ENNReal.ofReal (π / 2 * (2 * π) ^ n) := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm with hedef
  have hep (p : ℝ × (Fin n → ℝ)) : e p = Fin.cons p.1 p.2 := by
    rw [← Fin.insertNth_zero']
    rfl
  have hS : e ⁻¹' {x | 0 < x 0} = Ioi 0 ×ˢ univ := by
    ext p
    simp [hep]
  have h1 := half_prod ih (f := f ∘ e) (g := g ∘ e) (fun p ↦ hf _)
    ((he.integrable_comp_emb e.measurableEmbedding).2 hfi)
    (fun i ↦ by
      have h2 := (he.integrable_comp_emb e.measurableEmbedding).2 (hxi i.succ)
      simpa only [Function.comp_def, hep, Fin.cons_succ] using h2)
    (fun i ↦ by
      have h2 := he.setIntegral_preimage_emb e.measurableEmbedding (fun x ↦ x i.succ * f x)
        {x | 0 < x 0}
      rw [hS, hx i] at h2
      simpa only [Function.comp_def, hep, Fin.cons_succ] using h2) (hg.comp e.measurable)
    fun p q ↦ by
      refine (h (e p) (e q)).trans (le_of_eq ?_)
      simp [hep, dotProduct, Fin.sum_univ_succ]
  rw [← hS] at h1
  have h3 := he.setIntegral_preimage_emb e.measurableEmbedding f {x | 0 < x 0}
  have h4 := he.setLIntegral_comp_preimage_emb e.measurableEmbedding g {x | 0 < x 0}
  simp only [Function.comp_def] at h1
  rwa [h3, h4] at h1

private theorem volume_dotProduct_eq_zero {u : Fin n → ℝ} (hu : u ≠ 0) :
    volume {x : Fin n → ℝ | u ⬝ᵥ x = 0} = 0 := by
  have h : {x : Fin n → ℝ | u ⬝ᵥ x = 0} = LinearMap.ker (dotProductBilin ℝ ℝ u) := by
    ext x
    simp
  rw [h]
  refine Measure.addHaar_submodule _ _ fun h1 ↦ hu ?_
  rw [LinearMap.ker_eq_top] at h1
  have h2 := congrArg (fun φ ↦ φ u) h1
  simpa using h2

private theorem compl_ae_eq {u : Fin n → ℝ} (hu : u ≠ 0) :
    ({x : Fin n → ℝ | 0 < u ⬝ᵥ x}ᶜ : Set _) =ᵐ[volume] {x | u ⬝ᵥ x < 0} := by
  have h : ∀ᵐ x : Fin n → ℝ, u ⬝ᵥ x ≠ 0 := by
    rw [ae_iff]
    simpa using volume_dotProduct_eq_zero hu
  filter_upwards [h] with x hx
  rw [mem_compl_iff, mem_ofPred_eq, not_lt]
  exact ⟨fun h ↦ lt_of_le_of_ne h hx, le_of_lt⟩

private theorem measurableSet_dotProduct_pos (u : Fin n → ℝ) :
    MeasurableSet {x : Fin n → ℝ | 0 < u ⬝ᵥ x} :=
  measurableSet_lt measurable_const (by unfold dotProduct; fun_prop)

/-- The induction step, if the hyperplane `x 0 = 0` halves the integral of `f` and the centres of
gravity of both halves are on the axis of the first coordinate. -/
private theorem santalo_of_halves (ih : SantaloProperty n) {f : (Fin (n + 1) → ℝ) → ℝ}
    {g : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hxi : ∀ i, Integrable fun x ↦ x i * f x) (hx0 : ∀ i, ∫ x, x i * f x = 0)
    (hx : ∀ i : Fin n, ∫ x in {x | 0 < x 0}, x i.succ * f x = 0)
    (hhalf : ∫ x in {x | 0 < x 0}, f x = (∫ x, f x) / 2) (hg : Measurable g)
    (h : ∀ x y, ENNReal.ofReal (f x) * g y ≤ ENNReal.ofReal (exp (-(x ⬝ᵥ y)))) :
    ENNReal.ofReal (∫ x, f x) * ∫⁻ y, g y ≤ ENNReal.ofReal ((2 * π) ^ (n + 1)) := by
  have hu : (Pi.single 0 1 : Fin (n + 1) → ℝ) ≠ 0 := by simp
  have hdot (x : Fin (n + 1) → ℝ) : Pi.single 0 1 ⬝ᵥ x = x 0 := by simp
  have hSm := measurableSet_dotProduct_pos (Pi.single 0 1 : Fin (n + 1) → ℝ)
  have hae := compl_ae_eq hu
  simp only [hdot] at hSm hae
  set S : Set (Fin (n + 1) → ℝ) := {x | 0 < x 0} with hS
  have hneg : (fun x : Fin (n + 1) → ℝ ↦ -x) ⁻¹' {x | x 0 < 0} = S := by
    ext x
    simp [hS]
  have hme : MeasurableEmbedding fun x : Fin (n + 1) → ℝ ↦ -x :=
    (MeasurableEquiv.neg (Fin (n + 1) → ℝ)).measurableEmbedding
  have hmp := Measure.measurePreserving_neg (volume : Measure (Fin (n + 1) → ℝ))
  have hI {φ : (Fin (n + 1) → ℝ) → ℝ} (hφ : Integrable φ) :
      ∫ x in S, φ (-x) = (∫ x, φ x) - ∫ x in S, φ x := by
    have h1 := hmp.setIntegral_preimage_emb hme φ {x | x 0 < 0}
    rw [hneg] at h1
    rw [h1, ← setIntegral_congr_set hae, ← integral_add_compl hSm hφ, add_sub_cancel_left]
  have h1 := half_pi ih hf hfi hxi hx hg h
  have h2 := half_pi ih (f := fun x ↦ f (-x)) (g := fun y ↦ g (-y)) (fun x ↦ hf _) hfi.comp_neg
    (fun i ↦ by simpa using (hxi i).comp_neg.neg)
    (fun i ↦ by
      have h3 := hI (hxi i.succ)
      rw [hx0, hx, sub_zero] at h3
      simpa [integral_neg] using h3) (hg.comp measurable_neg) fun x y ↦ by
      simpa using h (-x) (-y)
  rw [← hS] at h1 h2
  rw [hI hfi, hhalf, sub_half] at h2
  rw [hhalf] at h1
  have h3 : ∫⁻ y, g y = (∫⁻ y in S, g y) + ∫⁻ y in S, g (-y) := by
    have h4 := hmp.setLIntegral_comp_preimage_emb hme g {x | x 0 < 0}
    rw [hneg] at h4
    rw [h4, ← setLIntegral_congr hae, lintegral_add_compl g hSm]
  have h5 : ENNReal.ofReal (∫ x, f x) = 2 * ENNReal.ofReal ((∫ x, f x) / 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  calc ENNReal.ofReal (∫ x, f x) * ∫⁻ y, g y
      = 2 * (ENNReal.ofReal ((∫ x, f x) / 2) * (∫⁻ y in S, g y) +
          ENNReal.ofReal ((∫ x, f x) / 2) * ∫⁻ y in S, g (-y)) := by
        rw [h5, h3, ← mul_add, mul_assoc]
    _ ≤ 2 * (ENNReal.ofReal (π / 2 * (2 * π) ^ n) + ENNReal.ofReal (π / 2 * (2 * π) ^ n)) := by
        gcongr
    _ = ENNReal.ofReal ((2 * π) ^ (n + 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul zero_le_two]
        congr 1
        ring

/-- A linear form `u` and a vector `b` with `u b ≠ 0`: there is a basis of the space that consists
of `b` and vectors of the kernel of `u`, written as an invertible matrix. -/
private theorem exists_matrix {u b : Fin (n + 1) → ℝ} (hub : u ⬝ᵥ b ≠ 0) :
    ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, M.det ≠ 0 ∧ M *ᵥ Pi.single 0 1 = b ∧
      ∀ x, u ⬝ᵥ (M *ᵥ x) = x 0 * (u ⬝ᵥ b) := by
  set φ : Dual ℝ (Fin (n + 1) → ℝ) := dotProductBilin ℝ ℝ u with hφ
  have hφa (x : Fin (n + 1) → ℝ) : φ x = u ⬝ᵥ x := rfl
  have hφ0 : φ ≠ 0 := by
    intro h0
    exact hub (by rw [← hφa, h0]; rfl)
  have hd : finrank ℝ (LinearMap.ker φ) = n := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hφ0
    rw [finrank_fin_fun] at h1
    omega
  set β : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ) :=
    Basis.mkFinCons b (finBasisOfFinrankEq ℝ (LinearMap.ker φ) hd)
      (fun c x hx hcx ↦ by
        have h1 := congrArg φ hcx
        rw [map_add, map_smul, LinearMap.mem_ker.1 hx, add_zero, map_zero, smul_eq_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_right hub)
      (fun z ↦ ⟨-(φ z / φ b), by
        rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, neg_mul,
          div_mul_cancel₀ _ (show φ b ≠ 0 from hub), add_neg_cancel]⟩) with hβ
  have hβ0 : β 0 = b := by rw [hβ, Basis.coe_mkFinCons, Fin.cons_zero]
  have hβs (i : Fin n) : φ (β i.succ) = 0 := by
    rw [hβ, Basis.coe_mkFinCons, Fin.cons_succ]
    exact LinearMap.mem_ker.1 (Subtype.prop _)
  set M := (Pi.basisFun ℝ (Fin (n + 1))).toMatrix β with hM
  have hMx (x : Fin (n + 1) → ℝ) : M *ᵥ x = ∑ i, x i • β i := by
    ext j
    simp [hM, mulVec, dotProduct, Basis.toMatrix_apply, mul_comm]
  refine ⟨M, ?_, ?_, fun x ↦ ?_⟩
  · have := (Pi.basisFun ℝ (Fin (n + 1))).invertibleToMatrix β
    exact (isUnit_det_of_invertible M).ne_zero
  · rw [hMx, Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp [hβ0]
  · rw [hMx, ← hφa, map_sum, Fin.sum_univ_succ, map_smul, hβ0, hφa, smul_eq_mul]
    simp [hβs]

private theorem exists_halving {f : (Fin (n + 2) → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfi : Integrable f) :
    ∃ u : Fin (n + 2) → ℝ, u ≠ 0 ∧ ∫ x in {x | 0 < u ⬝ᵥ x}, f x = (∫ x, f x) / 2 := by
  set ν := (volume : Measure (Fin (n + 2) → ℝ)).withDensity fun x ↦ ENNReal.ofReal (f x) with hν
  have hνS {S : Set (Fin (n + 2) → ℝ)} (hS : MeasurableSet S) :
      ν S = ENNReal.ofReal (∫ x in S, f x) := by
    rw [hν, withDensity_apply _ hS,
      ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (.of_forall hf)]
  have hνu : ν univ = ENNReal.ofReal (∫ x, f x) := by
    rw [hνS .univ, Measure.restrict_univ]
  have : IsFiniteMeasure ν := ⟨by rw [hνu]; exact ENNReal.ofReal_lt_top⟩
  set u : ℝ → Fin (n + 2) → ℝ := fun t ↦
    (Pi.single 0 t : Fin (n + 2) → ℝ) + (Pi.single 1 (1 - t ^ 2) : Fin (n + 2) → ℝ) with hu
  have hux (t : ℝ) (x : Fin (n + 2) → ℝ) : u t ⬝ᵥ x = t * x 0 + (1 - t ^ 2) * x 1 := by
    simp [hu, add_dotProduct]
  have hu0 (t : ℝ) : u t ≠ 0 := by
    intro h
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    simp only [hu, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, ne_eq, zero_ne_one,
      not_false_eq_true, Pi.single_eq_of_ne, add_zero, one_ne_zero, zero_add] at h1 h2
    rw [h1] at h2
    norm_num at h2
  have hac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hcompl : ν {x | 0 < u (-1) ⬝ᵥ x} + ν {x | 0 < u 1 ⬝ᵥ x} = ν univ := by
    have h1 : {x | 0 < u (-1) ⬝ᵥ x} = {x | u 1 ⬝ᵥ x < 0} := by
      ext x
      simp [hux]
    rw [h1, ← measure_congr ((compl_ae_eq (hu0 1)).filter_mono hac.ae_le), add_comm,
      measure_add_measure_compl (measurableSet_dotProduct_pos _)]
  obtain ⟨t, -, ht⟩ := exists_measure_pos_eq ν (h := fun t x ↦ u t ⬝ᵥ x)
    (fun x ↦ by simp only [hux]; fun_prop) (fun t ↦ by simp only [hux]; fun_prop)
    (fun t _ ↦ hac (volume_dotProduct_eq_zero (hu0 t))) (L := ν univ / 2) (by
      rw [← hcompl]
      rcases le_total (ν {x | 0 < u (-1) ⬝ᵥ x}) (ν {x | 0 < u 1 ⬝ᵥ x}) with h | h
      · rw [uIcc_of_le h]
        refine ⟨?_, ?_⟩
        · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_two]
          gcongr
        · refine ENNReal.div_le_of_le_mul ?_
          rw [mul_two]
          gcongr
      · rw [uIcc_of_ge h]
        refine ⟨?_, ?_⟩
        · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_two]
          gcongr
        · refine ENNReal.div_le_of_le_mul ?_
          rw [mul_two]
          gcongr)
  refine ⟨u t, hu0 t, ?_⟩
  rw [hνS (measurableSet_dotProduct_pos _), hνu, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_div_of_pos two_pos] at ht
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ hf x)
    (div_nonneg (integral_nonneg hf) two_pos.le)).1 ht

private theorem santaloProperty_succ (ih : SantaloProperty (n + 1)) :
    SantaloProperty (n + 2) := by
  intro f g hf hfi hxi hx hg h
  have h00 : 0 ≤ ∫ x, f x := integral_nonneg fun x ↦ hf x
  rcases h00.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  obtain ⟨u, hu0, hu⟩ := exists_halving hf hfi
  set S : Set (Fin (n + 2) → ℝ) := {x | 0 < u ⬝ᵥ x} with hS
  have hSm : MeasurableSet S := measurableSet_dotProduct_pos u
  -- The centre of gravity of the half in `S`, up to a factor.
  set b : Fin (n + 2) → ℝ := fun i ↦ ∫ x in S, x i * f x with hb
  have hlin (w : Fin (n + 2) → ℝ) (T : Set (Fin (n + 2) → ℝ)) :
      ∫ x in T, (w ⬝ᵥ x) * f x = w ⬝ᵥ fun i ↦ ∫ x in T, x i * f x := by
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ ↦ ((hxi i).integrableOn.const_mul _)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hlini (w : Fin (n + 2) → ℝ) : Integrable fun x ↦ (w ⬝ᵥ x) * f x := by
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun i _ ↦ (hxi i).const_mul _
  have hub : u ⬝ᵥ b ≠ 0 := by
    rw [hb, ← hlin]
    intro h1
    rw [setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hSm).2 (.of_forall fun x (hxS : 0 < u ⬝ᵥ x) ↦
        mul_nonneg hxS.le (hf x))) (hlini u).integrableOn] at h1
    have h2 : ∫ x in S, f x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1, ae_restrict_mem hSm] with x hx1 hx2
      exact (mul_eq_zero.1 hx1).resolve_left (ne_of_gt hx2)
    rw [hu] at h2
    linarith
  have hub' : 0 < u ⬝ᵥ b := by
    refine lt_of_le_of_ne ?_ hub.symm
    rw [hb, ← hlin]
    exact setIntegral_nonneg hSm fun x (hxS : 0 < u ⬝ᵥ x) ↦ mul_nonneg hxS.le (hf x)
  obtain ⟨M, hdet, hMb, hMu⟩ := exists_matrix hub
  have hunit : IsUnit M.det := hdet.isUnit
  set d := |M.det| with hd
  have hd0 : 0 < d := abs_pos.2 hdet
  have hMi (x : Fin (n + 2) → ℝ) : M⁻¹ *ᵥ (M *ᵥ x) = x := by
    rw [mulVec_mulVec, nonsing_inv_mul M hunit, one_mulVec]
  have hemb : MeasurableEmbedding fun x ↦ M *ᵥ x :=
    (by fun_prop : Continuous fun x ↦ M *ᵥ x).measurableEmbedding
      (Function.LeftInverse.injective hMi)
  have hmap : volume.map (fun x ↦ M *ᵥ x) = ENNReal.ofReal d⁻¹ • volume := by
    rw [hd, ← abs_inv]
    exact Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  have hint {φ : (Fin (n + 2) → ℝ) → ℝ} (hφ : Integrable φ) :
      Integrable fun x ↦ φ (M *ᵥ x) := by
    have h1 : Integrable φ (volume.map fun x ↦ M *ᵥ x) := by
      rw [hmap]
      exact hφ.smul_measure ENNReal.ofReal_ne_top
    exact (hemb.integrable_map_iff).1 h1
  have hInt (φ : (Fin (n + 2) → ℝ) → ℝ) (T : Set (Fin (n + 2) → ℝ)) :
      ∫ x in (fun x ↦ M *ᵥ x) ⁻¹' T, φ (M *ᵥ x) = d⁻¹ * ∫ x in T, φ x := by
    rw [← hemb.setIntegral_map, hmap, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.2 hd0.le), smul_eq_mul]
  have hInt' (φ : (Fin (n + 2) → ℝ) → ℝ) : ∫ x, φ (M *ᵥ x) = d⁻¹ * ∫ x, φ x := by
    simpa using hInt φ univ
  have hpre : (fun x ↦ M *ᵥ x) ⁻¹' S = {x | 0 < x 0} := by
    ext x
    simp only [hS, mem_preimage, mem_ofPred_eq, hMu]
    exact mul_pos_iff_of_pos_right hub'
  have hcoord (i : Fin (n + 2)) (x : Fin (n + 2) → ℝ) : M⁻¹ i ⬝ᵥ (M *ᵥ x) = x i :=
    congrFun (hMi x) i
  have key := santalo_of_halves ih (f := fun x ↦ f (M *ᵥ x)) (g := fun y ↦ g (M⁻¹ᵀ *ᵥ y))
    (fun x ↦ hf _) (hint hfi)
    (fun i ↦ by simpa only [hcoord] using hint (hlini (M⁻¹ i)))
    (fun i ↦ by
      have h1 := hInt' fun x ↦ (M⁻¹ i ⬝ᵥ x) * f x
      have h2 := hlin (M⁻¹ i) univ
      simp only [Measure.restrict_univ, hx] at h2
      rw [h2] at h1
      simp only [hcoord] at h1
      rw [h1]
      simp [dotProduct])
    (fun i ↦ by
      have h1 := hInt (fun x ↦ (M⁻¹ i.succ ⬝ᵥ x) * f x) S
      rw [hlin, hpre] at h1
      simp only [hcoord] at h1
      rw [h1, ← hb, ← hMb, hcoord]
      simp)
    (by rw [← hpre, hInt, hu, hInt']; ring)
    (hg.comp (by fun_prop : Continuous fun y ↦ M⁻¹ᵀ *ᵥ y).measurable) fun x y ↦ by
      refine (h _ _).trans (le_of_eq ?_)
      rw [dotProduct_mulVec, vecMul_transpose, hMi]
  have hdet' : M⁻¹ᵀ.det ≠ 0 := by
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdet
  have hg' : ∫⁻ y, g (M⁻¹ᵀ *ᵥ y) = ENNReal.ofReal d * ∫⁻ y, g y := by
    have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet'
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', inv_inv, ← hd] at h1
    have h2 : ∫⁻ y, g (M⁻¹ᵀ *ᵥ y) = ∫⁻ y, g y ∂volume.map (toLin' M⁻¹ᵀ) :=
      (lintegral_map hg (toLin' M⁻¹ᵀ).continuous_of_finiteDimensional.measurable).symm
    rw [h2, h1, lintegral_smul_measure, smul_eq_mul]
  rw [hInt', hg', mul_comm d⁻¹, ENNReal.ofReal_mul h0.le, mul_assoc,
    ← mul_assoc (ENNReal.ofReal d⁻¹), ← ENNReal.ofReal_mul (inv_nonneg.2 hd0.le),
    inv_mul_cancel₀ hd0.ne', ENNReal.ofReal_one, one_mul] at key
  exact key

private theorem santaloProperty : ∀ n, SantaloProperty n
  | 0 => santaloProperty_zero
  | 1 => santaloProperty_one
  | n + 2 => santaloProperty_succ (santaloProperty (n + 1))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The functional Santaló inequality.** Let `f` be a nonnegative integrable function on a
Euclidean space of dimension `n` with centre of gravity `0`, and let `g` be a measurable function
with values in `[0, ∞]` such that `f x * g y ≤ exp (-⟪x, y⟫)` for all `x` and `y`. Then
`∫ f * ∫ g ≤ (2 π) ^ n`. -/
theorem ofReal_integral_mul_lintegral_le_two_pi_pow {f : E → ℝ} {g : E → ℝ≥0∞}
    (hf : ∀ x, 0 ≤ f x) (hfi : Integrable f) (hxi : Integrable fun x ↦ f x • x)
    (hx : ∫ x, f x • x = 0) (hg : Measurable g)
    (h : ∀ x y, ENNReal.ofReal (f x) * g y ≤ ENNReal.ofReal (exp (-⟪x, y⟫))) :
    ENNReal.ofReal (∫ x, f x) * ∫⁻ y, g y ≤ ENNReal.ofReal ((2 * π) ^ finrank ℝ E) := by
  set b := stdOrthonormalBasis ℝ E with hb
  set e : (Fin (finrank ℝ E) → ℝ) → E := fun x ↦ b.repr.symm (WithLp.toLp 2 x) with he
  have hmp : MeasurePreserving e :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp _)
  have hemb : MeasurableEmbedding e :=
    b.repr.symm.toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Fin (finrank ℝ E) → ℝ)).measurableEmbedding
  have hcoord (i : Fin (finrank ℝ E)) (x : Fin (finrank ℝ E) → ℝ) : ⟪b i, e x⟫ = x i := by
    rw [← b.repr_apply_apply, he, LinearIsometryEquiv.apply_symm_apply]
  have hinner (x y : Fin (finrank ℝ E) → ℝ) : ⟪e x, e y⟫ = x ⬝ᵥ y := by
    rw [he, LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_toLp_toLp, star_trivial,
      dotProduct_comm]
  have hci (i : Fin (finrank ℝ E)) (x : Fin (finrank ℝ E) → ℝ) :
      ⟪b i, f (e x) • e x⟫ = x i * f (e x) := by
    rw [real_inner_smul_right, hcoord, mul_comm]
  have key := santaloProperty (finrank ℝ E) (f ∘ e) (g ∘ e) (fun x ↦ hf _)
    ((hmp.integrable_comp_emb hemb).2 hfi)
    (fun i ↦ by
      have h1 := (hmp.integrable_comp_emb hemb).2 (hxi.const_inner (𝕜 := ℝ) (b i))
      simpa only [Function.comp_def, hci] using h1)
    (fun i ↦ by
      have h1 := hmp.integral_comp hemb fun x ↦ ⟪b i, f x • x⟫
      rw [integral_inner hxi, hx, inner_zero_right] at h1
      simpa only [Function.comp_def, hci] using h1) (hg.comp hmp.measurable) fun x y ↦ by
      rw [← hinner]
      exact h _ _
  have h1 := hmp.integral_comp hemb f
  have h2 := hmp.lintegral_comp hg
  simp only [Function.comp_def] at key
  rwa [h1, h2] at key

end TopComb
