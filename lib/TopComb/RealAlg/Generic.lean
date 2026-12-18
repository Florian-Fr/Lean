module

public import TopComb.RealAlg.Components
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Generic data exist

`exists_generic`: every nonempty open set of parameters `(δ, a)` contains generic data in the
sense of `Generic`. Almost every parameter is generic: by the Morse–Sard theorem (TauCeti's
`ContDiff.ae_forall_surjective_fderiv`) almost every value of `(g_j)_{j ∈ S}` and of the Lagrange
map of `(g_j)_{j ∈ S}` is regular, and the conditions on `δ_S` and `(a, δ_S)` pull back to the
parameter space along surjective linear maps (`ae_comp_linearMap_mem_iff`).
-/

noncomputable section

open MvPolynomial MeasureTheory Set Function
open scoped ContDiff

namespace TopComb.RealAlg

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ F] in
/-- An almost-everywhere property pulls back along a surjective linear map. -/
theorem ae_comp_of_surjective (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F)
    [ν.IsAddHaarMeasure] {L : E →ₗ[ℝ] F} (hL : Surjective L) {P : F → Prop}
    (h : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (L x) := by
  set N := toMeasurable ν {y | ¬ P y}
  have hN : ν N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
  have h1 : ∀ᵐ y ∂ν, y ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.mp hN
  have h2 := (ae_comp_linearMap_mem_iff (μ := μ) (ν := ν) (L := L) hL
    (measurableSet_toMeasurable _ _).compl).mpr h1
  filter_upwards [h2] with x hx
  by_contra hP
  exact hx (subset_toMeasurable ν _ hP)

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

/-- The parameters `δ_S` as a linear map. -/
def restrictParam (S : Finset κ) : ((κ ⊕ σ) → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun p j := p (.inl j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The parameters `(a, δ_S)` as a linear map. -/
def lagrangeParam (S : Finset κ) : ((κ ⊕ σ) → ℝ) →ₗ[ℝ] (σ ⊕ S → ℝ) where
  toFun p := Sum.elim (fun l => p (.inr l)) fun j => p (.inl j)
  map_add' _ _ := by ext v; rcases v with _ | _ <;> rfl
  map_smul' _ _ := by ext v; rcases v with _ | _ <;> rfl

/-- The parameter `a` as a linear map. -/
def dirParam : ((κ ⊕ σ) → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun p l := p (.inr l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq σ] [Fintype σ] [Fintype κ] [DecidableEq κ] in
theorem surjective_restrictParam (S : Finset κ) : Surjective (restrictParam (σ := σ) S) := by
  classical
  intro c
  refine ⟨Sum.elim (fun j => if h : j ∈ S then c ⟨j, h⟩ else 0) 0, ?_⟩
  ext j; simp [restrictParam]

omit [DecidableEq σ] [Fintype σ] [Fintype κ] [DecidableEq κ] in
theorem surjective_lagrangeParam (S : Finset κ) : Surjective (lagrangeParam (σ := σ) S) := by
  classical
  intro c
  refine ⟨Sum.elim (fun j => if h : j ∈ S then c (.inr ⟨j, h⟩) else 0) fun l => c (.inl l), ?_⟩
  ext v; rcases v with l | j <;> simp [lagrangeParam]

omit [DecidableEq σ] [Fintype σ] [Fintype κ] [DecidableEq κ] in
theorem surjective_dirParam : Surjective (dirParam (σ := σ) (κ := κ)) := by
  intro c
  exact ⟨Sum.elim 0 c, by ext; simp [dirParam]⟩

omit [DecidableEq σ] [DecidableEq κ] in
/-- Almost every parameter `(δ, a)` is generic, if there is a variable. -/
theorem ae_generic [Nonempty σ] (g : κ → MvPolynomial σ ℝ) :
    ∀ᵐ p ∂(volume : Measure ((κ ⊕ σ) → ℝ)),
      Generic g (fun j => p (.inl j)) (fun l => p (.inr l)) := by
  have h1 : ∀ᵐ p ∂(volume : Measure ((κ ⊕ σ) → ℝ)), (fun l => p (.inr l)) ≠ 0 := by
    have : ∀ᵐ c ∂(volume : Measure (σ → ℝ)), c ≠ 0 := by
      rw [ae_iff]; simp
    exact ae_comp_of_surjective volume volume (surjective_dirParam (κ := κ)) this
  have h2 : ∀ᵐ p ∂(volume : Measure ((κ ⊕ σ) → ℝ)), ∀ S : Finset κ, ∀ x : σ → ℝ,
      (∀ j : S, eval x (g j) = p (.inl j)) →
        Surjective (fderiv ℝ (polyMap (restrictFamily g S)) x) := by
    rw [ae_all_iff]
    intro S
    have hS := (contDiff_polyMap (restrictFamily g S) (n := ω)).ae_forall_surjective_fderiv
      (volume : Measure (S → ℝ)) le_top
    filter_upwards [ae_comp_of_surjective volume volume (surjective_restrictParam S) hS]
      with p hp x hx
    exact hp x (funext hx)
  have h3 : ∀ᵐ p ∂(volume : Measure ((κ ⊕ σ) → ℝ)), ∀ S : Finset κ, ∀ z : σ ⊕ S → ℝ,
      polyMap (lagrange g S) z = lagrangeValue (fun l => p (.inr l)) (fun j => p (.inl j)) S →
        Surjective (fderiv ℝ (polyMap (lagrange g S)) z) := by
    rw [ae_all_iff]
    intro S
    have hS := (contDiff_polyMap (lagrange g S) (n := ω)).ae_forall_surjective_fderiv
      (volume : Measure (σ ⊕ S → ℝ)) le_top
    filter_upwards [ae_comp_of_surjective volume volume (surjective_lagrangeParam S) hS]
      with p hp z hz
    refine hp z (hz.trans ?_)
    ext v; rcases v with _ | _ <;> rfl
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  exact ⟨hp1, hp2, hp3⟩

omit [DecidableEq σ] [DecidableEq κ] in
/-- **Generic data exist** in every nonempty open set of parameters. -/
theorem exists_generic [Nonempty σ] (g : κ → MvPolynomial σ ℝ) {O : Set ((κ ⊕ σ) → ℝ)}
    (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ p ∈ O, Generic g (fun j => p (.inl j)) (fun l => p (.inr l)) := by
  by_contra h
  push Not at h
  exact hO.measure_ne_zero volume hne
    (measure_mono_null (fun p hp => h p hp) (ae_iff.mp (ae_generic g)))

end TopComb.RealAlg
