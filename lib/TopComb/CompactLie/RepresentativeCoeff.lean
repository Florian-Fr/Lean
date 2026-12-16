module

public import TopComb.CompactLie.KernelOperator
public import TopComb.CompactLie.Orthogonal
public import Mathlib.Topology.TietzeExtension

/-!
# Coefficients of finite-dimensional representations of a compact group

Tools for Theorems 0.4.2 and 0.4.3 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), which approximate functions on a compact group `G` by functions
coming from finite-dimensional representations.

* `contRepresentationOfGL` and `glHomOfContRepresentation`: a continuous homomorphism
  `K →* GL(n, ℝ)` and a continuous representation of `K` on `ℝⁿ = Fin n → ℝ` are the same thing;
  `exists_glHom_of_contRepresentation` puts a continuous representation on a finite-dimensional
  space into matrix form.
* `exists_intertwining_average`: averaging `k ↦ τ(k)⁻¹ ∘ T ∘ σ(k)` over the normalized Haar
  measure of a compact group turns a linear map `T` into an intertwining map from `σ` to `τ`.
* `IsRepCoeff f`: `f : G → E` has the form `x ↦ L (π x a)` for a continuous representation `π`
  of `G` on a finite-dimensional space, a vector `a` and a linear map `L`; these functions form a
  subspace (`IsRepCoeff.add`, `IsRepCoeff.comp`, `IsRepCoeff.sum`), contain the matrix
  coefficients and, by the Peter–Weyl density theorem (TauCeti's
  `dense_representativeSubmodule`), approximate every continuous `f : G → ℝⁿ` uniformly
  (`exists_isRepCoeff_dist_lt`).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace TopComb

/-! ### Matrix form of representations on `ℝⁿ` -/

section Matrices

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- **The representation on `ℝⁿ` given by matrices**: a homomorphism `ρ : K →* GL(n, ℝ)` acting on
`ℝⁿ = Fin n → ℝ` by `v ↦ ρ(k) v`. -/
noncomputable def contRepresentationOfGL {n : ℕ} (ρ : K →* Matrix.GeneralLinearGroup (Fin n) ℝ) :
    ContRepresentation ℝ K (Fin n → ℝ) :=
  .ofMonoidHom
    { toFun := fun k => LinearMap.toContinuousLinearMap
        (Matrix.toLin' (ρ k : Matrix (Fin n) (Fin n) ℝ))
      map_one' := ContinuousLinearMap.ext fun v => by simp
      map_mul' := fun k l => ContinuousLinearMap.ext fun v => by
        simp [Matrix.mulVec_mulVec] }

omit [TopologicalSpace K] in
/-- The action of `contRepresentationOfGL ρ` is matrix multiplication. -/
theorem contRepresentationOfGL_apply {n : ℕ} (ρ : K →* Matrix.GeneralLinearGroup (Fin n) ℝ)
    (k : K) (v : Fin n → ℝ) :
    contRepresentationOfGL ρ k v = (ρ k : Matrix (Fin n) (Fin n) ℝ) *ᵥ v :=
  Matrix.toLin'_apply _ v

/-- The linear map from matrices to operators on `ℝⁿ`; it is continuous. -/
theorem continuous_toContinuousLinearMap_toLin' {n : ℕ} :
    Continuous fun A : Matrix (Fin n) (Fin n) ℝ => LinearMap.toContinuousLinearMap
      (Matrix.toLin' A) :=
  ((LinearMap.toContinuousLinearMap : ((Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
    (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).toLinearMap).continuous_of_finiteDimensional

/-- `contRepresentationOfGL ρ` is continuous when `ρ` is. -/
theorem continuous_contRepresentationOfGL {n : ℕ}
    (ρ : K →* Matrix.GeneralLinearGroup (Fin n) ℝ) (hρ : Continuous ρ) :
    Continuous (contRepresentationOfGL ρ) :=
  continuous_toContinuousLinearMap_toLin'.comp (Units.continuous_val.comp hρ)

/-- **The matrices of a representation on `ℝⁿ`**: a representation `π` of `K` on `Fin n → ℝ`, as a
homomorphism `K →* GL(n, ℝ)` (`π(k)` written in the standard basis). -/
noncomputable def glHomOfContRepresentation {n : ℕ} (π : ContRepresentation ℝ K (Fin n → ℝ)) :
    K →* Matrix.GeneralLinearGroup (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp π.toRepresentation.asGroupHom

omit [TopologicalSpace K] in
/-- The matrix of `π(k)` acts as `π(k)`. -/
theorem glHomOfContRepresentation_mulVec {n : ℕ} (π : ContRepresentation ℝ K (Fin n → ℝ))
    (k : K) (v : Fin n → ℝ) :
    (glHomOfContRepresentation π k : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = π k v := by
  simp only [glHomOfContRepresentation, Matrix.GeneralLinearGroup.toLin,
    Representation.asGroupHom]
  rw [← Matrix.toLinAlgEquiv'_apply]
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
    Function.comp_apply]
  simp
  rfl

omit [TopologicalSpace K] in
/-- The matrix of `π(k)` is the matrix of the linear map `π(k)`. -/
theorem coe_glHomOfContRepresentation {n : ℕ} (π : ContRepresentation ℝ K (Fin n → ℝ)) (k : K) :
    (glHomOfContRepresentation π k : Matrix (Fin n) (Fin n) ℝ) =
      LinearMap.toMatrix' ((π k : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] _) := by
  ext i j
  rfl

/-- `glHomOfContRepresentation π` is continuous when `π` is. -/
theorem continuous_glHomOfContRepresentation [IsTopologicalGroup K] {n : ℕ}
    (π : ContRepresentation ℝ K (Fin n → ℝ)) (hπ : Continuous π) :
    Continuous (glHomOfContRepresentation π) := by
  have hM : Continuous fun A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) =>
      LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :=
    ((LinearMap.toMatrix' : ((Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
  have hval : Continuous fun k => (glHomOfContRepresentation π k : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [coe_glHomOfContRepresentation]
    exact hM.comp hπ
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  simp only [← map_inv]
  exact hval.comp continuous_inv

/-- **Matrix form of a representation**: a continuous representation `π` of `K` on a
finite-dimensional real normed space `V` is equivalent, through a linear isomorphism
`e : V ≃ ℝᵐ`, to a continuous homomorphism `η : K →* GL(m, ℝ)`: `η(k) (e v) = e (π(k) v)`. -/
theorem exists_glHom_of_contRepresentation [IsTopologicalGroup K] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (π : ContRepresentation ℝ K V) (hπ : Continuous π) :
    ∃ (m : ℕ) (e : V ≃L[ℝ] (Fin m → ℝ)) (η : K →* Matrix.GeneralLinearGroup (Fin m) ℝ),
      Continuous η ∧ ∀ (k : K) (v : V), (η k : Matrix (Fin m) (Fin m) ℝ) *ᵥ e v = e (π k v) := by
  let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  refine ⟨_, e, glHomOfContRepresentation (ContinuousLinearEquiv.congr e π),
    continuous_glHomOfContRepresentation _ (ContinuousLinearEquiv.continuous_congr e hπ),
    fun k v => ?_⟩
  rw [glHomOfContRepresentation_mulVec, ContinuousLinearEquiv.congr_apply,
    ContinuousLinearEquiv.symm_apply_apply]

end Matrices

/-! ### Averaging linear maps over a compact group -/

section Average

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **Averaging to an intertwining map**: for continuous representations `σ` on `X` and `τ` on `Y`
of a compact group `K` and a continuous linear `T : X → Y`, the average
`T' = ∫ τ(k)⁻¹ ∘ T ∘ σ(k) dk` over the normalized Haar measure intertwines `σ` and `τ`. -/
theorem exists_intertwining_average (σ : ContRepresentation ℝ K X) (hσ : Continuous σ)
    (τ : ContRepresentation ℝ K Y) (hτ : Continuous τ) (T : X →L[ℝ] Y) :
    ∃ T' : X →L[ℝ] Y, (∀ (k : K) (x : X), T' (σ k x) = τ k (T' x)) ∧
      ∀ x, T' x = ∫ k, τ k⁻¹ (T (σ k x)) ∂TauCeti.haarProb K := by
  have hF : Continuous fun k : K => (τ k⁻¹).comp (T.comp (σ k)) :=
    (hτ.comp continuous_inv).clm_comp (continuous_const.clm_comp hσ)
  have happ : ∀ x, (∫ k, (τ k⁻¹).comp (T.comp (σ k)) ∂TauCeti.haarProb K) x =
      ∫ k, τ k⁻¹ (T (σ k x)) ∂TauCeti.haarProb K := fun x =>
    ContinuousLinearMap.integral_apply (integrable_haarProb hF) x
  refine ⟨∫ k, (τ k⁻¹).comp (T.comp (σ k)) ∂TauCeti.haarProb K, fun k x => ?_, happ⟩
  rw [happ, happ, ← (τ k).integral_comp_comm (integrable_haarProb (by fun_prop)),
    ← integral_mul_right_eq_self (fun l => τ k (τ l⁻¹ (T (σ l x)))) k]
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  simp only [ContRepresentation.apply_apply, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

end Average

/-! ### Representative functions -/

section Coeff

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Coefficient of a finite-dimensional representation**: `f : G → E` has the form
`f(x) = L (π(x) a)` for a continuous representation `π` of `G` on a finite-dimensional real normed
space `V`, a vector `a ∈ V` and a linear map `L : V → E`. -/
def IsRepCoeff (f : G → E) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (π : ContRepresentation ℝ G V), Continuous π ∧
      ∃ (a : V) (L : V →ₗ[ℝ] E), ∀ x, f x = L (π x a)

/-- The direct sum `π₁ ⊕ π₂` of two continuous representations, on `V₁ × V₂`. -/
noncomputable def contRepresentationProd {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (π₁ : ContRepresentation ℝ G V₁) (π₂ : ContRepresentation ℝ G V₂) :
    ContRepresentation ℝ G (V₁ × V₂) :=
  .ofMonoidHom
    { toFun := fun g => (π₁ g).prodMap (π₂ g)
      map_one' := ContinuousLinearMap.ext fun v => by simp
      map_mul' := fun g h => ContinuousLinearMap.ext fun v => Prod.ext (by simp) (by simp) }

omit [TopologicalSpace G] in
/-- The action of `π₁ ⊕ π₂`. -/
theorem contRepresentationProd_apply {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (π₁ : ContRepresentation ℝ G V₁) (π₂ : ContRepresentation ℝ G V₂) (g : G) (v : V₁ × V₂) :
    contRepresentationProd π₁ π₂ g v = (π₁ g v.1, π₂ g v.2) :=
  rfl

/-- `π₁ ⊕ π₂` is continuous when `π₁` and `π₂` are. -/
theorem continuous_contRepresentationProd {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [FiniteDimensional ℝ V₂] {π₁ : ContRepresentation ℝ G V₁} {π₂ : ContRepresentation ℝ G V₂}
    (h₁ : Continuous π₁) (h₂ : Continuous π₂) : Continuous (contRepresentationProd π₁ π₂) := by
  refine continuous_clm_apply.mpr fun v => ?_
  simp only [contRepresentationProd_apply]
  exact (continuous_clm_apply.mp h₁ v.1).prodMk (continuous_clm_apply.mp h₂ v.2)

/-- The zero function is a representation coefficient. -/
theorem isRepCoeff_zero : IsRepCoeff (0 : G → E) :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, ContRepresentation.trivial ℝ G ℝ,
    continuous_const, 0, 0, fun _ => rfl⟩

/-- Composing a representation coefficient with a linear map gives a representation
coefficient. -/
theorem IsRepCoeff.comp {f : G → E} (hf : IsRepCoeff f) (M : E →ₗ[ℝ] F) :
    IsRepCoeff fun x => M (f x) := by
  obtain ⟨V, i₁, i₂, i₃, π, hπ, a, L, hL⟩ := hf
  exact ⟨V, i₁, i₂, i₃, π, hπ, a, M ∘ₗ L, fun x => by simp [hL]⟩

/-- The sum of two representation coefficients is a representation coefficient (of the direct
sum of the two representations). -/
theorem IsRepCoeff.add {f₁ f₂ : G → E} (h₁ : IsRepCoeff f₁) (h₂ : IsRepCoeff f₂) :
    IsRepCoeff (f₁ + f₂) := by
  obtain ⟨V₁, _, _, _, π₁, hπ₁, a₁, L₁, hL₁⟩ := h₁
  obtain ⟨V₂, _, _, _, π₂, hπ₂, a₂, L₂, hL₂⟩ := h₂
  refine ⟨V₁ × V₂, inferInstance, inferInstance, inferInstance, contRepresentationProd π₁ π₂,
    continuous_contRepresentationProd hπ₁ hπ₂, (a₁, a₂),
    L₁ ∘ₗ LinearMap.fst ℝ V₁ V₂ + L₂ ∘ₗ LinearMap.snd ℝ V₁ V₂, fun x => ?_⟩
  simp [contRepresentationProd_apply, hL₁, hL₂]

/-- A finite sum of representation coefficients is a representation coefficient. -/
theorem IsRepCoeff.sum {ι : Type*} (s : Finset ι) {f : ι → G → E}
    (hf : ∀ i ∈ s, IsRepCoeff (f i)) : IsRepCoeff fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isRepCoeff_zero : IsRepCoeff (0 : G → E))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Every element of TauCeti's representative ring (the span of the matrix coefficients of the
finite-dimensional continuous representations) is a representation coefficient. -/
theorem isRepCoeff_of_mem_representativeSubmodule {f : C(G, ℝ)}
    (hf : f ∈ TauCeti.representativeSubmodule ℝ G) : IsRepCoeff (f : G → ℝ) := by
  rw [TauCeti.representativeSubmodule_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, π, hπ, v, w, rfl⟩ := TauCeti.isRepresentative_iff.mp hf
    refine ⟨EuclideanSpace ℝ (Fin n), inferInstance, inferInstance, inferInstance, π, hπ, v,
      (innerSL ℝ w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ), fun x => ?_⟩
    simp [real_inner_comm]
  | zero => exact isRepCoeff_zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf =>
    exact hf.comp (c • LinearMap.id)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Uniform approximation by representation coefficients** (Peter–Weyl): every continuous
`ψ : G → ℝⁿ` on a compact group is uniformly within any `ε > 0` of a representation
coefficient. -/
theorem exists_isRepCoeff_dist_lt {n : ℕ} (ψ : C(G, Fin n → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : G → (Fin n → ℝ), IsRepCoeff φ ∧ ∀ x, ‖φ x - ψ x‖ < ε := by
  have happrox : ∀ i : Fin n, ∃ φ ∈ TauCeti.representativeSubmodule ℝ G,
      dist (⟨fun x => ψ x i, by fun_prop⟩ : C(G, ℝ)) φ < ε := fun i =>
    (TauCeti.dense_representativeSubmodule ℝ G).exists_dist_lt _ hε
  choose φ hφ hdist using happrox
  refine ⟨fun x i => φ i x, ?_, fun x => (pi_norm_lt_iff hε).mpr fun i => ?_⟩
  · have hsum : IsRepCoeff fun x => ∑ i, LinearMap.single ℝ (fun _ : Fin n => ℝ) i (φ i x) :=
      IsRepCoeff.sum Finset.univ fun i _ =>
        (isRepCoeff_of_mem_representativeSubmodule (hφ i)).comp
          (LinearMap.single ℝ (fun _ : Fin n => ℝ) i)
    convert hsum using 2 with x
    ext j
    simp [Pi.single_apply]
  · have h := (ContinuousMap.dist_apply_le_dist (f := (⟨fun x => ψ x i, by fun_prop⟩ : C(G, ℝ)))
      (g := φ i) x).trans_lt (hdist i)
    rw [dist_comm, Real.dist_eq] at h
    simpa [Real.norm_eq_abs] using h

end Coeff

end TopComb
