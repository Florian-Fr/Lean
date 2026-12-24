module

public import TopComb.CompactLie.Approximation
public import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Representations of a closed subgroup inside representations of the group

Let `𝕜` be `ℝ` or `ℂ`, `G` a compact group and `H` a closed subgroup.

* `exists_unitary_model`: a finite-dimensional continuous representation of a compact group is
  isomorphic to a unitary representation on some `𝕜ⁿ`.
* `exists_equivariant_embedding_unitary`: every finite-dimensional continuous representation `V`
  of `H` over `𝕜` has an injective `H`-equivariant linear map to a unitary representation of `G`
  (T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, III (4.5)). For real
  representations this is `exists_glHom_restrict_equiv` (G. E. Bredon, *Introduction to Compact
  Transformation Groups*, Theorem 0.4.2). For `𝕜 = ℂ` we compose a real embedding `ι : V → ℝᵐ`
  with the complexification: `v ↦ ι v - i ι (i v)` is complex linear, equivariant and injective.
-/

@[expose] public section

noncomputable section

open Topology Function
open scoped Matrix

namespace TopComb

/-- A finite-dimensional continuous representation of a compact group is isomorphic to a unitary
representation on a standard space `𝕜ⁿ`. -/
theorem exists_unitary_model {𝕜 : Type*} [RCLike 𝕜] {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (σ : Representation 𝕜 K V)
    (hσ : ∀ (ℓ : Module.Dual 𝕜 V) (v : V), Continuous fun k => ℓ (σ k v)) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 K (EuclideanSpace 𝕜 (Fin n)))
      (e : V ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)), Continuous π ∧ ContRepresentation.IsUnitary π ∧
        ∀ k v, e (σ k v) = π k (e v) := by
  let b := Module.finBasis 𝕜 V
  let T : V ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)) :=
    b.equivFun.trans (EuclideanSpace.equiv _ 𝕜).symm.toLinearEquiv
  let π : ContRepresentation 𝕜 K (EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V))) := .ofMonoidHom
    { toFun := fun k => LinearMap.toContinuousLinearMap (T.conj (σ k))
      map_one' := by ext1 v; simp [LinearEquiv.conj_apply]
      map_mul' := fun k l => by ext1 v; simp [LinearEquiv.conj_apply] }
  have hπT : ∀ k v, π k (T v) = T (σ k v) := fun k v =>
    congrArg (fun w => T (σ k w)) (T.symm_apply_apply v)
  have hπ : Continuous π := by
    refine continuous_clm_apply.mpr fun y => ?_
    refine (EuclideanSpace.equiv _ 𝕜).symm.continuous.comp (continuous_pi fun i => ?_)
    exact hσ (b.coord i) (T.symm y)
  obtain ⟨e, he⟩ := ContRepresentation.exists_isUnitary_congr_euclideanSpace π hπ
  refine ⟨_, _, T.trans e.toLinearEquiv, ContinuousLinearEquiv.continuous_congr e hπ, he,
    fun k v => ?_⟩
  change e (T (σ k v)) = ContinuousLinearEquiv.congr e π k (e (T v))
  rw [ContinuousLinearEquiv.congr_apply, e.symm_apply_apply, hπT]

section Complexify

variable {𝕜 : Type*} [RCLike 𝕜] {W : Type*} [AddCommGroup W] [Module 𝕜 W] [Module ℝ W]
  [IsScalarTower ℝ 𝕜 W] {m : ℕ}

/-- The `𝕜`-linear map `v ↦ ι v - I ι (I v)` defined by a real linear map `ι : W → ℝᵐ`; here `I` is
the imaginary unit of `𝕜`, which is `0` for `𝕜 = ℝ`. -/
def scalarExtension (ι : W →ₗ[ℝ] (Fin m → ℝ)) : W →ₗ[𝕜] (Fin m → 𝕜) where
  toFun v k := (ι v k : 𝕜) - RCLike.I * (ι ((RCLike.I : 𝕜) • v) k : 𝕜)
  map_add' v w := by
    ext k
    simp only [smul_add, map_add, Pi.add_apply]
    ring
  map_smul' a v := by
    have h1 : ∀ w : W, a • w = (RCLike.re a) • w + (RCLike.im a) • ((RCLike.I : 𝕜) • w) := by
      intro w
      conv_lhs => rw [← RCLike.re_add_im a]
      rw [add_smul, mul_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
        ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    ext k
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [smul_comm (RCLike.I : 𝕜) a v, h1 v, h1 ((RCLike.I : 𝕜) • v), smul_smul (RCLike.I : 𝕜)]
    rw [show (a * ((ι v k : 𝕜) - RCLike.I * (ι ((RCLike.I : 𝕜) • v) k : 𝕜)) : 𝕜) =
      ((RCLike.re a : 𝕜) + (RCLike.im a : 𝕜) * RCLike.I) *
        ((ι v k : 𝕜) - RCLike.I * (ι ((RCLike.I : 𝕜) • v) k : 𝕜)) by rw [RCLike.re_add_im]]
    rcases RCLike.I_mul_I_ax (K := 𝕜) with h | h
    · simp only [h, mul_zero, zero_smul, smul_zero, map_zero, map_smul, add_zero, sub_zero,
        Pi.zero_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_mul]
    · simp only [h, map_add, map_smul, neg_smul, one_smul, map_neg, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul, RCLike.ofReal_mul]
      linear_combination ((RCLike.im a : 𝕜) * (ι ((RCLike.I : 𝕜) • v) k : 𝕜)) * h

theorem scalarExtension_apply (ι : W →ₗ[ℝ] (Fin m → ℝ)) (v : W) (k : Fin m) :
    scalarExtension (𝕜 := 𝕜) ι v k = (ι v k : 𝕜) - RCLike.I * (ι ((RCLike.I : 𝕜) • v) k : 𝕜) :=
  rfl

theorem injective_scalarExtension {ι : W →ₗ[ℝ] (Fin m → ℝ)} (hι : Injective ι) :
    Injective (scalarExtension (𝕜 := 𝕜) ι) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => hι ?_
  rw [map_zero]
  ext k
  have h := congrArg RCLike.re (congrFun hv k)
  rw [scalarExtension_apply] at h
  simpa using h

/-- Real matrices act on `𝕜ᵐ`, and `scalarExtension` commutes with this action. -/
theorem scalarExtension_mulVec (ι : W →ₗ[ℝ] (Fin m → ℝ)) (M : Matrix (Fin m) (Fin m) ℝ)
    (A : W →ₗ[𝕜] W) (h : ∀ v, ι (A v) = M *ᵥ ι v) (v : W) :
    scalarExtension (𝕜 := 𝕜) ι (A v) =
      M.map (RCLike.ofReal : ℝ → 𝕜) *ᵥ scalarExtension (𝕜 := 𝕜) ι v := by
  ext k
  rw [scalarExtension_apply, ← map_smul, h, h]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, scalarExtension_apply, mul_sub,
    Finset.sum_sub_distrib, RCLike.ofReal_sum, RCLike.ofReal_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

end Complexify

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]

/-- The representation on `𝕜ᵐ` defined by a homomorphism to the real matrices. -/
def matrixRepresentation (𝕜 : Type*) [RCLike 𝕜] {m : ℕ}
    (η : G →* Matrix.GeneralLinearGroup (Fin m) ℝ) : Representation 𝕜 G (Fin m → 𝕜) where
  toFun g := Matrix.toLin' ((η g : Matrix (Fin m) (Fin m) ℝ).map (RCLike.ofReal : ℝ → 𝕜))
  map_one' := by
    rw [map_one, Units.val_one, Matrix.map_one _ RCLike.ofReal_zero RCLike.ofReal_one,
      Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    have h1 : ((η (g * h) : Matrix (Fin m) (Fin m) ℝ)).map (RCLike.ofReal : ℝ → 𝕜) =
        (η g : Matrix (Fin m) (Fin m) ℝ).map (RCLike.ofReal : ℝ → 𝕜) *
          (η h : Matrix (Fin m) (Fin m) ℝ).map (RCLike.ofReal : ℝ → 𝕜) := by
      rw [map_mul, Units.val_mul]
      exact Matrix.map_mul (f := (algebraMap ℝ 𝕜))
    rw [h1, Matrix.toLin'_mul]
    rfl

omit [TopologicalSpace G] in
theorem matrixRepresentation_apply {m : ℕ} (η : G →* Matrix.GeneralLinearGroup (Fin m) ℝ) (g : G)
    (v : Fin m → 𝕜) : matrixRepresentation 𝕜 η g v =
      (η g : Matrix (Fin m) (Fin m) ℝ).map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v :=
  Matrix.toLin'_apply _ v

theorem continuous_matrixRepresentation {m : ℕ} {η : G →* Matrix.GeneralLinearGroup (Fin m) ℝ}
    (hη : Continuous η) (ℓ : Module.Dual 𝕜 (Fin m → 𝕜)) (v : Fin m → 𝕜) :
    Continuous fun g => ℓ (matrixRepresentation 𝕜 η g v) := by
  refine ℓ.continuous_of_finiteDimensional.comp (continuous_pi fun k => ?_)
  simp only [matrixRepresentation_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact continuous_finsetSum _ fun j _ => (RCLike.continuous_ofReal.comp
    ((Units.continuous_val.comp hη).matrix_elem k j)).mul continuous_const

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G]

/-- **Representations of subgroups**: for a closed subgroup `H` of a compact group `G`, every
finite-dimensional continuous representation of `H` over `𝕜 = ℝ, ℂ` is contained in the restriction
of a unitary representation of `G` (Bredon, *Introduction to Compact Transformation Groups*, Theorem
0.4.2; Bröcker–tom Dieck, *Representations of Compact Lie Groups*, III (4.5)). -/
theorem exists_equivariant_embedding_unitary (H : Subgroup G) (hH : IsClosed (H : Set G))
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] (σ : Representation 𝕜 H V)
    (hσ : ∀ (ℓ : Module.Dual 𝕜 V) (v : V), Continuous fun h => ℓ (σ h v)) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (J : V →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)), Continuous π ∧ ContRepresentation.IsUnitary π ∧
        Injective J ∧ ∀ (h : H) v, J (σ h v) = π h (J v) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨n₁, ρ, e₁, hρ, -, he₁⟩ := exists_unitary_model σ hσ
  -- the underlying real representation
  let ρ' : ContRepresentation ℝ H (EuclideanSpace 𝕜 (Fin n₁)) := .ofMonoidHom
    { toFun := fun h => (ρ h).restrictScalars ℝ
      map_one' := by rw [map_one]; rfl
      map_mul' := fun h k => by rw [map_mul]; rfl }
  have hρ' : Continuous ρ' := by
    have h1 := continuous_clm_apply.1 hρ
    exact continuous_clm_apply.2 h1
  have : FiniteDimensional ℝ (EuclideanSpace 𝕜 (Fin n₁)) :=
    FiniteDimensional.trans ℝ 𝕜 (EuclideanSpace 𝕜 (Fin n₁))
  obtain ⟨m₁, e₂, η₁, hη₁, he₂⟩ := exists_glHom_of_contRepresentation ρ' hρ'
  obtain ⟨m, k, η, μ, e, hη, -, he⟩ := exists_glHom_restrict_equiv H hH η₁ hη₁
  let ι : EuclideanSpace 𝕜 (Fin n₁) →ₗ[ℝ] (Fin m → ℝ) :=
    e.toLinearMap ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ e₂.toLinearEquiv.toLinearMap
  have hι : Injective ι := e.injective.comp (LinearMap.inl_injective.comp e₂.injective)
  have hιeq : ∀ (h : H) v, ι (ρ h v) = (η h : Matrix (Fin m) (Fin m) ℝ) *ᵥ ι v := fun h v => by
    change e (e₂ (ρ' h v), 0) = _ *ᵥ e (e₂ v, 0)
    rw [he, he₂, Matrix.mulVec_zero]
  obtain ⟨n, π, e', hπ, hu, he'⟩ :=
    exists_unitary_model (matrixRepresentation 𝕜 η) (continuous_matrixRepresentation hη)
  refine ⟨n, π, e'.toLinearMap ∘ₗ scalarExtension ι ∘ₗ e₁.toLinearMap, hπ, hu,
    e'.injective.comp ((injective_scalarExtension hι).comp e₁.injective), fun h v => ?_⟩
  change e' (scalarExtension ι (e₁ (σ h v))) = π h (e' (scalarExtension ι (e₁ v)))
  rw [he₁, ← he', matrixRepresentation_apply]
  exact congrArg e' (scalarExtension_mulVec ι _ (ρ h : _ →ₗ[𝕜] _) (hιeq h) (e₁ v))

end TopComb
