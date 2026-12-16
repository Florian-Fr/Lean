module

public import TopComb.CompactLie.RepresentativeCoeff

/-!
# Approximation by representations

Theorems 0.4.2 and 0.4.3 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), for a compact group `G` and a closed subgroup `H`:

* `exists_glHom_isotropy_subset` (Theorem 0.4.3): for a neighbourhood `U` of `1` there are a
  continuous homomorphism `ρ : G →* GL(n, ℝ)` and `v ∈ ℝⁿ` with `H ⊆ G_v ⊆ U H`;
* `exists_glHom_restrict_equiv` (Theorem 0.4.2): every continuous homomorphism
  `ρ : H →* GL(n, ℝ)` is contained in the restriction to `H` of a continuous homomorphism
  `η : G →* GL(m, ℝ)`: `η | H ≈ ρ ⊕ μ` for a continuous `μ : H →* GL(k, ℝ)`.

The book derives both from the spectral theory of the compact symmetric operators
`f ↦ ∫ h(x y⁻¹) f(y) dy` of Lemma 0.4.1. The proofs here use instead the Peter–Weyl density of the
coefficients of finite-dimensional representations (`exists_isRepCoeff_dist_lt`) and Haar
averaging over `H` (`exists_intertwining_average`):

* for 0.4.3, a function `f` on `G` equal to `1` on `H` and to `0` off `U H` is approximated within
  `1/3` by a coefficient `x ↦ ℓ (π(x) a)`; the average `v = ∫_H π(y) a dy` is fixed by `H`, and
  `ℓ (π(x) v)` is close to `∫_H f(x y) dy`, which is `1` at `x = 1` and `0` off `U H`;
* for 0.4.2, averaging coefficients over `H` gives linear maps `L : V → ℝⁿ` with
  `L ∘ π(y) = ρ(y) ∘ L` for `y ∈ H`, whose images are dense, hence fill `ℝⁿ`; a surjective such
  `L` has an `H`-equivariant section (Haar averaging again), which splits `π | H` as `ρ ⊕ μ` with
  `μ` the representation of `H` on the kernel of `L`.
-/

@[expose] public section

open MeasureTheory Topology
open scoped Matrix Pointwise

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G]

/-! ### Theorem 0.4.3 -/

/-- **Isotropy groups between `H` and `U H`**: for a closed subgroup `H` of a compact group `G`
and a neighbourhood `U` of `1` there are a continuous representation `π` of `G` on a
finite-dimensional real normed space and a vector `v` fixed by `H` whose isotropy group
`{g | π(g) v = v}` lies in `U H`. -/
theorem exists_contRepresentation_isotropy_subset (H : Subgroup G) (hH : IsClosed (H : Set G))
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (π : ContRepresentation ℝ G V) (v : V), Continuous π ∧ (∀ h ∈ H, π h v = v) ∧
        ∀ g, π g v = v → g ∈ U * (H : Set G) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  -- The open set `O = (interior U) H`, saturated under right multiplication by `H`.
  set O : Set G := interior U * (H : Set G) with hOdef
  have hO : IsOpen O := isOpen_interior.mul_right
  have hHO : (H : Set G) ⊆ O := fun h hh =>
    ⟨1, mem_interior_iff_mem_nhds.mpr hU, h, hh, one_mul h⟩
  have hOsat : ∀ (x : G) (y : H), x * y ∈ O → x ∈ O := by
    rintro x y ⟨u, hu, h, hh, hxy⟩
    refine ⟨u, hu, h * (y : G)⁻¹, H.mul_mem hh (H.inv_mem y.2), ?_⟩
    simp only at hxy ⊢
    rw [← mul_assoc, hxy, mul_inv_cancel_right]
  have hOU : O ⊆ U * (H : Set G) := Set.mul_subset_mul_right interior_subset
  -- A function `f` equal to `0` off `O` and to `1` on `H`.
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl hH
    (Set.disjoint_compl_left_iff_subset.mpr hHO)
  -- A representation coefficient `φ(x) = ℓ (π(x) a)` within `1/3` of `f`.
  obtain ⟨φ, hφ, hdist⟩ := (TauCeti.dense_representativeSubmodule ℝ G).exists_dist_lt f
    (by norm_num : (0 : ℝ) < 1 / 3)
  obtain ⟨V, _, _, _, π, hπ, a, ℓ, hℓ⟩ := isRepCoeff_of_mem_representativeSubmodule hφ
  have hφf : ∀ x, ‖φ x - f x‖ ≤ 1 / 3 := fun x => by
    rw [← dist_eq_norm, dist_comm]
    exact ((ContinuousMap.dist_apply_le_dist x).trans_lt hdist).le
  -- The average `v = ∫_H π(y) a dy`.
  have hint : ∀ b : V, Integrable (fun y : H => π y b) (TauCeti.haarProb H) := fun b =>
    integrable_haarProb ((continuous_clm_apply.mp hπ b).comp continuous_subtype_val)
  set v : V := ∫ y : H, π y a ∂TauCeti.haarProb H
  refine ⟨V, inferInstance, inferInstance, inferInstance, π, v, hπ, fun h hh => ?_, fun g hg => ?_⟩
  · rw [← (π h).integral_comp_comm (hint a)]
    simp only [ContRepresentation.apply_apply]
    exact integral_mul_left_eq_self (fun y : H => π y a) (⟨h, hh⟩ : H)
  -- `ℓ (π(x) v)` is within `1/3` of `∫_H f(x y) dy`.
  have hmain : ∀ x, ‖ℓ (π x v) - ∫ y : H, f (x * y) ∂TauCeti.haarProb H‖ ≤ 1 / 3 := fun x => by
    have hℓx : ℓ (π x v) = ∫ y : H, φ (x * y) ∂TauCeti.haarProb H := by
      rw [show ℓ (π x v) = (LinearMap.toContinuousLinearMap ℓ ∘L π x) v from rfl,
        ← ContinuousLinearMap.integral_comp_comm _ (hint a)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      show ℓ (π x (π (y : G) a)) = φ (x * y)
      rw [hℓ, map_mul]
      rfl
    rw [hℓx, ← integral_sub (integrable_haarProb (by fun_prop)) (integrable_haarProb (by fun_prop))]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => hφf _)).trans ?_
    simp
  have h1 := hmain 1
  have hπ1 : π 1 v = v := by simp
  simp only [hπ1, one_mul] at h1
  rw [integral_congr_ae (ae_of_all _ fun y : H => hf1 y.2)] at h1
  simp only [Pi.one_apply, integral_const, probReal_univ, one_smul] at h1
  by_contra hgU
  have hg0 := hmain g
  rw [hg, integral_congr_ae (ae_of_all _ fun y : H =>
    hf0 (fun hgy => hgU (hOU (hOsat g y hgy))))] at hg0
  simp only [Pi.zero_apply, integral_zero, sub_zero] at hg0
  rw [Real.norm_eq_abs] at h1 hg0
  linarith [(abs_le.mp h1).1, (abs_le.mp hg0).2]

/-- **Theorem 0.4.3**: for a closed subgroup `H` of a compact group `G` and a neighbourhood `U` of
`1` there are a continuous homomorphism `ρ : G →* GL(n, ℝ)` and `v ∈ ℝⁿ` with
`H ⊆ G_v ⊆ U H`, where `G_v = {g | ρ(g) v = v}`. See Bredon, *Introduction to Compact
Transformation Groups*, Theorem 0.4.3 (p. 20). -/
theorem exists_glHom_isotropy_subset (H : Subgroup G) (hH : IsClosed (H : Set G)) {U : Set G}
    (hU : U ∈ 𝓝 (1 : G)) :
    ∃ (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) (v : Fin n → ℝ), Continuous ρ ∧
      (H : Set G) ⊆ {g | (ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = v} ∧
        {g | (ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = v} ⊆ U * (H : Set G) := by
  obtain ⟨V, _, _, _, π, v, hπ, hH', hU'⟩ := exists_contRepresentation_isotropy_subset H hH hU
  obtain ⟨m, e, η, hη, hηe⟩ := exists_glHom_of_contRepresentation π hπ
  refine ⟨m, η, e v, hη, fun h hh => ?_, fun g hg => hU' g (e.injective ?_)⟩
  · simp only [Set.mem_ofPred_eq, hηe, hH' h hh]
  · rw [← hηe]
    exact hg

/-! ### Theorem 0.4.2 -/

section Induced

variable (H : Subgroup G) {n : ℕ} (ρ : ContRepresentation ℝ H (Fin n → ℝ))

/-- The subspaces `W ⊆ ℝⁿ` contained in the image of a linear map `L : V → ℝⁿ` from a continuous
finite-dimensional representation `π` of `G` with `L ∘ π(y) = ρ(y) ∘ L` for `y ∈ H`. -/
private def InducedRange (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (π : ContRepresentation ℝ G V), Continuous π ∧ ∃ L : V →ₗ[ℝ] (Fin n → ℝ),
      (∀ (h : H) (b : V), L (π h b) = ρ h (L b)) ∧ W ≤ LinearMap.range L

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] in
private theorem inducedRange_bot : InducedRange H ρ ⊥ :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, ContRepresentation.trivial ℝ G ℝ,
    continuous_const, 0, fun _ _ => by simp, bot_le⟩

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] in
private theorem InducedRange.mono {W W' : Submodule ℝ (Fin n → ℝ)} (hW : InducedRange H ρ W)
    (h : W' ≤ W) : InducedRange H ρ W' := by
  obtain ⟨V, i₁, i₂, i₃, π, hπ, L, hL, hWL⟩ := hW
  exact ⟨V, i₁, i₂, i₃, π, hπ, L, hL, h.trans hWL⟩

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] in
private theorem InducedRange.sup {W₁ W₂ : Submodule ℝ (Fin n → ℝ)} (h₁ : InducedRange H ρ W₁)
    (h₂ : InducedRange H ρ W₂) : InducedRange H ρ (W₁ ⊔ W₂) := by
  obtain ⟨V₁, _, _, _, π₁, hπ₁, L₁, hL₁, hW₁⟩ := h₁
  obtain ⟨V₂, _, _, _, π₂, hπ₂, L₂, hL₂, hW₂⟩ := h₂
  refine ⟨V₁ × V₂, inferInstance, inferInstance, inferInstance, contRepresentationProd π₁ π₂,
    continuous_contRepresentationProd hπ₁ hπ₂,
    L₁ ∘ₗ LinearMap.fst ℝ V₁ V₂ + L₂ ∘ₗ LinearMap.snd ℝ V₁ V₂, fun h b => ?_,
    sup_le (hW₁.trans ?_) (hW₂.trans ?_)⟩
  · simp [contRepresentationProd_apply, hL₁, hL₂]
  · rintro _ ⟨b, rfl⟩
    exact ⟨(b, 0), by simp⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨(0, b), by simp⟩

/-- **Approximate equivariant evaluation**: for a continuous representation `ρ` of a closed
subgroup `H` of a compact group `G` on `ℝⁿ`, a vector `v` and `ε > 0` there are a continuous
finite-dimensional representation `π` of `G`, a linear map `L : V → ℝⁿ` with
`L ∘ π(y) = ρ(y) ∘ L` for `y ∈ H` and a vector `a` with `‖L a - v‖ < ε`. The map `L` is the
average over `H` of `y ↦ ρ(y)⁻¹ ∘ L₀ ∘ π(y)`, for a coefficient `x ↦ L₀ (π(x) a)` approximating
an extension to `G` of `y ↦ ρ(y) v`. -/
theorem exists_intertwining_dist_lt (hH : IsClosed (H : Set G)) (hρ : Continuous ρ)
    (v : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (π : ContRepresentation ℝ G V), Continuous π ∧ ∃ (L : V →ₗ[ℝ] (Fin n → ℝ)) (a : V),
        (∀ (h : H) (b : V), L (π h b) = ρ h (L b)) ∧ ‖L a - v‖ < ε := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  -- A continuous extension `ψ` of `y ↦ ρ(y) v` from `H` to `G` (Tietze).
  obtain ⟨ψ, hψ⟩ := ContinuousMap.exists_restrict_eq hH
    (⟨fun y : H => ρ y v, continuous_clm_apply.mp hρ v⟩ : C(H, Fin n → ℝ))
  have hψH : ∀ y : H, ψ y = ρ y v := fun y => DFunLike.congr_fun hψ y
  -- A bound `C` for the operators `ρ(y)⁻¹`.
  obtain ⟨C, hC⟩ := (isCompact_univ (X := H)).exists_bound_of_continuousOn
    (hρ.comp continuous_inv).continuousOn
  have hC' : 0 < |C| + 1 := by positivity
  -- A representation coefficient `φ(x) = L₀ (π(x) a)` near `ψ`.
  obtain ⟨φ, hφ, hφψ⟩ := exists_isRepCoeff_dist_lt ψ (div_pos hε (mul_pos two_pos hC'))
  obtain ⟨V, _, _, _, π, hπ, a, L₀, hL₀⟩ := hφ
  let σ : ContRepresentation ℝ H V := π.restrict H.subtype
  have hσ : Continuous σ := hπ.comp continuous_subtype_val
  obtain ⟨T, hT, hTapp⟩ :=
    exists_intertwining_average σ hσ ρ hρ (LinearMap.toContinuousLinearMap L₀)
  refine ⟨V, inferInstance, inferInstance, inferInstance, π, hπ, T, a, fun h b => hT h b, ?_⟩
  have hv : v = ∫ y : H, ρ y⁻¹ (ψ y) ∂TauCeti.haarProb H := by
    simp only [hψH, ContRepresentation.apply_apply, inv_mul_cancel, map_one,
      one_apply_eq_self, integral_const, probReal_univ, one_smul]
  have hcont : Continuous fun y : H => ρ y⁻¹ := hρ.comp continuous_inv
  have hint₁ : Integrable (fun y : H => ρ y⁻¹ (LinearMap.toContinuousLinearMap L₀ (σ y a)))
      (TauCeti.haarProb H) := integrable_haarProb (hcont.clm_apply
        ((LinearMap.toContinuousLinearMap L₀).continuous.comp (continuous_clm_apply.mp hσ a)))
  have hint₂ : Integrable (fun y : H => ρ y⁻¹ (ψ y)) (TauCeti.haarProb H) :=
    integrable_haarProb (hcont.clm_apply (ψ.continuous.comp continuous_subtype_val))
  change ‖T a - v‖ < ε
  rw [hTapp, hv, ← integral_sub hint₁ hint₂]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2) (ae_of_all _ fun y => ?_)).trans_lt ?_
  · change ‖ρ y⁻¹ (L₀ (π y a)) - ρ y⁻¹ (ψ y)‖ ≤ ε / 2
    rw [← hL₀, ← map_sub]
    refine ((ρ y⁻¹).le_opNorm _).trans ?_
    have hy : ‖ρ y⁻¹‖ ≤ |C| + 1 := (hC y (Set.mem_univ _)).trans ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one))
    calc ‖ρ y⁻¹‖ * ‖φ y - ψ y‖ ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) :=
          mul_le_mul hy (hφψ y).le (norm_nonneg _) hC'.le
      _ = ε / 2 := by field_simp
  · simp only [probReal_univ, mul_one]
    linarith

/-- **Surjective equivariant maps**: for a continuous representation `ρ` of a closed subgroup `H`
of a compact group `G` on `ℝⁿ` there are a continuous finite-dimensional representation `π` of `G`
and a surjective linear map `L : V → ℝⁿ` with `L ∘ π(y) = ρ(y) ∘ L` for `y ∈ H`. -/
theorem exists_intertwining_surjective (hH : IsClosed (H : Set G)) (hρ : Continuous ρ) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (π : ContRepresentation ℝ G V), Continuous π ∧ ∃ L : V →ₗ[ℝ] (Fin n → ℝ),
        (∀ (h : H) (b : V), L (π h b) = ρ h (L b)) ∧ Function.Surjective L := by
  -- The vectors `w` with `InducedRange H ρ (span {w})` form a subspace `S`.
  let S : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {w | InducedRange H ρ (Submodule.span ℝ {w})}
      zero_mem' := by simpa using inducedRange_bot H ρ
      add_mem' := fun {w₁ w₂} h₁ h₂ => (h₁.sup H ρ h₂).mono H ρ (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (Submodule.add_mem_sup
          (Submodule.mem_span_singleton_self w₁) (Submodule.mem_span_singleton_self w₂))))
      smul_mem' := fun c w hw => hw.mono H ρ (Submodule.span_singleton_smul_le ℝ c w) }
  -- `S` is dense, hence everything.
  have hS : ∀ w, w ∈ S := by
    intro w
    show w ∈ (S : Set (Fin n → ℝ))
    rw [← S.isClosed_of_finiteDimensional.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨V, i₁, i₂, i₃, π, hπ, L, a, hL, hLa⟩ := exists_intertwining_dist_lt H ρ hH hρ w hε
    refine ⟨L a, ⟨V, i₁, i₂, i₃, π, hπ, L, hL, ?_⟩, by rwa [dist_eq_norm, norm_sub_rev]⟩
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self L a)
  -- Finitely many vectors span `ℝⁿ`.
  have hspan : ∀ s : Finset (Fin n → ℝ), InducedRange H ρ (Submodule.span ℝ s) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using inducedRange_bot H ρ
    | insert w s _ ih =>
      rw [Finset.coe_insert, Submodule.span_insert]
      exact (hS w).sup H ρ ih
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := Fin n → ℝ)
  obtain ⟨V, i₁, i₂, i₃, π, hπ, L, hL, htop⟩ := hspan s
  rw [hs] at htop
  exact ⟨V, i₁, i₂, i₃, π, hπ, L, hL, LinearMap.range_eq_top.mp (top_le_iff.mp htop)⟩

end Induced

/-- **Theorem 0.4.2**: let `H` be a closed subgroup of a compact group `G` and
`ρ : H →* GL(n, ℝ)` a continuous homomorphism. Then there is a continuous homomorphism
`η : G →* GL(m, ℝ)` such that `ρ` is contained in the restriction of `η` to `H`:
`η | H ≈ ρ ⊕ μ` for a continuous `μ : H →* GL(k, ℝ)`, through a linear isomorphism
`e : ℝⁿ × ℝᵏ ≃ ℝᵐ` with `η(h) (e (u, w)) = e (ρ(h) u, μ(h) w)`. See Bredon, *Introduction to
Compact Transformation Groups*, Theorem 0.4.2 (p. 18). -/
theorem exists_glHom_restrict_equiv (H : Subgroup G) (hH : IsClosed (H : Set G)) {n : ℕ}
    (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℝ) (hρ : Continuous ρ) :
    ∃ (m k : ℕ) (η : G →* Matrix.GeneralLinearGroup (Fin m) ℝ)
      (μ : H →* Matrix.GeneralLinearGroup (Fin k) ℝ)
      (e : ((Fin n → ℝ) × (Fin k → ℝ)) ≃ₗ[ℝ] (Fin m → ℝ)), Continuous η ∧ Continuous μ ∧
        ∀ (h : H) (u : Fin n → ℝ) (w : Fin k → ℝ),
          (η h : Matrix (Fin m) (Fin m) ℝ) *ᵥ e (u, w) =
            e ((ρ h : Matrix (Fin n) (Fin n) ℝ) *ᵥ u, (μ h : Matrix (Fin k) (Fin k) ℝ) *ᵥ w) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  set ρ' := contRepresentationOfGL ρ
  have hρ' : Continuous ρ' := continuous_contRepresentationOfGL ρ hρ
  obtain ⟨V, _, _, _, π, hπ, L, hL, hsurj⟩ := exists_intertwining_surjective H ρ' hH hρ'
  let σ : ContRepresentation ℝ H V := π.restrict H.subtype
  have hσ : Continuous σ := hπ.comp continuous_subtype_val
  -- An `H`-equivariant section `s` of `L`.
  obtain ⟨s₀, hs₀⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  obtain ⟨s, hs, hsapp⟩ := exists_intertwining_average ρ' hρ' σ hσ
    (LinearMap.toContinuousLinearMap s₀)
  have hLs : ∀ u, L (s u) = u := fun u => by
    have hint : Integrable (fun y : H => σ y⁻¹ (LinearMap.toContinuousLinearMap s₀ (ρ' y u)))
        (TauCeti.haarProb H) := integrable_haarProb ((hσ.comp continuous_inv).clm_apply
          ((LinearMap.toContinuousLinearMap s₀).continuous.comp (continuous_clm_apply.mp hρ' u)))
    rw [hsapp]
    change LinearMap.toContinuousLinearMap L _ = u
    rw [← ContinuousLinearMap.integral_comp_comm _ hint]
    have h : ∀ y : H, L (σ y⁻¹ (s₀ (ρ' y u))) = u := fun y => by
      rw [show σ y⁻¹ = π (y⁻¹ : H) from rfl, hL, show L (s₀ (ρ' y u)) = ρ' y u from
        congrArg (· (ρ' y u)) hs₀, ContRepresentation.apply_apply, inv_mul_cancel, map_one,
        one_apply_eq_self]
    simp only [LinearMap.coe_toContinuousLinearMap', h, integral_const, probReal_univ, one_smul]
  -- The representation `μ₀` of `H` on the kernel of `L`.
  set N := LinearMap.ker L
  have hN : ∀ (h : H) (w : V), w ∈ N → π h w ∈ N := fun h w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [hL, hw, map_zero]
  let μ₀ : ContRepresentation ℝ H N := .ofMonoidHom
    { toFun := fun h => ((π h).comp N.subtypeL).codRestrict N fun w => hN h w w.2
      map_one' := ContinuousLinearMap.ext fun w => Subtype.ext (by simp)
      map_mul' := fun h₁ h₂ => ContinuousLinearMap.ext fun w => Subtype.ext (by
        show π (↑(h₁ * h₂)) w = π h₁ (π h₂ w)
        rw [Subgroup.coe_mul, map_mul]
        rfl) }
  have hμ₀app : ∀ (h : H) (w : N), (μ₀ h w : V) = π h w := fun _ _ => rfl
  have hμ₀ : Continuous μ₀ := continuous_clm_apply.mpr fun w =>
    ((continuous_clm_apply.mp hπ (w : V)).comp continuous_subtype_val).subtype_mk _
  -- The splitting `ℝⁿ × N ≃ V`, `(u, w) ↦ s u + w`.
  let Φ : ((Fin n → ℝ) × N) ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap
    ((s : (Fin n → ℝ) →ₗ[ℝ] V).coprod N.subtype)
    (L.prod (LinearMap.codRestrict N (LinearMap.id - (s : (Fin n → ℝ) →ₗ[ℝ] V) ∘ₗ L)
      fun b => by rw [LinearMap.mem_ker]; simp [hLs]))
    (LinearMap.ext fun b => by simp)
    (LinearMap.ext fun p => Prod.ext (by simp [hLs, LinearMap.mem_ker.mp p.2.2])
      (Subtype.ext (by simp [hLs, LinearMap.mem_ker.mp p.2.2])))
  have hΦ : ∀ (h : H) (u : Fin n → ℝ) (w : N), π h (Φ (u, w)) = Φ (ρ' h u, μ₀ h w) :=
    fun h u w => by
      simp only [Φ, LinearEquiv.coe_ofLinearMap, LinearMap.coprod_apply,
        Submodule.coe_subtype, map_add, hμ₀app]
      rw [show (s : (Fin n → ℝ) →ₗ[ℝ] V) (ρ' h u) = s (ρ' h u) from rfl, hs]
      rfl
  -- Matrix form.
  obtain ⟨m, eV, η, hη, hηe⟩ := exists_glHom_of_contRepresentation π hπ
  obtain ⟨k, eN, μ, hμ, hμe⟩ := exists_glHom_of_contRepresentation μ₀ hμ₀
  refine ⟨m, k, η, μ, ((LinearEquiv.refl ℝ _).prodCongr eN.symm.toLinearEquiv).trans
    (Φ.trans eV.toLinearEquiv), hη, hμ, fun h u w => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv]
  rw [hηe, hΦ, ← contRepresentationOfGL_apply, ← eN.apply_symm_apply w, hμe,
    eN.symm_apply_apply, eN.symm_apply_apply]

end TopComb
