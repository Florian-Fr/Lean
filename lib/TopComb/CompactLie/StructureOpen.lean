module

public import TopComb.CompactLie.StructureSubgroup
public import TauCeti.Geometry.Lie.Exponential.Derivative.Log
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Products of exponential curves cover a neighbourhood in a closed subgroup

Let `K` be a closed subgroup of a Lie group with Lie algebra `𝔨`, and let `aₖ, bₖ ∈ 𝔨`
(`k < d`) be such that the sums `aₖ + bₖ` span `𝔨`. Then every element `exp Y` with `Y ∈ 𝔨` near
`0` is a product `∏ₖ exp (tₖ aₖ) exp (tₖ bₖ)`. The proof applies the inverse function theorem to
the logarithm of this product, whose derivative at `0` is `t ↦ ∑ₖ tₖ (aₖ + bₖ)`.

This is the analytic input for the simplicity of the factors in the structure theorem for compact
connected Lie groups (Bredon, *Introduction to Compact Transformation Groups*, Theorem 0.6.9,
p. 30).

## Main results

* `TopComb.CompactLieStructure.eventually_exists_lieExp_eq`: near the identity, an element of a
  closed subgroup is the exponential of a small element of its Lie algebra.
* `TopComb.CompactLieStructure.exists_nhds_lieExp_eq_list_prod`: the covering statement above.
-/

@[expose] public section

noncomputable section

open Set Topology Filter TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace TopComb.CompactLieStructure

/-- A list product all of whose factors except one are `1`. -/
theorem list_prod_ofFn_eq_of_forall_ne {M : Type*} [Monoid M] :
    ∀ {d : ℕ} (f : Fin d → M) (k : Fin d), (∀ j, j ≠ k → f j = 1) → (List.ofFn f).prod = f k
  | 0, _, k, _ => k.elim0
  | d + 1, f, k, h => by
    rw [List.ofFn_succ, List.prod_cons]
    cases k using Fin.cases with
    | zero =>
      rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ x).1 hx
      exact h _ (Fin.succ_ne_zero j)
    | succ k =>
      rw [h 0 (Fin.succ_ne_zero k).symm, one_mul]
      exact list_prod_ofFn_eq_of_forall_ne _ k fun j hj ↦ h _ fun h' ↦ hj (Fin.succ_injective _ h')

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] finiteDimensional_lieAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- A finite ordered product of smooth curves, evaluated coordinatewise, is smooth. -/
theorem contMDiff_list_prod_ofFn :
    ∀ {d : ℕ} (γ : Fin d → ℝ → G), (∀ k, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ k)) →
      ContMDiff 𝓘(ℝ, Fin d → ℝ) I ∞ (fun t : Fin d → ℝ ↦ (List.ofFn fun k ↦ γ k (t k)).prod)
  | 0, _, _ => by simpa using contMDiff_const
  | d + 1, γ, hγ => by
    simp only [List.ofFn_succ, List.prod_cons]
    have h0 : ContMDiff 𝓘(ℝ, Fin (d + 1) → ℝ) I ∞ fun t : Fin (d + 1) → ℝ ↦ γ 0 (t 0) :=
      (hγ 0).comp (ContinuousLinearMap.proj 0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ).contMDiff
    have h1 := (contMDiff_list_prod_ofFn (fun k : Fin d ↦ γ k.succ) fun k ↦ hγ _).comp
      (ContinuousLinearMap.pi fun k : Fin d ↦
        (ContinuousLinearMap.proj k.succ : (Fin (d + 1) → ℝ) →L[ℝ] ℝ)).contMDiff
    exact h0.mul h1

/-- **Small logarithms in a closed subgroup.** For a closed subgroup `K` and a neighbourhood `V`
of `0` in the Lie algebra, every element of `K` near the identity is `exp Y` for some `Y ∈ V` in
the Lie algebra of `K`. -/
theorem eventually_exists_lieExp_eq {K : Subgroup G} (hK : IsClosed (K : Set G))
    {V : Set (LeftInvariantDerivation I G)} (hV : V ∈ 𝓝 0) :
    ∀ᶠ g in 𝓝 (1 : G), g ∈ K → ∃ Y ∈ lieSubalgebraOfSubgroup (I := I) K, Y ∈ V ∧
      lieExp (I := I) Y = g := by
  obtain ⟨q, ε, _, hε, hsep, hf⟩ := exists_complement_data_of_isClosed_subgroup (I := I) hK
  set p := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  set f := Submodule.lieExpMulLieExp (I := I) (G := G) p q
  have hf1 : f 0 = 1 := Submodule.lieExpMulLieExp_zero p q
  let W : Set (p × q) := (fun z : p × q ↦ (z.1 : LeftInvariantDerivation I G)) ⁻¹' V ∩
    (fun z : p × q ↦ ‖(z.2 : LeftInvariantDerivation I G)‖) ⁻¹' Iio ε
  have hW : W ∈ 𝓝 (0 : p × q) := by
    refine inter_mem ?_ ?_
    · exact (continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
        (by simpa using hV)
    · exact (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
        |>.preimage_mem_nhds (by
          simp only [Function.comp_apply, Prod.snd_zero, ZeroMemClass.coe_zero, norm_zero]
          exact Iio_mem_nhds hε)
  have hψ0 : hf.localInverse 1 = 0 := by
    rw [← hf1]
    exact hf.localInverse_left_inv hf.localInverse_mem_target
  have hcont := hf.continuousAt_localInverse
  rw [hf1] at hcont
  have hpre : hf.localInverse ⁻¹' W ∈ 𝓝 (1 : G) := hcont.preimage_mem_nhds (by rwa [hψ0])
  have hsrc : hf.localInverse.source ∈ 𝓝 (1 : G) := by
    have := hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source
    rwa [hf1] at this
  filter_upwards [hpre, hsrc] with g hg hgs hgK
  set z := hf.localInverse g
  have hz : f z = g := hf.localInverse_right_inv hgs
  have hz' : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) *
      lieExp (I := I) (z.2 : LeftInvariantDerivation I G) = g := by
    rw [← hz]
    exact (Submodule.lieExpMulLieExp_apply p q z).symm
  have h1K : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) ∈ K := by
    have := (mem_lieSubalgebraOfSubgroup (I := I) hK).1 z.1.2 1
    rwa [one_smul] at this
  have h2 : (z.2 : LeftInvariantDerivation I G) = 0 := by
    refine (hsep _ z.2.2 hg.2).1 ?_
    have : lieExp (I := I) (z.2 : LeftInvariantDerivation I G) =
        (lieExp (I := I) (z.1 : LeftInvariantDerivation I G))⁻¹ * g := by
      rw [← hz', inv_mul_cancel_left]
    rw [this]
    exact K.mul_mem (K.inv_mem h1K) hgK
  refine ⟨z.1, z.1.2, hg.1, ?_⟩
  rw [← hz', h2, lieExp_zero, mul_one]

/-- **Products of exponential curves cover a neighbourhood** in a closed subgroup `K`: if
`aₖ, bₖ` lie in the Lie algebra `𝔨` of `K` and the sums `aₖ + bₖ` span `𝔨`, then for `Y ∈ 𝔨` near
`0` the element `exp Y` is a product `∏ₖ exp (tₖ aₖ) exp (tₖ bₖ)`. -/
theorem exists_nhds_lieExp_eq_list_prod {K : Subgroup G} (hK : IsClosed (K : Set G)) {d : ℕ}
    (a b : Fin d → LeftInvariantDerivation I G)
    (ha : ∀ k, a k ∈ lieSubalgebraOfSubgroup (I := I) K)
    (hb : ∀ k, b k ∈ lieSubalgebraOfSubgroup (I := I) K)
    (hspan : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule ≤
      Submodule.span ℝ (Set.range fun k ↦ a k + b k)) :
    ∃ V ∈ 𝓝 (0 : LeftInvariantDerivation I G), ∀ Y ∈ lieSubalgebraOfSubgroup (I := I) K,
      Y ∈ V → ∃ t : Fin d → ℝ,
        (List.ofFn fun k ↦ lieExp (I := I) (t k • a k) * lieExp (I := I) (t k • b k)).prod =
          lieExp (I := I) Y := by
  set p := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule with hp
  -- coordinates on the Lie algebra
  let Lq := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let e : LeftInvariantDerivation I G ≃L[ℝ] E :=
    (Lq : LeftInvariantDerivation I G ≃ₗ[ℝ] E).toContinuousLinearEquiv
  have hexp : ∀ Y, lieExp (I := I) Y =
      mulInvariantExp (I := I) (G := G) (e Y : GroupLieAlgebra I G) :=
    fun Y ↦ lieExp_eq_mulInvariantExp Y
  let γ : Fin d → ℝ → G := fun k s ↦ lieExp (I := I) (s • a k) * lieExp (I := I) (s • b k)
  let Φ : (Fin d → ℝ) → G := fun t ↦ (List.ofFn fun k ↦ γ k (t k)).prod
  let lg : G → E := fun g ↦ mulInvariantLog (I := I) (G := G) g
  let ex : E → G := fun v ↦ mulInvariantExp (I := I) (G := G) v
  have hexp' : ∀ Y, lieExp (I := I) Y = ex (e Y) := hexp
  let F : (Fin d → ℝ) → LeftInvariantDerivation I G := fun t ↦ e.symm (lg (Φ t))
  -- smoothness of `F`
  have hsmul : ∀ c : LeftInvariantDerivation I G,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, LeftInvariantDerivation I G) ∞ fun s : ℝ ↦ s • c :=
    fun c ↦ (contDiff_id.smul contDiff_const).contMDiff
  have hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ k) := fun k ↦
    ((contMDiff_lieExp (I := I) (G := G)).comp (hsmul (a k))).mul
      ((contMDiff_lieExp (I := I) (G := G)).comp (hsmul (b k)))
  have hΦ : ContMDiff 𝓘(ℝ, Fin d → ℝ) I ∞ Φ := contMDiff_list_prod_ofFn γ hγ
  have hΦ0 : Φ 0 = 1 := by
    simp only [Φ, γ, Pi.zero_apply, zero_smul, lieExp_zero, mul_one]
    exact List.prod_eq_one fun x hx ↦ by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ x).1 hx
      rfl
  have hlog : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ (fun t ↦ lg (Φ t)) 0 :=
    ContMDiffAt.comp_of_eq (contMDiffAt_mulInvariantLog_one (I := I) (G := G)) hΦ.contMDiffAt hΦ0
  have hF : ContDiffAt ℝ ∞ F 0 :=
    e.symm.contDiff.contDiffAt.comp 0 (contMDiffAt_iff_contDiffAt.1 hlog)
  have hD := hF.hasStrictFDerivAt_fderiv (by simp)
  set D := fderiv ℝ F 0
  -- the derivative on the coordinate vectors
  have hDk : ∀ k, D (Pi.single k 1) = a k + b k := by
    intro k
    have h1 : HasDerivAt (fun s : ℝ ↦ F (s • Pi.single k 1)) (D (Pi.single k 1)) 0 := by
      have := hD.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))) (by simp)
      simp only [id, one_smul] at this
      exact this
    have h2 : (fun s : ℝ ↦ F (s • Pi.single k 1)) = fun s ↦ e.symm (show E from
        mulInvariantLog (I := I) (G := G)
          (mulInvariantExp (I := I) (G := G) (s • (e (a k) : GroupLieAlgebra I G)) *
            mulInvariantExp (I := I) (G := G) (s • (e (b k) : GroupLieAlgebra I G)))) := by
      funext s
      simp only [F, Φ]
      rw [list_prod_ofFn_eq_of_forall_ne _ k]
      · simp only [γ, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hexp, map_smul]
        rfl
      · intro j hj
        simp [γ, Pi.single_eq_of_ne hj]
    have h3 := hasDerivAt_mulInvariantLog_mulInvariantExp_smul_mul_mulInvariantExp_smul
      (I := I) (G := G) (e (a k)) (e (b k))
    have h4 := e.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    rw [h2] at h1
    rw [h1.unique h4]
    change e.symm (e (a k) + e (b k)) = _
    simp
  -- the range of `D` contains `𝔨`
  have hrange : p ≤ LinearMap.range (D : (Fin d → ℝ) →ₗ[ℝ] LeftInvariantDerivation I G) :=
    hspan.trans (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ⟨_, hDk k⟩))
  -- project to `𝔨` along a complement
  obtain ⟨q, hq⟩ := p.exists_isCompl
  let π : LeftInvariantDerivation I G →L[ℝ] p :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto p q hq)
  have hπ : ∀ Y (hY : Y ∈ p), π Y = ⟨Y, hY⟩ := fun Y hY ↦
    Submodule.projectionOnto_apply_left hq ⟨Y, hY⟩
  let H : (Fin d → ℝ) → p := fun t ↦ π (F t)
  have hH : HasStrictFDerivAt H (π.comp D) 0 := π.hasStrictFDerivAt.comp 0 hD
  have hsurj : (π.comp D).range = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨t, ht⟩ := hrange y.2
    refine ⟨t, ?_⟩
    change π (D t) = y
    rw [show D t = (y : LeftInvariantDerivation I G) from ht, hπ _ y.2]
  have hmap := hH.map_nhds_eq_of_surj hsurj
  have hlg1 : lg 1 = 0 := mulInvariantLog_one (I := I) (G := G)
  have hF0 : F 0 = 0 := by
    simp only [F, hΦ0, hlg1, map_zero]
  have hH0 : H 0 = 0 := by simp only [H, hF0, map_zero]
  -- near `0`, `F t` lies in `𝔨` and exponentiates to `Φ t`
  have hV₀ : {Y : LeftInvariantDerivation I G | lg (ex (e Y)) = e Y} ∈ 𝓝 0 := by
    have h : {v : E | lg (ex v) = v} ∈ 𝓝 (e 0) := by
      rw [map_zero]
      exact eventually_mulInvariantLog_exp (I := I) (G := G)
    exact e.continuous.continuousAt.preimage_mem_nhds h
  have hev1 := eventually_exists_lieExp_eq (I := I) hK hV₀
  have hev2 := eventually_mulInvariantExp_log (I := I) (G := G)
  have hΦc : Tendsto Φ (𝓝 0) (𝓝 1) := hΦ0 ▸ hΦ.continuous.tendsto 0
  have hγK : ∀ k s, γ k s ∈ K := fun k s ↦
    K.mul_mem ((mem_lieSubalgebraOfSubgroup (I := I) hK).1 (ha k) s)
      ((mem_lieSubalgebraOfSubgroup (I := I) hK).1 (hb k) s)
  have hS : ∀ᶠ t in 𝓝 0, F t ∈ p ∧ lieExp (I := I) (F t) = Φ t := by
    filter_upwards [hΦc.eventually hev1, hΦc.eventually hev2] with t h1 h2
    have hΦK : Φ t ∈ K := list_prod_mem fun x hx ↦ by
      obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ x).1 hx
      exact hγK k (t k)
    obtain ⟨Y, hYK, hYV, hY⟩ := h1 hΦK
    have hFY : F t = Y := by
      simp only [F]
      rw [← hY, hexp', show lg (ex (e Y)) = e Y from hYV, ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨hFY ▸ hYK, ?_⟩
    rw [hexp']
    simp only [F, ContinuousLinearEquiv.apply_symm_apply]
    exact h2
  have himg : H '' {t | F t ∈ p ∧ lieExp (I := I) (F t) = Φ t} ∈ 𝓝 (0 : p) := by
    rw [← hH0, ← hmap]
    exact image_mem_map hS
  rw [nhds_subtype, Filter.mem_comap] at himg
  obtain ⟨V, hV, hVsub⟩ := himg
  refine ⟨V, by simpa using hV, fun Y hY hYV ↦ ?_⟩
  obtain ⟨t, ⟨htp, htΦ⟩, hHt⟩ := hVsub (show (⟨Y, hY⟩ : p) ∈ Subtype.val ⁻¹' V from hYV)
  have hFt : F t = Y := by
    have := congrArg Subtype.val hHt
    simp only [H] at this
    rwa [hπ _ htp] at this
  exact ⟨t, by rw [← hFt]; exact htΦ.symm⟩

end TopComb.CompactLieStructure
