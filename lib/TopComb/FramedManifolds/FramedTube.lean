module

public import TopComb.FramedManifolds.PointSets
public import TopComb.KTheory.FixedPointRepresentationExamples.StableFramings
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import Mathlib.Geometry.Manifold.WhitneyEmbedding

@[expose] public section

/-!
# Framed tubes of stably parallelizable manifolds

Let `M` be a closed smooth manifold with a framing `T_x M ⊕ V ≅ W`. Then `M` has an embedding in a
normed space `X` that extends to a smooth open embedding of `M × P`, where `P` is a normed space
with `dim X = dim M + dim P`, and the map `e(x, z) ↦ z` is a submersive collapse map
(`TopComb.FramedManifolds.exists_framedTube`).
-/

noncomputable section

open Bundle Function Set Topology TopologicalSpace Module Filter
open scoped ContDiff Manifold

namespace TopComb.FramedManifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {V W R : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup R] [NormedSpace ℝ R]
  [FiniteDimensional ℝ R]

/-- **Smooth families that extend a framing approximately**: let `i : M → R` be an immersion
of a compact manifold with a framing `T_x M ⊕ V ≅ W`. There is a smooth family of linear maps
`B_x : R ⊕ V → W` that are injective on the subspaces `di(T_x M) ⊕ V`. -/
theorem exists_smooth_injOn_family [CompactSpace M] [T2Space M]
    (hM : HasFraming 𝓘(ℝ, E) M V W) {i : M → R} (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R) ∞ i)
    (hi' : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i x)) :
    ∃ B : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, R × V →L[ℝ] W), R × V →L[ℝ] W⟯,
      ∀ (x : M) (τ : TangentSpace 𝓘(ℝ, E) x) (v : V),
        B x ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i x τ : R), v) = 0 → τ = 0 ∧ v = 0 := by
  obtain ⟨θ, hb, hθ⟩ := hM
  let D (x : M) (τ : TangentSpace 𝓘(ℝ, E) x) : R := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i x τ
  have hD : Continuous fun q : TangentBundle 𝓘(ℝ, E) M => D q.1 q.2 := by
    have h₁ := hi.continuous_tangentMap (by simp)
    exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, R)).continuous.comp h₁)
  let t (x : M) : Set (R × V →L[ℝ] W) := {B | ∀ τ v, (τ, v) ≠ 0 →
    ‖B (D x τ, v) - θ x (τ, v)‖ < ‖θ x (τ, v)‖}
  have ht (x) : Convex ℝ (t x) := by
    intro B hB B' hB' a b ha hb hab τ v hτv
    have h₁ := hB τ v hτv
    have h₂ := hB' τ v hτv
    have h₃ := convex_ball (θ x (τ, v)) ‖θ x (τ, v)‖ (mem_ball_iff_norm.2 h₁)
      (mem_ball_iff_norm.2 h₂) ha hb hab
    exact mem_ball_iff_norm.1 h₃
  have key : ∀ x₀ : M, ∃ B₀ : R × V →L[ℝ] W, ∀ᶠ y in 𝓝 x₀, B₀ ∈ t y := by
    intro x₀
    -- the linear map at `x₀`
    let S : E × V →ₗ[ℝ] R × V :=
      (show E →ₗ[ℝ] R from (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i x₀).toLinearMap).prodMap LinearMap.id
    have hS : LinearMap.ker S = ⊥ := LinearMap.ker_eq_bot.2 ((hi' x₀).prodMap injective_id)
    obtain ⟨L, hL⟩ := S.exists_leftInverse_of_injective hS
    let B₀ : R × V →L[ℝ] W :=
      LinearMap.toContinuousLinearMap ((show E × V →ₗ[ℝ] W from θ x₀) ∘ₗ L)
    have hB₀ (τ : TangentSpace 𝓘(ℝ, E) x₀) (v : V) : B₀ (D x₀ τ, v) = θ x₀ (τ, v) :=
      congrArg (θ x₀) (LinearMap.congr_fun hL (τ, v))
    refine ⟨B₀, ?_⟩
    -- the pairs `(τ, v)` with the required estimate form an open set
    let O : Set (TangentBundle 𝓘(ℝ, E) M × V) :=
      {q | ‖B₀ (D q.1.1 q.1.2, q.2) - θ q.1.1 (q.1.2, q.2)‖ < ‖θ q.1.1 (q.1.2, q.2)‖}
    have hO : IsOpen O := isOpen_lt ((((B₀.continuous.comp ((hD.comp continuous_fst).prodMk
      continuous_snd)).sub hθ)).norm) hθ.norm
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type) x₀
    have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have h₁ : ∀ᶠ y in 𝓝 x₀, ∀ p ∈ Metric.sphere (0 : E × V) 1,
        y ∈ e.baseSet → ((⟨y, e.symmL ℝ y p.1⟩ : TangentBundle 𝓘(ℝ, E) M), p.2) ∈ O := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun p hp => ?_
      have h₂ : ContinuousAt (fun z : M × (E × V) =>
          ((⟨z.1, e.symm z.1 z.2.1⟩ : TangentBundle 𝓘(ℝ, E) M), z.2.2)) (x₀, p) := by
        refine ContinuousAt.prodMk ?_ (by fun_prop)
        exact (e.continuousOn_symm.continuousAt (x := (x₀, p.1))
          ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)).comp
            (x := (x₀, p)) (f := fun z : M × (E × V) => (z.1, z.2.1)) (by fun_prop)
      have h₃ : ((⟨x₀, e.symm x₀ p.1⟩ : TangentBundle 𝓘(ℝ, E) M), p.2) ∈ O := by
        have h₄ : (e.symm x₀ p.1, p.2) ≠ (0 : TangentSpace 𝓘(ℝ, E) x₀ × V) := fun h₀ => by
          have h₅ : p = 0 := Prod.ext
            ((e.continuousLinearEquivAt ℝ x₀ hx₀).symm.map_eq_zero_iff.1
              ((congrFun (e.symm_continuousLinearEquivAt_eq hx₀) p.1).trans
                ((e.symmL_apply hx₀ _).trans (Prod.ext_iff.1 h₀).1))) (Prod.ext_iff.1 h₀).2
          rw [h₅] at hp
          simp at hp
        change ‖B₀ (D x₀ (e.symm x₀ p.1), p.2) - θ x₀ (e.symm x₀ p.1, p.2)‖ < _
        rw [hB₀, sub_self, norm_zero]
        exact norm_pos_iff.2 fun h₅ => h₄ ((hb x₀).1 (h₅.trans (map_zero _).symm))
      filter_upwards [h₂.preimage_mem_nhds (hO.mem_nhds h₃)] with z hz hz'
      rw [e.symmL_apply hz']
      exact hz
    filter_upwards [h₁, e.open_baseSet.mem_nhds hx₀] with y hy hye τ v hτv
    let ε : E := e.continuousLinearEquivAt ℝ y hye τ
    have hε : e.symmL ℝ y ε = τ := by
      rw [← e.symm_continuousLinearEquivAt_eq hye]
      exact (e.continuousLinearEquivAt ℝ y hye).symm_apply_apply τ
    have hp : ((ε, v) : E × V) ≠ 0 := fun h₀ => hτv (by
      have h₁ : ε = 0 := (Prod.ext_iff.1 h₀).1
      have h₂ : v = 0 := (Prod.ext_iff.1 h₀).2
      rw [← hε, h₁, map_zero, h₂]
      rfl)
    have hc : 0 < ‖((ε, v) : E × V)‖ := norm_pos_iff.2 hp
    have h₂ := hy (‖((ε, v) : E × V)‖⁻¹ • (ε, v)) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']) hye
    change ‖B₀ (D y (e.symmL ℝ y (‖((ε, v) : E × V)‖⁻¹ • ε)), ‖((ε, v) : E × V)‖⁻¹ • v) -
      θ y (e.symmL ℝ y (‖((ε, v) : E × V)‖⁻¹ • ε), ‖((ε, v) : E × V)‖⁻¹ • v)‖ <
        ‖θ y (e.symmL ℝ y (‖((ε, v) : E × V)‖⁻¹ • ε), ‖((ε, v) : E × V)‖⁻¹ • v)‖ at h₂
    rw [map_smul, hε] at h₂
    have h₃ : θ y (‖((ε, v) : E × V)‖⁻¹ • τ, ‖((ε, v) : E × V)‖⁻¹ • v) =
      ‖((ε, v) : E × V)‖⁻¹ • θ y (τ, v) := map_smul (θ y) _ (τ, v)
    have h₄ : B₀ (D y (‖((ε, v) : E × V)‖⁻¹ • τ), ‖((ε, v) : E × V)‖⁻¹ • v) =
        ‖((ε, v) : E × V)‖⁻¹ • B₀ (D y τ, v) := by
      rw [← map_smul]
      exact congrArg B₀ (Prod.ext (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i y) _ τ) rfl)
    rw [h₃, h₄, ← smul_sub, norm_smul, norm_smul] at h₂
    exact lt_of_mul_lt_mul_left h₂ (norm_nonneg _)
  obtain ⟨B, hB⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, E) ht
    key
  refine ⟨B, fun x τ v h => ?_⟩
  by_contra hcon
  have h₁ := hB x τ v fun h₀ => hcon (Prod.ext_iff.1 h₀)
  rw [show B x (D x τ, v) = 0 from h, zero_sub, norm_neg] at h₁
  exact lt_irrefl _ h₁

/-- **Local diffeomorphisms along the zero section**: for a compact manifold `M` with a framing
`T_x M ⊕ V ≅ W`, an immersion `i : M → R` and a linear isomorphism `A : F ≅ R ⊕ V` there is a smooth
map `e : M × F → R ⊕ W` with `e(x, 0) = (i(x), 0)` that is a local diffeomorphism at the points
`(x, 0)`. -/
theorem exists_isLocalDiffeomorphAt [CompactSpace M] [T2Space M] [Nonempty M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ W] (hM : HasFraming 𝓘(ℝ, E) M V W) {i : M → R}
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R) ∞ i)
    (hi' : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i x)) (A : F ≃L[ℝ] R × V) :
    ∃ e : M × F → R × W, ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, R × W) ∞ e ∧
      (∀ x, e (x, 0) = (i x, 0)) ∧
      ∀ x, IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, R × W) ∞ e (x, 0) := by
  obtain ⟨B, hB⟩ := exists_smooth_injOn_family hM hi hi'
  have hdim : finrank ℝ (E × F) = finrank ℝ (R × W) := by
    obtain ⟨θ, hb, -⟩ := hM
    have h₁ : finrank ℝ (E × V) = finrank ℝ W :=
      (LinearEquiv.ofBijective (θ (Classical.arbitrary M)) (hb _)).finrank_eq
    have h₂ := A.toLinearEquiv.finrank_eq
    rw [finrank_prod] at h₁ h₂ ⊢
    rw [finrank_prod]
    omega
  let e : M × F → R × W := fun q => (i q.1 + (A q.2).1, B q.1 (A q.2))
  have hA : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, R × V) ∞ fun q : M × F => A q.2 :=
    A.contDiff.contMDiff.comp contMDiff_snd
  have he : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, R × W) ∞ e := by
    refine ContMDiff.prodMk_space ((hi.comp contMDiff_fst).add ?_) ?_
    · exact (ContinuousLinearMap.fst ℝ R V).contDiff.contMDiff.comp hA
    · exact (B.contMDiff.comp contMDiff_fst).clm_apply hA
  have he₀ (x) : e (x, 0) = (i x, 0) := by simp [e]
  refine ⟨e, he, he₀, fun x => ?_⟩
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (s := univ) he.contMDiffOn isOpen_univ
    (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) ?_ hdim
  -- the partial derivatives
  let D (τ : TangentSpace 𝓘(ℝ, E) x) : R := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i x τ
  have h₁ (τ : TangentSpace 𝓘(ℝ, E) x) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R × W) (fun z : M => e (z, 0)) x τ =
        (D τ, (0 : W)) := by
    have h := (ContinuousLinearMap.inl ℝ R W).hasMFDerivAt.comp x
      ((hi x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h' : (fun z : M => e (z, 0)) = ContinuousLinearMap.inl ℝ R W ∘ i := funext he₀
    rw [h']
    exact congrArg (fun φ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] R × W => φ τ) h.mfderiv
  have h₂ (p : F) : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, R × W) (fun z : F => e (x, z)) 0 p =
      ((A p).1, B x (A p)) := by
    let C : F →L[ℝ] R × W := ((ContinuousLinearMap.fst ℝ R V).comp A.toContinuousLinearMap).prod
      ((B x).comp A.toContinuousLinearMap)
    have h : HasFDerivAt (fun z : F => e (x, z)) C 0 := by
      have h' : (fun z : F => e (x, z)) = fun z => (i x, 0) + C z := funext fun z => by
        simp [e, C]
      rw [h']
      exact C.hasFDerivAt.const_add _
    exact congrArg (fun φ : F →L[ℝ] R × W => φ p) h.hasMFDerivAt.mfderiv
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨τ, p⟩ hv
  have h₃ := (mfderiv_prod_eq_add_apply (v := (τ, p)) ((he (x, 0)).mdifferentiableAt
    (by simp))).symm.trans hv
  have h₄ : (D τ, (0 : W)) + ((A p).1, B x (A p)) = 0 :=
    (congrArg₂ (· + ·) (h₁ τ) (h₂ p)).symm.trans h₃
  have h₅ : D τ + (A p).1 = 0 := congrArg Prod.fst h₄
  have h₆ : B x (A p) = 0 := (zero_add _).symm.trans (congrArg Prod.snd h₄)
  have h₇ : A p = (D (-τ), (A p).2) :=
    Prod.ext ((eq_neg_of_add_eq_zero_right h₅).trans
      (map_neg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i x) _).symm) rfl
  rw [h₇] at h₆
  obtain ⟨h₈, h₉⟩ := hB x _ _ h₆
  have h₁₀ : τ = 0 := neg_eq_zero.1 h₈
  have h₁₁ : p = 0 := A.map_eq_zero_iff.1 (by
    rw [h₇, h₉, h₈]
    exact Prod.ext (map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i x)) rfl)
  exact Prod.ext h₁₀ h₁₁

/-- **Framed tubes**: let `M` be a closed manifold with a framing `T_x M ⊕ V ≅ W`. For all large `r`
there is a framed embedding `e` of `M` with fibre `ℝʳ` in the open cube `(0, 1)ᴺ`, `N = dim M + r`,
such that near each point of the image the map `e(x, z) ↦ z` is smooth with a surjective
derivative. -/
theorem exists_framedTube [CompactSpace M] [T2Space M] [Nonempty M] [FiniteDimensional ℝ W]
    (hM : HasFraming 𝓘(ℝ, E) M V W) : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ N, finrank ℝ E + r = N →
      ∃ e : FramedEmbedding M (EuclideanSpace ℝ (Fin r)) (Fin N → ℝ),
        (∀ z j, e.toMap z j ∈ Ioo (0 : ℝ) 1) ∧
        ∀ z, ∃ g : (Fin N → ℝ) → EuclideanSpace ℝ (Fin r), ContDiffAt ℝ ∞ g (e.toMap z) ∧
          (∀ᶠ q in 𝓝 z, g (e.toMap q) = q.2) ∧ Surjective (fderiv ℝ g (e.toMap z)) := by
  obtain ⟨s, i₀, hi₀, hi₀c, hi₀'⟩ := exists_embedding_euclidean_of_compact
    (I := 𝓘(ℝ, E)) (M := M)
  refine ⟨s + finrank ℝ V, fun r hr N hN => ?_⟩
  let R := EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin (r - (s + finrank ℝ V)))
  let F := EuclideanSpace ℝ (Fin r)
  let i : M → R := fun x => (i₀ x, 0)
  have hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R) ∞ i := hi₀.prodMk_space contMDiff_const
  have hii : Injective i := fun x y hxy => hi₀c.injective (Prod.ext_iff.1 hxy).1
  have hi' (x) : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i x) := by
    have h₁ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin s))
      (EuclideanSpace ℝ (Fin (r - (s + finrank ℝ V))))).hasMFDerivAt.comp x
        ((hi x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h₂ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) i₀ x = _ := h₁.mfderiv
    have h₃ := hi₀' x
    rw [h₂] at h₃
    exact fun u v huv => h₃ (congrArg Prod.fst huv)
  have hR : finrank ℝ R = r - finrank ℝ V := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  let A : F ≃L[ℝ] R × V := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod, hR, finrank_euclideanSpace_fin]
    omega)
  have hW : finrank ℝ E + finrank ℝ V = finrank ℝ W := by
    obtain ⟨θ, hb, -⟩ := hM
    have h₁ : finrank ℝ (E × V) = finrank ℝ W :=
      (LinearEquiv.ofBijective (θ (Classical.arbitrary M)) (hb _)).finrank_eq
    rwa [finrank_prod] at h₁
  let C : (R × W) ≃L[ℝ] (Fin N → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod, hR, finrank_fin_fun]
    omega)
  obtain ⟨e₁, he₁, he₁₀, hloc⟩ := exists_isLocalDiffeomorphAt hM hi hi' A
  -- a radius
  obtain ⟨δ, hδ, hinj, hlocδ⟩ : ∃ δ > 0, InjOn e₁ (univ ×ˢ Metric.ball 0 δ) ∧
      ∀ q ∈ (univ : Set M) ×ˢ Metric.ball (0 : F) δ,
        IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, R × W) ∞ e₁ q := by
    have hK : IsCompact ((univ : Set M) ×ˢ {(0 : F)}) := isCompact_univ.prod isCompact_singleton
    obtain ⟨t, ht, htinj⟩ := Set.InjOn.exists_mem_nhdsSet (f := e₁) (s := univ ×ˢ {(0 : F)}) (by
      rintro ⟨x, z⟩ ⟨-, rfl⟩ ⟨y, w⟩ ⟨-, rfl⟩ hxy
      rw [he₁₀, he₁₀] at hxy
      rw [hii (Prod.ext_iff.1 hxy).1]) hK (fun q _ => he₁.continuous.continuousAt) (by
        rintro ⟨x, z⟩ ⟨-, rfl⟩
        exact (hloc x).exists_mem_nhds_injOn)
    have ht' : {q | IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, R × W) ∞ e₁ q} ∈
        𝓝ˢ ((univ : Set M) ×ˢ {(0 : F)}) := by
      refine mem_nhdsSet_iff_forall.2 ?_
      rintro ⟨x, z⟩ ⟨-, rfl⟩
      exact (hloc x).eventually
    obtain ⟨O, hO, hKO, hOt⟩ := mem_nhdsSet_iff_exists.1 (inter_mem ht ht')
    obtain ⟨U, U', -, hU', hU, h0U', hUU'⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton hO hKO
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU' 0 (h0U' rfl)
    have h₁ : (univ : Set M) ×ˢ Metric.ball (0 : F) δ ⊆ O :=
      (prod_mono hU hδU).trans hUU'
    exact ⟨δ, hδ, htinj.mono fun q hq => (hOt (h₁ hq)).1, fun q hq => (hOt (h₁ hq)).2⟩
  -- the fibres as balls
  let β := OpenPartialHomeomorph.univBall (0 : F) δ
  have hβ (z : F) : β z ∈ Metric.ball (0 : F) δ := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : F) hδ]
    exact β.map_source (by simp [β])
  have hβc : ContDiff ℝ ∞ β := OpenPartialHomeomorph.contDiff_univBall
  have hββ (z : F) : β.symm (β z) = z := β.left_inv (by simp [β])
  let κ : M × F → M × F := Prod.map id β
  have hκβ (q) : κ q ∈ (univ : Set M) ×ˢ Metric.ball (0 : F) δ := ⟨mem_univ _, hβ _⟩
  have hκ : IsOpenEmbedding κ := IsOpenEmbedding.id.prodMap (by
    exact β.isOpenEmbedding (by simp [β]))
  -- the open cube
  obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ > 0, ∀ q, ‖C (e₁ (κ q))‖ ≤ ρ := by
    have hK : IsCompact (C ∘ e₁ '' (univ ×ˢ Metric.closedBall (0 : F) δ)) :=
      (isCompact_univ.prod (isCompact_closedBall _ _)).image (C.continuous.comp he₁.continuous)
    obtain ⟨ρ, hρ, h⟩ := hK.isBounded.exists_pos_norm_le
    exact ⟨ρ, hρ, fun q => h _ ⟨κ q, ⟨mem_univ _, Metric.ball_subset_closedBall (hβ _)⟩, rfl⟩⟩
  let a : ℝ := 1 / (4 * ρ)
  have ha : 0 < a := by positivity
  let b : Fin N → ℝ := fun _ => 1 / 2
  let σ : (R × W) ≃ₜ (Fin N → ℝ) := C.toHomeomorph.trans
    ((Homeomorph.smulOfNeZero a ha.ne').trans (Homeomorph.addLeft b))
  have hσ (y) : σ y = b + a • C y := rfl
  have hσd : ContDiff ℝ ∞ σ := (contDiff_const (c := b)).add (C.contDiff.const_smul a)
  have hσs (y) : σ.symm y = C.symm (a⁻¹ • (-b + y)) := rfl
  have hσsd : ContDiff ℝ ∞ σ.symm := by
    have h₁ : ContDiff ℝ ∞ fun y : Fin N → ℝ => C.symm (a⁻¹ • (-b + y)) :=
      C.symm.contDiff.comp (((contDiff_const (c := -b)).add contDiff_id).const_smul a⁻¹)
    exact h₁
  let e₂ : M × F → Fin N → ℝ := σ ∘ e₁ ∘ κ
  have he₂ : Continuous e₂ := σ.continuous.comp (he₁.continuous.comp hκ.continuous)
  have he₂o : IsOpenEmbedding e₂ := by
    refine σ.isOpenEmbedding.comp (.of_continuous_injective_isOpenMap
      (he₁.continuous.comp hκ.continuous)
      (fun p q hpq => hκ.injective (hinj (hκβ p) (hκβ q) hpq))
      (IsOpenMap.of_nhds_le fun q => ?_))
    have hq := hlocδ _ (hκβ q)
    have h₀ : hq.localInverse (e₁ (κ q)) = κ q :=
      hq.localInverse_left_inv hq.localInverse_mem_target
    have h₁ : 𝓝 (e₁ (κ q)) ≤ map e₁ (𝓝 (κ q)) :=
      Filter.le_map_of_right_inverse hq.localInverse_eventuallyEq_right
        (by simpa only [h₀] using hq.continuousAt_localInverse.tendsto)
    rw [← Filter.map_map, hκ.map_nhds_eq]
    exact h₁
  let e : FramedEmbedding M F (Fin N → ℝ) :=
    { toMap := ⟨e₂, he₂⟩
      isOpenEmbedding := he₂o
      isClosed_core := (isCompact_range (he₂.comp (by fun_prop))).isClosed }
  refine ⟨e, fun q j => ?_, fun q => ?_⟩
  · have h₁ : |C (e₁ (κ q)) j| ≤ ρ := (norm_le_pi_norm (C (e₁ (κ q))) j).trans (hρC q)
    have h₂ : |a * C (e₁ (κ q)) j| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos ha]
      calc a * |C (e₁ (κ q)) j| ≤ a * ρ := mul_le_mul_of_nonneg_left h₁ ha.le
        _ = 1 / 4 := by simp only [a]; field_simp
    have h₃ : e.toMap q j = 1 / 2 + a * C (e₁ (κ q)) j := rfl
    rw [h₃]
    obtain ⟨h₄, h₅⟩ := abs_le.1 h₂
    constructor <;> linarith
  · have hq := hlocδ _ (hκβ q)
    let Φ := hq.localInverse
    have hσe (p) : σ.symm (e₂ p) = e₁ (κ p) := σ.symm_apply_apply _
    let g : (Fin N → ℝ) → F := fun y => β.symm (Φ (σ.symm y)).2
    have hg : ContDiffAt ℝ ∞ g (e₂ q) := by
      have h₂ : ContMDiffAt 𝓘(ℝ, R × W) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ Φ (σ.symm (e₂ q)) := by
        rw [hσe]
        exact hq.contMDiffAt_localInverse
      have h₃ : ContDiffAt ℝ ∞ (fun y => (Φ (σ.symm y)).2) (e₂ q) :=
        (contMDiffAt_snd.comp _ (h₂.comp _ hσsd.contMDiff.contMDiffAt)).contDiffAt
      refine ContDiffAt.comp (e₂ q) (g := β.symm) ?_ h₃
      rw [hσe, show Φ (e₁ (κ q)) = κ q from hq.localInverse_left_inv hq.localInverse_mem_target]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
        (Metric.isOpen_ball.mem_nhds (hβ _))
    have hge : ∀ᶠ p in 𝓝 q, g (e₂ p) = p.2 := by
      filter_upwards [hκ.continuous.continuousAt.tendsto.eventually
        hq.localInverse_eventuallyEq_left] with p hp
      change β.symm (Φ (σ.symm (e₂ p))).2 = p.2
      rw [hσe, show Φ (e₁ (κ p)) = κ p from hp]
      exact hββ _
    refine ⟨g, hg, hge, ?_⟩
    have h₁ : ContDiff ℝ ∞ fun z : F => e₂ (q.1, z) := by
      refine hσd.comp (contMDiff_iff_contDiff.1 (he₁.comp ?_))
      exact contMDiff_const.prodMk hβc.contMDiff
    refine surjective_fderiv_of_rightInverse (s := fun z : F => e₂ (q.1, z)) (z := q.2)
      (hg.differentiableAt (by simp)) (h₁.differentiable (by simp) _) ?_
    exact (Continuous.tendsto (f := fun z : F => (q.1, z)) (by fun_prop) q.2).eventually hge

end TopComb.FramedManifolds
