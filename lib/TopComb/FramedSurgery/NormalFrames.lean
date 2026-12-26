module

public import TopComb.FramedSurgery.ReplacementFraming
public import TopComb.FramedSurgery.FrameHomotopy

@[expose] public section

/-!
# Normal frames of an immersed sphere in a framed manifold

* `TopComb.FramedSurgery.IsNullFamily`: a family of isomorphisms over a space that is homotopic to
  a constant family; `TopComb.FramedSurgery.IsNullFamily.of_homotopy`;
* `TopComb.FramedSurgery.exists_normal_frame`: a normal frame `N` of an immersion `f : Sⁱ → X`,
  `i ≤ l`, `dim X = i + l + 1`, for which the framing of `X` along `f`, compared with the framing of
  `Sⁱ × ℝˡ⁺¹`, is homotopic to a constant family;
* `TopComb.FramedSurgery.IsSphereTube.isFramedTube`: a tube is framed if the comparison of the
  framings along the core is homotopic to a constant family.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric Module Bundle

open scoped ContDiff Manifold EuclideanSpace RealInnerProductSpace

namespace TopComb.FramedSurgery

section Null

variable {Q Z W : Type} [TopologicalSpace Q] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A family of isomorphisms that is homotopic to a constant family. -/
def IsNullFamily (L : Q → Z ≃ₗ[ℝ] W) : Prop :=
  ∃ Λ : Q × ℝ → Z ≃ₗ[ℝ] W, IsContinuousFamily Λ ∧ (∀ x y, Λ (x, 0) = Λ (y, 0)) ∧
    ∀ x, Λ (x, 1) = L x

/-- A family that is homotopic to a null-homotopic family is null-homotopic. -/
theorem IsNullFamily.of_homotopy [FiniteDimensional ℝ Z] [FiniteDimensional ℝ W]
    {L L' : Q → Z ≃ₗ[ℝ] W} (h : IsNullFamily L)
    {M : Q × ℝ → Z ≃ₗ[ℝ] W} (hM : IsContinuousFamily M) (h₀ : ∀ x, M (x, 0) = L x)
    (h₁ : ∀ x, M (x, 1) = L' x) : IsNullFamily L' := by
  obtain ⟨Λ, hΛ, hc, hL⟩ := h
  let a : ℝ → ℝ := fun t ↦ max 0 (2 * t - 1)
  let b : ℝ → ℝ := fun t ↦ min 1 (2 * t)
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  refine ⟨fun p ↦ (M (p.1, a p.2)).trans ((M (p.1, 0)).symm.trans (Λ (p.1, b p.2))),
    (hM.comp (f := fun p : Q × ℝ ↦ (p.1, a p.2)) (by fun_prop)).trans
      ((hM.comp (f := fun p : Q × ℝ ↦ (p.1, (0 : ℝ))) (by fun_prop)).symm.trans
        (hΛ.comp (f := fun p : Q × ℝ ↦ (p.1, b p.2)) (by fun_prop))), fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h1 : a 0 = 0 := by norm_num [a]
    have h2 : b 0 = 0 := by norm_num [b]
    refine LinearEquiv.ext fun z ↦ ?_
    simp only [h1, h2, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hc x y]
  · have h1 : a 1 = 1 := by norm_num [a]
    have h2 : b 1 = 1 := by norm_num [b]
    refine LinearEquiv.ext fun z ↦ ?_
    simp only [h1, h2, LinearEquiv.trans_apply, h₀, hL, LinearEquiv.apply_symm_apply, h₁]

end Null

variable {E X V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {i l : ℕ}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The derivative of a map of manifolds, as a linear map of the model spaces. -/
def flatDeriv {E₁ E₂ H₁ H₂ M₁ M₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂) [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂] (f : M₁ → M₂) (x : M₁) :
    E₁ →L[ℝ] E₂ := mfderiv I₁ I₂ f x

/-- The inverse of the framing of `Sⁱ × ℝˡ⁺¹`. -/
def coreSymm (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (x : UnitSphere i) :
    FrameSpace i l f ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin i) × Ambient l) × V :=
  (LinearEquiv.ofBijective _ (bijective_coreFraming f hf x)).symm

omit [FiniteDimensional ℝ V] in
theorem coreSymm_coreFraming (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (x : UnitSphere i)
    (z : (EuclideanSpace ℝ (Fin i) × Ambient l) × V) :
    coreSymm f hf x (coreFraming f hf x z) = z :=
  (LinearEquiv.ofBijective _ (bijective_coreFraming f hf x)).symm_apply_apply z

omit [FiniteDimensional ℝ V] in
theorem coreFraming_coreSymm (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (x : UnitSphere i)
    (z : FrameSpace i l f) : coreFraming f hf x (coreSymm f hf x z) = z :=
  (LinearEquiv.ofBijective _ (bijective_coreFraming f hf x)).apply_symm_apply z

omit [FiniteDimensional ℝ V] in
theorem coreSymm_snd (f : V →ₗ[ℝ] ℝ) {v₁ : V} (hf : f v₁ = 1) (x : UnitSphere i)
    (z : FrameSpace i l f) : (coreSymm f hf x z).1.2 = z.2.1 :=
  congrArg (fun z ↦ z.2.1) (coreFraming_coreSymm f hf x z)

omit [FiniteDimensional ℝ E] in
/-- **A tube is framed** if the framing of `X` along the core, compared with the framing of
`Sⁱ × ℝˡ⁺¹`, is homotopic to a constant family. -/
theorem IsSphereTube.isFramedTube {φ : UnitSphere i × Ambient l → X}
    (h : IsSphereTube (E := E) φ) {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    (hθ : IsFraming θ) {f : V →ₗ[ℝ] ℝ} {v₁ : V} (hf : f v₁ = 1)
    {L : UnitSphere i → FrameSpace i l f ≃ₗ[ℝ] W} (hL : IsNullFamily L)
    (hLθ : ∀ x (ζ : EuclideanSpace ℝ (Fin i) × Ambient l) (v : V),
      L x (coreFraming f hf x (ζ, v)) =
        θ (φ (x, 0)) (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) φ (x, 0) ζ, v)) :
    IsFramedTube φ θ := by
  obtain ⟨M, hM, hMθ⟩ := (isFraming_coreFraming (i := i) (l := l) f hf).exists_comparison
    (isFraming_pullback hθ h.isLocalDiffeomorph)
  have h1 : IsNullFamily fun p : UnitSphere i × Ambient l ↦ L p.1 := by
    obtain ⟨Λ, hΛ, hc, hΛL⟩ := hL
    exact ⟨fun q ↦ Λ (q.1.1, q.2), hΛ.comp (f := fun q : (UnitSphere i × Ambient l) × ℝ ↦
      (q.1.1, q.2)) (by fun_prop), fun p q ↦ hc _ _, fun p ↦ hΛL _⟩
  have h2 : IsNullFamily M := h1.of_homotopy
    (M := fun q : (UnitSphere i × Ambient l) × ℝ ↦ M (q.1.1, q.2 • q.1.2))
    (hM.comp (f := fun q : (UnitSphere i × Ambient l) × ℝ ↦ (q.1.1, q.2 • q.1.2)) (by fun_prop))
    (fun p ↦ LinearEquiv.ext fun z ↦ by
      obtain ⟨⟨ζ, v⟩, rfl⟩ := (bijective_coreFraming f hf p.1).2 z
      rw [zero_smul]
      exact (hMθ (p.1, 0) (ζ, v)).trans (hLθ p.1 ζ v).symm) fun p ↦ by rw [one_smul]
  obtain ⟨Λ, hΛ, hc, hΛM⟩ := h2
  refine ⟨f, v₁, hf, Λ, hΛ, hc, fun p ζ v ↦ ?_⟩
  rw [hΛM]
  exact hMθ p (ζ, v)

/-- **Normal frames.** Let `X` be framed, `dim X = i + l + 1`, `1 ≤ i ≤ l`, and let `f : Sⁱ → X` be
an immersion. There are continuous families `N(x) : ℝˡ⁺¹ → T_{f(x)}X` and `b(x) : ℝˡ⁺¹ → V` such
that the isomorphisms `(ξ, β, v) ↦ θ(df(ξ) + N(x) β, v + b(x) β)`, compared with the framing of
`Sⁱ × ℝˡ⁺¹`, are homotopic to a constant family. -/
theorem exists_normal_frame (hE : finrank ℝ E = i + l + 1) (hi : i ≠ 0) (hil : i ≤ l)
    {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (hθ : IsFraming θ) {f : V →ₗ[ℝ] ℝ} {v₁ : V}
    (hf : f v₁ = 1) {g : UnitSphere i → X} (hg : ContMDiff (𝓡 i) 𝓘(ℝ, E) ∞ g)
    (hg' : ∀ x, Injective (mfderiv (𝓡 i) 𝓘(ℝ, E) g x)) :
    haveI : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by simp)
    ∃ (N : UnitSphere i → Ambient l →ₗ[ℝ] E) (b : UnitSphere i → Ambient l →ₗ[ℝ] V),
      (Continuous fun p : UnitSphere i × Ambient l ↦
        (⟨g p.1, N p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
      (Continuous fun p : UnitSphere i × Ambient l ↦ b p.1 p.2) ∧
      ∃ L : UnitSphere i → FrameSpace i l f ≃ₗ[ℝ] W, IsNullFamily L ∧
        ∀ x (ξ : EuclideanSpace ℝ (Fin i)) (β : Ambient l) (v : V),
          L x (coreFraming f hf x ((ξ, β), v)) =
            θ (g x) (flatDeriv (𝓡 i) 𝓘(ℝ, E) g x ξ + N x β, v + b x β) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by simp)
  let U : Type := Ambient i × LinearMap.ker f
  let j : U →ₗ[ℝ] FrameSpace i l f :=
    { toFun := fun u ↦ (u.1, 0, u.2)
      map_add' := fun u u' ↦ Prod.ext rfl (Prod.ext (add_zero _).symm rfl)
      map_smul' := fun c u ↦ Prod.ext rfl (Prod.ext (smul_zero _).symm rfl) }
  let G : UnitSphere i × Ambient l → X := g ∘ Prod.fst
  have hG : ContMDiff ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) ∞ G := hg.comp contMDiff_fst
  have hG' : ∀ x b (ζ : EuclideanSpace ℝ (Fin i) × Ambient l),
      (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) G (x, b) ζ : E) =
        mfderiv (𝓡 i) 𝓘(ℝ, E) g x ζ.1 := fun x b ζ ↦
    DFunLike.congr_fun ((hg.mdifferentiable (by simp) x).hasMFDerivAt.comp (x, b)
      (hasMFDerivAt_fst (I := 𝓡 i) (I' := 𝓘(ℝ, Ambient l)) (x, b))).mfderiv ζ
  let A : UnitSphere i → U →ₗ[ℝ] W := fun x ↦ θ (g x) ∘ₗ LinearMap.prodMap
    (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) G (x, 0)).toLinearMap .id ∘ₗ
      (coreSymm f hf x).toLinearMap ∘ₗ j
  have hA' : ∀ x (u : U) ξ v, coreFraming f hf x ((ξ, 0), v) = j u →
      A x u = θ (g x) (mfderiv (𝓡 i) 𝓘(ℝ, E) g x ξ, v) := by
    intro x u ξ v h
    have h1 : coreSymm f hf x (j u) = ((ξ, 0), v) := by
      rw [← h, coreSymm_coreFraming]
    change θ (g x) (mfderiv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) G (x, 0)
      (coreSymm f hf x (j u)).1, (coreSymm f hf x (j u)).2) = _
    rw [h1]
    exact congrArg (fun ζ : E ↦ θ (g x) (ζ, v)) (hG' x 0 (ξ, 0))
  have hA'' : ∀ x (u : U), ∃ ξ v, coreFraming f hf x ((ξ, 0), v) = j u := by
    intro x u
    refine ⟨(coreSymm f hf x (j u)).1.1, (coreSymm f hf x (j u)).2, ?_⟩
    have h1 : (coreSymm f hf x (j u)).1.2 = 0 := coreSymm_snd f hf x (j u)
    refine Eq.trans (congrArg _ ?_) (coreFraming_coreSymm f hf x (j u))
    exact Prod.ext (Prod.ext rfl h1.symm) rfl
  have hj : Injective j := fun u u' h ↦
    Prod.ext (congrArg (fun z : FrameSpace i l f ↦ z.1) h)
      (congrArg (fun z : FrameSpace i l f ↦ z.2.2) h)
  have hAi : ∀ x, Injective (A x) := by
    intro x
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    obtain ⟨ξ, v, h⟩ := hA'' x u
    rw [hA' x u ξ v h] at hu
    have h1 := (hθ.1 (g x)).1 (hu.trans (map_zero _).symm)
    have h2 : ξ = 0 := hg' x ((congrArg Prod.fst h1).trans (map_zero _).symm)
    have h3 : v = 0 := congrArg Prod.snd h1
    refine hj ?_
    rw [← h, h2, h3]
    exact (map_zero (coreFraming f hf x)).trans (map_zero j).symm
  have hAc : Continuous fun p : UnitSphere i × U ↦ A p.1 p.2 := by
    have : IsManifold ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 1 (UnitSphere i × Ambient l) :=
      .of_le (n := ∞) (by simp)
    have h1 := (isFraming_coreFraming (i := i) (l := l) f hf).continuous_symm
    have h2 : Continuous fun p : UnitSphere i × U ↦ ((p.1, (0 : Ambient l)), j p.2) :=
      (continuous_fst.prodMk continuous_const).prodMk
        (j.continuous_of_finiteDimensional.comp continuous_snd)
    have h3 := h1.comp h2
    exact hθ.2.comp (((hG.continuous_tangentMap (by simp)).comp h3.fst).prodMk h3.snd)
  have hV : finrank ℝ (LinearMap.ker f) + 1 = finrank ℝ V := by
    have h1 : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun t ↦
      ⟨t • v₁, by rw [map_smul, hf, smul_eq_mul, mul_one]⟩
    have h2 := f.finrank_range_add_finrank_ker
    rw [h1, finrank_top, finrank_self] at h2
    omega
  have hU : finrank ℝ U = i + 1 + finrank ℝ (LinearMap.ker f) := by
    rw [finrank_prod, finrank_euclideanSpace_fin]
  have hW : finrank ℝ W = i + l + 1 + finrank ℝ V := by
    have h1 := (LinearEquiv.ofBijective _ (hθ.1 (g (basePoint i)))).finrank_eq
    rw [← h1, ← hE]
    exact finrank_prod
  have hB : finrank ℝ (Ambient l) = l + 1 := finrank_euclideanSpace_fin
  obtain ⟨Λ, hΛ, hc, hΛA⟩ := exists_family_extension (B := Ambient l) hi (by omega) (by omega)
    hAc hAi
  let ρ : FrameSpace i l f ≃ₗ[ℝ] U × Ambient l :=
    { toFun := fun z ↦ ((z.1, z.2.2), z.2.1)
      invFun := fun z ↦ (z.1.1, z.2, z.1.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let L : UnitSphere i → FrameSpace i l f ≃ₗ[ℝ] W := fun x ↦ ρ.trans (Λ (x, 1))
  have hρ : Continuous ρ := ρ.toLinearMap.continuous_of_finiteDimensional
  have hL : IsNullFamily L := ⟨fun p ↦ ρ.trans (Λ p), Continuous.comp hΛ
    (continuous_fst.prodMk (hρ.comp continuous_snd)), fun x y ↦ congrArg ρ.trans (hc x y),
    fun _ ↦ rfl⟩
  let k : Ambient l →ₗ[ℝ] FrameSpace i l f := LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _
  let T : UnitSphere i → Ambient l →ₗ[ℝ] E × V := fun x ↦
    (LinearEquiv.ofBijective (θ (g x)) (hθ.1 (g x))).symm.toLinearMap ∘ₗ (L x).toLinearMap ∘ₗ k
  have hT : ∀ x β, θ (g x) (T x β) = L x (k β) := fun x β ↦
    (LinearEquiv.ofBijective (θ (g x)) (hθ.1 (g x))).apply_symm_apply _
  have hTc := hθ.continuous_symm.comp (f := fun p : UnitSphere i × Ambient l ↦
    (g p.1, L p.1 (k p.2))) ((hg.continuous.comp continuous_fst).prodMk
      (Continuous.comp hΛ ((continuous_fst.prodMk continuous_const).prodMk
        (hρ.comp (k.continuous_of_finiteDimensional.comp continuous_snd)))))
  refine ⟨fun x ↦ LinearMap.fst ℝ E V ∘ₗ T x, fun x ↦ LinearMap.snd ℝ E V ∘ₗ T x, hTc.fst,
    hTc.snd, L, hL, fun x ξ β v ↦ ?_⟩
  let u : U := ((coreFraming f hf x ((ξ, β), v)).1, (coreFraming f hf x ((ξ, β), v)).2.2)
  have h1 : coreFraming f hf x ((ξ, 0), v) = j u := rfl
  have h2 : coreFraming f hf x ((ξ, β), v) = j u + k β :=
    Prod.ext (add_zero _).symm (Prod.ext (zero_add _).symm (add_zero _).symm)
  have h3 : L x (j u) = A x u := hΛA x u
  rw [h2, map_add, h3, hA' x u ξ v h1, ← hT]
  exact (map_add (θ (g x)) (mfderiv (𝓡 i) 𝓘(ℝ, E) g x ξ, v) (T x β)).symm

end TopComb.FramedSurgery
