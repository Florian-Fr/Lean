module

public import TopComb.FramedSurgery.NormalFrames
public import TopComb.FramedSurgery.SphereTubes

@[expose] public section

/-!
# Framed tubes of embedded spheres

* `TopComb.FramedSurgery.exists_framed_tube`: an embedded sphere `Sⁱ`, `1 ≤ i ≤ l`, in a framed
  manifold of dimension `i + l + 1` is the core of a framed tube in a given neighbourhood.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric Module Bundle

open scoped ContDiff Manifold EuclideanSpace

namespace TopComb.FramedSurgery

section Perturbation

variable {Q Z B R W : Type} [TopologicalSpace Q] [CompactSpace Q] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The isomorphism `L(x)` changed on the part `B` of `Z`: the map
`z ↦ L(x) z + J(x) ν(β) - K₀(x) β - s K₁(x) β`, `β = pr(z)`. -/
def changeOn (L : Q → Z ≃ₗ[ℝ] W) (pr : Z →ₗ[ℝ] B) (J : Q → R →ₗ[ℝ] W) (K₀ K₁ : Q → B →ₗ[ℝ] W)
    (x : Q) (ν : B →L[ℝ] R) (s : ℝ) : Z →ₗ[ℝ] W :=
  (L x).toLinearMap + (J x ∘ₗ ν.toLinearMap - K₀ x - s • K₁ x) ∘ₗ pr

omit [FiniteDimensional ℝ B] in
/-- **Perturbation of a null-homotopic family.** Let `J(x) n(x) = K₀(x)`. If `ν` is close to `n`,
then the family `z ↦ L(x) z + ε J(x) ν(x) β - K₀(x) β - K₁(x) β` is homotopic to a constant family,
provided that injectivity of the maps `changeOn` depends only on `ν`, up to nonzero factors. -/
theorem exists_null_perturbation {L : Q → Z ≃ₗ[ℝ] W} (hL : IsNullFamily L) (pr : Z →ₗ[ℝ] B)
    {J : Q → R →ₗ[ℝ] W} {K₀ K₁ : Q → B →ₗ[ℝ] W} (hJ : Continuous fun p : Q × R ↦ J p.1 p.2)
    (hK₀ : Continuous fun p : Q × B ↦ K₀ p.1 p.2) (hK₁ : Continuous fun p : Q × B ↦ K₁ p.1 p.2)
    {n : Q → B →L[ℝ] R} (hn : Continuous n) (hJn : ∀ x β, J x (n x β) = K₀ x β)
    (hgood : ∀ x ν, Injective (changeOn L pr J K₀ K₁ x ν 0) → ∀ c : ℝ, c ≠ 0 → ∀ s,
      Injective (changeOn L pr J K₀ K₁ x (c • ν) s)) :
    ∃ δ > 0, ∀ ν : Q → B →L[ℝ] R, Continuous ν → (∀ x, dist (ν x) (n x) < δ) → ∀ ε : ℝ, 0 < ε →
      (∀ x, Injective (changeOn L pr J K₀ K₁ x (ν x) 0)) ∧
        ∃ L' : Q → Z ≃ₗ[ℝ] W, IsNullFamily L' ∧
          ∀ x z, L' x z = changeOn L pr J K₀ K₁ x (ε • ν x) 1 z := by
  have hpr : Continuous pr := pr.continuous_of_finiteDimensional
  have hLc : Continuous fun p : Q × Z ↦ L p.1 p.2 := by
    obtain ⟨Λ, hΛ, -, hΛL⟩ := hL
    simp only [← hΛL]
    exact Continuous.comp hΛ (f := fun p : Q × Z ↦ ((p.1, (1 : ℝ)), p.2)) (by fun_prop)
  have hP : ∀ x ν s z, changeOn L pr J K₀ K₁ x ν s z =
      L x z + (J x (ν (pr z)) - K₀ x (pr z) - s • K₁ x (pr z)) := fun x ν s z ↦ rfl
  have hPc : Continuous fun p : (Q × (B →L[ℝ] R) × ℝ) × Z ↦
      changeOn L pr J K₀ K₁ p.1.1 p.1.2.1 p.1.2.2 p.2 := by
    simp only [hP]
    have h0 : Continuous fun p : (Q × (B →L[ℝ] R) × ℝ) × Z ↦ pr p.2 := hpr.comp continuous_snd
    have h1 : Continuous fun p : (Q × (B →L[ℝ] R) × ℝ) × Z ↦ L p.1.1 p.2 :=
      hLc.comp (f := fun p : (Q × (B →L[ℝ] R) × ℝ) × Z ↦ (p.1.1, p.2)) (by fun_prop)
    have h2 : Continuous fun p : (Q × (B →L[ℝ] R) × ℝ) × Z ↦ J p.1.1 (p.1.2.1 (pr p.2)) :=
      hJ.comp (f := fun p : (Q × (B →L[ℝ] R) × ℝ) × Z ↦ (p.1.1, p.1.2.1 (pr p.2)))
        (by fun_prop)
    have h3 : Continuous fun p : (Q × (B →L[ℝ] R) × ℝ) × Z ↦ K₀ p.1.1 (pr p.2) :=
      hK₀.comp (f := fun p : (Q × (B →L[ℝ] R) × ℝ) × Z ↦ (p.1.1, pr p.2)) (by fun_prop)
    have h4 : Continuous fun p : (Q × (B →L[ℝ] R) × ℝ) × Z ↦ K₁ p.1.1 (pr p.2) :=
      hK₁.comp (f := fun p : (Q × (B →L[ℝ] R) × ℝ) × Z ↦ (p.1.1, pr p.2)) (by fun_prop)
    fun_prop
  have hdim : ∀ x : Q, finrank ℝ Z = finrank ℝ W := fun x ↦ (L x).finrank_eq
  -- the maps for `ν` near `n` are isomorphisms
  let G : Set (Q × (B →L[ℝ] R)) := {q | Injective (changeOn L pr J K₀ K₁ q.1 q.2 0)}
  have hG : IsOpen G := by
    let T : Q × (B →L[ℝ] R) → Z →L[ℝ] W := fun q ↦
      (changeOn L pr J K₀ K₁ q.1 q.2 0).toContinuousLinearMap
    have hT : Continuous T := continuous_clm_apply.2 fun z ↦
      hPc.comp (f := fun q : Q × (B →L[ℝ] R) ↦ ((q.1, q.2, (0 : ℝ)), z)) (by fun_prop)
    have h1 : G = T ⁻¹' range ((↑) : (Z ≃L[ℝ] W) → Z →L[ℝ] W) := by
      ext q
      constructor
      · intro hq
        exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hq (hdim q.1)).toContinuousLinearEquiv,
          ContinuousLinearMap.ext fun _ ↦ rfl⟩
      · rintro ⟨w, hw⟩
        change Injective (T q)
        rw [← hw]
        exact w.injective
    rw [h1]
    exact ContinuousLinearEquiv.isOpen.preimage hT
  have hGn : ∀ x, (x, n x) ∈ G := by
    intro x
    have h1 : changeOn L pr J K₀ K₁ x (n x) 0 = (L x).toLinearMap := LinearMap.ext fun z ↦ by
      rw [hP, hJn, sub_self, zero_smul, sub_zero, add_zero]
      rfl
    change Injective (changeOn L pr J K₀ K₁ x (n x) 0)
    rw [h1]
    exact (L x).injective
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Q))
    (isCompact_singleton (x := (0 : B →L[ℝ] R)))
    (hG.preimage (f := fun q : Q × (B →L[ℝ] R) ↦ (q.1, n q.1 + q.2)) (by fun_prop)) (by
      rintro ⟨x, μ⟩ ⟨-, rfl⟩
      change (x, n x + 0) ∈ G
      rw [add_zero]
      exact hGn x)
  obtain ⟨δ, hδ, hδv⟩ := Metric.nhds_basis_ball.mem_iff.1 (hv.mem_nhds (h0v (mem_singleton _)))
  have hball : ∀ x μ, ‖μ‖ < δ → Injective (changeOn L pr J K₀ K₁ x (n x + μ) 0) := fun x μ hμ ↦
    huv (show (x, μ) ∈ u ×ˢ v from ⟨hu trivial, hδv (mem_ball_zero_iff.2 hμ)⟩)
  refine ⟨δ, hδ, fun ν hν hνn ε hε ↦ ?_⟩
  have hd : ∀ x, ‖ν x - n x‖ < δ := fun x ↦ by rw [← dist_eq_norm]; exact hνn x
  have hinj : ∀ x, Injective (changeOn L pr J K₀ K₁ x (ν x) 0) := fun x ↦ by
    have h := hball x _ (hd x)
    rwa [add_sub_cancel] at h
  let τ : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hτ : Continuous τ := by fun_prop
  have hτ0 : ∀ t, 0 ≤ τ t := fun t ↦ le_max_left _ _
  have hτ1 : ∀ t, τ t ≤ 1 := fun t ↦ max_le zero_le_one (min_le_left _ _)
  let N : Q × ℝ → B →L[ℝ] R := fun p ↦ (1 - τ p.2) • n p.1 + (τ p.2 * ε) • ν p.1
  have hN : Continuous N := by fun_prop
  have hNinj : ∀ p : Q × ℝ, Injective (changeOn L pr J K₀ K₁ p.1 (N p) (τ p.2)) := by
    intro p
    have h0 := hτ0 p.2
    have h1 := hτ1 p.2
    let c : ℝ := 1 - τ p.2 + τ p.2 * ε
    have hc : 0 < c := by
      rcases h1.eq_or_lt with h | h
      · change 0 < 1 - τ p.2 + τ p.2 * ε
        rw [h]
        linarith
      · have := mul_nonneg h0 hε.le
        change 0 < 1 - τ p.2 + τ p.2 * ε
        linarith
    have h2 : N p = c • (n p.1 + (τ p.2 * ε / c) • (ν p.1 - n p.1)) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hc.ne']
      change (1 - τ p.2) • n p.1 + (τ p.2 * ε) • ν p.1 =
        (1 - τ p.2 + τ p.2 * ε) • n p.1 + (τ p.2 * ε) • (ν p.1 - n p.1)
      module
    rw [h2]
    refine hgood _ _ (hball _ _ ?_) c hc.ne' _
    have h3 : 0 ≤ τ p.2 * ε / c := by positivity
    have h4 : τ p.2 * ε / c ≤ 1 := (div_le_one hc).2 (by change _ ≤ 1 - τ p.2 + τ p.2 * ε; linarith)
    rw [norm_smul, Real.norm_of_nonneg h3]
    exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans_lt (hd _)
  let M : Q × ℝ → Z ≃ₗ[ℝ] W := fun p ↦ .ofInjectiveOfFinrankEq _ (hNinj p) (hdim p.1)
  have hM : IsContinuousFamily M := hPc.comp
    (f := fun q : (Q × ℝ) × Z ↦ ((q.1.1, N q.1, τ q.1.2), q.2)) (by fun_prop)
  refine ⟨hinj, fun x ↦ M (x, 1), hL.of_homotopy hM (fun x ↦ LinearEquiv.ext fun z ↦ ?_)
    fun x ↦ rfl, fun x z ↦ ?_⟩
  · have h1 : τ 0 = 0 := by norm_num [τ]
    have h2 : N (x, 0) = n x := by simp only [N, h1, sub_zero, one_smul, zero_mul, zero_smul,
      add_zero]
    change changeOn L pr J K₀ K₁ x (N (x, 0)) (τ 0) z = L x z
    rw [h1, h2, hP, hJn, sub_self, zero_smul, sub_zero, add_zero]
  · have h1 : τ 1 = 1 := by norm_num [τ]
    have h2 : N (x, 1) = ε • ν x := by simp only [N, h1, sub_self, zero_smul, one_mul, zero_add]
    change changeOn L pr J K₀ K₁ x (N (x, 1)) (τ 1) z = _
    rw [h1, h2]

end Perturbation

variable {E X V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {i l : ℕ}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [T2Space X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The framing of `X` on the image of the derivative of a map `r : ℝᵐ → X` that is smooth on an
open set `O`. -/
theorem continuous_framing_retraction {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    (hθ : IsFraming θ) {R Q : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace Q]
    {r : R → X} {O : Set R} (hO : IsOpen O) (hr : ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) ∞ r O) {h : Q → R}
    (hh : Continuous h) (hhO : ∀ x, h x ∈ O) {g : Q → X} (hg : ∀ x, r (h x) = g x) :
    Continuous fun p : Q × R ↦ θ (g p.1) (flatDeriv 𝓘(ℝ, R) 𝓘(ℝ, E) r (h p.1) p.2, 0) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by simp)
  have h1 := hr.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn
  let T : Q × R → TangentBundle 𝓘(ℝ, R) R := fun p ↦ ⟨h p.1, p.2⟩
  have hT : Continuous T :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, R)).symm.continuous.comp
      ((hh.comp continuous_fst).prodMk continuous_snd)
  have h2 : Continuous fun p : Q × R ↦ tangentMapWithin 𝓘(ℝ, R) 𝓘(ℝ, E) r O (T p) :=
    h1.comp_continuous hT fun p ↦ hhO p.1
  refine (hθ.2.comp (h2.prodMk (continuous_const (y := (0 : V))))).congr fun p ↦ ?_
  have h3 : tangentMapWithin 𝓘(ℝ, R) 𝓘(ℝ, E) r O (T p) = tangentMap 𝓘(ℝ, R) 𝓘(ℝ, E) r (T p) :=
    tangentMapWithin_eq_tangentMap (hO.uniqueMDiffWithinAt (hhO p.1))
      ((hr.contMDiffAt (hO.mem_nhds (hhO p.1))).mdifferentiableAt (by simp))
  change θ (tangentMapWithin 𝓘(ℝ, R) 𝓘(ℝ, E) r O (T p)).proj
    ((tangentMapWithin 𝓘(ℝ, R) 𝓘(ℝ, E) r O (T p)).2, 0) = _
  rw [h3]
  have h4 : ∀ x y (ζ : E), x = y → θ x (ζ, 0) = θ y (ζ, 0) := by
    rintro _ _ _ rfl
    rfl
  exact h4 _ _ _ (hg p.1)

omit [T2Space X] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative at `(x, 0)` of a map `φ` of `Sⁱ × ℝˡ⁺¹` from its partial derivatives. -/
theorem mfderiv_eq_of_partial {φ : UnitSphere i × Ambient l → X} {g : UnitSphere i → X}
    (h₀ : ∀ x, φ (x, 0) = g x) {x : UnitSphere i}
    (hφ : MDifferentiableAt ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) φ (x, 0)) {D : Ambient l →L[ℝ] E}
    (hD : HasMFDerivAt 𝓘(ℝ, Ambient l) 𝓘(ℝ, E) (fun b ↦ φ (x, b)) 0 D)
    (ξ : EuclideanSpace ℝ (Fin i)) (β : Ambient l) :
    flatDeriv ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) φ (x, 0) (ξ, β) =
      flatDeriv (𝓡 i) 𝓘(ℝ, E) g x ξ + D β := by
  have h1 := mfderiv_prod_eq_add_apply (v := (ξ, β)) hφ
  have h2 : (fun z ↦ φ (z, 0)) = g := funext h₀
  refine h1.trans (congrArg₂ (fun a b : E ↦ a + b) ?_ (DFunLike.congr_fun hD.mfderiv β))
  exact congrArg (fun g' : UnitSphere i → X ↦ flatDeriv (𝓡 i) 𝓘(ℝ, E) g' x ξ) h2

/-- **Framed tubes.** Let `X` be a framed manifold of dimension `i + l + 1`, `1 ≤ i ≤ l`, and let
`g : Sⁱ → X` be a smooth embedding. There is a framed tube `φ : Sⁱ × ℝˡ⁺¹ → X` with
`φ(x, 0) = g(x)`, and its image has compact closure in a given neighbourhood `U` of `g(Sⁱ)`. -/
theorem exists_framed_tube [Nontrivial V] (hE : finrank ℝ E = i + l + 1) (hi : i ≠ 0) (hil : i ≤ l)
    {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (hθ : IsFraming θ) {g : UnitSphere i → X}
    (hg : ContMDiff (𝓡 i) 𝓘(ℝ, E) ∞ g) (hinj : Injective g)
    (hg' : ∀ x, Injective (mfderiv (𝓡 i) 𝓘(ℝ, E) g x)) {U : Set X} (hU : IsOpen U)
    (hgU : ∀ x, g x ∈ U) :
    ∃ φ : UnitSphere i × Ambient l → X, IsSphereTube (E := E) φ ∧ IsFramedTube φ θ ∧
      (∀ x, φ (x, 0) = g x) ∧ ∃ K, IsCompact K ∧ K ⊆ U ∧ range φ ⊆ K := by
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by simp)
  obtain ⟨f, v₁, hf⟩ : ∃ (f : V →ₗ[ℝ] ℝ) (v₁ : V), f v₁ = 1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
    exact ⟨f, v, hf⟩
  obtain ⟨N, b, hN, hb, L, hL, hLθ⟩ := exists_normal_frame hE hi hil hθ hf hg hg'
  obtain ⟨m, e, r, N', O, hN', hgN', hO, he, hr, her, hrU⟩ := exists_euclidean_retraction
    (E := E) (isCompact_range hg.continuous) hU (range_subset_iff.2 hgU) (range_nonempty g)
  have hgN : ∀ x, g x ∈ N' := fun x ↦ hgN' (mem_range_self x)
  let R : Type := EuclideanSpace ℝ (Fin m)
  let dr : UnitSphere i → R →L[ℝ] E := fun x ↦ flatDeriv 𝓘(ℝ, R) 𝓘(ℝ, E) r (e (g x))
  let de : UnitSphere i → E →L[ℝ] R := fun x ↦ flatDeriv 𝓘(ℝ, E) 𝓘(ℝ, R) e (g x)
  have heg : ContMDiff (𝓡 i) 𝓘(ℝ, R) ∞ fun x ↦ e (g x) := fun x ↦
    (he.contMDiffAt (hN'.mem_nhds (hgN x))).comp x (hg x)
  have hrd : ∀ x, MDifferentiableAt 𝓘(ℝ, R) 𝓘(ℝ, E) r (e (g x)) := fun x ↦
    (hr.contMDiffAt (hO.mem_nhds (her _ (hgN x)).1)).mdifferentiableAt (by simp)
  have hed : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, R) e (g x) := fun x ↦
    (he.contMDiffAt (hN'.mem_nhds (hgN x))).mdifferentiableAt (by simp)
  have hde : ∀ x ζ, dr x (de x ζ) = ζ := by
    intro x ζ
    have h1 : r ∘ e =ᶠ[𝓝 (g x)] id := by
      filter_upwards [hN'.mem_nhds (hgN x)] with y hy
      exact (her y hy).2
    have h2 := DFunLike.congr_fun (h1.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))) ζ
    rw [mfderiv_id] at h2
    exact (mfderiv_comp_apply (g x) (hrd x) (hed x) ζ).symm.trans h2
  -- the comparison of the framings, as a perturbation of the null-homotopic family `L`
  let J : UnitSphere i → R →ₗ[ℝ] W := fun x ↦
    θ (g x) ∘ₗ LinearMap.inl ℝ E V ∘ₗ (dr x).toLinearMap
  let K₀ : UnitSphere i → Ambient l →ₗ[ℝ] W := fun x ↦ θ (g x) ∘ₗ LinearMap.inl ℝ E V ∘ₗ N x
  let K₁ : UnitSphere i → Ambient l →ₗ[ℝ] W := fun x ↦ θ (g x) ∘ₗ LinearMap.inr ℝ E V ∘ₗ b x
  let pr : FrameSpace i l f →ₗ[ℝ] Ambient l := LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _
  let n : UnitSphere i → Ambient l →L[ℝ] R := fun x ↦
    ((de x).toLinearMap ∘ₗ N x).toContinuousLinearMap
  have hJ : Continuous fun p : UnitSphere i × R ↦ J p.1 p.2 :=
    continuous_framing_retraction hθ hO hr heg.continuous (fun x ↦ (her _ (hgN x)).1)
      fun x ↦ (her _ (hgN x)).2
  have hK₀ : Continuous fun p : UnitSphere i × Ambient l ↦ K₀ p.1 p.2 :=
    hθ.2.comp (hN.prodMk (continuous_const (y := (0 : V))))
  have hK₁ : Continuous fun p : UnitSphere i × Ambient l ↦ K₁ p.1 p.2 :=
    hθ.2.comp (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : X → Type)
      (IB := 𝓘(ℝ, E)) (F := E) (n := 1)).continuous.comp
        (hg.continuous.comp continuous_fst)).prodMk hb)
  have hn : Continuous n := continuous_clm_apply.2 fun β ↦ by
    have h1 := he.continuousOn_tangentMapWithin (by simp) hN'.uniqueMDiffOn
    have h2 := h1.comp_continuous (hN.comp (continuous_id.prodMk (continuous_const (y := β))))
      fun x ↦ hgN x
    refine (continuous_vectorTangent.comp h2).congr fun x ↦ ?_
    exact congrArg (fun e : TangentBundle 𝓘(ℝ, R) R ↦ (e.2 : R)) (tangentMapWithin_eq_tangentMap
      (hN'.uniqueMDiffWithinAt (hgN x)) (hed x))
  have hJn : ∀ x β, J x (n x β) = K₀ x β := fun x β ↦
    congrArg (fun ζ : E ↦ θ (g x) (ζ, 0)) (hde x (N x β))
  have key : ∀ x (ν : Ambient l →L[ℝ] R) s ξ β v,
      changeOn L pr J K₀ K₁ x ν s (coreFraming f hf x ((ξ, β), v)) =
        θ (g x) (flatDeriv (𝓡 i) 𝓘(ℝ, E) g x ξ + dr x (ν β), v + b x β - s • b x β) := by
    intro x ν s ξ β v
    change L x (coreFraming f hf x ((ξ, β), v)) + (θ (g x) (dr x (ν β), 0) - θ (g x) (N x β, 0) -
      s • θ (g x) (0, b x β)) = _
    rw [hLθ, ← map_sub, ← map_smul, ← map_sub, ← map_add]
    refine congrArg (θ (g x)) (Prod.ext ?_ ?_)
    · change flatDeriv (𝓡 i) 𝓘(ℝ, E) g x ξ + N x β + (dr x (ν β) - N x β - s • (0 : E)) = _
      rw [smul_zero, sub_zero, add_assoc, add_sub_cancel]
    · change v + b x β + ((0 : V) - 0 - s • b x β) = _
      rw [sub_zero, zero_sub, sub_eq_add_neg]
  have hzero : ∀ x (ν : Ambient l →L[ℝ] R), Injective (changeOn L pr J K₀ K₁ x ν 0) →
      ∀ ξ β, flatDeriv (𝓡 i) 𝓘(ℝ, E) g x ξ + dr x (ν β) = 0 → ξ = 0 ∧ β = 0 := by
    intro x ν hν ξ β h
    have h1 := key x ν 0 ξ β (-b x β)
    rw [h, neg_add_cancel, zero_smul, sub_zero] at h1
    have h2 := (bijective_coreFraming f hf x).1 ((hν ((h1.trans (map_zero (θ (g x)))).trans
      (map_zero _).symm)).trans (map_zero _).symm)
    exact ⟨congrArg (fun z ↦ z.1.1) h2, congrArg (fun z ↦ z.1.2) h2⟩
  obtain ⟨δ, hδ, hδν⟩ := exists_null_perturbation hL pr hJ hK₀ hK₁ hn hJn (by
    intro x ν hν c hc s
    refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨⟨⟨ξ, β⟩, v⟩, rfl⟩ := (bijective_coreFraming f hf x).2 z
    rw [key] at hz
    have h1 := (hθ.1 (g x)).1 (hz.trans (map_zero _).symm)
    have h2 : flatDeriv (𝓡 i) 𝓘(ℝ, E) g x ξ + dr x (ν (c • β)) = 0 := by
      rw [map_smul]
      exact congrArg Prod.fst h1
    have h3 : v + b x β - s • b x β = 0 := congrArg Prod.snd h1
    obtain ⟨rfl, h4⟩ := hzero x ν hν ξ (c • β) h2
    obtain rfl := (smul_eq_zero.1 h4).resolve_left hc
    rw [map_zero, smul_zero, sub_zero, add_zero] at h3
    rw [h3]
    exact map_zero _)
  -- a smooth approximation of the normal frame, and the map `φ₀`
  obtain ⟨ν, hν, -⟩ := hn.exists_contMDiff_approx (𝓡 i) ⊤ (continuous_const (y := δ)) fun _ ↦ hδ
  let h : UnitSphere i × Ambient l → R := fun p ↦ e (g p.1) + ν p.1 p.2
  let φ₀ : UnitSphere i × Ambient l → X := fun p ↦ r (h p)
  have hh : ContMDiff ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, R) ∞ h :=
    (heg.comp contMDiff_fst).add ((ν.contMDiff.comp contMDiff_fst).clm_apply contMDiff_snd)
  have hh0 : ∀ x, h (x, 0) = e (g x) := fun x ↦ by
    change e (g x) + ν x 0 = _
    rw [map_zero, add_zero]
  have hΩ : IsOpen (h ⁻¹' O) := hO.preimage hh.continuous
  have hφ₀ : ContMDiffOn ((𝓡 i).prod 𝓘(ℝ, Ambient l)) 𝓘(ℝ, E) ∞ φ₀ (h ⁻¹' O) :=
    hr.comp hh.contMDiffOn subset_rfl
  have h0Ω : ∀ x, (x, 0) ∈ h ⁻¹' O := fun x ↦ by
    change h (x, 0) ∈ O
    rw [hh0]
    exact (her _ (hgN x)).1
  have hφg : ∀ x, φ₀ (x, 0) = g x := fun x ↦ (congrArg r (hh0 x)).trans (her _ (hgN x)).2
  have hφD : ∀ x, HasMFDerivAt 𝓘(ℝ, Ambient l) 𝓘(ℝ, E) (fun b ↦ φ₀ (x, b)) 0
      (dr x ∘L ν x) := by
    intro x
    have h1 : HasMFDerivAt 𝓘(ℝ, R) 𝓘(ℝ, E) r (h (x, 0)) (dr x) := by
      rw [hh0]
      exact (hrd x).hasMFDerivAt
    exact h1.comp (0 : Ambient l) (((ν x).hasFDerivAt (x := 0)).const_add (e (g x))).hasMFDerivAt
  have hinj₀ := fun x ↦ (hδν ν ν.contMDiff.continuous hν 1 one_pos).1 x
  obtain ⟨ε, hε, htube, K, hK, hKU, hφK⟩ := exists_isSphereTube hE hΩ hφ₀ h0Ω
    (fun x y hxy ↦ hinj (by simpa only [hφg] using hxy)) (fun x ↦ by
      refine (injective_iff_map_eq_zero _).2 fun ζ hζ ↦ ?_
      have h1 := mfderiv_eq_of_partial hφg ((hφ₀.contMDiffAt
        (hΩ.mem_nhds (h0Ω x))).mdifferentiableAt (by simp)) (hφD x) ζ.1 ζ.2
      obtain ⟨h2, h3⟩ := hzero x (ν x) (hinj₀ x) ζ.1 ζ.2 (h1.symm.trans hζ)
      exact Prod.ext h2 h3) hU fun x ↦ by rw [hφg]; exact hgU x
  have hφx : ∀ x, (φ₀ ∘ fibreShrink i l ε) (x, 0) = g x := fun x ↦
    (congrArg φ₀ (fibreShrink_zero ε x)).trans (hφg x)
  obtain ⟨-, L', hL', hL'P⟩ := hδν ν ν.contMDiff.continuous hν ε hε
  refine ⟨φ₀ ∘ fibreShrink i l ε, htube, htube.isFramedTube hθ hf hL' fun x ζ v ↦ ?_, hφx, K, hK,
    hKU, hφK⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, Ambient l) 𝓘(ℝ, E)
      (fun b ↦ (φ₀ ∘ fibreShrink i l ε) (x, b)) 0 ((dr x ∘L ν x) ∘L (ε • .id ℝ (Ambient l))) := by
    have h2 : HasMFDerivAt 𝓘(ℝ, Ambient l) 𝓘(ℝ, E) (fun b ↦ φ₀ (x, b))
        (OpenPartialHomeomorph.univBall (0 : Ambient l) ε 0) (dr x ∘L ν x) := by
      rw [OpenPartialHomeomorph.univBall_apply_zero]
      exact hφD x
    exact h2.comp (0 : Ambient l) (hasFDerivAt_univBall_zero hε).hasMFDerivAt
  have h3 := mfderiv_eq_of_partial hφx ((htube.isLocalDiffeomorph (x, 0)).mdifferentiableAt
    (by simp)) h1 ζ.1 ζ.2
  rw [hL'P]
  refine (key x (ε • ν x) 1 ζ.1 ζ.2 v).trans ?_
  rw [one_smul, add_sub_cancel_right]
  have h4 : ∀ y (η η' : E), g x = y → η = η' → θ (g x) (η, v) = θ y (η', v) := by
    rintro _ _ _ rfl rfl
    rfl
  refine h4 _ _ _ (hφx x).symm (Eq.trans ?_ h3.symm)
  refine congrArg (flatDeriv (𝓡 i) 𝓘(ℝ, E) g x ζ.1 + ·) ?_
  exact congrArg (dr x) ((ν x).map_smul ε ζ.2).symm

end TopComb.FramedSurgery
