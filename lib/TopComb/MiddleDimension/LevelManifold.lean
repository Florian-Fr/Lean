module

public import TopComb.TransformationGroups.SmoothKnots.EmbeddedExtension
public import TopComb.TransformationGroups.SmoothKnots.SubmanifoldStructure
public import TopComb.CircleBoundaryIndex.FramedGluing
public import TopComb.FramedSurgery.CollarFrames
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

@[expose] public section

/-!
# Regular levels of functions on framed manifolds

Let `g` be a smooth function on a manifold `Z` and let `c` be a regular value.

* `TopComb.MiddleDimension.exists_levelManifold`: the level `{g = c}` is a smooth manifold, smoothly
  embedded in `Z`;
* `TopComb.MiddleDimension.isFraming_level`: a framing `TZ ⊕ V ≅ W` of `Z` gives a framing
  `T{g = c} ⊕ V ⊕ ℝ ≅ W` of the level.
-/

noncomputable section

open Set Function Topology Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z] {d : ℕ}

/-- **Regular levels are submanifolds.** -/
theorem isSubmanifoldAt_level (hE : finrank ℝ E = d + 1) {g : Z → ℝ}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) {x : Z} (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x ≠ 0) :
    IsSubmanifoldAt 𝓘(ℝ, E) (g ⁻¹' {g x}) x d := by
  have : IsManifold 𝓘(ℝ, E) 1 Z := .of_le (n := ∞) (by simp)
  let D : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x
  obtain ⟨v, hv⟩ : ∃ v, D v = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
      by_contra! h
      exact hx (ContinuousLinearMap.ext h)
    exact ⟨(D v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  let e : Z → E := extChartAt 𝓘(ℝ, E) x
  have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e (chartAt E x).source := contMDiffOn_extChartAt
  let F : Z → E := fun z ↦ (e z - e x) + (g z - g x - D (e z - e x)) • v
  have hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F (chartAt E x).source := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z ↦ e z - e x) (chartAt E x).source :=
      he.sub contMDiffOn_const
    exact h1.add (((hg.contMDiffOn.sub contMDiffOn_const).sub
      (D.contMDiff.comp_contMDiffOn h1)).smul contMDiffOn_const)
  have hxs : x ∈ (chartAt E x).source := mem_chart_source E x
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x = ContinuousLinearMap.id ℝ E := by
    have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e x (ContinuousLinearMap.id ℝ E) := by
      have h4 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hxs).hasMFDerivAt
      rwa [mfderiv_extChartAt_self] at h4
    have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ e z - e x) x (ContinuousLinearMap.id ℝ E) :=
      ((hasFDerivAt_id (e x)).sub_const (e x)).hasMFDerivAt.comp x h3
    have h5 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x D := (hg.mdifferentiable (by simp) x).hasMFDerivAt
    have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z ↦ g z - D (e z - e x)) x (D - D) :=
      h5.sub (D.hasFDerivAt.hasMFDerivAt.comp x h4)
    have h7 : HasFDerivAt (fun t : ℝ ↦ (t - g x) • v)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (g x - D (e x - e x)) :=
      ((hasFDerivAt_id _).sub_const (g x)).smul_const v
    have h8 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ (g z - D (e z - e x) - g x) • v) x
        (((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp (D - D)) := h7.hasMFDerivAt.comp x h6
    have h9 : F = (fun z ↦ e z - e x) + fun z ↦ (g z - D (e z - e x) - g x) • v :=
      funext fun z ↦ by
        change (e z - e x) + (g z - g x - D (e z - e x)) • v =
          (e z - e x) + (g z - D (e z - e x) - g x) • v
        rw [sub_right_comm]
    rw [h9]
    refine (h4.add h8).mfderiv.trans ?_
    rw [sub_self]
    exact (congrArg (fun T : E →L[ℝ] E ↦ ContinuousLinearMap.id ℝ E + T)
      (ContinuousLinearMap.comp_zero _)).trans
      (add_zero _)
  have hF' : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F x :=
    isLocalDiffeomorphAt_of_injective_mfderiv hF (chartAt E x).open_source hxs
      BoundarylessManifold.isInteriorPoint (by simp) (hd ▸ injective_id) rfl
  refine ⟨F, LinearMap.ker (D : E →ₗ[ℝ] ℝ), hF', ?_, .of_forall fun z ↦ ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] ℝ)
    have h2 : LinearMap.range (D : E →ₗ[ℝ] ℝ) = ⊤ := LinearMap.range_eq_top.2 fun t ↦
      ⟨t • v, by rw [map_smul]; exact (congrArg (t • ·) hv).trans (mul_one t)⟩
    rw [h2, finrank_top, finrank_self, hE] at h1
    omega
  · rw [LinearMap.mem_ker]
    change g z = g x ↔ D ((e z - e x) + (g z - g x - D (e z - e x)) • v) = 0
    rw [map_add, map_smul, hv, smul_eq_mul, mul_one, add_sub_cancel, sub_eq_zero]

/-- **The manifold of a regular level.** -/
theorem exists_levelManifold (hE : finrank ℝ E = d + 1) {g : Z → ℝ}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) {c : ℝ}
    (hc : ∀ x, g x = c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x ≠ 0) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (g ⁻¹' {c}), IsManifold (𝓡 d) ∞ (g ⁻¹' {c}) ∧
      IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) (Subtype.val : g ⁻¹' {c} → Z) :=
  exists_chartedSpace_of_isSubmanifoldAt fun x hx ↦ by
    obtain rfl : g x = c := hx
    exact isSubmanifoldAt_level hE hg (hc x rfl)

section Framing

variable {C : Type} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin d)) C]
  [IsManifold (𝓡 d) ∞ C] {ι : C → Z} {g : Z → ℝ} {c : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Z] [IsManifold (𝓡 d) ∞ C] in
/-- The differential of the inclusion of a level: it is injective, and its image is the kernel of
the differential of the function. -/
theorem injective_mfderiv_level (hι : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ι)
    (y : C) : Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y) := by
  obtain ⟨ρ, hρ, h⟩ := hι.exists_retraction y
  have h1 := mfderiv_comp y (hρ.mdifferentiableAt (by simp))
    (hι.contMDiff.contMDiffAt.mdifferentiableAt (x := y) (by simp))
  have h2 : ρ ∘ ι =ᶠ[𝓝 y] id := h
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  exact fun a b hab ↦ (DFunLike.congr_fun h1 a).trans ((congrArg _ hab).trans
    (DFunLike.congr_fun h1 b).symm)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Z] [IsManifold (𝓡 d) ∞ C] in
theorem mfderiv_level_eq_zero (hι : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ι)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) (h : ∀ y, g (ι y) = c) (y : C)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (ι y) (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y ξ) : ℝ) = 0 := by
  have h1 := mfderiv_comp y (hg.contMDiffAt.mdifferentiableAt (x := ι y) (by simp))
    (hι.contMDiff.contMDiffAt.mdifferentiableAt (x := y) (by simp))
  have h2 : g ∘ ι = fun _ ↦ c := funext h
  rw [h2, mfderiv_const] at h1
  exact (DFunLike.congr_fun h1 ξ).symm

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {θ : ∀ z : Z, TangentSpace 𝓘(ℝ, E) z × V →ₗ[ℝ] W}

/-- The differential of `g` as a functional on `W`, for a framing `TZ ⊕ V ≅ W`. -/
def conormal (hθ : IsFraming θ) (g : Z → ℝ) (z : Z) : W →ₗ[ℝ] ℝ where
  toFun w := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g z
    ((LinearEquiv.ofBijective (θ z) (hθ.1 z)).symm w).1 : ℝ)
  map_add' w w' := by
    rw [map_add]
    exact map_add (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g z) _ _
  map_smul' a w := by
    rw [map_smul]
    exact map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g z) _ _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem conormal_apply (hθ : IsFraming θ) (z : Z) (ξ : E) (v : V) :
    conormal hθ g z (θ z (ξ, v)) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g z ξ := by
  have h1 := (LinearEquiv.ofBijective (θ z) (hθ.1 z)).symm_apply_apply (ξ, v)
  exact congrArg (fun p : E × V ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g z p.1 : ℝ)) h1

theorem continuous_conormal (hθ : IsFraming θ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) (w : W) :
    Continuous fun z ↦ conormal hθ g z w := by
  have : IsManifold 𝓘(ℝ, E) 1 Z := .of_le (n := ∞) (by simp)
  have h1 : Continuous fun z : Z ↦ (z, w) := by fun_prop
  exact continuous_realTangent.comp ((hg.continuous_tangentMap (by simp)).comp
    (continuous_fst.comp (hθ.continuous_symm.comp h1)))

/-- The vector `∑ λ(bᵢ) bᵢ` of the functional `λ` of the differential of `g`, for a basis `b`. -/
def normalVector {κ : Type} [Fintype κ] (b : Basis κ ℝ W) (hθ : IsFraming θ) (g : Z → ℝ) (z : Z) :
    W := ∑ i, conormal hθ g z (b i) • b i

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem conormal_normalVector_ne_zero {κ : Type} [Fintype κ] (b : Basis κ ℝ W) (hθ : IsFraming θ)
    {z : Z} (hz : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g z ≠ 0) :
    conormal hθ g z (normalVector b hθ g z) ≠ 0 := by
  intro h0
  rw [normalVector, map_sum] at h0
  simp only [map_smul, smul_eq_mul] at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _] at h0
  have h1 : conormal hθ g z = 0 := b.ext fun i ↦ mul_self_eq_zero.1 (h0 i (Finset.mem_univ i))
  refine hz (ContinuousLinearMap.ext fun ξ ↦ ?_)
  rw [← conormal_apply (g := g) hθ z ξ 0, h1]
  rfl

/-- **The framing of a level** `T{g = c} ⊕ V ⊕ ℝ → W`, given by a framing `TZ ⊕ V ≅ W` and the
normal vectors. -/
def levelFraming {κ : Type} [Fintype κ] (b : Basis κ ℝ W) (hθ : IsFraming θ) (g : Z → ℝ)
    (ι : C → Z) (y : C) : TangentSpace (𝓡 d) y × (V × ℝ) →ₗ[ℝ] W where
  toFun q := θ (ι y) (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y q.1, q.2.1) +
    q.2.2 • normalVector b hθ g (ι y)
  map_add' p q := by
    have h1 : (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y (p + q).1, (p + q).2.1) =
        (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y p.1, p.2.1) + (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y q.1, q.2.1) :=
      Prod.ext (map_add _ _ _) rfl
    rw [h1, map_add]
    change _ + (p.2.2 + q.2.2) • _ = _
    rw [add_smul]
    abel
  map_smul' a q := by
    have h1 : (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y (a • q).1, (a • q).2.1) =
        a • (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y q.1, q.2.1) := Prod.ext (map_smul _ _ _) rfl
    rw [h1, map_smul]
    change _ + (a * q.2.2) • _ = _
    rw [mul_smul, ← smul_add]
    rfl

/-- **The framing of a level** is a framing. -/
theorem isFraming_level {κ : Type} [Fintype κ] (b : Basis κ ℝ W) (hθ : IsFraming θ)
    (hE : finrank ℝ E = d + 1) (hι : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ι)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) (h : ∀ y, g (ι y) = c)
    (hc : ∀ x, g x = c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x ≠ 0) :
    IsFraming (I := 𝓡 d) (levelFraming (d := d) b hθ g ι) := by
  have m₁ : IsManifold 𝓘(ℝ, E) 1 Z := .of_le (n := ∞) (by simp)
  have m₂ : IsManifold (𝓡 d) 1 C := .of_le (n := ∞) (by simp)
  refine ⟨fun y ↦ ?_, ?_⟩
  · have hinj : Injective (levelFraming (d := d) b hθ g ι y) := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨ξ, v, s⟩ hq ↦ ?_
      change θ (ι y) (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y ξ, v) + s • normalVector b hθ g (ι y) = 0 at hq
      have h1 := congrArg (conormal hθ g (ι y)) hq
      have h4 : conormal hθ g (ι y) (θ (ι y) (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y ξ, v)) = (0 : ℝ) :=
        (conormal_apply (g := g) hθ (ι y) (mfderiv (𝓡 d) 𝓘(ℝ, E) ι y ξ) v).trans
        (mfderiv_level_eq_zero hι hg h y ξ)
      rw [map_add, h4, zero_add, map_smul, map_zero, smul_eq_mul, mul_eq_zero] at h1
      obtain rfl := h1.resolve_right (conormal_normalVector_ne_zero b hθ (hc _ (h y)))
      rw [zero_smul, add_zero] at hq
      have h2 := (injective_iff_map_eq_zero _).1 (hθ.1 (ι y)).1 _ hq
      have h3 : ξ = 0 := injective_mfderiv_level hι y
        ((congrArg Prod.fst h2).trans (map_zero _).symm)
      obtain rfl : v = 0 := congrArg Prod.snd h2
      exact Prod.ext h3 rfl
    have hd : finrank ℝ (EuclideanSpace ℝ (Fin d) × (V × ℝ)) = finrank ℝ W := by
      have h1 := (LinearEquiv.ofBijective (θ (ι y)) (hθ.1 (ι y))).finrank_eq
      have h2 : finrank ℝ (E × V) = finrank ℝ W := h1
      rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_self]
      rw [finrank_prod, hE] at h2
      omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := EuclideanSpace ℝ (Fin d) × (V × ℝ)) hd).1 hinj⟩
  · have h1 : Continuous fun q : TangentBundle (𝓡 d) C × (V × ℝ) ↦
        ((tangentMap (𝓡 d) 𝓘(ℝ, E) ι q.1, q.2.1) : TangentBundle 𝓘(ℝ, E) Z × V) :=
      ((hι.contMDiff.continuous_tangentMap (by simp)).comp continuous_fst).prodMk (by fun_prop)
    have h2 : Continuous fun z ↦ normalVector b hθ g z :=
      continuous_finsetSum _ fun i _ ↦ (continuous_conormal hθ hg (b i)).smul continuous_const
    have h3 : Continuous fun q : TangentBundle (𝓡 d) C × (V × ℝ) ↦ ι q.1.proj :=
      hι.contMDiff.continuous.comp ((FiberBundle.continuous_proj _ _).comp continuous_fst)
    exact (hθ.2.comp h1).add ((continuous_snd.comp continuous_snd).smul (h2.comp h3))

end Framing

end TopComb.MiddleDimension
