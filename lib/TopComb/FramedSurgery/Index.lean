module

public import TopComb.FramedSurgery.CollarFrames
public import TopComb.CircleBoundaryIndex.CollarCohomology
public import TopComb.CircleBoundaryIndex.FramedOrientation

@[expose] public section

/-!
# The index of framed manifolds with the same framed collar

* `TopComb.FramedSurgery.foldFamily`: a path from `(τ, v) ↦ (-r τ, R v)`, where `R` is a reflection
  of `V` and `r > 0`, to the identity of `ℝ ⊕ V`;
* `TopComb.FramedSurgery.pairIndex_eq_of_framingsAgree`: two framed manifolds with open collars over
  `S` on which the framings agree have the same index, for functionals with the same boundary value.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module
open TopComb.SimplexCochains TopComb.FramedManifolds

open scoped ContDiff Manifold

namespace TopComb.FramedSurgery

section Fold

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The automorphism of `ℝ ⊕ V` that is the rotation with matrix `(c, -s; s, c)` after the
multiplication by `m` in the first factor, on the plane of `ℝ` and `v₁`, and the identity on the
kernel of `ℓ`. -/
def foldEquiv (l : V →ₗ[ℝ] ℝ) {v₁ : V} (hl : l v₁ = 1) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) {m : ℝ}
    (hm : m ≠ 0) : (ℝ × V) ≃ₗ[ℝ] ℝ × V where
  toFun z := (c * (m * z.1) - s * l z.2, z.2 + (s * (m * z.1) + c * l z.2 - l z.2) • v₁)
  invFun z := (m⁻¹ * (c * z.1 + s * l z.2), z.2 + (-s * z.1 + c * l z.2 - l z.2) • v₁)
  map_add' z z' := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      module
  map_smul' a z := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
      module
  left_inv z := by
    have h1 : l (z.2 + (s * (m * z.1) + c * l z.2 - l z.2) • v₁) = s * (m * z.1) + c * l z.2 := by
      rw [map_add, map_smul, hl, smul_eq_mul, mul_one]
      ring
    refine Prod.ext ?_ ?_
    · change m⁻¹ * (c * (c * (m * z.1) - s * l z.2) + s * l (z.2 + _)) = z.1
      rw [h1, show c * (c * (m * z.1) - s * l z.2) + s * (s * (m * z.1) + c * l z.2) =
        (c ^ 2 + s ^ 2) * (m * z.1) by ring, h, one_mul, inv_mul_cancel_left₀ hm]
    · change z.2 + _ + (-s * (c * (m * z.1) - s * l z.2) + c * l (z.2 + _) - l (z.2 + _)) • v₁ = z.2
      rw [h1, add_assoc, ← add_smul, show s * (m * z.1) + c * l z.2 - l z.2 +
        (-s * (c * (m * z.1) - s * l z.2) + c * (s * (m * z.1) + c * l z.2) -
          (s * (m * z.1) + c * l z.2)) = ((c ^ 2 + s ^ 2) - 1) * l z.2 by ring, h, sub_self,
        zero_mul, zero_smul, add_zero]
  right_inv z := by
    have h1 : l (z.2 + (-s * z.1 + c * l z.2 - l z.2) • v₁) = -s * z.1 + c * l z.2 := by
      rw [map_add, map_smul, hl, smul_eq_mul, mul_one]
      ring
    refine Prod.ext ?_ ?_
    · change c * (m * (m⁻¹ * (c * z.1 + s * l z.2))) - s * l (z.2 + _) = z.1
      rw [h1, mul_inv_cancel_left₀ hm, show c * (c * z.1 + s * l z.2) - s * (-s * z.1 + c * l z.2) =
        (c ^ 2 + s ^ 2) * z.1 by ring, h, one_mul]
    · change z.2 + _ + (s * (m * (m⁻¹ * (c * z.1 + s * l z.2))) + c * l (z.2 + _) -
        l (z.2 + _)) • v₁ = z.2
      rw [h1, mul_inv_cancel_left₀ hm, add_assoc, ← add_smul,
        show -s * z.1 + c * l z.2 - l z.2 + (s * (c * z.1 + s * l z.2) +
          c * (-s * z.1 + c * l z.2) - (-s * z.1 + c * l z.2)) = ((c ^ 2 + s ^ 2) - 1) * l z.2 by
          ring, h, sub_self, zero_mul, zero_smul, add_zero]

/-- The number `s`, cut off to `[0, 1]`. -/
def clamp (s : ℝ) : ℝ := max 0 (min s 1)

theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

theorem clamp_mem (s : ℝ) : 0 ≤ clamp s ∧ clamp s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp_zero : clamp 0 = 0 := by simp [clamp]

theorem clamp_one : clamp 1 = 1 := by simp [clamp]

/-- **The path** `D_s`, `0 ≤ s ≤ 1`, of automorphisms of `ℝ ⊕ V` from `(τ, v) ↦ (-r τ, R v)`, where
`R v = v - 2 ℓ(v) v₁`, to the identity. -/
def foldFamily (l : V →ₗ[ℝ] ℝ) {v₁ : V} (hl : l v₁ = 1) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (ℝ × V) ≃ₗ[ℝ] ℝ × V :=
  foldEquiv l hl (-Real.cos (Real.pi * clamp s)) (Real.sin (Real.pi * clamp s))
    (by rw [neg_sq, Real.cos_sq_add_sin_sq]) (m := (1 - clamp s) * r + clamp s) (by
      obtain ⟨h0, h1⟩ := clamp_mem s
      rcases h0.eq_or_lt with h | h
      · rw [← h]
        simpa using hr.ne'
      · have := mul_nonneg (sub_nonneg.2 h1) hr.le
        positivity)

omit [FiniteDimensional ℝ V] in
theorem foldFamily_zero (l : V →ₗ[ℝ] ℝ) {v₁ : V} (hl : l v₁ = 1) {r : ℝ} (hr : 0 < r)
    (z : ℝ × V) : foldFamily l hl hr 0 z = (-(r * z.1), z.2 - (2 * l z.2) • v₁) := by
  change (-Real.cos (Real.pi * clamp 0) * (((1 - clamp 0) * r + clamp 0) * z.1) -
    Real.sin (Real.pi * clamp 0) * l z.2, z.2 + (Real.sin (Real.pi * clamp 0) *
      (((1 - clamp 0) * r + clamp 0) * z.1) + -Real.cos (Real.pi * clamp 0) * l z.2 - l z.2) •
      v₁) = _
  rw [clamp_zero, mul_zero, Real.cos_zero, Real.sin_zero]
  refine Prod.ext ?_ ?_
  · ring
  · module

omit [FiniteDimensional ℝ V] in
theorem foldFamily_one (l : V →ₗ[ℝ] ℝ) {v₁ : V} (hl : l v₁ = 1) {r : ℝ} (hr : 0 < r)
    (z : ℝ × V) : foldFamily l hl hr 1 z = z := by
  change (-Real.cos (Real.pi * clamp 1) * (((1 - clamp 1) * r + clamp 1) * z.1) -
    Real.sin (Real.pi * clamp 1) * l z.2, z.2 + (Real.sin (Real.pi * clamp 1) *
      (((1 - clamp 1) * r + clamp 1) * z.1) + -Real.cos (Real.pi * clamp 1) * l z.2 - l z.2) •
      v₁) = _
  rw [clamp_one, mul_one, Real.cos_pi, Real.sin_pi]
  refine Prod.ext ?_ ?_
  · ring
  · module

theorem continuous_foldFamily (l : V →ₗ[ℝ] ℝ) {v₁ : V} (hl : l v₁ = 1) {r : ℝ} (hr : 0 < r) :
    Continuous fun p : ℝ × (ℝ × V) ↦ foldFamily l hl hr p.1 p.2 := by
  have h1 : Continuous l := l.continuous_of_finiteDimensional
  have h2 := continuous_clamp
  change Continuous fun p : ℝ × (ℝ × V) ↦ (_, _)
  refine Continuous.prodMk ?_ ?_
  · fun_prop
  · fun_prop

/-- The reflection `v ↦ v - 2 ℓ(v) v₁`. -/
def foldReflection (l : V →ₗ[ℝ] ℝ) (v₁ : V) : V →ₗ[ℝ] V := .id - (2 : ℝ) • l.smulRight v₁

omit [FiniteDimensional ℝ V] in
theorem foldReflection_apply (l : V →ₗ[ℝ] ℝ) (v₁ v : V) :
    foldReflection l v₁ v = v - (2 * l v) • v₁ := by simp [foldReflection, smul_smul]

omit [FiniteDimensional ℝ V] in
theorem bijective_foldReflection (l : V →ₗ[ℝ] ℝ) {v₁ : V} (hl : l v₁ = 1) :
    Bijective (foldReflection l v₁) := by
  refine Involutive.bijective fun v ↦ ?_
  rw [foldReflection_apply, foldReflection_apply, map_sub, map_smul, hl, smul_eq_mul]
  module

end Fold

variable {E F H S X₁ X₂ V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
  [TopologicalSpace X₁] [TopologicalSpace X₂] [ChartedSpace E X₁] [ChartedSpace E X₂]
  [IsManifold 𝓘(ℝ, E) ∞ X₁] [IsManifold 𝓘(ℝ, E) ∞ X₂] [T2Space X₁] [T2Space X₂]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [T2Space X₁] [FiniteDimensional ℝ W] in
/-- The composite of a framing with an automorphism of the trivial summand. -/
theorem isFraming_comp_right {θ : ∀ x : X₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    (h : IsFraming θ) {R : V →ₗ[ℝ] V} (hR : Bijective R) :
    IsFraming fun x : X₁ ↦ θ x ∘ₗ LinearMap.prodMap .id R := by
  have : IsManifold 𝓘(ℝ, E) 1 X₁ := .of_le (n := ∞) (by simp)
  exact ⟨fun x ↦ (h.1 x).comp (bijective_id.prodMap hR),
    h.2.comp (continuous_id.prodMap R.continuous_of_finiteDimensional)⟩

omit [T2Space X₁] [T2Space X₂] in
/-- **The comparison of framings that agree on collars.** Let the framings `θ₁` and `θ₂` agree on
open collars over `S`. There is a homotopy from the constant family `1` to the family of
automorphisms of `W` that corresponds to `(τ, η, v) ↦ (-r τ, η, R v)` for the framings at the middle
slices of the two collars, where `R v = v - 2 ℓ(v) v₁`. -/
theorem exists_fold_homotopy {c₁ : OpenCollar X₁ S} {c₂ : OpenCollar X₂ S}
    (hc₁ : c₁.IsSmooth (E := E) J) (hc₂ : c₂.IsSmooth (E := E) J)
    {θ₁ : ∀ x : X₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    {θ₂ : ∀ x : X₂, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (h₁ : IsFraming θ₁) (h₂ : IsFraming θ₂)
    (ha : OpenCollar.FramingsAgree J c₁ θ₁ c₂ θ₂) {r : ℝ} (hr : 0 < r) (l : V →ₗ[ℝ] ℝ) {v₁ : V}
    (hl : l v₁ = 1) :
    ∃ g : ℝ × S → W ≃ₗ[ℝ] W, IsContinuousFamily g ∧ (∀ y, g (1, y) = .refl ℝ W) ∧
      ∀ y (z : (ℝ × F) × V), g (0, y) (c₁.frame J θ₁ (c₁.size / 2, y) z) =
        c₂.frame J θ₂ (c₂.size / 2, y) ((-(r * z.1.1), z.1.2), foldReflection l v₁ z.2) := by
  obtain ⟨ε, hε, hε₁, hε₂, hag⟩ := ha
  have z₁ := c₁.size_pos
  have z₂ := c₂.size_pos
  let t₁ : ℝ → ℝ := fun s ↦ (1 - clamp s) * (c₁.size / 2) + clamp s * (ε / 2)
  let t₂ : ℝ → ℝ := fun s ↦ (1 - clamp s) * (c₂.size / 2) + clamp s * (ε / 2)
  have aux : ∀ (a s : ℝ), 0 < a → ε ≤ a → 0 < (1 - clamp s) * (a / 2) + clamp s * (ε / 2) ∧
      (1 - clamp s) * (a / 2) + clamp s * (ε / 2) < a := by
    intro a s ha hεa
    obtain ⟨h0, h1⟩ := clamp_mem s
    constructor <;> nlinarith
  have q₁ : ∀ p : ℝ × S, (t₁ p.1, p.2) ∈ c₁.strip := fun p ↦ aux _ p.1 z₁ hε₁
  have q₂ : ∀ p : ℝ × S, (t₂ p.1, p.2) ∈ c₂.strip := fun p ↦ aux _ p.1 z₂ hε₂
  have hcl := continuous_clamp
  have ct₁ : Continuous t₁ := by fun_prop
  have ct₂ : Continuous t₂ := by fun_prop
  have hf := continuous_foldFamily l hl hr
  have hD : IsContinuousFamily fun p : ℝ × S ↦ foldFamily l hl hr p.1 :=
    hf.comp (f := fun q : (ℝ × S) × (ℝ × V) ↦ (q.1.1, q.2)) (by fun_prop)
  obtain ⟨g, hg, key⟩ := OpenCollar.exists_comparison_frame (t₁ := fun p : ℝ × S ↦ t₁ p.1)
    (t₂ := fun p : ℝ × S ↦ t₂ p.1) (y := fun p : ℝ × S ↦ p.2) hc₁ hc₂ h₁ h₂
    (ct₁.comp continuous_fst) (ct₂.comp continuous_fst) continuous_snd q₁ q₂ hD
  refine ⟨g, hg, fun y ↦ LinearEquiv.ext fun w ↦ ?_, fun y z ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := (OpenCollar.bijective_frame hc₁ h₁.1 (q₁ (1, y))).2 w
    have e1 : t₁ 1 = ε / 2 := by simp [t₁, clamp_one]
    have e2 : t₂ 1 = ε / 2 := by simp [t₂, clamp_one]
    have h3 : OpenCollar.spread (foldFamily l hl hr 1) z = z := by
      have h4 := foldFamily_one l hl hr (z.1.1, z.2)
      exact Prod.ext (Prod.ext (congrArg (fun q : ℝ × V ↦ q.1) h4) rfl)
        (congrArg (fun q : ℝ × V ↦ q.2) h4)
    refine (key (1, y) z).trans ?_
    change c₂.frame J θ₂ (t₂ 1, y) _ = c₁.frame J θ₁ (t₁ 1, y) z
    rw [h3, e1, e2]
    exact (LinearMap.congr_fun (hag _ y (half_pos hε) (half_lt_self hε)) z).symm
  · have e1 : t₁ 0 = c₁.size / 2 := by simp [t₁, clamp_zero]
    have e2 : t₂ 0 = c₂.size / 2 := by simp [t₂, clamp_zero]
    have h3 : OpenCollar.spread (foldFamily l hl hr 0) z =
        ((-(r * z.1.1), z.1.2), foldReflection l v₁ z.2) := by
      have h4 := foldFamily_zero l hl hr (z.1.1, z.2)
      rw [foldReflection_apply]
      exact Prod.ext (Prod.ext (congrArg (fun q : ℝ × V ↦ q.1) h4) rfl)
        (congrArg (fun q : ℝ × V ↦ q.2) h4)
    have h4 : g (0, y) (c₁.frame J θ₁ (t₁ 0, y) z) = c₂.frame J θ₂ (t₂ 0, y) _ := key (0, y) z
    rwa [h3, e1, e2] at h4

omit [IsManifold J ∞ S] [IsManifold 𝓘(ℝ, E) ∞ X₁] [IsManifold 𝓘(ℝ, E) ∞ X₂] [T2Space X₁]
  [T2Space X₂] [FiniteDimensional ℝ E] in
/-- The derivative of the identification `(t, y) ↦ r⁻¹ (ε - t, y)` of two collars at the middle
slice. -/
theorem mfderiv_neck_rescale {c₁ : OpenCollar X₁ S} {c₂ : OpenCollar X₂ S}
    (hc₁ : c₁.IsSmooth (E := E) J) (hc₂ : c₂.IsSmooth (E := E) J) {r : ℝ} (hr : 0 < r)
    (h : c₁.size = (c₂.rescale hr).size) (y : S) (z : ℝ × F) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁.neck (c₂.rescale hr) h) (c₁.slice y)
        (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c₁.param (c₁.size / 2, y) z) =
      mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c₂.param (c₂.size / 2, y) (-(r⁻¹ * z.1), z.2) := by
  have q₁ : (c₁.size / 2, y) ∈ c₁.strip := ⟨half_pos c₁.size_pos, half_lt_self c₁.size_pos⟩
  have q₂ : (c₂.size / 2, y) ∈ c₂.strip := ⟨half_pos c₂.size_pos, half_lt_self c₂.size_pos⟩
  have hz : c₁.size = r * c₂.size := h
  let f : ℝ × S → ℝ × S := fun q ↦ (r⁻¹ * (c₁.size - q.1), q.2)
  have hf : f (c₁.size / 2, y) = (c₂.size / 2, y) := by
    refine Prod.ext ?_ rfl
    change r⁻¹ * (c₁.size - c₁.size / 2) = c₂.size / 2
    rw [hz]
    field_simp
    ring
  have h1 : c₁.neck (c₂.rescale hr) h ∘ c₁.param =ᶠ[𝓝 (c₁.size / 2, y)] c₂.param ∘ f := by
    filter_upwards [c₁.isOpen_strip.mem_nhds q₁] with q hq
    exact c₁.neck_param (c₂.rescale hr) h q.2 hq.1 hq.2
  have hn : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁.neck (c₂.rescale hr) h)
      (c₁.param (c₁.size / 2, y)) :=
    ((hc₁.neck (hc₂.rescale hr) h).contMDiffAt
      (c₁.isOpen_collarSet.mem_nhds (c₁.slice_mem y))).mdifferentiableAt (by simp)
  have ha : HasDerivAt (fun t : ℝ ↦ r⁻¹ * (c₁.size - t)) (-r⁻¹) (c₁.size / 2) := by
    simpa using ((hasDerivAt_id (c₁.size / 2)).const_sub c₁.size).const_mul r⁻¹
  have hf₁ : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun q : ℝ × S ↦ r⁻¹ * (c₁.size - q.1)) (c₁.size / 2, y) :=
    MDifferentiableAt.comp (c₁.size / 2, y) (g := fun t : ℝ ↦ r⁻¹ * (c₁.size - t))
      (f := (Prod.fst : ℝ × S → ℝ)) ha.differentiableAt.mdifferentiableAt mdifferentiableAt_fst
  have hf₂ : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) f (c₁.size / 2, y) :=
    hf₁.prodMk mdifferentiableAt_snd
  have hf₃ : (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) f (c₁.size / 2, y) z : ℝ × F) =
      (-(r⁻¹ * z.1), z.2) := by
    have h2 : mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun q : ℝ × S ↦ r⁻¹ * (c₁.size - q.1))
        (c₁.size / 2, y) z = -(r⁻¹ * z.1) := by
      have h3 := mfderiv_comp (c₁.size / 2, y) (g := fun t : ℝ ↦ r⁻¹ * (c₁.size - t))
        (f := (Prod.fst : ℝ × S → ℝ)) (I := 𝓘(ℝ, ℝ).prod J) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
        ha.differentiableAt.mdifferentiableAt mdifferentiableAt_fst
      refine (DFunLike.congr_fun h3 z).trans ?_
      rw [mfderiv_fst, mfderiv_eq_fderiv]
      change fderiv ℝ (fun t : ℝ ↦ r⁻¹ * (c₁.size - t)) (c₁.size / 2) z.1 = _
      rw [ha.hasFDerivAt.fderiv]
      simp [mul_comm]
    rw [mfderiv_prodMk hf₁ mdifferentiableAt_snd, mfderiv_snd]
    exact Prod.ext h2 rfl
  have h4 := mfderiv_comp (c₁.size / 2, y) hn (hc₁.mdifferentiableAt_param q₁)
  have h5 := mfderiv_comp (c₁.size / 2, y) (g := c₂.param) (hf ▸ hc₂.mdifferentiableAt_param q₂) hf₂
  have h6 := h4.symm.trans (h1.mfderiv_eq.trans h5)
  refine (DFunLike.congr_fun h6 z).trans ?_
  change (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c₂.param (f (c₁.size / 2, y))
    (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) f (c₁.size / 2, y) z : ℝ × F) : E) = _
  rw [hf₃, hf]

omit [T2Space X₁] [T2Space X₂] in
/-- **The union of two manifolds along framed collars has a framing.** Let `X₁` and `X₂` have
framings that agree on open collars over `S`. The closed manifold `Y = X₁ ∪ X₂`, glued along the
collars by a decreasing linear map in the first coordinate, is stably parallelizable. -/
theorem hasFraming_of_framingsAgree [Nonempty S] [Nontrivial V] {Y : Type} [TopologicalSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [T2Space Y] {c₁ : OpenCollar X₁ S}
    {c₂ : OpenCollar X₂ S} (hc₁ : c₁.IsSmooth (E := E) J) (hc₂ : c₂.IsSmooth (E := E) J)
    {θ₁ : ∀ x : X₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    {θ₂ : ∀ x : X₂, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (h₁ : IsFraming θ₁) (h₂ : IsFraming θ₂)
    (ha : OpenCollar.FramingsAgree J c₁ θ₁ c₂ θ₂) {r : ℝ} (hr : 0 < r)
    (h : c₁.size = (c₂.rescale hr).size) {s₁ : X₁ → Y} {s₂ : X₂ → Y}
    (o₁ : IsOpenEmbedding s₁) (o₂ : IsOpenEmbedding s₂)
    (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁) (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂)
    (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂)
    (hs : ∀ x y, s₁ x = s₂ y ↔ x ∈ c₁.collarSet ∧ c₁.neck (c₂.rescale hr) h x = y) :
    HasFraming 𝓘(ℝ, E) Y V W := by
  obtain ⟨y₀⟩ := ‹Nonempty S›
  have : Nonempty X₁ := ⟨c₁.slice y₀⟩
  have : Nonempty X₂ := ⟨c₂.slice y₀⟩
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V)
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one ℝ hv₁
  obtain ⟨g, hg, hg₁, hg₀⟩ := exists_fold_homotopy hc₁ hc₂ h₁ h₂ ha (inv_pos.2 hr) l hl
  have h₂' := isFraming_comp_right h₂ (bijective_foldReflection l hl)
  have hF := OpenCollar.hasFraming_gluing (h := h) o₁ o₂ d₁ d₂ hc hs h₁ h₂'
    (ρ := fun _ ↦ 1) continuous_const (fun _ ↦ le_rfl)
    (g := fun s y ↦ g (s, y)) (a := .refl ℝ W)
    (hg.comp (by fun_prop :
      Continuous fun p : ℝ × {y : S // (0 : ℝ) < 1} ↦ (p.1, (p.2 : S))))
    (fun y ↦ hg₁ y) ?_ ⊤ fun z _ y hy ↦ absurd hy (by norm_num)
  · refine hF.of_isLocalDiffeomorph
      (f := fun y : Y ↦ (⟨y, trivial⟩ : (⊤ : TopologicalSpace.Opens Y))) fun y ↦ ?_
    exact .of_comp_left (f := (Subtype.val : (⊤ : TopologicalSpace.Opens Y) → Y))
      ((Diffeomorph.refl 𝓘(ℝ, E) Y ∞).isLocalDiffeomorph y) (isLocalDiffeomorph_subtype_val _)
      (Continuous.subtype_mk continuous_id _).continuousAt
  · rintro ⟨y, -⟩ u v
    have q₁ : (c₁.size / 2, y) ∈ c₁.strip := ⟨half_pos c₁.size_pos, half_lt_self c₁.size_pos⟩
    obtain ⟨z, rfl⟩ := (hc₁.bijective_mfderiv_param q₁).2 u
    refine (hg₀ y (z, v)).trans ?_
    have h3 := mfderiv_neck_rescale hc₁ hc₂ hr h y z
    have h4 : c₁.neck (c₂.rescale hr) h (c₁.slice y) = c₂.param (c₂.size / 2, y) :=
      (c₁.neck_slice _ h y).trans (DFunLike.congr_fun (c₂.slice_rescale hr) y)
    have h5 : ∀ (x x' : X₂) (ξ ξ' : E), x' = x → ξ' = ξ →
        θ₂ x (ξ, foldReflection l v₁ v) = θ₂ x' (ξ', foldReflection l v₁ v) := by
      rintro x _ ξ _ rfl rfl
      rfl
    exact h5 _ _ _ _ h4 h3

/-- **The index is determined by the framed collar.** Let `X₁` and `X₂` be manifolds of dimension
`2k`, `k` even, with open collars over a closed manifold `S` with `Hᵏ⁻¹(S; ℝ) = Hᵏ(S; ℝ) = 0`, and
let `X₁` and `X₂` have stable framings that agree on the collars. Functionals on
`H²ᵏ(Xⱼ, {fⱼ < εⱼ}; ℝ)` with the same boundary value on `S` give the same index. -/
theorem pairIndex_eq_of_framingsAgree [Nonempty S] [Nontrivial V] {c₁ : OpenCollar X₁ S}
    {c₂ : OpenCollar X₂ S} (hc₁ : c₁.IsSmooth (E := E) J) (hc₂ : c₂.IsSmooth (E := E) J)
    {θ₁ : ∀ x : X₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    {θ₂ : ∀ x : X₂, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (h₁ : IsFraming θ₁) (h₂ : IsFraming θ₂)
    (ha : OpenCollar.FramingsAgree J c₁ θ₁ c₂ θ₂) {i k n : ℕ} (hE : finrank ℝ E = n + 1)
    (hi : i + 1 = k) (hk : k + k = n + 1) (he : Even k) (S₁ : Subsingleton (AbsH ℝ S i))
    (S₂ : Subsingleton (AbsH ℝ S k)) {ν₁ : PairH ℝ X₁ c₁.collarSet (n + 1) →ₗ[ℝ] ℝ}
    {ν₂ : PairH ℝ X₂ c₂.collarSet (n + 1) →ₗ[ℝ] ℝ} {v : (Sing (TopCat.of S) n → ℝ) → ℝ}
    (hν₁ : HasBoundaryValue ν₁ c₁.slice v) (hν₂ : HasBoundaryValue ν₂ c₂.slice v) :
    pairIndex c₁.collarSet hk ν₁ = pairIndex c₂.collarSet hk ν₂ := by
  have : LocallyCompactSpace X₁ := ChartedSpace.locallyCompactSpace E X₁
  have : LocallyCompactSpace X₂ := ChartedSpace.locallyCompactSpace E X₂
  -- a collar of `X₂` of the length of the collar of `X₁`
  have hr : 0 < c₁.size / c₂.size := div_pos c₁.size_pos c₂.size_pos
  have h : c₁.size = (c₂.rescale hr).size := (div_mul_cancel₀ _ c₂.size_pos.ne').symm
  obtain ⟨ν₃, hν₃, hi₃⟩ : ∃ ν₃ : PairH ℝ X₂ (c₂.rescale hr).collarSet (n + 1) →ₗ[ℝ] ℝ,
      HasBoundaryValue ν₃ (c₂.rescale hr).slice v ∧
      pairIndex (c₂.rescale hr).collarSet hk ν₃ = pairIndex c₂.collarSet hk ν₂ := by
    rw [c₂.slice_rescale hr, c₂.collarSet_rescale hr]
    exact ⟨ν₂, hν₂, rfl⟩
  obtain ⟨Y, tY, s₁, s₂, hT, hC, o₁, o₂, hc, hs⟩ := c₁.exists_gluing_top (c₂.rescale hr) h
  obtain ⟨cY, mY, d₁, d₂⟩ := exists_chartedSpace_of_openCover (c₁.neck (c₂.rescale hr) h)
    (hc₁.neck (hc₂.rescale hr) h) (by
      rw [OpenCollar.neck_symm]
      exact (hc₂.rescale hr).neck hc₁ h.symm) o₁ o₂ hc hs
  have hF := hasFraming_of_framingsAgree hc₁ hc₂ h₁ h₂ ha hr h o₁ o₂ d₁ d₂ hc hs
  have : FiniteDimensional ℝ (AbsH ℝ Y k) := finiteDimensional_absH ℝ Y E k
  obtain ⟨μ, hμ⟩ := OpenCollar.exists_cupIndex_eq_add o₁ o₂ hc hs hi hk S₁ S₂ hν₁ hν₃.neg
    fun φ _ ↦ add_neg_cancel _
  rw [cupIndex_eq_zero_of_framing hE he (by omega) hk hF μ, pairIndex_neg, hi₃] at hμ
  linarith

end TopComb.FramedSurgery
