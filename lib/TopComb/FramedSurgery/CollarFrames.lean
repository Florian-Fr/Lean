module

public import TopComb.CircleBoundaryIndex.FramedGluing
public import TopComb.CircleBoundaryIndex.LinearFamilies

@[expose] public section

/-!
# Framings in the coordinates of a collar

A framing `θ` of a manifold `X` with a smooth open collar `(t, y) ↦ c(t, y)` over `S` gives the
isomorphisms `θ ∘ (dc ⊕ 1) : T_{(t, y)}(ℝ × S) ⊕ V → W`.

* `TopComb.OpenCollar.frame`: these isomorphisms;
* `TopComb.OpenCollar.continuous_frame_symm_comp`: for two collars, the comparison of the
  isomorphisms along paths in the collars is continuous;
* `TopComb.OpenCollar.FramingsAgree`: two framings that are equal on collars;
* `TopComb.OpenCollar.rescale`: a collar with another length and the same open subset.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Bundle

open scoped ContDiff Manifold

namespace TopComb

section Tangent

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J 1 S]

/-- The tangent vector `(τ, η)` of `ℝ × S` at `(t, y)` depends continuously on `(t, τ)` and on the
tangent vector `η` of `S` at `y`. -/
theorem continuous_pairTangent : Continuous fun p : (ℝ × ℝ) × TangentBundle J S ↦
    (⟨(p.1.1, p.2.proj), (p.1.2, p.2.2)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × S)) := by
  have h1 : Continuous fun q : ℝ × ℝ ↦ (⟨q.1, q.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous
  exact (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := J)
    (M' := S)).continuous.comp (h1.prodMap continuous_id)

/-- The vector part of a tangent vector of `ℝ`. -/
theorem continuous_realTangent : Continuous fun e : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ (e.2 : ℝ) :=
  continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous

end Tangent

namespace OpenCollar

variable {E F H S X V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The open subset `(0, ε) × S` of `ℝ × S`. -/
def strip (c : OpenCollar X S) : Set (ℝ × S) := {q | 0 < q.1 ∧ q.1 < c.size}

theorem isOpen_strip (c : OpenCollar X S) : IsOpen c.strip :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)

theorem param_strip_mem (c : OpenCollar X S) {q : ℝ × S} (hq : q ∈ c.strip) :
    c.param q ∈ c.collarSet := c.param_mem q.2 hq.1 hq.2

section Derivatives

variable {c : OpenCollar X S} (hc : c.IsSmooth (E := E) J)

include hc

theorem IsSmooth.mdifferentiableAt_param {q : ℝ × S} (hq : q ∈ c.strip) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c.param q :=
  (hc.param.contMDiffAt (c.isOpen_strip.mem_nhds hq)).mdifferentiableAt (by simp)

theorem IsSmooth.mdifferentiableAt_dist {x : X} (hx : x ∈ c.collarSet) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) c.dist x :=
  (hc.dist.contMDiffAt (c.isOpen_collarSet.mem_nhds hx)).mdifferentiableAt (by simp)

theorem IsSmooth.mdifferentiableAt_proj {x : X} (hx : x ∈ c.collarSet) :
    MDifferentiableAt 𝓘(ℝ, E) J c.proj x :=
  (hc.proj.contMDiffAt (c.isOpen_collarSet.mem_nhds hx)).mdifferentiableAt (by simp)

theorem IsSmooth.mfderiv_dist_param {q : ℝ × S} (hq : q ∈ c.strip) (z : ℝ × F) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) c.dist (c.param q)
      (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c.param q z) : ℝ) = z.1 := by
  have h1 : c.dist ∘ c.param =ᶠ[𝓝 q] Prod.fst := by
    filter_upwards [c.isOpen_strip.mem_nhds hq] with p hp
    exact c.dist_param p.1 p.2 hp.1 hp.2
  have h2 := mfderiv_comp q (hc.mdifferentiableAt_dist (c.param_strip_mem hq))
    (hc.mdifferentiableAt_param hq)
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (c.dist ∘ c.param) q z = z.1 := by
    rw [h1.mfderiv_eq, mfderiv_fst]
    rfl
  rw [h2] at h3
  exact h3

theorem IsSmooth.mfderiv_proj_param {q : ℝ × S} (hq : q ∈ c.strip) (z : ℝ × F) :
    (mfderiv 𝓘(ℝ, E) J c.proj (c.param q)
      (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c.param q z) : F) = z.2 := by
  have h1 : c.proj ∘ c.param =ᶠ[𝓝 q] Prod.snd := by
    filter_upwards [c.isOpen_strip.mem_nhds hq] with p hp
    exact c.proj_param p.1 p.2 hp.1 hp.2
  have h2 := mfderiv_comp q (hc.mdifferentiableAt_proj (c.param_strip_mem hq))
    (hc.mdifferentiableAt_param hq)
  have h3 : (mfderiv (𝓘(ℝ, ℝ).prod J) J (c.proj ∘ c.param) q z : F) = z.2 := by
    rw [h1.mfderiv_eq, mfderiv_snd]
    rfl
  rw [h2] at h3
  exact h3

theorem IsSmooth.mfderiv_param_dist {x : X} (hx : x ∈ c.collarSet) (ξ : E) :
    (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c.param (c.dist x, c.proj x)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) c.dist x ξ : ℝ), (mfderiv 𝓘(ℝ, E) J c.proj x ξ : F)) : E) =
      ξ := by
  have hq : (c.dist x, c.proj x) ∈ c.strip := ⟨c.dist_pos x, hx⟩
  have h1 : c.param ∘ (fun x ↦ (c.dist x, c.proj x)) =ᶠ[𝓝 x] id := by
    filter_upwards [c.isOpen_collarSet.mem_nhds hx] with p hp
    exact c.param_dist p hp
  have h2 := mfderiv_comp x (hc.mdifferentiableAt_param hq)
    ((hc.mdifferentiableAt_dist hx).prodMk (hc.mdifferentiableAt_proj hx))
  have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c.param ∘ (fun x ↦ (c.dist x, c.proj x))) x ξ = ξ := by
    rw [h1.mfderiv_eq, mfderiv_id]
    rfl
  rw [h2, mfderiv_prodMk (hc.mdifferentiableAt_dist hx) (hc.mdifferentiableAt_proj hx)] at h3
  exact h3

theorem IsSmooth.bijective_mfderiv_param {q : ℝ × S} (hq : q ∈ c.strip) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c.param q) := by
  constructor
  · intro z z' h
    refine Prod.ext ?_ ?_
    · exact (hc.mfderiv_dist_param hq z).symm.trans ((congrArg _ h).trans
        (hc.mfderiv_dist_param hq z'))
    · exact (hc.mfderiv_proj_param hq z).symm.trans ((congrArg _ h).trans
        (hc.mfderiv_proj_param hq z'))
  · intro ξ
    have h1 := hc.mfderiv_param_dist (c.param_strip_mem hq) ξ
    rw [c.dist_param q.1 q.2 hq.1 hq.2, c.proj_param q.1 q.2 hq.1 hq.2] at h1
    exact ⟨_, h1⟩

end Derivatives

variable (J) in
/-- **A framing in the coordinates of a collar**: the homomorphism
`θ ∘ (dc ⊕ 1) : T_{(t, y)}(ℝ × S) ⊕ V → W`. -/
def frame (c : OpenCollar X S) (θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W) (q : ℝ × S) :
    (ℝ × F) × V →ₗ[ℝ] W :=
  θ (c.param q) ∘ₗ LinearMap.prodMap
    (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c.param q).toLinearMap .id

theorem frame_apply (c : OpenCollar X S) (θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W)
    (q : ℝ × S) (z : ℝ × F) (v : V) : c.frame J θ q (z, v) =
      θ (c.param q) (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c.param q z, v) := rfl

theorem bijective_frame {c : OpenCollar X S} (hc : c.IsSmooth (E := E) J)
    {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (h : ∀ x, Bijective (θ x)) {q : ℝ × S}
    (hq : q ∈ c.strip) : Bijective (c.frame J θ q) :=
  (h _).comp ((hc.bijective_mfderiv_param hq).prodMap bijective_id)

variable (J) in
/-- **Framings that agree on collars.** The framings `θ₁` of `X₁` and `θ₂` of `X₂` are equal at the
points `(t, y)`, `0 < t < ε`, of open collars over `S`, for some `ε > 0`. -/
def FramingsAgree {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [ChartedSpace E X₁]
    [ChartedSpace E X₂] (c₁ : OpenCollar X₁ S)
    (θ₁ : ∀ x : X₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W) (c₂ : OpenCollar X₂ S)
    (θ₂ : ∀ x : X₂, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W) : Prop :=
  ∃ ε, 0 < ε ∧ ε ≤ c₁.size ∧ ε ≤ c₂.size ∧
    ∀ t y, 0 < t → t < ε → c₁.frame J θ₁ (t, y) = c₂.frame J θ₂ (t, y)

section Agree

variable {X₁ X₂ X₃ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
  [ChartedSpace E X₁] [ChartedSpace E X₂] [ChartedSpace E X₃] {c₁ : OpenCollar X₁ S}
  {c₂ : OpenCollar X₂ S} {c₃ : OpenCollar X₃ S}
  {θ₁ : ∀ x : X₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
  {θ₂ : ∀ x : X₂, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
  {θ₃ : ∀ x : X₃, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}

theorem FramingsAgree.refl (c₁ : OpenCollar X₁ S)
    (θ₁ : ∀ x : X₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W) : FramingsAgree J c₁ θ₁ c₁ θ₁ :=
  ⟨c₁.size, c₁.size_pos, le_rfl, le_rfl, fun _ _ _ _ ↦ rfl⟩

theorem FramingsAgree.symm (h : FramingsAgree J c₁ θ₁ c₂ θ₂) : FramingsAgree J c₂ θ₂ c₁ θ₁ := by
  obtain ⟨ε, h0, h1, h2, h3⟩ := h
  exact ⟨ε, h0, h2, h1, fun t y h h' ↦ (h3 t y h h').symm⟩

theorem FramingsAgree.trans (h : FramingsAgree J c₁ θ₁ c₂ θ₂) (h' : FramingsAgree J c₂ θ₂ c₃ θ₃) :
    FramingsAgree J c₁ θ₁ c₃ θ₃ := by
  obtain ⟨ε, h0, h1, h2, h3⟩ := h
  obtain ⟨ε', h0', h1', h2', h3'⟩ := h'
  exact ⟨min ε ε', lt_min h0 h0', (min_le_left _ _).trans h1, (min_le_right _ _).trans h2',
    fun t y h h' ↦ (h3 t y h (h'.trans_le (min_le_left _ _))).trans
      (h3' t y h (h'.trans_le (min_le_right _ _)))⟩

end Agree

section Comparison

variable [IsManifold J ∞ S] {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace E X₁] [ChartedSpace E X₂] [IsManifold 𝓘(ℝ, E) ∞ X₁] [IsManifold 𝓘(ℝ, E) ∞ X₂]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {c₁ : OpenCollar X₁ S} {c₂ : OpenCollar X₂ S}
  {θ₁ : ∀ x : X₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
  {θ₂ : ∀ x : X₂, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}

/-- **The comparison of two framings along collars is continuous.** Let `t₁(p)` and `t₂(p)` be
points of the intervals of the two collars and let `D_p` be a continuous family of linear maps of
`ℝ ⊕ V`. If `(τ, η, v)` is the vector that the first framing sends to `w` at `(t₁(p), y(p))`, then
the image of `(D_p(τ, v), η)` under the second framing at `(t₂(p), y(p))` is continuous in
`(p, w)`. -/
theorem continuous_frame_symm_comp {P : Type} [TopologicalSpace P] (hc₁ : c₁.IsSmooth (E := E) J)
    (hc₂ : c₂.IsSmooth (E := E) J) (h₁ : IsFraming θ₁) (h₂ : IsFraming θ₂) {t₁ t₂ : P → ℝ}
    {y : P → S} (ht₁ : Continuous t₁) (ht₂ : Continuous t₂) (hy : Continuous y)
    (s₁ : ∀ p, (t₁ p, y p) ∈ c₁.strip) (s₂ : ∀ p, (t₂ p, y p) ∈ c₂.strip)
    {D : P → ℝ × V → ℝ × V} (hD : Continuous fun q : P × (ℝ × V) ↦ D q.1 q.2) :
    Continuous fun q : P × W ↦
      let z := (LinearEquiv.ofBijective _ (bijective_frame hc₁ h₁.1 (s₁ q.1))).symm q.2
      let a := D q.1 (z.1.1, z.2)
      c₂.frame J θ₂ (t₂ q.1, y q.1) ((a.1, z.1.2), a.2) := by
  have : IsManifold 𝓘(ℝ, E) 1 X₁ := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 X₂ := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 S := .of_le (n := ∞) (by simp)
  let x : P × W → X₁ := fun q ↦ c₁.param (t₁ q.1, y q.1)
  have hx : Continuous x := c₁.continuousOn_param.comp_continuous (by fun_prop) fun q ↦ s₁ q.1
  have hxm : ∀ q, x q ∈ c₁.collarSet := fun q ↦ c₁.param_strip_mem (s₁ q.1)
  let β : P × W → E × V := fun q ↦ (LinearEquiv.ofBijective (θ₁ (x q)) (h₁.1 (x q))).symm q.2
  have hβ : Continuous fun q ↦ ((⟨x q, (β q).1⟩ : TangentBundle 𝓘(ℝ, E) X₁), (β q).2) :=
    h₁.continuous_symm.comp (hx.prodMk continuous_snd)
  have hβ₁ : Continuous fun q ↦ (⟨x q, (β q).1⟩ : TangentBundle 𝓘(ℝ, E) X₁) := hβ.fst
  have hβ₂ : Continuous fun q ↦ (β q).2 := hβ.snd
  -- the components of the tangent vector in the coordinates of the first collar
  let τ : P × W → ℝ := fun q ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) c₁.dist (x q) (β q).1
  let η : P × W → F := fun q ↦ mfderiv 𝓘(ℝ, E) J c₁.proj (x q) (β q).1
  have tan : ∀ {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
      {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
      (f : X₁ → N), ContMDiffOn 𝓘(ℝ, E) I' ∞ f c₁.collarSet → Continuous fun q ↦
        (⟨f (x q), mfderiv 𝓘(ℝ, E) I' f (x q) (β q).1⟩ : TangentBundle I' N) := by
    intro E' H' N _ _ _ I' _ _ _ f hf
    have h1 := (hf.continuousOn_tangentMapWithin (by simp)
      c₁.isOpen_collarSet.uniqueMDiffOn).comp_continuous hβ₁ fun q ↦ hxm q
    refine h1.congr fun q ↦ ?_
    exact tangentMapWithin_eq_tangentMap
      (p := (⟨x q, (β q).1⟩ : TangentBundle 𝓘(ℝ, E) X₁))
      (c₁.isOpen_collarSet.uniqueMDiffWithinAt (hxm q))
      ((hf.contMDiffAt (c₁.isOpen_collarSet.mem_nhds (hxm q))).mdifferentiableAt (by simp))
  have hτ : Continuous τ := continuous_realTangent.comp (tan c₁.dist hc₁.dist)
  have hη : Continuous fun q ↦ (⟨c₁.proj (x q), η q⟩ : TangentBundle J S) := tan c₁.proj hc₁.proj
  have hpy : ∀ q, c₁.proj (x q) = y q.1 := fun q ↦ c₁.proj_param _ _ (s₁ q.1).1 (s₁ q.1).2
  have hz : ∀ q, (LinearEquiv.ofBijective _ (bijective_frame hc₁ h₁.1 (s₁ q.1))).symm q.2 =
      ((τ q, η q), (β q).2) := fun q ↦ by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    have h1 := hc₁.mfderiv_param_dist (hxm q) (β q).1
    rw [hpy q, show c₁.dist (x q) = t₁ q.1 from c₁.dist_param _ _ (s₁ q.1).1 (s₁ q.1).2] at h1
    refine ((LinearEquiv.ofBijective (θ₁ (x q)) (h₁.1 (x q))).apply_symm_apply q.2).symm.trans ?_
    change θ₁ (x q) (β q) = θ₁ (x q) (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c₁.param
      (t₁ q.1, y q.1) (τ q, η q), (β q).2)
    exact congrArg (θ₁ (x q)) (Prod.ext h1.symm rfl)
  let a : P × W → ℝ × V := fun q ↦ D q.1 (τ q, (β q).2)
  have ha : Continuous a := hD.comp (continuous_fst.prodMk (hτ.prodMk hβ₂))
  have h3 : Continuous fun q : P × W ↦ (⟨(t₂ q.1, c₁.proj (x q)), ((a q).1, η q)⟩ :
      TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × S)) :=
    continuous_pairTangent.comp (((ht₂.comp continuous_fst).prodMk ha.fst).prodMk hη)
  have h4 : ∀ q, (t₂ q.1, c₁.proj (x q)) ∈ c₂.strip := fun q ↦ (hpy q).symm ▸ s₂ q.1
  have h5 := (hc₂.param.continuousOn_tangentMapWithin (by simp)
    c₂.isOpen_strip.uniqueMDiffOn).comp_continuous h3 h4
  have h6 := h₂.2.comp (h5.prodMk ha.snd)
  refine h6.congr fun q ↦ ?_
  have h7 : tangentMapWithin (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c₂.param c₂.strip
      ⟨(t₂ q.1, c₁.proj (x q)), ((a q).1, η q)⟩ = tangentMap (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c₂.param
      ⟨(t₂ q.1, c₁.proj (x q)), ((a q).1, η q)⟩ :=
    tangentMapWithin_eq_tangentMap (c₂.isOpen_strip.uniqueMDiffWithinAt (h4 q))
      (hc₂.mdifferentiableAt_param (h4 q))
  have h8 : ∀ y', y' = y q.1 → c₂.frame J θ₂ (t₂ q.1, y') (((a q).1, η q), (a q).2) =
      c₂.frame J θ₂ (t₂ q.1, y q.1) (((a q).1, η q), (a q).2) := by
    rintro _ rfl
    rfl
  simp only [hz q]
  refine Eq.trans ?_ (h8 _ (hpy q))
  exact congrArg (fun e : TangentBundle 𝓘(ℝ, E) X₂ ↦ θ₂ e.proj (e.2, (a q).2)) h7

/-- The automorphism `(τ, η, v) ↦ (D(τ, v), η)` of `ℝ ⊕ F ⊕ V` for an automorphism `D` of
`ℝ ⊕ V`. -/
def spread (D : (ℝ × V) ≃ₗ[ℝ] ℝ × V) : ((ℝ × F) × V) ≃ₗ[ℝ] (ℝ × F) × V where
  toFun z := (((D (z.1.1, z.2)).1, z.1.2), (D (z.1.1, z.2)).2)
  invFun z := (((D.symm (z.1.1, z.2)).1, z.1.2), (D.symm (z.1.1, z.2)).2)
  map_add' z z' := by
    have h1 := D.map_add (z.1.1, z.2) (z'.1.1, z'.2)
    exact Prod.ext (Prod.ext (congrArg (fun q : ℝ × V ↦ q.1) h1) rfl)
        (congrArg (fun q : ℝ × V ↦ q.2) h1)
  map_smul' a z := by
    have h1 := D.map_smul a (z.1.1, z.2)
    exact Prod.ext (Prod.ext (congrArg (fun q : ℝ × V ↦ q.1) h1) rfl)
        (congrArg (fun q : ℝ × V ↦ q.2) h1)
  left_inv z := by
    have h1 := D.symm_apply_apply (z.1.1, z.2)
    exact Prod.ext (Prod.ext (congrArg (fun q : ℝ × V ↦ q.1) h1) rfl)
        (congrArg (fun q : ℝ × V ↦ q.2) h1)
  right_inv z := by
    have h1 := D.apply_symm_apply (z.1.1, z.2)
    exact Prod.ext (Prod.ext (congrArg (fun q : ℝ × V ↦ q.1) h1) rfl)
        (congrArg (fun q : ℝ × V ↦ q.2) h1)

/-- **The comparison isomorphisms of two framings along collars** form a continuous family. -/
theorem exists_comparison_frame {P : Type} [TopologicalSpace P] (hc₁ : c₁.IsSmooth (E := E) J)
    (hc₂ : c₂.IsSmooth (E := E) J) (h₁ : IsFraming θ₁) (h₂ : IsFraming θ₂) {t₁ t₂ : P → ℝ}
    {y : P → S} (ht₁ : Continuous t₁) (ht₂ : Continuous t₂) (hy : Continuous y)
    (s₁ : ∀ p, (t₁ p, y p) ∈ c₁.strip) (s₂ : ∀ p, (t₂ p, y p) ∈ c₂.strip)
    {D : P → (ℝ × V) ≃ₗ[ℝ] ℝ × V} (hD : IsContinuousFamily D) :
    ∃ g : P → W ≃ₗ[ℝ] W, IsContinuousFamily g ∧ ∀ p (z : (ℝ × F) × V),
      g p (c₁.frame J θ₁ (t₁ p, y p) z) = c₂.frame J θ₂ (t₂ p, y p) (spread (D p) z) :=
  ⟨fun p ↦ ((LinearEquiv.ofBijective _ (bijective_frame hc₁ h₁.1 (s₁ p))).symm.trans
    (spread (D p))).trans (.ofBijective _ (bijective_frame hc₂ h₂.1 (s₂ p))),
    continuous_frame_symm_comp hc₁ hc₂ h₁ h₂ ht₁ ht₂ hy s₁ s₂ (D := fun p ↦ D p) hD, fun p z ↦
    congrArg (fun z ↦ c₂.frame J θ₂ (t₂ p, y p) (spread (D p) z)) ((LinearEquiv.ofBijective _
      (bijective_frame hc₁ h₁.1 (s₁ p))).symm_apply_apply z)⟩

end Comparison

section Rescale

/-- **A collar with another length**: the points `(t, y)` of the collar `c` are the points
`(λ t, y)`. -/
def rescale (c : OpenCollar X S) {r : ℝ} (hr : 0 < r) : OpenCollar X S where
  dist x := r * c.dist x
  proj := c.proj
  size := r * c.size
  param q := c.param (r⁻¹ * q.1, q.2)
  continuous_dist := continuous_const.mul c.continuous_dist
  dist_pos x := mul_pos hr (c.dist_pos x)
  size_pos := mul_pos hr c.size_pos
  continuousOn_proj := c.continuousOn_proj.mono fun _ hx ↦ lt_of_mul_lt_mul_left hx hr.le
  continuousOn_param := c.continuousOn_param.comp (by fun_prop) fun q hq ↦
    ⟨mul_pos (inv_pos.2 hr) hq.1, (inv_mul_lt_iff₀ hr).2 hq.2⟩
  dist_param t y h h' := by
    rw [c.dist_param _ y (mul_pos (inv_pos.2 hr) h) ((inv_mul_lt_iff₀ hr).2 h'),
      mul_inv_cancel_left₀ hr.ne']
  proj_param t y h h' :=
    c.proj_param _ y (mul_pos (inv_pos.2 hr) h) ((inv_mul_lt_iff₀ hr).2 h')
  param_dist x hx := by
    change c.param (r⁻¹ * (r * c.dist x), _) = x
    rw [inv_mul_cancel_left₀ hr.ne']
    exact c.param_dist x (lt_of_mul_lt_mul_left hx hr.le)
  isCompact δ hδ := by
    refine (congrArg IsCompact (Set.ext fun x ↦ ?_)).mpr (c.isCompact _ (div_pos hδ hr))
    exact (div_le_iff₀' hr).symm

theorem collarSet_rescale (c : OpenCollar X S) {r : ℝ} (hr : 0 < r) :
    (c.rescale hr).collarSet = c.collarSet :=
  Set.ext fun _ ↦ mul_lt_mul_iff_right₀ hr

theorem slice_rescale (c : OpenCollar X S) {r : ℝ} (hr : 0 < r) :
    (c.rescale hr).slice = c.slice := by
  refine ContinuousMap.ext fun y ↦ congrArg c.param (Prod.ext ?_ rfl)
  change r⁻¹ * (r * c.size / 2) = c.size / 2
  field_simp

theorem IsSmooth.rescale {c : OpenCollar X S} (hc : c.IsSmooth (E := E) J) {r : ℝ} (hr : 0 < r) :
    (c.rescale hr).IsSmooth (E := E) J where
  dist := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ ↦ r * t := contDiff_const.mul contDiff_id
    exact h1.contMDiff.comp_contMDiffOn (hc.dist.mono (c.collarSet_rescale hr).subset)
  proj := hc.proj.mono (c.collarSet_rescale hr).subset
  param := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ ↦ r⁻¹ * t := contDiff_const.mul contDiff_id
    exact hc.param.comp ((h1.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun q hq ↦ ⟨mul_pos (inv_pos.2 hr) hq.1, (inv_mul_lt_iff₀ hr).2 hq.2⟩

end Rescale

end OpenCollar

end TopComb
