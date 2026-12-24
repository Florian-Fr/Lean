module

public import TopComb.KTheory.FixedPointRepresentationExamples.StableFramings
public import TauCeti.Geometry.Manifold.ConnectedSum.Smooth
public import Mathlib.Geometry.Euclidean.Inversion.Calculus

@[expose] public section

/-!
# The tangent bundle of a connected sum

The connected sum `M # N` along two balls `e₁ : E → M` and `e₂ : E → N` glues `e₁ v` to
`e₂ (v / |v|²)`, `v ≠ 0`. If the tangent bundles of `M` and `N` are stably trivial, then so is the
tangent bundle of `M # N`.

The two balls meet in the unit sphere of `E`, on which the gluing map is the identity and has the
derivative `R_v = 1 - 2 v vᵀ` at `v`. A framing of `T M ⊕ V` can be changed to one which is a given
family of matrices `B_v` over the closed unit ball. For `N` this is `B_v = 1`. For `M` it is the
reflection of `E ⊕ ℝ ⊕ K` in the vector `(v, √(1 - |v|²), 0)`, which is `R_v ⊕ 1` if `|v| = 1`.

* `TopComb.HasFraming.exists_eq_on_ball`: the change of a framing over a ball;
* `TopComb.hasFraming_connectedSum`: the framing of the connected sum;
* `TopComb.isStablyTrivial_tangentBundleOf_connectedSum`: stable triviality for connected sums.
-/

noncomputable section

open Bundle Set Topology Function Module EuclideanGeometry
open scoped Manifold ContDiff InnerProductSpace

namespace TopComb

/-! ### Two maps -/

section Maps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `E → E` which is the identity on the closed unit ball and zero outside of the ball of
radius `2`. -/
def ballCutoff (v : E) : E := max 0 (min 1 (2 - ‖v‖)) • v

theorem continuous_ballCutoff : Continuous (ballCutoff : E → E) := by
  unfold ballCutoff
  fun_prop

theorem ballCutoff_of_norm_le {v : E} (hv : ‖v‖ ≤ 1) : ballCutoff v = v := by
  rw [ballCutoff, min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]

theorem ballCutoff_of_two_le {v : E} (hv : 2 ≤ ‖v‖) : ballCutoff v = 0 := by
  rw [ballCutoff, max_eq_left ((min_le_right _ _).trans (by linarith)), zero_smul]

/-- For an open embedding `e : E → M` into a Hausdorff space, the map `M → E` which is
`ballCutoff ∘ e⁻¹` on the image of `e` and zero elsewhere. -/
theorem continuous_extend_ballCutoff [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [T2Space M] {e : E → M} (he : IsOpenEmbedding e) :
    Continuous (extend e ballCutoff fun _ => (0 : E)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range e
  · obtain ⟨v, rfl⟩ := hx
    rw [← he.continuousAt_iff, extend_comp he.injective]
    exact continuous_ballCutoff.continuousAt
  · have h1 : IsClosed (e '' Metric.closedBall 0 2) :=
      ((isCompact_closedBall 0 2).image he.continuous).isClosed
    refine (continuousAt_const (y := (0 : E))).congr ?_
    filter_upwards [h1.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
    by_cases hy' : y ∈ range e
    · obtain ⟨v, rfl⟩ := hy'
      rw [he.injective.extend_apply, ballCutoff_of_two_le]
      by_contra h2
      exact hy ⟨v, by simpa using (not_le.1 h2).le, rfl⟩
    · rw [extend_apply' _ _ _ hy']

end Maps

/-! ### The reflections -/

section Reflections

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (K : Type) [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The second coordinate of the vector `(v, √(1 - |v|²), 0)`. -/
def ballHeight (v : E) : ℝ := √(1 - ‖v‖ ^ 2)

omit [InnerProductSpace ℝ E] in
theorem norm_sq_add_ballHeight_pos (v : E) : 0 < ‖v‖ ^ 2 + ballHeight v ^ 2 := by
  rcases le_or_gt (‖v‖ ^ 2) 1 with h | h
  · rw [ballHeight, Real.sq_sqrt (by linarith)]
    linarith
  · positivity

/-- The coefficient of the reflection in the vector `(v, √(1 - |v|²), 0)`. -/
def ballReflectionCoeff (v : E) (x : E × (ℝ × K)) : ℝ :=
  2 * (⟪v, x.1⟫_ℝ + ballHeight v * x.2.1) / (‖v‖ ^ 2 + ballHeight v ^ 2)

/-- The reflection of `E ⊕ ℝ ⊕ K` in the vector `(v, √(1 - |v|²), 0)`, as a linear map. -/
def ballReflectionMap (v : E) : E × (ℝ × K) →ₗ[ℝ] E × (ℝ × K) where
  toFun x := (x.1 - ballReflectionCoeff K v x • v,
    x.2.1 - ballReflectionCoeff K v x * ballHeight v, x.2.2)
  map_add' x y := by
    have h : ballReflectionCoeff K v (x + y) =
        ballReflectionCoeff K v x + ballReflectionCoeff K v y := by
      simp only [ballReflectionCoeff, Prod.fst_add, Prod.snd_add, inner_add_right]
      ring
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [h, Prod.fst_add, add_smul]
      abel
    · simp only [h, Prod.fst_add, Prod.snd_add]
      ring
  map_smul' c x := by
    have h : ballReflectionCoeff K v (c • x) = c * ballReflectionCoeff K v x := by
      simp only [ballReflectionCoeff, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]
      ring
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [h, Prod.smul_fst, smul_sub, smul_smul, RingHom.id_apply]
    · simp only [h, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring

theorem involutive_ballReflectionMap (v : E) : Involutive (ballReflectionMap K v) := by
  intro x
  have h0 := (norm_sq_add_ballHeight_pos v).ne'
  have h : ballReflectionCoeff K v (ballReflectionMap K v x) = -ballReflectionCoeff K v x := by
    have h1 : ballReflectionCoeff K v x * (‖v‖ ^ 2 + ballHeight v ^ 2) =
        2 * (⟪v, x.1⟫_ℝ + ballHeight v * x.2.1) := div_mul_cancel₀ _ h0
    change 2 * (⟪v, x.1 - ballReflectionCoeff K v x • v⟫_ℝ +
      ballHeight v * (x.2.1 - ballReflectionCoeff K v x * ballHeight v)) / _ = _
    rw [div_eq_iff h0, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination -h1
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change x.1 - ballReflectionCoeff K v x • v -
      ballReflectionCoeff K v (ballReflectionMap K v x) • v = x.1
    rw [h, neg_smul, sub_neg_eq_add, sub_add_cancel]
  · change x.2.1 - ballReflectionCoeff K v x * ballHeight v -
      ballReflectionCoeff K v (ballReflectionMap K v x) * ballHeight v = x.2.1
    rw [h]
    ring

/-- The reflection of `E ⊕ ℝ ⊕ K` in the vector `(v, √(1 - |v|²), 0)`. -/
def ballReflection (v : E) : (E × (ℝ × K)) ≃ₗ[ℝ] (E × (ℝ × K)) :=
  .ofInvolutive (ballReflectionMap K v) (involutive_ballReflectionMap K v)

theorem isContinuousFamily_ballReflection :
    IsContinuousFamily (ballReflection K : E → (E × (ℝ × K)) ≃ₗ[ℝ] (E × (ℝ × K))) := by
  have h0 : Continuous (ballHeight : E → ℝ) := by
    unfold ballHeight
    fun_prop
  have h1 : Continuous fun p : E × (E × (ℝ × K)) => ballReflectionCoeff K p.1 p.2 := by
    unfold ballReflectionCoeff
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => (norm_sq_add_ballHeight_pos p.1).ne'
  change Continuous fun p : E × (E × (ℝ × K)) =>
    (p.2.1 - ballReflectionCoeff K p.1 p.2 • p.1,
      p.2.2.1 - ballReflectionCoeff K p.1 p.2 * ballHeight p.1, p.2.2.2)
  fun_prop

/-- On the unit sphere the reflection is the sum of the reflection of `E` in `v` and the
identity. -/
theorem ballReflection_of_norm_eq_one {v : E} (hv : ‖v‖ = 1) (u : E) (k : ℝ × K) :
    ballReflection K v (u, k) = ((ℝ ∙ v)ᗮ.reflection u, k) := by
  have h0 : ballHeight v = 0 := by simp [ballHeight, hv]
  have h1 : ballReflectionCoeff K v (u, k) = 2 * ⟪v, u⟫_ℝ := by simp [ballReflectionCoeff, h0, hv]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change u - ballReflectionCoeff K v (u, k) • v = _
    rw [h1, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [hv, mul_smul, two_smul]
  · change k.1 - ballReflectionCoeff K v (u, k) * ballHeight v = k.1
    rw [h0, mul_zero, sub_zero]

end Reflections

/-! ### The change of a framing over a ball -/

section Change

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Change of a framing over a ball**: let `T_x M ⊕ V ≅ W` be a framing of `M`, let `e : E → M` be
an open embedding which is a local diffeomorphism, and let `B_v`, `v ∈ E`, be a continuous family of
automorphisms of `E ⊕ V`. Then there is a framing `θ_x : T_x M ⊕ V ≅ E ⊕ V` of `M` such that
`θ_{e(v)} ∘ (de_v ⊕ 1) = B_v` for `|v| ≤ 1`. -/
theorem HasFraming.exists_eq_on_ball (h : HasFraming I M V W) {e : E → M} (he : IsOpenEmbedding e)
    (de : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ e) {B : E → (E × V) ≃ₗ[ℝ] (E × V)}
    (hB : IsContinuousFamily B) :
    ∃ θ : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] E × V, (∀ x, Bijective (θ x)) ∧
      (Continuous fun q : TangentBundle I M × V => θ q.1.proj (q.1.2, q.2)) ∧
      ∀ v : E, ‖v‖ ≤ 1 → ∀ (u : E) (k : V), θ (e v) (mfderiv 𝓘(ℝ, E) I e v u, k) = B v (u, k) := by
  obtain ⟨θ, hb, hθ⟩ := h
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h1 : ∀ v, Bijective (mfderiv 𝓘(ℝ, E) I e v) := fun v => by
    rw [← de.mfderivToContinuousLinearEquiv_coe (by simp) v]
    exact ContinuousLinearEquiv.bijective _
  let a : ∀ v : E, E × V →ₗ[ℝ] W := fun v =>
    θ (e v) ∘ₗ LinearMap.prodMap (mfderiv 𝓘(ℝ, E) I e v).toLinearMap .id
  let A : E → (E × V) ≃ₗ[ℝ] W := fun v =>
    .ofBijective (a v) ((hb _).comp ((h1 v).prodMap bijective_id))
  have hA : IsContinuousFamily A := by
    have h2 : Continuous fun p : E × (E × V) => (⟨p.1, p.2.1⟩ : TangentBundle 𝓘(ℝ, E) E) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact hθ.comp (((de.contMDiff.continuous_tangentMap (by simp)).comp h2).prodMk
      (continuous_snd.comp continuous_snd))
  let L : M → W ≃ₗ[ℝ] (E × V) := fun x =>
    (A (extend e ballCutoff (fun _ => 0) x)).symm.trans (B (extend e ballCutoff (fun _ => 0) x))
  have hL : IsContinuousFamily L :=
    (hA.symm.trans hB).comp (continuous_extend_ballCutoff he)
  refine ⟨fun x => (L x).toLinearMap ∘ₗ θ x, fun x => (L x).bijective.comp (hb x),
    hL.continuous.comp (((FiberBundle.continuous_proj E (TangentSpace I : M → Type)).comp
      continuous_fst).prodMk hθ), fun v hv u k => ?_⟩
  have h3 : extend e ballCutoff (fun _ => 0) (e v) = v := by
    rw [he.injective.extend_apply, ballCutoff_of_norm_le hv]
  change B (extend e ballCutoff (fun _ => 0) (e v))
    ((A (extend e ballCutoff (fun _ => 0) (e v))).symm (A v (u, k))) = _
  rw [h3, LinearEquiv.symm_apply_apply]

end Change

/-! ### Glueing of framings -/

section Glueing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Glueing of framings**: two families of isomorphisms `T_x X ⊕ V ≅ W` over closed sets which
cover `X` and which agree over the intersection define a framing of `X`. -/
theorem hasFraming_of_isClosed {S₁ S₂ : Set X} (h₁ : IsClosed S₁) (h₂ : IsClosed S₂)
    (hS : S₁ ∪ S₂ = univ) {θ₁ θ₂ : ∀ x : X, TangentSpace I x × V →ₗ[ℝ] W}
    (b₁ : ∀ x ∈ S₁, Bijective (θ₁ x)) (b₂ : ∀ x ∈ S₂, Bijective (θ₂ x))
    (c₁ : ContinuousOn (fun q : TangentBundle I X × V => θ₁ q.1.proj (q.1.2, q.2))
      {q | q.1.proj ∈ S₁})
    (c₂ : ContinuousOn (fun q : TangentBundle I X × V => θ₂ q.1.proj (q.1.2, q.2))
      {q | q.1.proj ∈ S₂})
    (h : ∀ x ∈ S₁, x ∈ S₂ → θ₁ x = θ₂ x) : HasFraming I X V W := by
  classical
  have : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  let θ : ∀ x : X, TangentSpace I x × V →ₗ[ℝ] W := fun x => if x ∈ S₁ then θ₁ x else θ₂ x
  have e₁ : ∀ x ∈ S₁, θ x = θ₁ x := fun x hx => ite_eq_left hx
  have e₂ : ∀ x ∈ S₂, θ x = θ₂ x := fun x hx => by
    by_cases hx' : x ∈ S₁
    · exact (e₁ x hx').trans (h x hx' hx)
    · exact ite_eq_right hx'
  have hc : ∀ x, x ∈ S₁ ∨ x ∈ S₂ := fun x => hS.ge (mem_univ x)
  have hp : Continuous fun q : TangentBundle I X × V => q.1.proj :=
    (FiberBundle.continuous_proj E (TangentSpace I : X → Type)).comp continuous_fst
  refine ⟨θ, fun x => ?_, ?_⟩
  · rcases hc x with hx | hx
    · exact e₁ x hx ▸ b₁ x hx
    · exact e₂ x hx ▸ b₂ x hx
  · rw [← continuousOn_univ, ← eq_univ_of_forall (s := {q : TangentBundle I X × V |
      q.1.proj ∈ S₁} ∪ {q | q.1.proj ∈ S₂}) fun q => hc q.1.proj]
    exact (c₁.congr fun q hq => by rw [e₁ _ hq]).union_of_isClosed
      (c₂.congr fun q hq => by rw [e₂ _ hq]) (h₁.preimage hp) (h₂.preimage hp)

/-- The pull-back of a framing along a map which is a local diffeomorphism at the points of a set
is continuous over this set. -/
theorem continuousOn_framing_comp {θ : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] W}
    (hθ : Continuous fun q : TangentBundle I M × V => θ q.1.proj (q.1.2, q.2)) {r : X → M}
    {S : Set X} (hr : ∀ x ∈ S, IsLocalDiffeomorphAt I I ∞ r x) :
    ContinuousOn (fun q : TangentBundle I X × V =>
      (θ (r q.1.proj) ∘ₗ LinearMap.prodMap (mfderiv I I r q.1.proj).toLinearMap .id) (q.1.2, q.2))
      {q | q.1.proj ∈ S} := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  intro q hq
  have h1 : ContinuousAt (tangentMap I I r) q.1 :=
    (hr _ hq).contMDiffAt.continuousAt_tangentMap (by simp)
  exact (hθ.continuousAt.comp ((h1.comp continuousAt_fst).prodMk
    continuousAt_snd)).continuousWithinAt

omit [IsManifold I ∞ X] [IsManifold I ∞ M] in
theorem bijective_framing_comp {θ : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] W}
    (hθ : ∀ x, Bijective (θ x)) {r : X → M} {x : X} (hr : IsLocalDiffeomorphAt I I ∞ r x) :
    Bijective (θ (r x) ∘ₗ LinearMap.prodMap (mfderiv I I r x).toLinearMap .id) := by
  have h1 : Bijective (mfderiv I I r x) := by
    rw [← hr.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ContinuousLinearEquiv.bijective _
  exact (hθ _).comp (h1.prodMap bijective_id)

end Glueing

/-! ### Connected sums -/

section ConnectedSum

open TauCeti ConnectedSum

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace H N] [IsManifold I ∞ N]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {W₁ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  {W₂ : Type} [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [FiniteDimensional ℝ W₂]
  {e₁ : E → M} {e₂ : E → N}

/-- **Framings of connected sums**: framings `T_x M ⊕ (ℝ ⊕ K) ≅ W₁` and `T_y N ⊕ (ℝ ⊕ K) ≅ W₂`
define a framing `T_z (M # N) ⊕ (ℝ ⊕ K) ≅ E ⊕ (ℝ ⊕ K)` of the connected sum along two smooth
balls. -/
theorem hasFraming_connectedSum (hM : HasFraming I M (ℝ × K) W₁) (hN : HasFraming I N (ℝ × K) W₂)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ e₁) (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ e₂) :
    letI := chartedSpace (H := H) h₁ h₂
    haveI : IsManifold I ∞ (ConnectedSum e₁ e₂) := isManifold (n := ⊤) h₁ h₂ d₁ d₂
    HasFraming I (ConnectedSum e₁ e₂) (ℝ × K) (E × (ℝ × K)) := by
  let := chartedSpace (H := H) h₁ h₂
  have : IsManifold I ∞ (ConnectedSum e₁ e₂) := isManifold (n := ⊤) h₁ h₂ d₁ d₂
  obtain ⟨θ₁, b₁, c₁, a₁⟩ := hM.exists_eq_on_ball h₁ d₁ (isContinuousFamily_ballReflection K)
  obtain ⟨θ₂, b₂, c₂, a₂⟩ := hN.exists_eq_on_ball h₂ d₂
    (B := fun _ => .refl ℝ (E × (ℝ × K))) continuous_snd
  have o₁ := isOpenEmbedding_inl h₁ h₂
  have o₂ := isOpenEmbedding_inr h₁ h₂
  -- the inverses of the two embeddings of the punctured summands
  let r₁ : ConnectedSum e₁ e₂ → M := extend (inl e₁ e₂) Subtype.val fun _ => e₁ 0
  let r₂ : ConnectedSum e₁ e₂ → N := extend (inr e₁ e₂) Subtype.val fun _ => e₂ 0
  have hr₁ : ∀ x, r₁ (inl e₁ e₂ x) = x := fun x => o₁.injective.extend_apply _ _ _
  have hr₂ : ∀ x, r₂ (inr e₁ e₂ x) = x := fun x => o₂.injective.extend_apply _ _ _
  have l₁ : ∀ z ∈ range (inl e₁ e₂), IsLocalDiffeomorphAt I I ∞ r₁ z := by
    rintro _ ⟨x, rfl⟩
    refine IsLocalDiffeomorphAt.of_comp_right ?_ (isLocalDiffeomorph_inl h₁ h₂ d₁ d₂ x)
    rw [show r₁ ∘ inl e₁ e₂ = Subtype.val from funext hr₁]
    exact isLocalDiffeomorph_subtype_val x
  have l₂ : ∀ z ∈ range (inr e₁ e₂), IsLocalDiffeomorphAt I I ∞ r₂ z := by
    rintro _ ⟨x, rfl⟩
    refine IsLocalDiffeomorphAt.of_comp_right ?_ (isLocalDiffeomorph_inr h₁ h₂ d₁ d₂ x)
    rw [show r₂ ∘ inr e₁ e₂ = Subtype.val from funext hr₂]
    exact isLocalDiffeomorph_subtype_val x
  -- the two closed pieces
  let D₁ : Set (ConnectedSum e₁ e₂) := inl e₁ e₂ '' {x | (x : M) ∉ e₁ '' Metric.closedBall 0 1}
  let D₂ : Set (ConnectedSum e₁ e₂) := inr e₁ e₂ '' {y | (y : N) ∉ e₂ '' Metric.closedBall 0 1}
  have hD₁ : IsOpen D₁ := o₁.isOpenMap _ (((isCompact_closedBall 0 1).image
    h₁.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val)
  have hD₂ : IsOpen D₂ := o₂.isOpenMap _ (((isCompact_closedBall 0 1).image
    h₂.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val)
  have hglue : ∀ x y, inl e₁ e₂ x = inr e₁ e₂ y → ∃ v : E, v ≠ 0 ∧ e₁ v = x ∧
      e₂ (inversion 0 1 v) = y := fun x y h =>
    (inl_eq_inr_iff h₁.injective h₂.injective).1 h
  have hnorm : ∀ v : E, ‖inversion (0 : E) 1 v‖ = 1 / ‖v‖ := fun v => by
    rw [← dist_zero_right, dist_inversion_center, dist_zero_right, one_pow]
  have s₁ : D₂ᶜ ⊆ range (inl e₁ e₂) := by
    intro z hz
    rcases (ConnectedSum.range_inl_union_range_inr e₁ e₂).ge (mem_univ z) with h | ⟨y, rfl⟩
    · exact h
    · have h3 : (y : N) ∈ e₂ '' Metric.closedBall 0 1 := by
        by_contra h4
        exact hz ⟨y, h4, rfl⟩
      obtain ⟨w, -, hw⟩ := h3
      have hw0 : w ≠ 0 := fun h => mem_puncture.1 y.2 (by rw [← hw, h])
      exact ⟨⟨_, apply_inversion_mem_puncture h₁.injective hw0⟩,
        (inl_inversion_eq_inr _ (hw ▸ y.2)).trans (congrArg _ (Subtype.ext hw))⟩
  have s₂ : D₁ᶜ ⊆ range (inr e₁ e₂) := by
    intro z hz
    rcases (ConnectedSum.range_inl_union_range_inr e₁ e₂).ge (mem_univ z) with ⟨y, rfl⟩ | h
    · have h3 : (y : M) ∈ e₁ '' Metric.closedBall 0 1 := by
        by_contra h4
        exact hz ⟨y, h4, rfl⟩
      obtain ⟨w, -, hw⟩ := h3
      have hw0 : w ≠ 0 := fun h => mem_puncture.1 y.2 (by rw [← hw, h])
      exact ⟨⟨_, apply_inversion_mem_puncture h₂.injective hw0⟩,
        (inl_eq_inr w (hw ▸ y.2) _).symm.trans (congrArg _ (Subtype.ext hw))⟩
    · exact h
  refine hasFraming_of_isClosed hD₂.isClosed_compl hD₁.isClosed_compl ?_
    (fun z hz => bijective_framing_comp b₁ (l₁ z (s₁ hz)))
    (fun z hz => bijective_framing_comp b₂ (l₂ z (s₂ hz)))
    (continuousOn_framing_comp c₁ fun z hz => l₁ z (s₁ hz))
    (continuousOn_framing_comp c₂ fun z hz => l₂ z (s₂ hz)) ?_
  · rw [← compl_inter, compl_univ_iff, eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨y, hy, rfl⟩, x, hx, hxy⟩
    obtain ⟨v, -, hv₁, hv₂⟩ := hglue x y hxy
    have h3 : 1 < ‖v‖ := by
      by_contra h
      exact hx ⟨v, by simpa using h, hv₁⟩
    exact hy ⟨_, by rw [mem_closedBall_zero_iff, hnorm, div_le_one (by linarith)]; exact h3.le, hv₂⟩
  · intro z hz hz'
    obtain ⟨x, rfl⟩ := s₁ hz
    obtain ⟨y, hy⟩ := s₂ hz'
    obtain ⟨v, hv0, hv₁, hv₂⟩ := hglue x y hy.symm
    -- the point `z` is on the unit sphere
    have hx1 : (x : M) ∈ e₁ '' Metric.closedBall 0 1 := by
      by_contra h
      exact hz' ⟨x, h, rfl⟩
    have hy1 : (y : N) ∈ e₂ '' Metric.closedBall 0 1 := by
      by_contra h
      exact hz ⟨y, h, hy⟩
    rw [← hv₁, h₁.injective.mem_set_image, mem_closedBall_zero_iff] at hx1
    rw [← hv₂, h₂.injective.mem_set_image, mem_closedBall_zero_iff, hnorm,
      div_le_one (norm_pos_iff.2 hv0)] at hy1
    have hv : ‖v‖ = 1 := le_antisymm hx1 hy1
    -- the coordinate of the ball `e₁`
    let g : M → E := extend e₁ id fun _ => 0
    have hg : ∀ w, g (e₁ w) = w := fun w => h₁.injective.extend_apply _ _ _
    have lg : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ g (e₁ v) := by
      refine IsLocalDiffeomorphAt.of_comp_right ?_ (d₁ v)
      rw [show g ∘ e₁ = id from funext hg]
      exact (Diffeomorph.refl 𝓘(ℝ, E) E ∞).isLocalDiffeomorph v
    have hz₁ : r₁ (inl e₁ e₂ x) = e₁ v := (hr₁ x).trans hv₁.symm
    have hiv : inversion (0 : E) 1 v = v := inversion_of_mem_sphere (by simpa using hv)
    have hz₂ : r₂ (inl e₁ e₂ x) = e₂ v := by rw [← hy, hr₂, ← hv₂, hiv]
    let p : ConnectedSum e₁ e₂ → E := g ∘ r₁
    have hp : p (inl e₁ e₂ x) = v := (congrArg g hz₁).trans (hg v)
    have hpd : MDifferentiableAt I 𝓘(ℝ, E) p (inl e₁ e₂ x) :=
      ((hz₁ ▸ lg : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ g (r₁ (inl e₁ e₂ x))).mdifferentiableAt
        (by simp)).comp _ ((l₁ _ ⟨x, rfl⟩).mdifferentiableAt (by simp))
    -- the two inverses in terms of this coordinate
    have hnear : ∀ᶠ w in 𝓝 (inl e₁ e₂ x),
        r₁ w = (e₁ ∘ p) w ∧ r₂ w = (e₂ ∘ inversion 0 1 ∘ p) w := by
      filter_upwards [o₁.isOpen_range.mem_nhds ⟨x, rfl⟩, o₂.isOpen_range.mem_nhds ⟨y, hy⟩]
      rintro _ ⟨x', rfl⟩ ⟨y', hy'⟩
      obtain ⟨w, -, hw₁, hw₂⟩ := hglue x' y' hy'.symm
      have h3 : p (inl e₁ e₂ x') = w := by
        change g (r₁ _) = w
        rw [hr₁, ← hw₁, hg]
      refine ⟨?_, ?_⟩
      · rw [comp_apply, h3, hr₁, hw₁]
      · rw [comp_apply, comp_apply, h3, ← hy', hr₂, hw₂]
    have q₁ : r₁ =ᶠ[𝓝 (inl e₁ e₂ x)] e₁ ∘ p := hnear.mono fun _ h => h.1
    have q₂ : r₂ =ᶠ[𝓝 (inl e₁ e₂ x)] e₂ ∘ inversion 0 1 ∘ p := hnear.mono fun _ h => h.2
    have e₁d : MDifferentiableAt 𝓘(ℝ, E) I e₁ (p (inl e₁ e₂ x)) :=
      (d₁ _).mdifferentiableAt (by simp)
    have i₀ : HasFDerivAt (inversion (0 : E) 1) _ (p (inl e₁ e₂ x)) :=
      hasFDerivAt_inversion (by rwa [hp])
    have e₂d : MDifferentiableAt 𝓘(ℝ, E) I e₂ (inversion 0 1 (p (inl e₁ e₂ x))) :=
      (d₂ _).mdifferentiableAt (by simp)
    have m₁ : ∀ ξ : E, mfderiv I I r₁ (inl e₁ e₂ x) ξ =
        mfderiv 𝓘(ℝ, E) I e₁ v (mfderiv I 𝓘(ℝ, E) p (inl e₁ e₂ x) ξ) := fun ξ => by
      have h3 : mfderiv I I r₁ (inl e₁ e₂ x) ξ = mfderiv I I (e₁ ∘ p) (inl e₁ e₂ x) ξ := by
        rw [q₁.mfderiv_eq]
        rfl
      rw [h3, mfderiv_comp _ e₁d hpd]
      change mfderiv 𝓘(ℝ, E) I e₁ (p (inl e₁ e₂ x)) _ = _
      rw [hp]
      rfl
    have m₂ : ∀ ξ : E, mfderiv I I r₂ (inl e₁ e₂ x) ξ =
        mfderiv 𝓘(ℝ, E) I e₂ v ((ℝ ∙ v)ᗮ.reflection
          (mfderiv I 𝓘(ℝ, E) p (inl e₁ e₂ x) ξ)) := fun ξ => by
      have h3 : mfderiv I I r₂ (inl e₁ e₂ x) ξ =
          mfderiv I I (e₂ ∘ inversion 0 1 ∘ p) (inl e₁ e₂ x) ξ := by
        rw [q₂.mfderiv_eq]
        rfl
      rw [h3, mfderiv_comp (g := e₂) (f := inversion 0 1 ∘ p) (inl e₁ e₂ x) e₂d
          (i₀.hasMFDerivAt.mdifferentiableAt.comp _ hpd),
        mfderiv_comp _ i₀.hasMFDerivAt.mdifferentiableAt hpd, i₀.hasMFDerivAt.mfderiv]
      change mfderiv 𝓘(ℝ, E) I e₂ (inversion 0 1 (p (inl e₁ e₂ x))) _ = _
      rw [hp, hiv]
      congr 1
      simp [hv]
      rfl
    have t₁ : ∀ m, m = e₁ v → ∀ (η u : E) (k : ℝ × K), η = mfderiv 𝓘(ℝ, E) I e₁ v u →
        θ₁ m (η, k) = ballReflection K v (u, k) := by
      rintro _ rfl _ u k rfl
      exact a₁ v hv.le u k
    have t₂ : ∀ m, m = e₂ v → ∀ (η u : E) (k : ℝ × K), η = mfderiv 𝓘(ℝ, E) I e₂ v u →
        θ₂ m (η, k) = (u, k) := by
      rintro _ rfl _ u k rfl
      exact a₂ v hv.le u k
    refine LinearMap.ext fun ⟨ξ, k⟩ => ?_
    exact (t₁ _ hz₁ _ _ k (m₁ ξ)).trans ((ballReflection_of_norm_eq_one K hv _ k).trans
      (t₂ _ hz₂ _ _ k (m₂ ξ)).symm)

/-- **Connected sums and stable triviality**: if the tangent bundles of `M` and `N` are stably
trivial, then the tangent bundle of the connected sum of `M` and `N` along two smooth balls is
stably trivial. -/
theorem isStablyTrivial_tangentBundleOf_connectedSum (hM : (tangentBundleOf I M).IsStablyTrivial)
    (hN : (tangentBundleOf I N).IsStablyTrivial) (h₁ : IsOpenEmbedding e₁)
    (h₂ : IsOpenEmbedding e₂) (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ e₁)
    (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ e₂) :
    letI := chartedSpace (H := H) h₁ h₂
    haveI : IsManifold I ∞ (ConnectedSum e₁ e₂) := isManifold (n := ⊤) h₁ h₂ d₁ d₂
    (tangentBundleOf I (ConnectedSum e₁ e₂)).IsStablyTrivial := by
  let := chartedSpace (H := H) h₁ h₂
  have : IsManifold I ∞ (ConnectedSum e₁ e₂) := isManifold (n := ⊤) h₁ h₂ d₁ d₂
  obtain ⟨m, n, hM⟩ := exists_hasFraming hM
  obtain ⟨m', n', hN⟩ := exists_hasFraming hN
  -- both framings with the vector space `ℝ ⊕ (ℝᵐ ⊕ ℝᵐ')`
  let s : (ℝ × ((Fin m → ℝ) × (Fin m' → ℝ))) ≃ₗ[ℝ] (Fin m → ℝ) × (ℝ × (Fin m' → ℝ)) :=
    .ofFinrankEq _ _ (by simp; ring)
  let s' : (ℝ × ((Fin m → ℝ) × (Fin m' → ℝ))) ≃ₗ[ℝ] (Fin m' → ℝ) × (ℝ × (Fin m → ℝ)) :=
    .ofFinrankEq _ _ (by simp; ring)
  have h := hasFraming_connectedSum (hM.prod.congr s (.refl ℝ _)) (hN.prod.congr s' (.refl ℝ _))
    h₁ h₂ d₁ d₂
  have t : (Fin (1 + (m + m')) → ℝ) ≃ₗ[ℝ] (ℝ × ((Fin m → ℝ) × (Fin m' → ℝ))) :=
    .ofFinrankEq _ _ (by simp)
  exact (h.congr t (.refl ℝ _)).isStablyTrivial

end ConnectedSum

end TopComb
