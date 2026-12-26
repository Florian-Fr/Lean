module

public import TopComb.TransformationGroups.EquivariantTubularNeighborhood.TubularNeighborhood
public import TopComb.TransformationGroups.SphereInvolutions.InvolutionActions
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Orthogonal retractions onto manifolds with an involution

Let `θ : X → V` be a smooth embedding of a manifold with an involution `T` in a Euclidean space with
an isometric involution `σ`, `θ ∘ T = σ ∘ θ`.

* `TopComb.NormalFieldCuts.IsOrthogonalRetraction`: smooth equivariant maps `r` of an open
  neighbourhood of `θ(X)` to `X` with `r ∘ θ = id` that are constant in the directions normal to
  `θ(X)`;
* `TopComb.NormalFieldCuts.exists_isOrthogonalRetraction`: such maps exist;
* `TopComb.NormalFieldCuts.IsOrthogonalRetraction.inner_fderiv`: the derivatives of `θ ∘ r` at the
  points of `θ(X)` are self-adjoint.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Bundle Module TauCeti TopologicalSpace

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Orthogonal retractions** onto the image of an equivariant embedding `θ : X → V`: a smooth map
`r` to `X` on an open invariant set `O ⊇ θ(X)` with `r ∘ θ = id` and `r ∘ σ = T ∘ r`, constant near
`θ(x)` on the normal lines of `θ(X)`. -/
structure IsOrthogonalRetraction (T : X → X) (σ : V →L[ℝ] V) (θ : X → V) (O : Set V)
    (r : V → X) : Prop where
  isOpen : IsOpen O
  apply_mem : ∀ x, θ x ∈ O
  invol_mem : ∀ v ∈ O, σ v ∈ O
  contMDiffOn : ContMDiffOn 𝓘(ℝ, V) I ∞ r O
  retr_apply : ∀ x, r (θ x) = x
  retr_invol : ∀ v ∈ O, r (σ v) = T (r v)
  retr_normal : ∀ x a, (∀ u : TangentSpace I x, ⟪a, mvfderiv I θ x u⟫_ℝ = 0) →
    ∀ᶠ t in 𝓝 (0 : ℝ), r (θ x + t • a) = x

variable {I} [FiniteDimensional ℝ V] {T : X → X} {σ : V →L[ℝ] V} {θ : X → V}

/-- **Orthogonal retractions exist** for every equivariant smooth embedding of a manifold without
boundary. -/
theorem exists_isOrthogonalRetraction [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X]
    [Nonempty X] (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T) (hσ : ∀ v, σ (σ v) = v)
    (hσi : ∀ v, ‖σ v‖ = ‖v‖) (hθ : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ θ)
    (hθT : ∀ x, θ (T x) = σ (θ x)) : ∃ O r, IsOrthogonalRetraction I T σ θ O r := by
  classical
  let := chartedSpaceUnits
  have := lieGroup_units
  let := involutionAction T hT
  have := contMDiffSMul_involutionAction hT hsm
  let aV : DistribMulAction ℤˣ V :=
    { involutionAction σ hσ with
      smul_zero := fun g => by
        change (if g = 1 then (0 : V) else σ 0) = 0
        split_ifs <;> simp
      smul_add := fun g v w => by
        change (if g = 1 then v + w else σ (v + w)) =
          (if g = 1 then v else σ v) + if g = 1 then w else σ w
        split_ifs <;> simp }
  have hneg : ∀ v : V, aV.toMulAction.toSMul.smul (-1 : ℤˣ) v = σ v :=
    fun v => involutionAction_neg_one hσ v
  have hone : ∀ v : V, aV.toMulAction.toSMul.smul (1 : ℤˣ) v = v := fun v => aV.one_smul v
  have hc : @SMulCommClass ℤˣ ℝ V aV.toMulAction.toSMul _ :=
    @SMulCommClass.mk _ _ _ aV.toMulAction.toSMul _ fun g t v => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · exact (hone _).trans (congrArg (t • ·) (hone v).symm)
      · exact (hneg _).trans ((map_smul σ t v).trans (congrArg (t • ·) (hneg v).symm))
  have hV : ∀ (g : ℤˣ) (v : V), ‖aV.toMulAction.toSMul.smul g v‖ = ‖v‖ := fun g v => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [hone]
    · rw [hneg, hσi]
  let F : @MulActionHom ℤˣ ℤˣ id X _ V aV.toMulAction.toSMul :=
    @MulActionHom.mk _ _ _ _ _ _ aV.toMulAction.toSMul θ fun g x => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · exact (congrArg θ (one_smul _ x)).trans (hone _).symm
      · exact (congrArg θ (involutionAction_neg_one hT x)).trans ((hθT x).trans (hneg _).symm)
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V - finrank ℝ E))) =
    finrank ℝ V - finrank ℝ E := finrank_euclideanSpace_fin
  let := embeddingNormalFiberBundle hθ hF
  obtain ⟨ρ, -, hρ, hρT, S, W, hS, -, hWσ, Φ, hΦ⟩ :=
    exists_diffeomorph_invariant_normalTube 𝓘(ℝ, Fin 0 → ℝ) (G := ℤˣ) hV (f := F) hθ hF isOpen_univ
      (subset_univ _)
  let x₀ : X := Classical.arbitrary X
  let r : V → X := fun v => if h : v ∈ W then (Φ.symm ⟨v, h⟩).1.proj else x₀
  have key : ∀ (x : X) (a : V) (_ : a ∈ normalSubspace I θ x), ‖a‖ < ρ x →
      θ x + a ∈ W ∧ r (θ x + a) = x := fun x a ha hr => by
    let p : S := ⟨⟨x, ⟨a, ha⟩⟩, (hS _).2 hr⟩
    have h1 : (Φ p : V) = θ x + a := hΦ p
    have h2 : θ x + a ∈ W := h1 ▸ (Φ p).2
    refine ⟨h2, ?_⟩
    change (if h : θ x + a ∈ W then (Φ.symm ⟨θ x + a, h⟩).1.proj else x₀) = x
    rw [dite_eq_left h2, show (⟨θ x + a, h2⟩ : W) = Φ p from Subtype.ext h1.symm,
      Φ.symm_apply_apply]
  have h0 : ∀ x, (0 : V) ∈ normalSubspace I θ x := fun x => Submodule.zero_mem _
  refine ⟨W, r, W.isOpen, fun x => ?_, fun v hv => (hneg v) ▸ hWσ (-1) v hv, fun v hv => ?_,
    fun x => ?_, fun v hv => ?_, fun x a ha => ?_⟩
  · have h1 := (key x 0 (h0 x) (by rw [norm_zero]; exact hρ x)).1
    rwa [add_zero] at h1
  · refine ((contMDiffAt_subtype_iff (U := W) (x := ⟨v, hv⟩)).1 ?_).contMDiffWithinAt
    have h1 : ContMDiff 𝓘(ℝ, V) I ∞ fun z : W => (Φ.symm z).1.proj :=
      (contMDiff_proj _).comp (contMDiff_subtype_val.comp Φ.symm.contMDiff)
    refine (h1 ⟨v, hv⟩).congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact dite_eq_left z.2
  · have h1 := (key x 0 (h0 x) (by rw [norm_zero]; exact hρ x)).2
    rwa [add_zero] at h1
  · obtain ⟨p, hp⟩ := Φ.surjective ⟨v, hv⟩
    have h1 : θ p.1.proj + (p.1.2 : V) = v := (hΦ p).symm.trans (congrArg Subtype.val hp)
    have h2 : σ (p.1.2 : V) ∈ normalSubspace I θ (T p.1.proj) := by
      have h3 := smul_mem_normalSubspace (G := ℤˣ) hV
        (mdifferentiable_smul_of_contMDiffSMul 𝓘(ℝ, Fin 0 → ℝ))
        (f := F) (hθ.contMDiff.mdifferentiable (by simp)) (-1) p.1.2.2
      have h4 : (-1 : ℤˣ) • p.1.proj = T p.1.proj := involutionAction_neg_one hT _
      rw [h4] at h3
      exact (hneg (p.1.2 : V)) ▸ h3
    have h5 : ρ (T p.1.proj) = ρ p.1.proj :=
      (congrArg ρ (involutionAction_neg_one hT _)).symm.trans (hρT (-1) _)
    have h6 : ‖(p.1.2 : V)‖ < ρ p.1.proj := (hS _).1 p.2
    rw [← h1, map_add, ← hθT, (key _ _ h2 (by rw [hσi, h5]; exact h6)).2, (key _ _ p.1.2.2 h6).2]
  · have h1 : Tendsto (fun t : ℝ => ‖t • a‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => ‖t • a‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h1.eventually (gt_mem_nhds (hρ x))] with t ht
    exact (key x _ (Submodule.smul_mem _ t (mem_normalSubspace_iff_mvfderiv.2 ha)) ht).2

namespace IsOrthogonalRetraction

variable {O : Set V} {r : V → X} (hr : IsOrthogonalRetraction I T σ θ O r)

include hr

omit [FiniteDimensional ℝ V]

theorem contMDiffAt {v : V} (hv : v ∈ O) : ContMDiffAt 𝓘(ℝ, V) I ∞ r v :=
  hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hv)

theorem contDiffAt_comp {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : X → V'}
    (hg : ContMDiff I 𝓘(ℝ, V') ∞ g) {v : V} (hv : v ∈ O) : ContDiffAt ℝ ∞ (g ∘ r) v :=
  contMDiffAt_iff_contDiffAt.1 ((hg _).comp v (hr.contMDiffAt hv))

/-- The derivative of `g ∘ r` in a direction tangent to `θ(X)`. -/
theorem fderiv_comp_apply {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : X → V'}
    (hg : ContMDiff I 𝓘(ℝ, V') ∞ g) (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (x : X)
    (u : TangentSpace I x) : fderiv ℝ (g ∘ r) (θ x) (mvfderiv I θ x u) = mvfderiv I g x u := by
  have h1 := mvfderiv_comp_apply_of_differentiableAt (I := I) (φ := g ∘ r) (g := θ) (x := x)
    ((hr.contDiffAt_comp hg (hr.apply_mem x)).differentiableAt (by simp))
    ((hθ x).mdifferentiableAt (by simp)) u
  have h2 : (g ∘ r) ∘ θ = g := funext fun z => congrArg g (hr.retr_apply z)
  rw [← h1]
  exact congrArg (fun q : X → V' => mvfderiv I q x u) h2

/-- The derivative of `g ∘ r` is zero in the normal directions. -/
theorem fderiv_comp_normal {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : X → V'}
    (hg : ContMDiff I 𝓘(ℝ, V') ∞ g) {x : X} {a : V}
    (ha : ∀ u : TangentSpace I x, ⟪a, mvfderiv I θ x u⟫_ℝ = 0) :
    fderiv ℝ (g ∘ r) (θ x) a = 0 := by
  have h1 := ((hr.contDiffAt_comp hg (hr.apply_mem x)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => θ x + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (θ x)
  have h3 : HasDerivAt (fun t : ℝ => (g ∘ r) (θ x + t • a)) (fderiv ℝ (g ∘ r) (θ x) a) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := g ∘ r) ?_ h2
    rwa [zero_smul, add_zero]
  refine h3.unique ((hasDerivAt_const (0 : ℝ) (g x)).congr_of_eventuallyEq ?_)
  filter_upwards [hr.retr_normal x a ha] with t ht using congrArg g ht

/-- **The image of the derivative of the retraction** `θ ∘ r` at `θ(x)` is the tangent space. -/
theorem exists_fderiv_eq (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (x : X) (a : V) :
    ∃ u : TangentSpace I x, fderiv ℝ (θ ∘ r) (θ x) a = mvfderiv I θ x u := by
  have h1 := ((hθ (r (θ x))).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt.comp (θ x)
    ((hr.contMDiffAt (hr.apply_mem x)).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
  have h2 := h1.mfderiv
  rw [mfderiv_eq_fderiv] at h2
  have h3 := hr.retr_apply x
  refine ⟨(mfderiv 𝓘(ℝ, V) I r (θ x) a : E), (DFunLike.congr_fun h2 a).trans ?_⟩
  have h4 : ∀ z, z = x → ∀ u : E, (mfderiv I 𝓘(ℝ, V) θ z u : V) = mvfderiv I θ x u := by
    rintro z rfl u
    rfl
  exact h4 _ h3 _

/-- **The derivative of the retraction is an orthogonal projection** at the points of `θ(X)`. -/
theorem inner_fderiv [FiniteDimensional ℝ E] (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (x : X) (a b : V) :
    ⟪fderiv ℝ (θ ∘ r) (θ x) a, b⟫_ℝ = ⟪a, fderiv ℝ (θ ∘ r) (θ x) b⟫_ℝ := by
  let L : E →L[ℝ] V := mvfderiv I θ x
  have key : ∀ a : V, ∃ u : E, ∃ n : V, a = L u + n ∧ (∀ w : E, ⟪n, L w⟫_ℝ = 0) ∧
      fderiv ℝ (θ ∘ r) (θ x) a = L u := fun a => by
    obtain ⟨p, hp, n, hn, h1⟩ := L.range.exists_add_mem_mem_orthogonal a
    obtain ⟨u, rfl⟩ := hp
    have h2 : ∀ w : E, ⟪n, L w⟫_ℝ = 0 := fun w =>
      Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ w) hn
    refine ⟨u, n, h1, h2, ?_⟩
    rw [h1, map_add, hr.fderiv_comp_normal hθ h2, add_zero]
    exact hr.fderiv_comp_apply hθ hθ x u
  obtain ⟨u, n, h1, h2, h3⟩ := key a
  obtain ⟨u', n', h1', h2', h3'⟩ := key b
  rw [h3, h3', h1, h1', inner_add_left, inner_add_right, h2, real_inner_comm n' (L u), h2',
    add_zero]

end IsOrthogonalRetraction

end TopComb.NormalFieldCuts
