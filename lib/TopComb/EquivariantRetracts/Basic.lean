module

public import TopComb.EquivariantRetracts.LocallyConnected
public import TopComb.TransformationGroups.HomogeneousRetract
public import TopComb.TransformationGroups.GENRExtension
public import TopComb.TransformationGroups.OrthogonalOrbitTypes
public import TopComb.TransformationGroups.NeighborhoodRetractEmbedding

/-!
# Equivariant Euclidean neighborhood retracts, with the empty space

T. tom Dieck, *Transformation Groups*, Section II.8, pp. 158–159. The predicates
`TopComb.IsEuclideanNeighborhoodRetract` and `TopComb.IsOrthogonalNeighborhoodRetract` of the
library hold only for nonempty spaces. Fixed point sets can be empty, so the predicates here allow
the empty space.

* `TopComb.IsENR X`: `X` is empty or a Euclidean neighborhood retract. By
  `TopComb.isENR_iff` this holds if and only if `X` is separable, metrizable, locally compact, of
  finite covering dimension and locally contractible.
* `TopComb.IsGENR G X`: `X` is empty or an equivariant neighborhood retract in an orthogonal
  representation of `G`.
* `TopComb.IsGENR.fixedPoints`: for a subgroup `H` of a compact group, the fixed point set `X^H` of
  a `G`-ENR is an `NH`-ENR.
* `TopComb.IsGENR.finite_range_orbitTypeOf`: a `G`-ENR has finitely many orbit types.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace

namespace TopComb

/-- **Euclidean neighborhood retracts**, with the empty space allowed. -/
def IsENR (X : Type*) [TopologicalSpace X] : Prop :=
  IsEmpty X ∨ IsEuclideanNeighborhoodRetract X

/-- **`G`-equivariant Euclidean neighborhood retracts** (`G`-ENRs; tom Dieck, *Transformation
Groups*, p. 158), with the empty space allowed: `X` is empty or embeds equivariantly in an
orthogonal representation as an equivariant retract of an invariant open neighbourhood. -/
def IsGENR (G : Type*) [Group G] [TopologicalSpace G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] : Prop :=
  IsEmpty X ∨ IsOrthogonalNeighborhoodRetract G X

/-- **Characterization of Euclidean neighborhood retracts** (tom Dieck, *Transformation Groups*,
p. 159), the empty space included: `X` is a Euclidean neighborhood retract if and only if it is
separable, metrizable, locally compact, finite-dimensional and locally contractible. -/
theorem isENR_iff {X : Type*} [TopologicalSpace X] :
    IsENR X ↔ MetrizableSpace X ∧ SeparableSpace X ∧ LocallyCompactSpace X ∧
      (∃ n, HasCoveringDimLE X n) ∧ LocallyContractibleSpace X := by
  rcases isEmpty_or_nonempty X with h | h
  · refine ⟨fun _ ↦ ?_, fun _ ↦ Or.inl h⟩
    have he : IsEmbedding (fun x : X ↦ (h.elim x : EuclideanSpace ℝ (Fin 0))) :=
      ⟨⟨by ext s; simp [Subsingleton.elim s ∅]⟩, fun x ↦ h.elim x⟩
    exact ⟨he.metrizableSpace, ⟨∅, countable_empty, fun x ↦ h.elim x⟩, ⟨fun x ↦ h.elim x⟩,
      ⟨0, he.hasCoveringDimLE (hasCoveringDimLE_euclideanSpace 0)⟩, fun x ↦ h.elim x⟩
  · refine ⟨fun hX ↦ ?_, fun hX ↦ Or.inr (isEuclideanNeighborhoodRetract_iff.2 ⟨h, hX⟩)⟩
    exact (isEuclideanNeighborhoodRetract_iff.1 (hX.resolve_left (not_isEmpty_iff.2 h))).2

namespace IsENR

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem metrizableSpace (h : IsENR X) : MetrizableSpace X := (isENR_iff.1 h).1

theorem separableSpace (h : IsENR X) : SeparableSpace X := (isENR_iff.1 h).2.1

theorem locallyCompactSpace (h : IsENR X) : LocallyCompactSpace X := (isENR_iff.1 h).2.2.1

theorem exists_hasCoveringDimLE (h : IsENR X) : ∃ n, HasCoveringDimLE X n :=
  (isENR_iff.1 h).2.2.2.1

theorem locallyContractibleSpace (h : IsENR X) : LocallyContractibleSpace X :=
  (isENR_iff.1 h).2.2.2.2

/-- Spaces homeomorphic to a Euclidean neighborhood retract are Euclidean neighborhood retracts. -/
theorem of_homeomorph (h : IsENR X) (e : X ≃ₜ Y) : IsENR Y :=
  h.imp (fun h ↦ ⟨fun y ↦ h.false (e.symm y)⟩) fun h ↦ h.of_homeomorph e

/-- A retract of a Euclidean neighborhood retract is a Euclidean neighborhood retract. -/
theorem of_retract (h : IsENR X) {i : Y → X} {p : X → Y} (hi : Continuous i) (hp : Continuous p)
    (hpi : ∀ y, p (i y) = y) : IsENR Y := by
  rcases h with h | ⟨N, e, U, r, he, hU, heU, hr, hre⟩
  · exact Or.inl ⟨fun y ↦ h.false (i y)⟩
  · have hii : IsEmbedding i := .of_leftInverse hpi hp hi
    exact Or.inr ⟨N, e ∘ i, U, p ∘ r, he.comp hii, hU, (range_comp_subset_range i e).trans heU,
      hp.comp_continuousOn hr, fun y ↦ by simp [hre, hpi]⟩

/-- **Euclidean neighborhood retracts are locally contractible relative to the point** (tom Dieck,
*Transformation Groups*, p. 159): every neighbourhood `V` of `x` contains a neighbourhood `W` with a
homotopy `H : W × I → V` from the inclusion to the constant map `x` which fixes `x`. -/
theorem exists_contraction (h : IsENR X) {x : X} {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ V ∧ ∃ H : X × unitInterval → X, ContinuousOn H (W ×ˢ univ) ∧
      (∀ w ∈ W, ∀ t, H (w, t) ∈ V) ∧ (∀ w ∈ W, H (w, 0) = w) ∧ (∀ w ∈ W, H (w, 1) = x) ∧
        ∀ t, H (x, t) = x := by
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := h.resolve_left (not_isEmpty_iff.2 ⟨x⟩)
  have hxU : U ∈ 𝓝 (e x) := hU.mem_nhds (heU (mem_range_self x))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hxU
    ((hr.continuousAt hxU).preimage_mem_nhds (by rwa [hre])))
  let σ : X × unitInterval → EuclideanSpace ℝ (Fin N) :=
    fun p ↦ (1 - (p.2 : ℝ)) • e p.1 + (p.2 : ℝ) • e x
  have hσ : Continuous σ := by
    have := he.continuous
    fun_prop
  have hseg : ∀ w ∈ e ⁻¹' Metric.ball (e x) ε, ∀ t, σ (w, t) ∈ U ∩ r ⁻¹' V := fun w hw t ↦
    hball ((convex_ball (e x) ε) hw (Metric.mem_ball_self hε) (by linarith [t.2.2]) t.2.1 (by ring))
  refine ⟨_, he.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε),
    fun w hw ↦ by simpa [σ, hre] using (hseg w hw 0).2, r ∘ σ,
    hr.comp hσ.continuousOn fun p hp ↦ (hseg p.1 hp.1 p.2).1, fun w hw t ↦ (hseg w hw t).2,
    fun w _ ↦ by simp [σ, hre], fun w _ ↦ by simp [σ, hre], fun t ↦ ?_⟩
  have : σ (x, t) = e x := by
    change (1 - (t : ℝ)) • e x + (t : ℝ) • e x = e x
    rw [← add_smul, sub_add_cancel, one_smul]
  rw [Function.comp_apply, this, hre]

/-- An open subspace of a Euclidean neighborhood retract is a Euclidean neighborhood retract. -/
theorem of_isOpen (h : IsENR X) {U : Set X} (hU : IsOpen U) : IsENR U := by
  have := h.metrizableSpace
  have := h.separableSpace
  have := h.locallyCompactSpace
  obtain ⟨n, hn⟩ := h.exists_hasCoveringDimLE
  refine isENR_iff.2 ⟨IsEmbedding.subtypeVal.metrizableSpace, ?_, hU.locallyCompactSpace,
    ⟨n, IsEmbedding.subtypeVal.hasCoveringDimLE hn⟩, fun x V hV ↦ ?_⟩
  · have : SecondCountableTopology X := by
      let _ := metrizableSpaceMetric X
      exact UniformSpace.secondCountable_of_separable X
    infer_instance
  · obtain ⟨W, hWV, hW, hn⟩ := h.locallyContractibleSpace x (Subtype.val '' V)
      ((hU.isOpenEmbedding_subtypeVal.image_mem_nhds).2 hV)
    let ψ : C(Subtype.val '' V, V) :=
      ⟨fun y ↦ ⟨⟨y, by obtain ⟨z, -, hz⟩ := y.2; exact hz ▸ z.2⟩, by
        obtain ⟨z, hz, hz'⟩ := y.2
        exact (Subtype.ext hz' : z = ⟨y, _⟩) ▸ hz⟩, by fun_prop⟩
    have hsub : Subtype.val ⁻¹' W ⊆ V := fun y hy ↦ by
      obtain ⟨z, hz, hz'⟩ := hWV hy
      exact Subtype.ext hz' ▸ hz
    refine ⟨Subtype.val ⁻¹' W, hsub, continuous_subtype_val.continuousAt.preimage_mem_nhds hW, ?_⟩
    exact (hn.comp_left ⟨fun y : (Subtype.val ⁻¹' W : Set U) ↦ (⟨y.1, y.2⟩ : W),
      by fun_prop⟩).comp_right ψ

end IsENR

namespace IsGENR

variable {G : Type*} [Group G] [TopologicalSpace G] {X Y : Type*} [TopologicalSpace X]
  [MulAction G X] [TopologicalSpace Y] [MulAction G Y]

/-- Forgetting the action, a `G`-ENR is a Euclidean neighborhood retract. -/
theorem isENR (h : IsGENR G X) : IsENR X := h.imp id fun h ↦ h.isEuclideanNeighborhoodRetract

/-- The action on a `G`-ENR is continuous. -/
theorem continuousSMul (h : IsGENR G X) : ContinuousSMul G X := by
  rcases h with h | ⟨m, ρ, e, N, r, hρ, he, heG, -⟩
  · exact ⟨continuous_of_const fun p ↦ h.elim p.2⟩
  · refine ⟨he.isInducing.continuous_iff.2 ?_⟩
    have : (e ∘ fun p : G × X ↦ p.1 • p.2) = fun p ↦ orthogonalOp ρ p.1 (e p.2) :=
      funext fun p ↦ heG _ _
    rw [this]
    exact ((continuous_orthogonalOp ρ hρ).comp continuous_fst).clm_apply
      (he.continuous.comp continuous_snd)

/-- Restriction of a `G`-ENR along a continuous homomorphism. -/
theorem of_monoidHom {L : Type*} [Group L] [TopologicalSpace L] [MulAction L X] (φ : L →* G)
    (hφ : Continuous φ) (hφX : ∀ (l : L) (x : X), φ l • x = l • x) (h : IsGENR G X) :
    IsGENR L X :=
  h.imp id fun h ↦ h.of_monoidHom φ hφ hφX

/-- An equivariant retract of a `G`-ENR is a `G`-ENR. -/
theorem of_retract (h : IsGENR G X) {i : Y → X} {p : X → Y} (hi : Continuous i)
    (hp : Continuous p) (hpi : ∀ y, p (i y) = y) (hiG : ∀ (g : G) y, i (g • y) = g • i y)
    (hpG : ∀ (g : G) x, p (g • x) = g • p x) : IsGENR G Y := by
  rcases h with h | ⟨m, ρ, e, N, r, hρ, he, heG, hN, heN, hNG, hr, hre, hrG⟩
  · exact Or.inl ⟨fun y ↦ h.false (i y)⟩
  · have hii : IsEmbedding i := .of_leftInverse hpi hp hi
    exact Or.inr ⟨m, ρ, e ∘ i, N, p ∘ r, hρ, he.comp hii, fun g y ↦ by simp [hiG, heG], hN,
      (range_comp_subset_range i e).trans heN, hNG, hp.comp_continuousOn hr,
      fun y ↦ by simp [hre, hpi], fun g v hv ↦ by simp [hrG g v hv, hpG]⟩

/-- Spaces equivariantly homeomorphic to a `G`-ENR are `G`-ENRs. -/
theorem of_homeomorph (h : IsGENR G X) (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    IsGENR G Y :=
  h.of_retract e.symm.continuous e.continuous e.apply_symm_apply
    (fun g y ↦ e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])) he

/-- **Fixed point sets of `G`-ENRs.** For a subgroup `H`, the fixed point set `X^H` of a `G`-ENR is
an equivariant Euclidean neighborhood retract for the normalizer `NH`. -/
theorem fixedPoints (h : IsGENR G X) (H : Subgroup G) :
    IsGENR (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X) := by
  rcases isEmpty_or_nonempty (fixedSubMulAction H X) with hF | ⟨⟨x₀⟩⟩
  · exact Or.inl hF
  rcases h with h | ⟨m, ρ, e, N, r, hρ, he, heG, hN, heN, hNG, hr, hre, hrG⟩
  · exact (h.false x₀).elim
  classical
  obtain ⟨j, hj, hjG, V, hV, hjV, hVG, R, hR, hRG⟩ := exists_fixed_equivariant_retraction ρ H he heG
    hN heN hNG ⟨fun v ↦ r v, hr.domRestrict⟩ hre (fun g v ↦ hrG g v v.2)
  refine Or.inr ⟨_, (normalizerQuotientFixedHom ρ H).comp (QuotientGroup.mk' _), j, V,
    fun v ↦ if hv : v ∈ V then R ⟨v, hv⟩ else x₀,
    (continuous_normalizerQuotientFixedHom ρ H hρ).comp continuous_quotient_mk', hj,
    fun g y ↦ hjG (g : NormalizerQuotient H) y, hV, hjV,
    fun g v hv ↦ hVG (g : NormalizerQuotient H) v hv, ?_, fun y ↦ ?_, fun g v hv ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert R.continuous using 1
    exact funext fun v ↦ dite_eq_left v.2
  · exact (dite_eq_left (hjV (mem_range_self y))).trans (hR y)
  · have h1 : orthogonalOp ((normalizerQuotientFixedHom ρ H).comp (QuotientGroup.mk' _)) g v ∈ V :=
      hVG (g : NormalizerQuotient H) v hv
    have h2 : (fun v ↦ if hv : v ∈ V then R ⟨v, hv⟩ else x₀) v = R ⟨v, hv⟩ := dite_eq_left hv
    rw [h2]
    exact (dite_eq_left h1).trans (hRG (g : NormalizerQuotient H) ⟨v, hv⟩)

/-- **A `G`-ENR has finitely many orbit types** (tom Dieck, *Transformation Groups*, II (8.10),
p. 159), for a compact Lie group `G`. -/
theorem finite_range_orbitTypeOf [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) : (range (orbitTypeOf G : X → OrbitType G)).Finite := by
  rcases h with h | ⟨m, ρ, e, N, r, hρ, he, heG, -⟩
  · rw [range_eq_empty_iff.2 h]
    exact finite_empty
  · refine (finite_range_orbitTypeOf_orthogonalMulAction ρ hG hρ).subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨e x, congrArg OrbitType.mk ?_⟩
    ext g
    change orthogonalOp ρ g (e x) = e x ↔ g • x = x
    rw [← heG, he.injective.eq_iff]

end IsGENR

end TopComb
