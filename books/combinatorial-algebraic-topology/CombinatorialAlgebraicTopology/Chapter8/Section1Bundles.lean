module

public import CombinatorialAlgebraicTopology.Chapter6.Section2Examples
public import TopComb.Covering.FiberBundleHomotopy
public import TopComb.TransformationGroups.PrincipalBundleMaps
public import TopComb.TransformationGroups.SmoothBundles.InverseTangentBundle
public import TopComb.TransformationGroups.TwistedCircleBundle

/-!
# Chapter 8, Section 8.1: Locally trivial bundles

D. N. Kozlov, *Combinatorial Algebraic Topology*, pp. 111–113: 8.1–8.6.

A fibre bundle with fibre `F` is a continuous map `p : E → B` such that each point of `B` is in the
base set of a local trivialization `Bundle.Trivialization F p` (`definition_8_1`). The pullback
`φ^*E` is the space `InducedBundle p φ` of the pairs `(b, e)` with `φ(b) = p(e)`.
-/

@[expose] public section

noncomputable section

open Set Topology Function Bundle Manifold TauCeti TopComb TopComb.CircleTwist
open scoped unitInterval ContDiff

namespace CombinatorialAlgebraicTopology

/-! ### Fibre bundles -/

section Definition

variable {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]

private theorem exists_trivialization {p : E → B} (hp : Continuous p) {U : Set B} (hU : IsOpen U)
    [Nonempty (p ⁻¹' U)] (h : p ⁻¹' U ≃ₜ U × F) (hh : ∀ e, ((h e).1 : B) = p e) :
    ∃ τ : Trivialization F p, τ.baseSet = U := by
  have hUF : Nonempty (U × F) := ⟨h (Classical.arbitrary _)⟩
  have h1 : IsOpenEmbedding ((↑) : p ⁻¹' U → E) := (hU.preimage hp).isOpenEmbedding_subtypeVal
  have h2 : IsOpenEmbedding (Prod.map ((↑) : U → B) (id : F → F)) :=
    hU.isOpenEmbedding_subtypeVal.prodMap .id
  let φ := (h1.toOpenPartialHomeomorph _).symm.trans
    (h.toOpenPartialHomeomorph.trans (h2.toOpenPartialHomeomorph _))
  have hs : φ.source = p ⁻¹' U := by
    ext e
    simp [φ]
  have ht : φ.target = U ×ˢ univ := by
    ext x
    simp [φ]
  refine ⟨⟨φ, U, hU, hs, ht, fun e he => ?_⟩, rfl⟩
  rw [hs] at he
  have : (h1.toOpenPartialHomeomorph _).symm e = ⟨e, he⟩ :=
    h1.toOpenPartialHomeomorph_left_inv (x := ⟨e, he⟩)
  change ((h ((h1.toOpenPartialHomeomorph _).symm e)).1 : B) = p e
  rw [this, hh]

/-- **Definition 8.1** (p. 111). A continuous map `p : E → B` is a **locally trivial fibre bundle**
with fibre `F` if each point `x` of `B` has an open neighbourhood `U` with a homeomorphism
`p⁻¹(U) ≅ U × F` that turns `p` into the projection to `U`. This holds if and only if each point of
`B` is in the base set of a local trivialization of `p` with fibre `F`. -/
theorem definition_8_1 {p : E → B} (hp : Continuous p) :
    (∀ x, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∃ h : p ⁻¹' U ≃ₜ U × F, ∀ e, ((h e).1 : B) = p e) ↔
      ∀ x, ∃ τ : Trivialization F p, x ∈ τ.baseSet := by
  constructor
  · intro H x
    obtain ⟨U, hU, hx, h, hh⟩ := H x
    by_cases hne : Nonempty (p ⁻¹' U)
    · obtain ⟨τ, rfl⟩ := exists_trivialization hp hU h hh
      exact ⟨τ, hx⟩
    · -- the fibre and hence the total space are empty
      have hF : IsEmpty F := ⟨fun y => hne ⟨h.symm (⟨x, hx⟩, y)⟩⟩
      have hE : IsEmpty E := ⟨fun e => by
        obtain ⟨V, -, hV, k, -⟩ := H (p e)
        exact hF.false (k ⟨e, hV⟩).2⟩
      let φ : E ≃ₜ B × F := Homeomorph.empty
      exact ⟨⟨φ.toOpenPartialHomeomorph, univ, isOpen_univ, rfl, univ_prod_univ.symm,
        fun e => (hE.false e).elim⟩, mem_univ x⟩
  · intro H x
    obtain ⟨τ, hτ⟩ := H x
    exact ⟨τ.baseSet, τ.open_baseSet, hτ, τ.preimageHomeomorph Subset.rfl, fun e => by
      rw [τ.preimageHomeomorph_apply]⟩

/-- **The trivial bundle** (p. 112): the projection `B × F → B` is a fibre bundle with fibre `F`. -/
theorem definition_8_1_trivial (x : B) :
    ∃ τ : Trivialization F (Prod.fst : B × F → B), x ∈ τ.baseSet :=
  ⟨⟨(Homeomorph.refl (B × F)).toOpenPartialHomeomorph, univ, isOpen_univ, rfl,
    univ_prod_univ.symm, fun _ _ => rfl⟩, mem_univ x⟩

end Definition

/-! ### Examples of fibre bundles -/

private theorem natCard_eq_two {X : Type*} {a b : X} (hab : b ≠ a) (h : ∀ x, x = a ∨ x = b) :
    Nat.card X = 2 :=
  (Nat.card_eq_two_iff' a).2 ⟨b, hab, fun x hx => (h x).resolve_left hx⟩

private theorem natCard_sphere : Nat.card (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine natCard_eq_two (a := e) (b := -e) (fun h => ?_) fun x => ?_
  · have := congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 => y.1 0) h
    norm_num [e] at this
  · have hx : |x.1 0| = 1 := by
      have := mem_sphere_zero_iff_norm.1 x.2
      rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at this
    refine (eq_or_eq_neg_of_abs_eq hx).imp (fun h => ?_) fun h => ?_ <;>
    · refine Subtype.ext (PiLp.ext fun i => ?_)
      rw [Subsingleton.elim i 0]
      simpa [e] using h

/-- **Example 8.2 (1)** (p. 112): the squaring map `S¹ → S¹`, `z ↦ z²`, is a fibre bundle with fibre
`S⁰`. -/
theorem example_8_2_1 :
    Continuous (fun z : Circle => z ^ 2) ∧
      ∀ w : Circle, ∃ τ : Trivialization (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (fun z : Circle => z ^ 2), w ∈ τ.baseSet := by
  refine ⟨by fun_prop, fun w => ?_⟩
  have hcov := (Circle.isQuotientCoveringMap_npow 2).isCoveringMap
  obtain ⟨v, rfl⟩ := (Circle.isQuotientCoveringMap_npow 2).surjective w
  have hv (z : (fun z : Circle => z ^ 2) ⁻¹' {v ^ 2}) : (z : Circle) = v ∨ (z : Circle) = -v := by
    have h : ((z : Circle) : ℂ) ^ 2 = (v : ℂ) ^ 2 := congrArg (fun z : Circle => (z : ℂ)) z.2
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 h).imp Circle.ext Circle.ext
  have hcard : Nat.card ((fun z : Circle => z ^ 2) ⁻¹' {v ^ 2}) = 2 := by
    refine natCard_eq_two (a := ⟨v, rfl⟩) (b := ⟨-v, neg_sq v⟩) (fun h => ?_) fun z =>
      (hv z).imp Subtype.ext Subtype.ext
    have h1 : -(v : ℂ) = v :=
      congrArg (fun z : (fun z : Circle => z ^ 2) ⁻¹' {v ^ 2} => ((z : Circle) : ℂ)) h
    exact v.coe_ne_zero (self_eq_neg.1 h1.symm)
  have : Finite ((fun z : Circle => z ^ 2) ⁻¹' {v ^ 2}) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_sphere]; omega)
  let φ : ((fun z : Circle => z ^ 2) ⁻¹' {v ^ 2}) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    (Finite.card_eq.1 (hcard.trans natCard_sphere.symm)).some.toHomeomorphOfDiscrete
  have : Nonempty ((fun z : Circle => z ^ 2) ⁻¹' {v ^ 2}) := ⟨⟨v, rfl⟩⟩
  exact ⟨(hcov (v ^ 2)).toTrivialization.transFiberHomeomorph φ,
    (hcov (v ^ 2)).mem_toTrivialization_baseSet⟩

/-- **Example 8.2 (2)** (p. 112): the projection `p` of the Möbius band to its middle circle is a
fibre bundle with fibre `[0, 1]`. The Möbius band is the quotient of `[0, 1] × [0, 1]` by
`(0, x) ∼ (1, 1 - x)`, the projection is `[t, x] ↦ exp(2πit)`, and the map `m`, with
`m(exp(2πit)) = [t, 1/2]`, embeds the circle as the middle circle of the band. -/
theorem example_8_2_2 :
    ∃ p : C(MoebiusBand, Circle),
      (∀ t x : I, p (Quot.mk _ (t, x)) = Circle.exp (2 * Real.pi * t)) ∧
      (∀ z, ∃ τ : Trivialization I p, z ∈ τ.baseSet) ∧
      ∃ m : C(Circle, MoebiusBand), IsEmbedding m ∧ (∀ z, p (m z) = z) ∧
        ∀ t : I, m (Circle.exp (2 * Real.pi * t)) =
          Quot.mk _ (t, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  have hx : unitInterval.symm ⟨1 / 2, by norm_num, by norm_num⟩ =
      (⟨1 / 2, by norm_num, by norm_num⟩ : I) := Subtype.ext (by norm_num)
  refine ⟨TwistedCircleBundle.proj unitInterval.symm, fun _ _ => rfl, fun z => ?_,
    TwistedCircleBundle.fixedSection unitInterval.symm hx,
    TwistedCircleBundle.isEmbedding_fixedSection _ hx, TwistedCircleBundle.proj_fixedSection _ hx,
    TwistedCircleBundle.fixedSection_expI _ hx⟩
  obtain ⟨c, h0, h1, hz⟩ :=
    TwistedCircleBundle.exists_chart unitInterval.symm_involutive unitInterval.continuous_symm z
  exact ⟨_, hz⟩

/-! ### Vector bundles -/

/-- **Example 8.3 (1)** (p. 112): the twisted line bundle over the circle. The total space is the
quotient of `[0, 1] × ℝ` by `(0, x) ∼ (1, -x)`, with the projection `p : [t, x] ↦ exp(2πit)`. It is
a vector bundle: for each `t`, the map `x ↦ [t, x]` is a bijection from `ℝ` to the fibre over
`exp(2πit)`, and each point of the circle is in the base set of a local trivialization which is a
linear isomorphism on every fibre. It is not isomorphic to the trivial bundle `S¹ × ℝ → S¹`: there
is not even a homeomorphism of the total spaces over a map `g` of the circle. -/
theorem example_8_3_1 :
    (∀ t : I, BijOn (TwistedCircleBundle.mk (fun x : ℝ => -x) t) univ
      (TwistedCircleBundle.proj (fun x : ℝ => -x) ⁻¹' {Circle.exp (2 * Real.pi * t)})) ∧
    (∀ z, ∃ τ : Trivialization ℝ (TwistedCircleBundle.proj fun x : ℝ => -x), z ∈ τ.baseSet ∧
      ∀ t : I, Circle.exp (2 * Real.pi * t) ∈ τ.baseSet → ∃ L : ℝ ≃ₗ[ℝ] ℝ, ∀ x,
        τ (TwistedCircleBundle.mk _ t x) = (Circle.exp (2 * Real.pi * t), L x)) ∧
    ∀ (g : Circle → Circle) (h : TwistedCircleBundle (fun x : ℝ => -x) ≃ₜ Circle × ℝ),
      ¬ ∀ e, (h e).1 = g (TwistedCircleBundle.proj _ e) := by
  refine ⟨TwistedCircleBundle.bijOn_mk neg_neg, fun z => ?_,
    TwistedCircleBundle.not_homeomorph_neg⟩
  · obtain ⟨c, h0, h1, hz⟩ :=
      TwistedCircleBundle.exists_chart (ι := fun x : ℝ => -x) neg_neg continuous_neg z
    refine ⟨_, hz, fun t _ => ?_⟩
    rcases lt_or_ge c t with h | h
    · exact ⟨.refl ℝ ℝ, fun x => congrArg (Prod.mk _) (TwistedCircleBundle.side_of_lt h)⟩
    · exact ⟨.neg ℝ, fun x => congrArg (Prod.mk _) (TwistedCircleBundle.side_of_le h)⟩

section Tangent

variable {n t : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

private abbrev tangentSet (f : SmoothEmbedding (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin t)) ∞ M
    (EuclideanSpace ℝ (Fin t))) : Set (M × EuclideanSpace ℝ (Fin t)) :=
  {q | q.2 ∈ (embeddingDifferential f q.1).range}

private theorem exists_tangentHomeomorph (f : SmoothEmbedding (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin t))
      ∞ M (EuclideanSpace ℝ (Fin t))) :
    ∃ Φ : TangentBundle (𝓡 n) M ≃ₜ tangentSet f, ∀ v,
      (Φ v : M × EuclideanSpace ℝ (Fin t)) = (v.proj, embeddingDifferential f v.proj v.2) := by
  let _ := normalFiberBundle f
  let D := tangentNormalDiffeomorph f (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin t)))
  let g : TotalSpace (EuclideanSpace ℝ (Fin n) × NormalModelSpace (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin t))) (TangentSpace (𝓡 n) (M := M) ×ᵇ EmbeddingNormalSpace f) →
      TangentBundle (𝓡 n) M := fun e => ⟨e.proj, e.2.1⟩
  let i : tangentSet f → TangentBundle (𝓡 n) M := fun q => g (D.symm q.1)
  let j : TangentBundle (𝓡 n) M → tangentSet f :=
    fun v => ⟨(v.proj, embeddingDifferential f v.proj v.2), ⟨v.2, rfl⟩⟩
  have hD (x : M) (v : TangentSpace (𝓡 n) x) :
      D ⟨x, (v, 0)⟩ = (x, embeddingDifferential f x v) := by
    refine (tangentNormalDiffeomorph_apply f _ _).trans (Prod.ext rfl ?_)
    change embeddingDifferential f x v + normalLift f _ x 0 = _
    rw [map_zero, add_zero]
  have hi (x : M) (v : TangentSpace (𝓡 n) x) :
      i ⟨(x, embeddingDifferential f x v), ⟨v, rfl⟩⟩ = ⟨x, v⟩ := by
    have h : D.symm (x, embeddingDifferential f x v) = ⟨x, (v, 0)⟩ := by
      rw [← hD, D.symm_apply_apply]
    exact congrArg g h
  have hc : Continuous i :=
    continuous_fst.comp ((FiberBundle.Prod.isInducing_diag _ _ _ _).continuous.comp
      (D.symm.contMDiff.continuous.comp continuous_subtype_val))
  refine ⟨{ toFun := j
            invFun := i
            left_inv := fun v => hi v.proj v.2
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := hc }, fun _ => rfl⟩
  · rintro ⟨⟨x, w⟩, hw⟩
    obtain ⟨v, hv⟩ := hw
    change embeddingDifferential f x v = w at hv
    subst hv
    exact congrArg j (hi x v)
  · exact ((FiberBundle.continuous_proj _ _).prodMk
      (contMDiff_embeddingDifferential f).continuous).subtype_mk _

/-- **Example 8.3 (2)** (p. 113), the tangent bundle. For a smooth `n`-manifold `M` with a smooth
embedding `f : M → ℝᵗ`, let `E ⊆ M × ℝᵗ` be the set of the pairs `(x, w)` such that `w` is in the
tangent space of `M` at `x`, i.e. in the image of the differential of `f` at `x`. The projection
`E → M` is a fibre bundle with fibre `ℝⁿ`, with local trivializations which are linear on the
fibres. It is isomorphic to the tangent bundle `TM`, which is defined without an embedding, by the
map `(x, v) ↦ (x, df_x(v))`. -/
theorem example_8_3_2 (f : SmoothEmbedding (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin t)) ∞ M
      (EuclideanSpace ℝ (Fin t))) :
    (∃ Φ : TangentBundle (𝓡 n) M ≃ₜ
        {q : M × EuclideanSpace ℝ (Fin t) | q.2 ∈ (embeddingDifferential f q.1).range},
      ∀ v, (Φ v : M × EuclideanSpace ℝ (Fin t)) =
        (v.proj, mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin t)) f v.proj v.2)) ∧
    ∀ x : M, ∃ τ : Trivialization (EuclideanSpace ℝ (Fin n))
        (fun q : {q : M × EuclideanSpace ℝ (Fin t) | q.2 ∈ (embeddingDifferential f q.1).range} =>
          q.1.1), x ∈ τ.baseSet ∧
        ∀ y ∈ τ.baseSet, IsLinearMap ℝ fun w : (embeddingDifferential f y).range =>
          (τ ⟨(y, w), w.2⟩).2 := by
  obtain ⟨Φ, hΦ⟩ := exists_tangentHomeomorph f
  refine ⟨⟨Φ, hΦ⟩, fun x => ?_⟩
  let τ₀ := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) x
  have hproj : (fun q : tangentSet f => q.1.1) =
      TotalSpace.proj (F := EuclideanSpace ℝ (Fin n)) ∘ Φ.symm := by
    funext q
    obtain ⟨v, rfl⟩ := Φ.surjective q
    rw [comp_apply, Φ.symm_apply_apply, hΦ]
  change ∃ τ : Trivialization (EuclideanSpace ℝ (Fin n)) (fun q : tangentSet f => q.1.1), _
  rw [hproj]
  refine ⟨τ₀.compHomeomorph Φ.symm, FiberBundle.mem_baseSet_trivializationAt' x, fun y hy => ?_⟩
  have hsymm (v : TangentSpace (𝓡 n) y) :
      Φ.symm ⟨(y, embeddingDifferential f y v), ⟨v, rfl⟩⟩ = ⟨y, v⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hΦ ⟨y, v⟩).symm
  have key (w : (embeddingDifferential f y).range) (v : TangentSpace (𝓡 n) y)
      (hv : embeddingDifferential f y v = w) :
      ((τ₀.compHomeomorph Φ.symm) ⟨(y, w), w.2⟩).2 = (τ₀ ⟨y, v⟩).2 := by
    obtain ⟨w, hw⟩ := w
    change _ = w at hv
    subst hv
    exact congrArg (fun e => (τ₀ e).2) (hsymm v)
  have hlin := τ₀.linear ℝ hy
  constructor
  · intro w w'
    obtain ⟨v, hv⟩ := w.2
    obtain ⟨v', hv'⟩ := w'.2
    rw [key w v hv, key w' v' hv', key (w + w') (v + v')
      ((map_add (embeddingDifferential f y) v v').trans (congrArg₂ (· + ·) hv hv'))]
    exact hlin.map_add v v'
  · intro c w
    obtain ⟨v, hv⟩ := w.2
    rw [key w v hv, key (c • w) (c • v)
      ((map_smul (embeddingDifferential f y) c v).trans (congrArg (c • ·) hv))]
    exact hlin.map_smul c v

end Tangent

/-! ### Bundle maps -/

section Maps

variable {E E₁ E₂ E₃ B B' B₁ B₂ B₃ F : Type*} [TopologicalSpace E] [TopologicalSpace E₁]
  [TopologicalSpace E₂] [TopologicalSpace E₃] [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace B₃] [TopologicalSpace F]

/-- **Definition 8.4** (p. 113), the pullback. Let `p : E → B` be a fibre bundle with fibre `F` and
`φ : B' → B` a continuous map. The pullback `φ^*E` is the subspace of `B' × E` of the pairs `(b, e)`
with `φ(b) = p(e)`; with the projection to `B'` it is again a fibre bundle with fibre `F`. -/
theorem definition_8_4 {p : E → B} (h : ∀ b, ∃ τ : Trivialization F p, b ∈ τ.baseSet)
    {φ : B' → B} (hφ : Continuous φ) :
    (∃ e : InducedBundle p φ ≃ₜ {z : B' × E | φ z.1 = p z.2}, ∀ z, (e z : B' × E).1 = z.proj) ∧
    Continuous (InducedBundle.proj : InducedBundle p φ → B') ∧
      ∀ b, ∃ τ : Trivialization F (InducedBundle.proj : InducedBundle p φ → B'), b ∈ τ.baseSet := by
  refine ⟨⟨Homeomorph.refl _, fun _ => rfl⟩, InducedBundle.continuous_proj, fun b => ?_⟩
  obtain ⟨τ, hτ⟩ := h (φ b)
  exact ⟨inducedTrivialization τ hφ hτ, hτ⟩

/-- **Definition 8.5** (p. 113). A **bundle map** from `p₁ : E₁ → B₁` to `p₂ : E₂ → B₂` is a pair of
continuous maps `f_E : E₁ → E₂` and `f_B : B₁ → B₂` with `p₂ ∘ f_E = f_B ∘ p₁` such that, for each
`b ∈ B₁`, the restriction `p₁⁻¹(b) → p₂⁻¹(f_B(b))` of `f_E` is a homeomorphism. -/
structure IsBundleMap (p₁ : E₁ → B₁) (p₂ : E₂ → B₂) (fE : E₁ → E₂) (fB : B₁ → B₂) : Prop where
  /-- The map of the total spaces is continuous. -/
  continuous_total : Continuous fE
  /-- The map of the base spaces is continuous. -/
  continuous_base : Continuous fB
  /-- The diagram commutes. -/
  comm : ∀ e, p₂ (fE e) = fB (p₁ e)
  /-- The restrictions to the fibres are homeomorphisms. -/
  isHomeomorph_fiber : ∀ b, IsHomeomorph (MapsTo.restrict fE (p₁ ⁻¹' {b}) (p₂ ⁻¹' {fB b})
    fun e he => (comm e).trans (congrArg fB he))

/-- **The category of bundles** (p. 113): the identity is a bundle map, and the composition of two
bundle maps is a bundle map. -/
theorem definition_8_5 {p₁ : E₁ → B₁} {p₂ : E₂ → B₂} {p₃ : E₃ → B₃} :
    IsBundleMap p₁ p₁ id id ∧ ∀ {fE : E₁ → E₂} {fB : B₁ → B₂} {gE : E₂ → E₃} {gB : B₂ → B₃},
      IsBundleMap p₁ p₂ fE fB → IsBundleMap p₂ p₃ gE gB →
        IsBundleMap p₁ p₃ (gE ∘ fE) (gB ∘ fB) := by
  refine ⟨⟨continuous_id, continuous_id, fun _ => rfl, fun b => ?_⟩, fun hf hg =>
    ⟨hg.continuous_total.comp hf.continuous_total, hg.continuous_base.comp hf.continuous_base,
      fun e => (hg.comm _).trans (congrArg _ (hf.comm e)), fun b => ?_⟩⟩
  · exact (Homeomorph.refl _).isHomeomorph
  · exact (hg.isHomeomorph_fiber _).comp (hf.isHomeomorph_fiber b)

/-- **Definition 8.6** (p. 113). A bundle map `(f_E, f_B)` is a **bundle isomorphism** if both maps
are homeomorphisms. This holds if and only if it has an inverse in the category of bundles: a bundle
map `(g_E, g_B)` such that both compositions are the identities. -/
theorem definition_8_6 {p₁ : E₁ → B₁} {p₂ : E₂ → B₂} {fE : E₁ → E₂} {fB : B₁ → B₂}
    (hf : IsBundleMap p₁ p₂ fE fB) :
    (IsHomeomorph fE ∧ IsHomeomorph fB) ↔
      ∃ (gE : E₂ → E₁) (gB : B₂ → B₁), IsBundleMap p₂ p₁ gE gB ∧ gE ∘ fE = id ∧ fE ∘ gE = id ∧
        gB ∘ fB = id ∧ fB ∘ gB = id := by
  constructor
  · rintro ⟨h1, h2⟩
    let φ := h1.homeomorph
    let ψ := h2.homeomorph
    have hc (e : E₂) : p₁ (φ.symm e) = ψ.symm (p₂ e) := by
      rw [Homeomorph.eq_symm_apply]
      exact (hf.comm _).symm.trans (congrArg p₂ (φ.apply_symm_apply e))
    refine ⟨φ.symm, ψ.symm, ⟨φ.symm.continuous, ψ.symm.continuous, hc, fun b => ?_⟩,
      φ.symm_comp_self, φ.self_comp_symm, ψ.symm_comp_self, ψ.self_comp_symm⟩
    have hm : MapsTo φ (p₁ ⁻¹' {ψ.symm b}) (p₂ ⁻¹' {b}) := fun e he =>
      (hf.comm e).trans ((congrArg fB he).trans (ψ.apply_symm_apply b))
    exact Homeomorph.isHomeomorph
      { toFun := MapsTo.restrict φ.symm (p₂ ⁻¹' {b}) (p₁ ⁻¹' {ψ.symm b})
          fun e he => (hc e).trans (congrArg ψ.symm he)
        invFun := hm.restrict
        left_inv := fun e => Subtype.ext (φ.apply_symm_apply e)
        right_inv := fun e => Subtype.ext (φ.symm_apply_apply e)
        continuous_toFun := φ.symm.continuous.restrict _
        continuous_invFun := φ.continuous.restrict _ }
  · rintro ⟨gE, gB, hg, h1, h2, h3, h4⟩
    exact ⟨Homeomorph.isHomeomorph ⟨⟨fE, gE, congrFun h1, congrFun h2⟩, hf.continuous_total,
        hg.continuous_total⟩,
      Homeomorph.isHomeomorph ⟨⟨fB, gB, congrFun h3, congrFun h4⟩, hf.continuous_base,
        hg.continuous_base⟩⟩

end Maps

end CombinatorialAlgebraicTopology
