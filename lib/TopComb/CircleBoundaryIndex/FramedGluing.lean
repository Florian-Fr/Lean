module

public import TopComb.CircleBoundaryIndex.OpenCollars
public import TopComb.KTheory.FixedPointRepresentationExamples.ConnectedSumFramings

@[expose] public section

/-!
# Framings of a manifold glued along collars

Let `Y = X₁ ∪ X₂` be glued along the necks of open collars over `S`. Two framings of `X₁` and `X₂`
are compared by a family `g_y : W₁ → W₂` of isomorphisms, `y ∈ S`. If `g` is homotopic to a constant
family over an open subset `O` of `S`, then `Y` has a framing outside of the points of `S ∖ O` in
the middle of the neck.

* `TopComb.IsFraming`: framings as families of maps;
* `TopComb.IsFraming.exists_comparison`: the comparison of two framings;
* `TopComb.OpenCollar.exists_extension`: the extension of a family over the collar;
* `TopComb.OpenCollar.hasFraming_gluing`: the framing of `Y`.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Bundle

open scoped ContDiff Manifold

namespace TopComb

section Comparison

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']

/-- **A framing** `θ_x : T_x M ⊕ V ≅ W`: a continuous family of isomorphisms. -/
def IsFraming (θ : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] W) : Prop :=
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  (∀ x, Bijective (θ x)) ∧ Continuous fun q : TangentBundle I M × V => θ q.1.proj (q.1.2, q.2)

/-- **The inverse of a framing** depends continuously on the point and the vector. -/
theorem IsFraming.continuous_symm {θ : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] W} (h : IsFraming θ) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    Continuous fun p : M × W ↦ ((⟨p.1, ((LinearEquiv.ofBijective (θ p.1) (h.1 p.1)).symm p.2).1⟩ :
      TangentBundle I M), ((LinearEquiv.ofBijective (θ p.1) (h.1 p.1)).symm p.2).2) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let D := tangentBundleOf I M
  let P := TopVectorBundle.product ℝ M V
  let φ := TopVectorBundle.productHomeomorph ℝ M V
  let Φ : D.Total ≃ₜ TangentBundle I M :=
    TopVectorBundle.ofVectorBundleHomeomorph ℝ E (TangentSpace I : M → Type)
  let ψ := TopVectorBundle.productHomeomorph ℝ M W
  let T : D.whitneySum P ⟶ TopVectorBundle.product ℝ M W :=
    { app := θ
      continuous_total := by
        have h1 : Continuous fun e : (D.whitneySum P).Total => θ e.proj e.2 :=
          h.2.comp ((Φ.continuous.comp (D.continuous_whitneyFst P)).prodMk
            (continuous_snd.comp (φ.continuous.comp (D.continuous_whitneySnd P))))
        exact ψ.symm.continuous.comp ((D.whitneySum P).continuous_proj.prodMk h1) }
  have h1 := TopVectorBundle.Hom.continuous_inverse T
    (fun x ↦ (LinearEquiv.ofBijective (θ x) (h.1 x)).symm.toLinearMap)
    (fun x v ↦ (LinearEquiv.ofBijective (θ x) (h.1 x)).apply_symm_apply v)
    (fun x v ↦ (LinearEquiv.ofBijective (θ x) (h.1 x)).symm_apply_apply v)
  have h2 := h1.comp ψ.symm.continuous
  have h3 := continuous_snd.comp (φ.continuous.comp ((D.continuous_whitneySnd P).comp h2))
  exact (Φ.continuous.comp ((D.continuous_whitneyFst P).comp h2)).prodMk h3

omit [FiniteDimensional ℝ W'] in
/-- **The comparison of two framings** is a continuous family of isomorphisms. -/
theorem IsFraming.exists_comparison {θ : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] W}
    {θ' : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] W'} (h : IsFraming θ) (h' : IsFraming θ') :
    ∃ L : M → W ≃ₗ[ℝ] W', IsContinuousFamily L ∧ ∀ x q, L x (θ x q) = θ' x q :=
  ⟨fun x ↦ (LinearEquiv.ofBijective (θ x) (h.1 x)).symm.trans (.ofBijective (θ' x) (h'.1 x)),
    h'.2.comp h.continuous_symm, fun x q ↦ congrArg (θ' x)
      ((LinearEquiv.ofBijective (θ x) (h.1 x)).symm_apply_apply q)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The pull-back of a framing** along a local diffeomorphism. -/
theorem IsFraming.comp_isLocalDiffeomorph {H' M' : Type} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {θ : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] W} (h : IsFraming θ) {e : M' → M}
    (he : IsLocalDiffeomorph I' I ∞ e) :
    IsFraming fun x : M' ↦ θ (e x) ∘ₗ LinearMap.prodMap (mfderiv I' I e x).toLinearMap .id := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I' 1 M' := .of_le (n := ∞) (by simp)
  have hb : ∀ x, Bijective (mfderiv I' I e x) := fun x ↦ by
    rw [← he.mfderivToContinuousLinearEquiv_coe (by simp) x]
    exact ContinuousLinearEquiv.bijective _
  exact ⟨fun x ↦ (h.1 _).comp ((hb x).prodMap bijective_id),
    h.2.comp ((((he.contMDiff.continuous_tangentMap (by simp)).comp continuous_fst)).prodMk
      continuous_snd)⟩

end Comparison

section Extension

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {W W' : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- **The extension of a family over a collar.** Let `h` be a homotopy, over the open subset
`{ρ > 0}` of `S`, from a family `g_y` to a constant family. There is a family `L` on `X`
which is `g_y` at the points `(ε / 2, y)` with `ρ(y) > 0`, and which is continuous on `{f ≥ ε / 2}`
outside of the points `(ε / 2, y)` with `ρ(y) = 0`. -/
theorem OpenCollar.exists_extension (c : OpenCollar X S) {ρ : S → ℝ} (hρ : Continuous ρ)
    (hρ₁ : ∀ y, ρ y ≤ 1) {h : ℝ → {y : S // 0 < ρ y} → W ≃ₗ[ℝ] W'} {a : W ≃ₗ[ℝ] W'}
    (hh : IsContinuousFamily fun p : ℝ × {y : S // 0 < ρ y} ↦ h p.1 p.2) (h₁ : ∀ y, h 1 y = a) :
    ∃ L : X → W ≃ₗ[ℝ] W', (∀ y : {y : S // 0 < ρ y}, L (c.slice y) = h 0 y) ∧
      ContinuousOn (fun p : X × W ↦ L p.1 p.2)
        {p | c.size / 2 ≤ c.dist p.1 ∧ ∀ y, ρ y ≤ 0 → p.1 ≠ c.slice y} := by
  classical
  let u : X → ℝ := fun x ↦ min 1 ((c.dist x - c.size / 2) / (c.size / 4 * ρ (c.proj x)))
  let L : X → W ≃ₗ[ℝ] W' := fun x ↦
    if hx : 0 < ρ (c.proj x) ∧ c.dist x < c.size then h (u x) ⟨c.proj x, hx.1⟩ else a
  have hs := c.size_pos
  refine ⟨L, fun y ↦ ?_, ?_⟩
  · have d1 : c.dist (c.slice y) = c.size / 2 :=
      c.dist_param _ _ (half_pos hs) (half_lt_self hs)
    have d2 : c.proj (c.slice y) = y := c.proj_param _ _ (half_pos hs) (half_lt_self hs)
    have hx : 0 < ρ (c.proj (c.slice y)) ∧ c.dist (c.slice y) < c.size :=
      ⟨d2.symm ▸ y.2, d1 ▸ half_lt_self hs⟩
    refine (dite_eq_left hx).trans ?_
    have d3 : u (c.slice y) = 0 := by simp [u, d1]
    rw [d3]
    exact congrArg (h 0) (Subtype.ext d2)
  · -- the set on which the family is constant
    let B : Set X := {x | 3 / 4 * c.size < c.dist x} ∪
      {x | c.dist x < c.size ∧ c.size / 4 * ρ (c.proj x) < c.dist x - c.size / 2}
    have hB : IsOpen B := by
      refine (isOpen_lt continuous_const c.continuous_dist).union ?_
      have h1 : ContinuousOn (fun x ↦ (c.size / 4 * ρ (c.proj x), c.dist x - c.size / 2))
          c.collarSet := (continuousOn_const.mul (hρ.comp_continuousOn c.continuousOn_proj)).prodMk
        (c.continuous_dist.sub continuous_const).continuousOn
      exact h1.isOpen_inter_preimage c.isOpen_collarSet (isOpen_lt continuous_fst continuous_snd)
    have hBL : ∀ x ∈ B, L x = a := fun x hx ↦ by
      by_cases hx' : 0 < ρ (c.proj x) ∧ c.dist x < c.size
      · refine (dite_eq_left hx').trans ?_
        have h2 : c.size / 4 * ρ (c.proj x) ≤ c.dist x - c.size / 2 := by
          rcases hx with hx | hx
          · have := hρ₁ (c.proj x)
            have h3 : 3 / 4 * c.size < c.dist x := hx
            nlinarith
          · exact hx.2.le
        have h3 : u x = 1 := min_eq_left <| (one_le_div (by have := hx'.1; positivity)).2 h2
        rw [h3, h₁]
      · exact dite_eq_right hx'
    intro p hp
    by_cases hx : 0 < ρ (c.proj p.1) ∧ c.dist p.1 < c.size
    · -- near `p` the family is given by the homotopy
      let A : Set X := {x | x ∈ c.collarSet ∧ 0 < ρ (c.proj x)}
      have hA : IsOpen A :=
        (hρ.comp_continuousOn c.continuousOn_proj).isOpen_inter_preimage c.isOpen_collarSet
          isOpen_Ioi
      have hpr : Continuous fun x : A ↦ c.proj x :=
        continuousOn_iff_continuous_domRestrict.1 (c.continuousOn_proj.mono fun x hx ↦ hx.1)
      have hu : Continuous fun x : A ↦ u x := by
        have := c.continuous_dist
        refine continuous_const.min (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_)
        have := x.2.2
        positivity
      have h1 : Continuous fun q : A × W ↦ L q.1 q.2 := by
        have h2 : Continuous fun q : A × W ↦ h (u q.1) ⟨c.proj q.1, q.1.2.2⟩ q.2 :=
          hh.continuous.comp ((((hu.comp continuous_fst).prodMk
            ((hpr.comp continuous_fst).subtype_mk _))).prodMk continuous_snd)
        refine h2.congr fun q ↦ ?_
        have hq : 0 < ρ (c.proj q.1) ∧ c.dist q.1 < c.size := ⟨q.1.2.2, q.1.2.1⟩
        have h3 : L q.1 = h (u q.1) ⟨c.proj q.1, q.1.2.2⟩ := dite_eq_left hq
        rw [h3]
      have h3 : IsOpenEmbedding (Prod.map (Subtype.val : A → X) (id : W → W)) :=
        hA.isOpenEmbedding_subtypeVal.prodMap .id
      have h4 : ContinuousAt (fun p : X × W ↦ L p.1 p.2) (Prod.map (Subtype.val : A → X)
          (id : W → W) (⟨p.1, hx.2, hx.1⟩, p.2)) :=
        h3.continuousAt_iff.1 (h1.continuousAt (x := ((⟨p.1, hx.2, hx.1⟩ : A), p.2)))
      exact h4.continuousWithinAt
    · have hpB : p.1 ∈ B := by
        by_cases h1 : c.dist p.1 < c.size
        · have h2 : ρ (c.proj p.1) ≤ 0 := not_lt.1 fun h ↦ hx ⟨h, h1⟩
          refine .inr ⟨h1, ?_⟩
          have h3 : c.size / 2 ≠ c.dist p.1 := fun h ↦ hp.2 _ h2 (by
            refine (c.param_dist p.1 h1).symm.trans ?_
            rw [← h]
            rfl)
          have h4 := lt_of_le_of_ne hp.1 h3
          nlinarith
        · exact .inl (by change _ < _; linarith [not_lt.1 h1])
      refine ContinuousAt.continuousWithinAt ?_
      have h5 : ContinuousAt (fun p : X × W ↦ a p.2) p :=
        (a.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd).continuousAt
      refine h5.congr ?_
      filter_upwards [(hB.preimage continuous_fst).mem_nhds hpB] with q hq
      rw [hBL q.1 hq]

end Extension

section Gluing

variable {E H S X₁ X₂ Y V W₁ W₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace S]
  [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y] [ChartedSpace E X₁]
  [ChartedSpace E X₂] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ X₁] [IsManifold 𝓘(ℝ, E) ∞ X₂]
  [IsManifold 𝓘(ℝ, E) ∞ Y] [T2Space Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  {c₁ : OpenCollar X₁ S} {c₂ : OpenCollar X₂ S} {h : c₁.size = c₂.size}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X₁] [IsManifold 𝓘(ℝ, E) ∞ Y] [T2Space Y] in
/-- The inverse of an open embedding which is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_invFun [Nonempty X₁] {s : X₁ → Y} (o : IsOpenEmbedding s)
    (d : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s) (x : X₁) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (invFun s) (s x) := by
  refine IsLocalDiffeomorphAt.of_comp_right ?_ (d x)
  rw [invFun_comp o.injective]
  exact (Diffeomorph.refl 𝓘(ℝ, E) X₁ ∞).isLocalDiffeomorph x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X₁] [IsManifold 𝓘(ℝ, E) ∞ X₂]
  [IsManifold 𝓘(ℝ, E) ∞ Y] [T2Space Y] in
/-- The gluing map is smooth on the collar. -/
theorem OpenCollar.contMDiffAt_neck [Nonempty X₂] {s₁ : X₁ → Y} {s₂ : X₂ → Y}
    (o₂ : IsOpenEmbedding s₂)
    (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁) (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂)
    (hs : ∀ x y, s₁ x = s₂ y ↔ x ∈ c₁.collarSet ∧ c₁.neck c₂ h x = y) {x : X₁}
    (hx : x ∈ c₁.collarSet) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c₁.neck c₂ h) x := by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (invFun s₂) (s₁ x) := by
    rw [(hs x _).2 ⟨hx, rfl⟩]
    exact isLocalDiffeomorphAt_invFun o₂ d₂ _
  refine (h1.contMDiffAt.comp x (d₁ x).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [c₁.isOpen_collarSet.mem_nhds hx] with y hy
  rw [comp_apply, (hs y _).2 ⟨hy, rfl⟩]
  exact (leftInverse_invFun o₂.injective _).symm

omit [FiniteDimensional ℝ E] in
/-- **Framings of a glued manifold.** Let `Y = X₁ ∪ X₂` be glued along the necks of open collars
over `S`, let `θ₁` and `θ₂` be framings of `X₁` and `X₂`, and let `ρ : S → [0, 1]` be a map. Let the
family `g_y : W₁ → W₂`, `ρ(y) > 0`, that compares `θ₁` and `θ₂` at the point `(ε / 2, y)`, be
homotopic to a constant family. Then the open subset of `Y` without the points `(ε / 2, y)`,
`ρ(y) ≤ 0`, has a framing. -/
theorem OpenCollar.hasFraming_gluing [Nonempty X₁] [Nonempty X₂] {s₁ : X₁ → Y} {s₂ : X₂ → Y}
    (o₁ : IsOpenEmbedding s₁) (o₂ : IsOpenEmbedding s₂)
    (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁) (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂)
    (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂)
    (hs : ∀ x y, s₁ x = s₂ y ↔ x ∈ c₁.collarSet ∧ c₁.neck c₂ h x = y)
    {θ₁ : ∀ x : X₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W₁}
    {θ₂ : ∀ x : X₂, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W₂} (h₁ : IsFraming θ₁) (h₂ : IsFraming θ₂)
    {ρ : S → ℝ} (hρ : Continuous ρ) (hρ₁ : ∀ y, ρ y ≤ 1)
    {g : ℝ → {y : S // 0 < ρ y} → W₁ ≃ₗ[ℝ] W₂} {a : W₁ ≃ₗ[ℝ] W₂}
    (hg : IsContinuousFamily fun p : ℝ × {y : S // 0 < ρ y} ↦ g p.1 p.2) (hg₁ : ∀ y, g 1 y = a)
    (hg₀ : ∀ (y : {y : S // 0 < ρ y}) (u : E) (v : V), g 0 y (θ₁ (c₁.slice y) (u, v)) =
      θ₂ (c₁.neck c₂ h (c₁.slice y))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁.neck c₂ h) (c₁.slice y) u, v))
    (U : TopologicalSpace.Opens Y) (hU : ∀ z ∈ U, ∀ y, ρ y ≤ 0 → z ≠ s₁ (c₁.slice y)) :
    HasFraming 𝓘(ℝ, E) U V W₂ := by
  obtain ⟨L, hL₀, hL⟩ := c₁.exists_extension hρ hρ₁ hg hg₁
  have := c₁.size_pos
  -- the inverses of the two embeddings
  let r₁ : U → X₁ := fun z ↦ invFun s₁ z
  let r₂ : U → X₂ := fun z ↦ invFun s₂ z
  have hr₁ : ∀ (z : U) x, s₁ x = z → r₁ z = x := fun z x hx ↦
    (congrArg (invFun s₁) hx.symm).trans (leftInverse_invFun o₁.injective x)
  have hr₂ : ∀ (z : U) x, s₂ x = z → r₂ z = x := fun z x hx ↦
    (congrArg (invFun s₂) hx.symm).trans (leftInverse_invFun o₂.injective x)
  have l₁ : ∀ z : U, (z : Y) ∈ range s₁ → IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ r₁ z := by
    rintro z ⟨x, hx⟩
    exact (isLocalDiffeomorph_subtype_val z).comp
      (hg := hx ▸ isLocalDiffeomorphAt_invFun o₁ d₁ x)
  have l₂ : ∀ z : U, (z : Y) ∈ range s₂ → IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ r₂ z := by
    rintro z ⟨x, hx⟩
    exact (isLocalDiffeomorph_subtype_val z).comp
      (hg := hx ▸ isLocalDiffeomorphAt_invFun o₂ d₂ x)
  -- the two closed pieces
  let S₁ : Set U := Subtype.val ⁻¹' (s₁ '' {x | c₁.size / 2 ≤ c₁.dist x})
  let S₂ : Set U := Subtype.val ⁻¹' (s₂ '' {x | c₂.size / 2 ≤ c₂.dist x})
  have hS₁ : IsClosed S₁ := (((c₁.isCompact _ (half_pos c₁.size_pos)).image
    o₁.continuous).isClosed).preimage continuous_subtype_val
  have hS₂ : IsClosed S₂ := (((c₂.isCompact _ (half_pos c₂.size_pos)).image
    o₂.continuous).isClosed).preimage continuous_subtype_val
  have hS₁r : ∀ z ∈ S₁, (z : Y) ∈ range s₁ := fun z hz ↦ image_subset_range _ _ hz
  have hS₂r : ∀ z ∈ S₂, (z : Y) ∈ range s₂ := fun z hz ↦ image_subset_range _ _ hz
  have hgood : ∀ z ∈ S₁, r₁ z ∈ {x | c₁.size / 2 ≤ c₁.dist x ∧ ∀ y, ρ y ≤ 0 → x ≠ c₁.slice y} := by
    rintro z ⟨x, hx, hxz⟩
    rw [hr₁ z x hxz]
    refine ⟨hx, fun y hy hxy ↦ hU z z.2 y hy ?_⟩
    rw [← hxz, hxy]
  have hcover : S₁ ∪ S₂ = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    rcases hc z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rcases le_or_gt (c₁.size / 2) (c₁.dist x) with h1 | h1
      · exact .inl ⟨x, h1, hx⟩
      · have h2 : x ∈ c₁.collarSet := h1.trans (half_lt_self c₁.size_pos)
        refine .inr ⟨_, ?_, ((hs x _).2 ⟨h2, rfl⟩).symm.trans hx⟩
        change _ ≤ c₂.dist _
        rw [c₁.dist_neck c₂ h h2, ← h]
        linarith
    · rcases le_or_gt (c₂.size / 2) (c₂.dist x) with h1 | h1
      · exact .inr ⟨x, h1, hx⟩
      · have h2 : x ∈ c₂.collarSet := h1.trans (half_lt_self c₂.size_pos)
        have h3 := (c₁.neck c₂ h).map_target h2
        refine .inl ⟨(c₁.neck c₂ h).symm x, ?_,
          ((hs _ _).2 ⟨h3, (c₁.neck c₂ h).right_inv h2⟩).trans hx⟩
        change _ ≤ c₁.dist _
        rw [neck_symm, c₂.dist_neck c₁ h.symm h2, h]
        linarith
  have hp : Continuous fun q : TangentBundle 𝓘(ℝ, E) U × V => q.1.proj :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) : U → Type)).comp continuous_fst
  refine hasFraming_of_isClosed hS₁ hS₂ hcover
    (θ₁ := fun z ↦ (L (r₁ z)).toLinearMap ∘ₗ
      (θ₁ (r₁ z) ∘ₗ LinearMap.prodMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) r₁ z).toLinearMap .id))
    (fun z hz => (L _).bijective.comp (bijective_framing_comp h₁.1 (l₁ z (hS₁r z hz))))
    (fun z hz => bijective_framing_comp h₂.1 (l₂ z (hS₂r z hz))) ?_
    (continuousOn_framing_comp h₂.2 fun z hz => l₂ z (hS₂r z hz)) ?_
  · have h1 := continuousOn_framing_comp h₁.2 fun z hz => l₁ z (hS₁r z hz)
    refine ContinuousOn.comp (g := fun p : X₁ × W₁ ↦ L p.1 p.2) hL (ContinuousOn.prodMk
      (f := fun q : TangentBundle 𝓘(ℝ, E) U × V ↦ r₁ q.1.proj) (fun q hq ↦ ?_) h1)
      fun q hq ↦ hgood _ hq
    have h3 : ContinuousAt r₁ q.1.proj := (l₁ _ (hS₁r _ hq)).contMDiffAt.continuousAt
    exact (ContinuousAt.comp (f := fun q : TangentBundle 𝓘(ℝ, E) U × V ↦ q.1.proj) h3
      hp.continuousAt).continuousWithinAt
  · rintro z hz₁ hz₂
    obtain ⟨x, hx, hxz⟩ := hz₁
    obtain ⟨y, hy, hyz⟩ := hz₂
    obtain ⟨hxc, hxy⟩ := (hs x y).1 (hxz.trans hyz.symm)
    have hd : c₁.dist x = c₁.size / 2 := by
      have h1 : c₂.size / 2 ≤ c₂.dist y := hy
      rw [← hxy, c₁.dist_neck c₂ h hxc, ← h] at h1
      have h2 : c₁.size / 2 ≤ c₁.dist x := hx
      linarith
    have hxs : x = c₁.slice (c₁.proj x) := by
      refine (c₁.param_dist x hxc).symm.trans ?_
      rw [hd]
      rfl
    have hρx : 0 < ρ (c₁.proj x) := not_le.1 fun hn ↦ hU z z.2 _ hn (by rw [← hxs, hxz])
    -- the derivative of the second inverse
    have hnear : r₂ =ᶠ[𝓝 z] c₁.neck c₂ h ∘ r₁ := by
      have h1 : ∀ᶠ w : U in 𝓝 z, (w : Y) ∈ s₁ '' c₁.collarSet :=
        (continuous_subtype_val.tendsto z).eventually (p := fun w ↦ w ∈ s₁ '' c₁.collarSet)
          ((o₁.isOpenMap _ c₁.isOpen_collarSet).mem_nhds ⟨x, hxc, hxz⟩)
      filter_upwards [h1] with w ⟨x', hx', hw⟩
      rw [comp_apply, hr₁ w x' hw]
      exact hr₂ w _ (((hs x' _).2 ⟨hx', rfl⟩).symm.trans hw)
    have hz1 : r₁ z = c₁.slice (c₁.proj x) := (hr₁ z x hxz).trans hxs
    have hz2 : r₂ z = c₁.neck c₂ h (c₁.slice (c₁.proj x)) :=
      ((hr₂ z y hyz).trans hxy.symm).trans (congrArg _ hxs)
    have hxc' : c₁.slice (c₁.proj x) ∈ c₁.collarSet := c₁.slice_mem _
    have hnd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁.neck c₂ h) (r₁ z) := by
      rw [hz1]
      exact (contMDiffAt_neck o₂ d₁ d₂ hs hxc').mdifferentiableAt (by simp)
    have hder : ∀ ξ : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) r₂ z ξ =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁.neck c₂ h) (c₁.slice (c₁.proj x))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) r₁ z ξ) := fun ξ ↦ by
      have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) r₂ z ξ =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁.neck c₂ h ∘ r₁) z ξ := by
        rw [hnear.mfderiv_eq]
        rfl
      rw [h3, mfderiv_comp _ hnd ((l₁ z ⟨x, hxz⟩).mdifferentiableAt (by simp))]
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁.neck c₂ h) (r₁ z) _ = _
      rw [hz1]
      rfl
    have t₁ : ∀ m, m = c₁.slice (c₁.proj x) → ∀ (η : E) (v : V), L m (θ₁ m (η, v)) =
        θ₂ (c₁.neck c₂ h (c₁.slice (c₁.proj x)))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁.neck c₂ h) (c₁.slice (c₁.proj x)) η, v) := by
      rintro _ rfl η v
      rw [hL₀ ⟨c₁.proj x, hρx⟩]
      exact hg₀ ⟨c₁.proj x, hρx⟩ η v
    have t₂ : ∀ m, m = c₁.neck c₂ h (c₁.slice (c₁.proj x)) → ∀ (η η' : E) (v : V), η = η' →
        θ₂ m (η, v) = θ₂ (c₁.neck c₂ h (c₁.slice (c₁.proj x))) (η', v) := by
      rintro _ rfl η _ v rfl
      rfl
    refine LinearMap.ext fun ⟨ξ, v⟩ ↦ ?_
    exact (t₁ _ hz1 _ v).trans (t₂ _ hz2 _ _ v (hder ξ)).symm

omit [IsManifold 𝓘(ℝ, E) ∞ Y] [T2Space Y] in
/-- **The comparison of framings on the collar.** -/
theorem OpenCollar.exists_comparison_neck [FiniteDimensional ℝ V]
    [Nonempty X₂] {s₁ : X₁ → Y} {s₂ : X₂ → Y}
    (o₂ : IsOpenEmbedding s₂)
    (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁) (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂)
    (hs : ∀ x y, s₁ x = s₂ y ↔ x ∈ c₁.collarSet ∧ c₁.neck c₂ h x = y)
    {θ₁ : ∀ x : X₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W₁}
    {θ₂ : ∀ x : X₂, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W₂} (h₁ : IsFraming θ₁)
    (h₂ : IsFraming θ₂) :
    ∃ L : c₁.collarSet → W₁ ≃ₗ[ℝ] W₂, IsContinuousFamily L ∧
      ∀ (x : c₁.collarSet) (u : E) (v : V), L x (θ₁ x (u, v)) = θ₂ (c₁.neck c₂ h x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁.neck c₂ h) x u, v) := by
  let O : TopologicalSpace.Opens X₁ := ⟨c₁.collarSet, c₁.isOpen_collarSet⟩
  have : IsManifold 𝓘(ℝ, E) 1 X₁ := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 X₂ := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 O := .of_le (n := ∞) (by simp)
  let f : O → X₂ := fun x ↦ c₁.neck c₂ h x
  have hv : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : O → X₁) :=
    isLocalDiffeomorph_subtype_val
  have hfc : Continuous f :=
    continuousOn_iff_continuous_domRestrict.1 (c₁.neck c₂ h).continuousOn
  have hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := fun x ↦ by
    have h1 : s₂ ∘ f = s₁ ∘ Subtype.val := funext fun x ↦ ((hs x.1 _).2 ⟨x.2, rfl⟩).symm
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (s₂ ∘ f) x := by
      rw [h1]
      exact (hv x).comp (hg := d₁ _)
    exact h2.of_comp_left (d₂ _) hfc.continuousAt
  obtain ⟨L, hL, hLθ⟩ := (h₁.comp_isLocalDiffeomorph hv).exists_comparison
    (h₂.comp_isLocalDiffeomorph hf)
  refine ⟨L, hL, fun x u v ↦ ?_⟩
  have h1 : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : O → X₁) x) := by
    rw [← (hv x).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ContinuousLinearEquiv.bijective _
  obtain ⟨ξ, rfl⟩ := h1.2 u
  refine (hLθ x (ξ, v)).trans ?_
  let x' : O := x
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x' = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁.neck c₂ h) x.1).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : O → X₁) x') :=
    mfderiv_comp x' ((contMDiffAt_neck o₂ d₁ d₂ hs x.2).mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp))
  change θ₂ (f x') (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x' ξ, v) = _
  rw [h2]
  rfl

/-- **Almost framed manifolds.** Let `Y = X₁ ∪ X₂` be glued along the necks of open collars over a
compact space `S`, let `X₁` and `X₂` have framings, and let `S ∖ p` be contractible. Then the
complement of the point `(ε / 2, p)` of `Y` has a framing. -/
theorem OpenCollar.hasFraming_compl_point [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [FiniteDimensional ℝ V]
    [Nonempty X₁] [Nonempty X₂] {s₁ : X₁ → Y} {s₂ : X₂ → Y}
    (o₁ : IsOpenEmbedding s₁) (o₂ : IsOpenEmbedding s₂)
    (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁) (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂)
    (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂)
    (hs : ∀ x y, s₁ x = s₂ y ↔ x ∈ c₁.collarSet ∧ c₁.neck c₂ h x = y)
    (h₁ : HasFraming 𝓘(ℝ, E) X₁ V W₁) (h₂ : HasFraming 𝓘(ℝ, E) X₂ V W₂) (p : S)
    [ContractibleSpace ({p}ᶜ : Set S)] (U : TopologicalSpace.Opens Y)
    (hU : (U : Set Y) = {s₁ (c₁.slice p)}ᶜ) : HasFraming 𝓘(ℝ, E) U V W₂ := by
  obtain ⟨θ₁, h₁⟩ := h₁
  obtain ⟨θ₂, h₂⟩ := h₂
  obtain ⟨L, hL, hLθ⟩ := OpenCollar.exists_comparison_neck (c₁ := c₁) (c₂ := c₂) (h := h)
    o₂ d₁ d₂ hs h₁ h₂
  let _ : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  let ρ : S → ℝ := fun y ↦ min 1 (Dist.dist y p)
  have hρ : ∀ y, 0 < ρ y ↔ y ∈ ({p}ᶜ : Set S) := fun y ↦ by
    simp [ρ]
  let e : {y : S // 0 < ρ y} ≃ₜ ({p}ᶜ : Set S) := (Homeomorph.refl S).subtype hρ
  have : ContractibleSpace {y : S // 0 < ρ y} := e.contractibleSpace
  obtain ⟨y₀, ⟨H⟩⟩ := id_nullhomotopic {y : S // 0 < ρ y}
  let q : {y : S // 0 < ρ y} → c₁.collarSet := fun y ↦ ⟨c₁.slice y, c₁.slice_mem y⟩
  have hq : Continuous q := (c₁.slice.continuous.comp continuous_subtype_val).subtype_mk _
  refine OpenCollar.hasFraming_gluing (c₁ := c₁) (c₂ := c₂) (h := h) o₁ o₂ d₁ d₂ hc hs h₁ h₂
    (ρ := ρ) (by fun_prop) (fun y ↦ min_le_left _ _)
    (g := fun t y ↦ L (q (H (projIcc 0 1 zero_le_one t, y)))) (a := L (q y₀)) ?_ ?_ ?_ U ?_
  · refine hL.comp (f := fun p : ℝ × {y : S // 0 < ρ y} ↦
      q (H (projIcc 0 1 zero_le_one p.1, p.2))) (hq.comp (H.continuous.comp ?_))
    exact (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  · intro y
    have h3 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
    change L (q (H (projIcc (0 : ℝ) 1 zero_le_one 1, y))) = _
    rw [h3, H.apply_one]
    rfl
  · intro y u v
    have h3 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
    change L (q (H (projIcc (0 : ℝ) 1 zero_le_one 0, y))) _ = _
    rw [h3, H.apply_zero]
    exact hLθ (q y) u v
  · intro z hz y hy hzy
    have h3 : y = p := by
      by_contra h4
      exact not_lt.2 hy ((hρ y).2 h4)
    have h5 : z ∈ ({s₁ (c₁.slice p)}ᶜ : Set Y) := hU ▸ hz
    exact h5 (by rw [hzy, h3]; rfl)

end Gluing

end TopComb
