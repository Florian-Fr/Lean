module

public import TopComb.TransformationGroups.BundleExercises.GraphSubgroups
public import TopComb.EquivariantHomotopy.FamilyHomology.ParacompactNumerable
public import TopComb.EquivariantHomotopy.FamilyHomology.JoinModels
public import TopComb.TransformationGroups.HomogeneousRetract

/-!
# Products of `(Γ, G)`-bundles

Let `Γ`, `G₁`, `G₂` be compact Lie groups. The product of a `(Γ, G₁)`-bundle `E₁ → B₁` and a
`(Γ, G₂)`-bundle `E₂ → B₂`, with the diagonal action of `Γ`, is a `(Γ, G₁ × G₂)`-bundle
`E₁ × E₂ → B₁ × B₂`.

* `exists_isNumerable_prod`: the product of numerable bundles is numerable;
* `exists_isUniversal_prod`: the product of universal bundles is universal. Hence
  `B(Γ, G₁) × B(Γ, G₂)` is a model for `B(Γ, G₁ × G₂)` (T. tom Dieck, *Transformation Groups*
  (de Gruyter, 1987), (8.22), Exercise 10).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function
open scoped unitInterval

namespace TopComb

open TwistedBundle

/-- The action `(g₁, g₂) (x₁, x₂) = (g₁ x₁, g₂ x₂)` of `G₁ × G₂` on `E₁ × E₂`. -/
abbrev componentwiseAction (G₁ G₂ E₁ E₂ : Type*) [Group G₁] [Group G₂] [MulAction G₁ E₁]
    [MulAction G₂ E₂] : MulAction (G₁ × G₂) (E₁ × E₂) where
  smul g x := (g.1 • x.1, g.2 • x.2)
  one_smul x := Prod.ext (one_smul G₁ x.1) (one_smul G₂ x.2)
  mul_smul g h x := Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2)

section Numerable

variable {L L₁ L₂ : Type*} [Group L] [Group L₁] [Group L₂] [TopologicalSpace L]
  [TopologicalSpace L₁] [TopologicalSpace L₂]

/-- **Products of numerable spaces.** Let `X₁` be `𝔉₁`-numerable and `X₂` be `𝔉₂`-numerable, and let
`L` act on `Z` with maps to `X₁`, `X₂` along homomorphisms `θ₁`, `θ₂` of `L` to the two groups. If
the products `L₁/H₁ × L₂/H₂`, `H₁ ∈ 𝔉₁`, `H₂ ∈ 𝔉₂`, are `𝔉`-numerable `L`-spaces, then so is
`Z`. -/
theorem IsFamilyNumerable.of_two_maps (θ₁ : L →* L₁) (θ₂ : L →* L₂) {𝔉 : Set (Subgroup L)}
    {𝔉₁ : Set (Subgroup L₁)} {𝔉₂ : Set (Subgroup L₂)}
    (h𝔉 : ∀ H₁ ∈ 𝔉₁, ∀ H₂ ∈ 𝔉₂,
      letI := MulAction.compHom (L₁ ⧸ H₁) θ₁
      letI := MulAction.compHom (L₂ ⧸ H₂) θ₂
      IsFamilyNumerable 𝔉 ((L₁ ⧸ H₁) × (L₂ ⧸ H₂)))
    {X₁ X₂ Z : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Z]
    [MulAction L₁ X₁] [MulAction L₂ X₂] [MulAction L Z] (h₁ : IsFamilyNumerable 𝔉₁ X₁)
    (h₂ : IsFamilyNumerable 𝔉₂ X₂) (f₁ : C(Z, X₁)) (f₂ : C(Z, X₂))
    (hf₁ : ∀ (a : L) z, f₁ (a • z) = θ₁ a • f₁ z) (hf₂ : ∀ (a : L) z, f₂ (a • z) = θ₂ a • f₂ z) :
    IsFamilyNumerable 𝔉 Z := by
  obtain ⟨J₁, U₁, K₁, q₁, t₁, -, hK₁, hqc₁, hqe₁, htU₁, hti₁⟩ := h₁
  obtain ⟨J₂, U₂, K₂, q₂, t₂, -, hK₂, hqc₂, hqe₂, htU₂, hti₂⟩ := h₂
  let w (j : J₁ × J₂) : C(Z, ℝ) := ⟨fun z => t₁ j.1 (f₁ z) * t₂ j.2 (f₂ z),
    ((t₁ j.1).continuous.comp f₁.continuous).mul ((t₂ j.2).continuous.comp f₂.continuous)⟩
  have hw j (a : L) z : w j (a • z) = w j z := by
    change t₁ j.1 (f₁ (a • z)) * t₂ j.2 (f₂ (a • z)) = _
    rw [hf₁, hf₂, hti₁, hti₂]
    rfl
  refine .of_posSet w (fun j z => mul_nonneg (t₁.nonneg _ _) (t₂.nonneg _ _)) (fun z => ?_) hw
    fun j => ?_
  · have s₁ := hasSum_partitionOfUnity t₁ (f₁ z)
    have s₂ := hasSum_partitionOfUnity t₂ (f₂ z)
    have := s₁.mul s₂ (s₁.summable.mul_of_nonneg s₂.summable (fun _ => t₁.nonneg _ _)
      fun _ => t₂.nonneg _ _)
    rwa [one_mul] at this
  · let := MulAction.compHom (L₁ ⧸ K₁ j.1) θ₁
    let := MulAction.compHom (L₂ ⧸ K₂ j.2) θ₂
    have m₁ (z : posSet (w j) (hw j)) : f₁ z ∈ U₁ j.1 :=
      htU₁ j.1 (left_ne_zero_of_mul (ne_of_gt z.2))
    have m₂ (z : posSet (w j) (hw j)) : f₂ z ∈ U₂ j.2 :=
      htU₂ j.2 (right_ne_zero_of_mul (ne_of_gt z.2))
    refine (h𝔉 _ (hK₁ j.1) _ (hK₂ j.2)).comap ⟨⟨fun z => (q₁ j.1 ⟨f₁ z, m₁ z⟩, q₂ j.2 ⟨f₂ z, m₂ z⟩),
      ((hqc₁ j.1).comp ((f₁.continuous.comp continuous_subtype_val).subtype_mk _)).prodMk
        ((hqc₂ j.2).comp ((f₂.continuous.comp continuous_subtype_val).subtype_mk _))⟩,
      fun a z => Prod.ext ?_ ?_⟩
    · have e (y : X₁) (hy : y = θ₁ a • f₁ z) (hyU : y ∈ U₁ j.1) :
          q₁ j.1 ⟨y, hyU⟩ = θ₁ a • q₁ j.1 ⟨f₁ z, m₁ z⟩ := by
        subst hy
        exact hqe₁ j.1 (θ₁ a) ⟨f₁ z, m₁ z⟩
      exact e _ (hf₁ a z) _
    · have e (y : X₂) (hy : y = θ₂ a • f₂ z) (hyU : y ∈ U₂ j.2) :
          q₂ j.2 ⟨y, hyU⟩ = θ₂ a • q₂ j.2 ⟨f₂ z, m₂ z⟩ := by
        subst hy
        exact hqe₂ j.2 (θ₂ a) ⟨f₂ z, m₂ z⟩
      exact e _ (hf₂ a z) _

end Numerable

variable {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] [TopologicalSpace Γ]
  [TopologicalSpace G₁] [TopologicalSpace G₂]

namespace TwistedBundle

variable (Γ G₁ G₂) in
/-- The projection `(G₁ × G₂) × Γ → G₁ × Γ`. -/
def prodFstHom : (G₁ × G₂) ⋊[(1 : Γ →* MulAut (G₁ × G₂))] Γ →* G₁ ⋊[(1 : Γ →* MulAut G₁)] Γ where
  toFun a := ⟨a.left.1, a.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (Γ G₁ G₂) in
/-- The projection `(G₁ × G₂) × Γ → G₂ × Γ`. -/
def prodSndHom : (G₁ × G₂) ⋊[(1 : Γ →* MulAut (G₁ × G₂))] Γ →* G₂ ⋊[(1 : Γ →* MulAut G₂)] Γ where
  toFun a := ⟨a.left.2, a.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_prodFstHom : Continuous (prodFstHom Γ G₁ G₂) :=
  continuous_mk (continuous_fst.comp continuous_left) continuous_right

theorem continuous_prodSndHom : Continuous (prodSndHom Γ G₁ G₂) :=
  continuous_mk (continuous_snd.comp continuous_left) continuous_right

variable [CompactSpace Γ] [CompactSpace G₁] [CompactSpace G₂] [T2Space G₁] [T2Space G₂]
  [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]

/-- The image of a graph subgroup in `G₁ × Γ` is a graph subgroup. -/
theorem map_prodFstHom_mem (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    {H : Subgroup ((G₁ × G₂) ⋊[(1 : Γ →* MulAut (G₁ × G₂))] Γ)} (hH : H ∈ graphFamily 1) :
    H.map (prodFstHom Γ G₁ G₂) ∈ graphFamily 1 := by
  have : T2Space Γ := hΓ.1
  have : CompactSpace ((G₁ × G₂) ⋊[(1 : Γ →* MulAut (G₁ × G₂))] Γ) := compactSpace
  have : T2Space (G₁ ⋊[(1 : Γ →* MulAut G₁)] Γ) := (prodHomeomorph _).symm.t2Space
  obtain ⟨hc, hf⟩ := (mem_graphFamily_iff hΓ continuous_snd).1 hH
  refine (mem_graphFamily_iff hΓ continuous_snd).2 ⟨?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact (hc.isCompact.image continuous_prodFstHom).isClosed
  · rintro g ⟨a, ha, hag⟩
    have h1 : a.right = 1 := congrArg SemidirectProduct.right hag
    have h2 : a.left.1 = g := congrArg SemidirectProduct.left hag
    have h3 : a = inl a.left := SemidirectProduct.ext rfl h1
    rw [← h2, hf a.left (h3 ▸ ha)]
    rfl

/-- The image of a graph subgroup in `G₂ × Γ` is a graph subgroup. -/
theorem map_prodSndHom_mem (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    {H : Subgroup ((G₁ × G₂) ⋊[(1 : Γ →* MulAut (G₁ × G₂))] Γ)} (hH : H ∈ graphFamily 1) :
    H.map (prodSndHom Γ G₁ G₂) ∈ graphFamily 1 := by
  have : T2Space Γ := hΓ.1
  have : CompactSpace ((G₁ × G₂) ⋊[(1 : Γ →* MulAut (G₁ × G₂))] Γ) := compactSpace
  have : T2Space (G₂ ⋊[(1 : Γ →* MulAut G₂)] Γ) := (prodHomeomorph _).symm.t2Space
  obtain ⟨hc, hf⟩ := (mem_graphFamily_iff hΓ continuous_snd).1 hH
  refine (mem_graphFamily_iff hΓ continuous_snd).2 ⟨?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact (hc.isCompact.image continuous_prodSndHom).isClosed
  · rintro g ⟨a, ha, hag⟩
    have h1 : a.right = 1 := congrArg SemidirectProduct.right hag
    have h2 : a.left.2 = g := congrArg SemidirectProduct.left hag
    have h3 : a = inl a.left := SemidirectProduct.ext rfl h1
    rw [← h2, hf a.left (h3 ▸ ha)]
    rfl

variable [IsTopologicalGroup Γ]

/-- The product of two local objects is a numerable space for the group `(G₁ × G₂) × Γ`. -/
theorem isFamilyNumerable_quotient_prod (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG₁ : TopologicalGroup.IsFiniteDimRealLieGroup G₁)
    (hG₂ : TopologicalGroup.IsFiniteDimRealLieGroup G₂)
    {H₁ : Subgroup (G₁ ⋊[(1 : Γ →* MulAut G₁)] Γ)} (hH₁ : H₁ ∈ graphFamily 1)
    {H₂ : Subgroup (G₂ ⋊[(1 : Γ →* MulAut G₂)] Γ)} (hH₂ : H₂ ∈ graphFamily 1) :
    letI := MulAction.compHom ((G₁ ⋊[(1 : Γ →* MulAut G₁)] Γ) ⧸ H₁) (prodFstHom Γ G₁ G₂)
    letI := MulAction.compHom ((G₂ ⋊[(1 : Γ →* MulAut G₂)] Γ) ⧸ H₂) (prodSndHom Γ G₁ G₂)
    IsFamilyNumerable (graphFamily (1 : Γ →* MulAut (G₁ × G₂)))
      (((G₁ ⋊[(1 : Γ →* MulAut G₁)] Γ) ⧸ H₁) × ((G₂ ⋊[(1 : Γ →* MulAut G₂)] Γ) ⧸ H₂)) := by
  let := MulAction.compHom ((G₁ ⋊[(1 : Γ →* MulAut G₁)] Γ) ⧸ H₁) (prodFstHom Γ G₁ G₂)
  let := MulAction.compHom ((G₂ ⋊[(1 : Γ →* MulAut G₂)] Γ) ⧸ H₂) (prodSndHom Γ G₁ G₂)
  have := isTopologicalGroup (α := (1 : Γ →* MulAut G₁)) continuous_snd
  have := isTopologicalGroup (α := (1 : Γ →* MulAut G₂)) continuous_snd
  have := isTopologicalGroup (α := (1 : Γ →* MulAut (G₁ × G₂))) continuous_snd
  have : CompactSpace (G₁ ⋊[(1 : Γ →* MulAut G₁)] Γ) := compactSpace
  have : CompactSpace (G₂ ⋊[(1 : Γ →* MulAut G₂)] Γ) := compactSpace
  have : CompactSpace ((G₁ × G₂) ⋊[(1 : Γ →* MulAut (G₁ × G₂))] Γ) := compactSpace
  have hc₁ : IsClosed (H₁ : Set (G₁ ⋊[(1 : Γ →* MulAut G₁)] Γ)) := isClosed_of_mem_graphFamily hH₁
  have hc₂ : IsClosed (H₂ : Set (G₂ ⋊[(1 : Γ →* MulAut G₂)] Γ)) := isClosed_of_mem_graphFamily hH₂
  have hL := isFiniteDimRealLieGroup (α := (1 : Γ →* MulAut (G₁ × G₂))) continuous_snd hΓ
    (isFiniteDimRealLieGroup_prod hG₁ hG₂)
  have : ContinuousSMul ((G₁ × G₂) ⋊[(1 : Γ →* MulAut (G₁ × G₂))] Γ)
      (((G₁ ⋊[(1 : Γ →* MulAut G₁)] Γ) ⧸ H₁) × ((G₂ ⋊[(1 : Γ →* MulAut G₂)] Γ) ⧸ H₂)) :=
    ⟨((continuous_prodFstHom.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_prodSndHom.comp continuous_fst).smul (continuous_snd.comp continuous_snd))⟩
  refine isFamilyNumerable_of_paracompactSpace hL fun x => ?_
  refine (mem_graphFamily_iff hΓ continuous_snd).2
    ⟨isClosed_eq (continuous_id.smul continuous_const) continuous_const, fun g hg => ?_⟩
  have k₁ := ((mem_graphFamily_iff_free hΓ continuous_snd).1 hH₁).2 g.1 x.1 (congrArg Prod.fst hg)
  have k₂ := ((mem_graphFamily_iff_free hΓ continuous_snd).1 hH₂).2 g.2 x.2 (congrArg Prod.snd hg)
  exact Prod.ext k₁ k₂

end TwistedBundle

section Bundles

variable [CompactSpace Γ] [CompactSpace G₁] [CompactSpace G₂]
  [IsTopologicalGroup Γ] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
  {E₁ B₁ E₂ B₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace B₁] [TopologicalSpace E₂]
  [TopologicalSpace B₂] [MulAction G₁ E₁] [MulAction Γ E₁] [MulAction Γ B₁] [MulAction G₂ E₂]
  [MulAction Γ E₂] [MulAction Γ B₂] {p₁ : E₁ → B₁} {p₂ : E₂ → B₂}

/-- **Products of numerable bundles.** For compact Lie groups `Γ`, `G₁`, `G₂`, the product of a
numerable `(Γ, G₁)`-bundle and a numerable `(Γ, G₂)`-bundle is a numerable
`(Γ, G₁ × G₂)`-bundle. -/
theorem exists_isNumerable_prod (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG₁ : TopologicalGroup.IsFiniteDimRealLieGroup G₁)
    (hG₂ : TopologicalGroup.IsFiniteDimRealLieGroup G₂)
    (h₁ : IsTwistedBundle (1 : Γ →* MulAut G₁) p₁) (h₂ : IsTwistedBundle (1 : Γ →* MulAut G₂) p₂)
    (hn₁ : h₁.IsNumerable) (hn₂ : h₂.IsNumerable) :
    letI := componentwiseAction G₁ G₂ E₁ E₂
    ∃ h : IsTwistedBundle (1 : Γ →* MulAut (G₁ × G₂)) (Prod.map p₁ p₂), h.IsNumerable := by
  let := componentwiseAction G₁ G₂ E₁ E₂
  have : T2Space G₁ := hG₁.1
  have : T2Space G₂ := hG₂.1
  have := h₁.continuous_fiber
  have := h₂.continuous_fiber
  have := h₁.continuous_total
  have := h₂.continuous_total
  have : ContinuousSMul (G₁ × G₂) (E₁ × E₂) :=
    ⟨((continuous_fst.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).smul (continuous_snd.comp continuous_snd))⟩
  have ht (γ : Γ) (g : G₁ × G₂) (x : E₁ × E₂) :
      γ • (g • x) = (1 : Γ →* MulAut (G₁ × G₂)) γ g • (γ • x) :=
    Prod.ext (h₁.twist γ g.1 x.1) (h₂.twist γ g.2 x.2)
  have hnum : letI := semidirectAction ht
      IsFamilyNumerable (graphFamily (1 : Γ →* MulAut (G₁ × G₂))) (E₁ × E₂) := by
    let := semidirectAction ht
    let := h₁.action
    let := h₂.action
    exact IsFamilyNumerable.of_two_maps (prodFstHom Γ G₁ G₂) (prodSndHom Γ G₁ G₂)
      (fun _ hH₁ _ hH₂ => isFamilyNumerable_quotient_prod hΓ hG₁ hG₂ hH₁ hH₂)
      (h₁.isNumerable_iff_isFamilyNumerable.1 hn₁) (h₂.isNumerable_iff_isFamilyNumerable.1 hn₂)
      ⟨Prod.fst, continuous_fst⟩ ⟨Prod.snd, continuous_snd⟩ (fun _ _ => rfl) fun _ _ => rfl
  have h : IsTwistedBundle (1 : Γ →* MulAut (G₁ × G₂)) (Prod.map p₁ p₂) := by
    refine isTwistedBundle_of_isFamilyNumerable ht continuous_snd
      (h₁.principal.isOpenQuotientMap.prodMap h₂.principal.isOpenQuotientMap) (fun g x => ?_)
      (fun x y hxy => ?_) (fun γ x => ?_) hnum
    · exact Prod.ext (h₁.principal.proj_smul g.1 x.1) (h₂.principal.proj_smul g.2 x.2)
    · obtain ⟨g₁, hg₁⟩ := h₁.principal.exists_smul_eq (congrArg Prod.fst hxy)
      obtain ⟨g₂, hg₂⟩ := h₂.principal.exists_smul_eq (congrArg Prod.snd hxy)
      exact ⟨(g₁, g₂), Prod.ext hg₁ hg₂⟩
    · exact Prod.ext (h₁.proj_smul γ x.1) (h₂.proj_smul γ x.2)
  exact ⟨h, h.isNumerable_iff_isFamilyNumerable.2 hnum⟩

/-- **`B(Γ, G₁) × B(Γ, G₂)` is a model for `B(Γ, G₁ × G₂)`** (tom Dieck, *Transformation Groups*,
(8.22), Exercise 10). For compact Lie groups `Γ`, `G₁`, `G₂`, the product of a universal
`(Γ, G₁)`-bundle and a universal `(Γ, G₂)`-bundle is a universal `(Γ, G₁ × G₂)`-bundle. -/
theorem exists_isUniversal_prod (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG₁ : TopologicalGroup.IsFiniteDimRealLieGroup G₁)
    (hG₂ : TopologicalGroup.IsFiniteDimRealLieGroup G₂)
    {h₁ : IsTwistedBundle (1 : Γ →* MulAut G₁) p₁} {h₂ : IsTwistedBundle (1 : Γ →* MulAut G₂) p₂}
    (hu₁ : h₁.IsUniversal) (hu₂ : h₂.IsUniversal) :
    letI := componentwiseAction G₁ G₂ E₁ E₂
    ∃ h : IsTwistedBundle (1 : Γ →* MulAut (G₁ × G₂)) (Prod.map p₁ p₂), h.IsUniversal := by
  let := componentwiseAction G₁ G₂ E₁ E₂
  have : T2Space G₁ := hG₁.1
  have : T2Space G₂ := hG₂.1
  obtain ⟨h, hn⟩ := exists_isNumerable_prod hΓ hG₁ hG₂ h₁ h₂ hu₁.1 hu₂.1
  refine ⟨h, h.isUniversal_iff.2 ⟨hn, fun H hH => ?_⟩⟩
  let := h₁.action
  let := h₂.action
  obtain ⟨y₁, k₁, hk₁, a₁, b₁⟩ := hu₁.subgroupContractible (map_prodFstHom_mem hΓ hH)
  obtain ⟨y₂, k₂, hk₂, a₂, b₂⟩ := hu₂.subgroupContractible (map_prodSndHom_mem hΓ hH)
  refine ⟨(y₁, y₂), ⟨fun z => (k₁ (z.1, z.2.1), k₂ (z.1, z.2.2)), by fun_prop⟩, fun t a ha x => ?_,
    fun x => Prod.ext (a₁ _) (a₂ _), fun x => Prod.ext (b₁ _) (b₂ _)⟩
  exact Prod.ext (hk₁ t _ (Subgroup.mem_map_of_mem _ ha) x.1)
    (hk₂ t _ (Subgroup.mem_map_of_mem _ ha) x.2)

end Bundles

end TopComb
