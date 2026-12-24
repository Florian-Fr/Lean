module

public import TopComb.TransformationGroups.BundleExercises.NormalSubgroupFibration
public import TopComb.TransformationGroups.BundleExercises.ProductBundles
public import TopComb.TransformationGroups.BundleExercises.InducedClassifyingMaps
public import TopComb.TransformationGroups.BundleExercises.FixedPointComponents
public import TopComb.TransformationGroups.ClosedSubgroupInduction

/-!
# The fibration `B(Γ, H) → B(Γ, G) → B(Γ, G/H)` of a normal subgroup

The version for `(Γ, G)`-bundles of (8.22), Exercise 12, of Chapter I of T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987). Let `Γ` be a compact Lie group, `H` a closed normal
subgroup of `G`, `X → Y` a universal `(Γ, G/H)`-bundle and `E → B` a universal `(Γ, G)`-bundle.

* `exists_isUniversal_quotientProd`: `X × E → (X × E)/G` is a universal `(Γ, G)`-bundle, so
  `(X × E)/G` is a model for `B(Γ, G)`;
* `quotientProdMap`: the `Γ`-map `(X × E)/G → Y`, `[x, e] ↦ q x`; it is a fibre bundle with fibre
  `E/H` and structure group `G/H` (`isStructureBundle_quotientProdMap`), and it is a map `B(ρ)` for
  the projection `ρ : G → G/H` (`coversAlong_quotientProdMap`);
* `quotientProdFiberMap`: the `Γ`-map `E/H → (X × E)/G`, `H y ↦ [x₀, y]`, for a fixed point
  `x₀ ∈ X^Γ`. It is a map `B(ρ)` for the inclusion `ρ : H → G` (`coversAlong_quotientProdFiberMap`);
* `exists_isUniversal_restrictStructure`: for compact Lie groups `Γ`, `G` and a closed subgroup `H`,
  `E → E/H` is a universal `(Γ, H)`-bundle, so `E/H` is a model for `B(Γ, H)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function TauCeti

namespace TopComb

open TwistedBundle MilnorJoin

/-! ### Restriction of the structure group -/

section Restrict

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] [CompactSpace G]
  {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] [MulAction Γ E]
  [MulAction Γ B] {p : E → B} {H : Subgroup G}

/-- For compact Lie groups `Γ`, `G` and a closed subgroup `H` of `G`, a numerable space for the
family of the graph subgroups of `G × Γ` is numerable for the graph subgroups of `H × Γ`. -/
theorem isFamilyNumerable_restrictStructure (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    {X : Type*} [TopologicalSpace X] [MulAction (G ⋊[(1 : Γ →* MulAut G)] Γ) X]
    [MulAction (H ⋊[(1 : Γ →* MulAut H)] Γ) X]
    (hs : ∀ (a : H ⋊[(1 : Γ →* MulAut H)] Γ) (x : X), a • x = extendStructure Γ H.subtype a • x)
    (hX : IsFamilyNumerable (graphFamily (1 : Γ →* MulAut G)) X) :
    IsFamilyNumerable (graphFamily (1 : Γ →* MulAut H)) X := by
  have : T2Space G := hG.1
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  let θ := extendStructure Γ H.subtype
  have hθ : Continuous θ := continuous_extendStructure continuous_subtype_val
  refine IsFamilyNumerable.of_two_maps θ θ (fun S₁ hS₁ S₂ hS₂ => ?_) hX hX (.id X) (.id X) hs hs
  let := MulAction.compHom ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ S₁) θ
  let := MulAction.compHom ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ S₂) θ
  have := isTopologicalGroup (α := (1 : Γ →* MulAut G)) continuous_snd
  have := isTopologicalGroup (α := (1 : Γ →* MulAut H)) continuous_snd
  have : CompactSpace (G ⋊[(1 : Γ →* MulAut G)] Γ) := compactSpace
  have : CompactSpace (H ⋊[(1 : Γ →* MulAut H)] Γ) := compactSpace
  have hc₁ : IsClosed (S₁ : Set (G ⋊[(1 : Γ →* MulAut G)] Γ)) := isClosed_of_mem_graphFamily hS₁
  have hc₂ : IsClosed (S₂ : Set (G ⋊[(1 : Γ →* MulAut G)] Γ)) := isClosed_of_mem_graphFamily hS₂
  have hL := isFiniteDimRealLieGroup (α := (1 : Γ →* MulAut H)) continuous_snd hΓ
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH)
  have : ContinuousSMul (H ⋊[(1 : Γ →* MulAut H)] Γ)
      (((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ S₁) × ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ S₂)) :=
    ⟨((hθ.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).prodMk
      ((hθ.comp continuous_fst).smul (continuous_snd.comp continuous_snd))⟩
  refine isFamilyNumerable_of_paracompactSpace hL fun x => ?_
  refine (mem_graphFamily_iff hΓ continuous_snd).2
    ⟨isClosed_eq (continuous_id.smul continuous_const) continuous_const, fun g hg => ?_⟩
  exact Subtype.ext (((mem_graphFamily_iff_free hΓ continuous_snd).1 hS₁).2 g x.1
    (congrArg Prod.fst hg))

/-- **`E/H` is a model for `B(Γ, H)`** (tom Dieck, *Transformation Groups*, (8.22), Exercises 8 and
12). For compact Lie groups `Γ`, `G`, a closed subgroup `H` of `G` and a universal `(Γ, G)`-bundle
`E → B`, the orbit projection `E → E/H` is a universal `(Γ, H)`-bundle. -/
theorem exists_isUniversal_restrictStructure (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    {h : IsTwistedBundle (1 : Γ →* MulAut G) p} (hu : h.IsUniversal) :
    letI := orbitBaseAction (G := H) (X := E) (α := (1 : Γ →* MulAut H)) fun γ g x => h.twist γ g x
    ∃ h' : IsTwistedBundle (1 : Γ →* MulAut H) (Quotient.mk (orbitRel H E)), h'.IsUniversal := by
  have ht (γ : Γ) (g : H) (x : E) : γ • (g • x) = (1 : Γ →* MulAut H) γ g • (γ • x) :=
    h.twist γ g x
  let := orbitBaseAction ht
  have : T2Space G := hG.1
  have := h.continuous_fiber
  have := h.continuous_total
  have : ContinuousSMul H E :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  let := h.action
  have hnum : letI := semidirectAction ht
      IsFamilyNumerable (graphFamily (1 : Γ →* MulAut H)) E := by
    let := semidirectAction ht
    exact isFamilyNumerable_restrictStructure hΓ hG hH (fun _ _ => rfl)
      (h.isNumerable_iff_isFamilyNumerable.1 hu.1)
  have h' := isTwistedBundle_orbitProj ht (continuous_trivialTwist Γ H) hnum
  refine ⟨h', h'.isUniversal_iff.2 ⟨h'.isNumerable_iff_isFamilyNumerable.2 hnum, fun S hS => ?_⟩⟩
  obtain ⟨y, k, hk, h0, h1⟩ := hu.subgroupContractible
    (map_extendStructure_mem_graphFamily hΓ (ρ := H.subtype) continuous_subtype_val hS)
  exact ⟨y, k, fun t a ha x => hk t _ (Subgroup.mem_map_of_mem _ ha) x, h0, h1⟩

end Restrict

/-! ### The model `(X × E)/G` -/

section Normal

variable {Γ G : Type*} [Group Γ] [Group G] {H : Subgroup G} [H.Normal] {X Y E B : Type*}
  [MulAction (G ⧸ H) X] [MulAction Γ X] [MulAction Γ Y] [MulAction G E] [MulAction Γ E]
  [MulAction Γ B] {q : X → Y} {p : E → B}

omit [MulAction Γ B] in
/-- The diagonal actions of `G` and `Γ` on `X × E` commute. -/
theorem quotientProd_twist (hX : ∀ (γ : Γ) (g : G ⧸ H) (x : X), γ • (g • x) = g • (γ • x))
    (hE : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) (γ : Γ) (g : G) (z : X × E) :
    letI := quotientProdAction H X E
    γ • (g • z) = (1 : Γ →* MulAut G) γ g • (γ • z) :=
  Prod.ext (hX γ g z.1) (hE γ g z.2)

/-- The action `γ [x, e] = [γ x, γ e]` of `Γ` on `(X × E)/G`. -/
abbrev quotientProdActing (hX : ∀ (γ : Γ) (g : G ⧸ H) (x : X), γ • (g • x) = g • (γ • x))
    (hE : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) :
    MulAction Γ (QuotientProdOrbit H X E) :=
  letI := quotientProdAction H X E
  orbitBaseAction (quotientProd_twist hX hE)

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace B]

/-- The `Γ`-map `(X × E)/G → Y`, `[x, e] ↦ q x`, for a map `q : X → Y` which is constant on the
orbits of `G/H`. -/
def quotientProdMap (hX : ∀ (γ : Γ) (g : G ⧸ H) (x : X), γ • (g • x) = g • (γ • x))
    (hE : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) (hq : Continuous q)
    (hi : ∀ (g : G ⧸ H) x, q (g • x) = q x) (hγ : ∀ (γ : Γ) x, q (γ • x) = γ • q x) :
    letI := quotientProdActing hX hE
    EquivariantMap Γ (QuotientProdOrbit H X E) Y :=
  letI := quotientProdAction H X E
  letI := quotientProdActing hX hE
  ⟨⟨Quotient.lift (fun z => q z.1) (by rintro _ z ⟨g, rfl⟩; exact hi g z.1),
    (hq.comp continuous_fst).quotient_lift _⟩, by rintro γ ⟨z⟩; exact hγ γ z.1⟩

/-- The `Γ`-map `E/H → (X × E)/G`, `H y ↦ [x₀, y]`, for a fixed point `x₀` of `Γ` in `X`. -/
def quotientProdFiberMap (hX : ∀ (γ : Γ) (g : G ⧸ H) (x : X), γ • (g • x) = g • (γ • x))
    (hE : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) (x₀ : fixedPoints Γ X) :
    letI := orbitBaseAction (G := H) (X := E) (α := (1 : Γ →* MulAut H)) fun γ g x => hE γ g x
    letI := quotientProdActing hX hE
    EquivariantMap Γ (orbitRel.Quotient H E) (QuotientProdOrbit H X E) :=
  letI := orbitBaseAction (G := H) (X := E) (α := (1 : Γ →* MulAut H)) fun γ g x => hE γ g x
  letI := quotientProdActing hX hE
  ⟨⟨quotientProdInclusion H E x₀.1, isQuotientMap_quotient_mk'.continuous_iff.2
      (continuous_quotientProdMk.comp (continuous_const.prodMk continuous_id))⟩, by
    rintro γ ⟨y⟩
    refine congrArg (quotientProdMk H) (Prod.ext ?_ rfl)
    exact (x₀.2 γ).symm⟩

variable [TopologicalSpace Γ] [TopologicalSpace G]

/-- **The map `(X × E)/G → Y` is a map `B(ρ)`** for the projection `ρ : G → G/H` (tom Dieck,
*Transformation Groups*, (8.22), Exercise 12): it is covered by the projection `X × E → X`. -/
theorem coversAlong_quotientProdMap
    (hq : IsTwistedBundle (1 : Γ →* MulAut (G ⧸ H)) q)
    (hE : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) :
    letI := quotientProdAction H X E
    letI := quotientProdActing hq.twist hE
    CoversAlong (QuotientGroup.mk' H) (quotientProdMk H : X × E → _) q
      (quotientProdMap hq.twist hE hq.principal.continuous_proj hq.principal.proj_smul
        hq.proj_smul) := by
  let := quotientProdAction H X E
  exact ⟨ContinuousMap.fst, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

omit [TopologicalSpace Γ] [TopologicalSpace G] in
/-- **The map `E/H → (X × E)/G` is a map `B(ρ)`** for the inclusion `ρ : H → G` (tom Dieck,
*Transformation Groups*, (8.22), Exercise 12): it is covered by the map `y ↦ (x₀, y)`. -/
theorem coversAlong_quotientProdFiberMap
    (hX : ∀ (γ : Γ) (g : G ⧸ H) (x : X), γ • (g • x) = g • (γ • x))
    (hE : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) (x₀ : fixedPoints Γ X) :
    letI := orbitBaseAction (G := H) (X := E) (α := (1 : Γ →* MulAut H)) fun γ g x => hE γ g x
    letI := quotientProdAction H X E
    letI := quotientProdActing hX hE
    CoversAlong H.subtype (Quotient.mk (orbitRel H E)) (quotientProdMk H : X × E → _)
      (quotientProdFiberMap hX hE x₀) := by
  let := quotientProdAction H X E
  refine ⟨⟨fun y => (x₀.1, y), by fun_prop⟩, fun h y => Prod.ext ?_ rfl,
    fun γ y => Prod.ext (x₀.2 γ).symm rfl, fun _ => rfl⟩
  change x₀.1 = ((h : G) : G ⧸ H) • x₀.1
  rw [(QuotientGroup.eq_one_iff (h : G)).2 h.2, one_smul]

variable [IsTopologicalGroup G]

/-- **The map `(X × E)/G → Y` is a fibre bundle** with fibre `E/H` and structure group `G/H` (tom
Dieck, *Transformation Groups*, (8.22), Exercise 12). -/
theorem isStructureBundle_quotientProdMap [ContinuousSMul G E]
    (hq : IsTwistedBundle (1 : Γ →* MulAut (G ⧸ H)) q)
    (hE : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) :
    letI := quotientProdActing hq.twist hE
    ∃ Φ, IsStructureBundle (fun (f : orbitRel.Quotient H E) (a : G ⧸ H) => a⁻¹ • f)
      (quotientProdMap hq.twist hE hq.principal.continuous_proj hq.principal.proj_smul
        hq.proj_smul) Φ := by
  have := hq.continuous_fiber
  have := continuousSMul_orbitQuotient (H := H) (E := E)
  obtain ⟨e, he⟩ := exists_quotientProdHomeomorph (H := H) (X := X) (E := E)
  refine ⟨_, (hq.principal.isStructureBundle_balanced (F := orbitRel.Quotient H E)).congrTotal e
    fun z => ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := quotientProdMk_surjective z
  rw [he, hq.principal.proj_balancedProj_mk]
  rfl

/-- The map `E/H → (X × E)/G`, `H y ↦ [x₀, y]`, is an embedding onto the fibre of `(X × E)/G → Y`
over `q x₀`. -/
theorem isEmbedding_quotientProdFiberMap [ContinuousSMul G E]
    (hq : IsTwistedBundle (1 : Γ →* MulAut (G ⧸ H)) q)
    (hE : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) (x₀ : fixedPoints Γ X) :
    letI := orbitBaseAction (G := H) (X := E) (α := (1 : Γ →* MulAut H)) fun γ g x => hE γ g x
    letI := quotientProdActing hq.twist hE
    IsEmbedding (quotientProdFiberMap hq.twist hE x₀) ∧
      range (quotientProdFiberMap hq.twist hE x₀) =
        quotientProdMap hq.twist hE hq.principal.continuous_proj hq.principal.proj_smul
          hq.proj_smul ⁻¹' {q x₀.1} := by
  have := hq.continuous_fiber
  have hfib (x y : X) (hxy : q x = q y) : ∃ g : G ⧸ H, g • x = y :=
    hq.principal.exists_smul_eq hxy
  have hc : HasEquivariantCharts (G ⧸ H) (Quotient.mk (orbitRel (G ⧸ H) X)) :=
    hq.principal.congrBase (orbitHomeomorphOfIsQuotientMap
      hq.principal.isOpenQuotientMap.isQuotientMap hq.principal.proj_smul hfib).symm fun x =>
        ((Homeomorph.symm_apply_eq _).2 rfl).symm
  refine ⟨isEmbedding_quotientProdInclusion hc x₀.1,
    (range_quotientProdInclusion x₀.1).trans (Set.ext fun z => ?_)⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := quotientProdMk_surjective z
  change Quotient.mk _ x = Quotient.mk _ x₀.1 ↔ q x = q x₀.1
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    rw [← hg]
    exact hq.principal.proj_smul g _
  · intro h
    obtain ⟨g, hg⟩ := hfib _ _ h.symm
    exact Quotient.sound ⟨g, hg⟩

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

omit [IsTopologicalGroup G] [IsTopologicalGroup Γ] in
/-- The total space of a universal `(Γ, G)`-bundle has a point which is fixed by `Γ`. -/
theorem IsTwistedBundle.IsUniversal.nonempty_fixedPoints [IsTopologicalGroup Γ]
    [IsTopologicalGroup G] [T2Space G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    {h : IsTwistedBundle (1 : Γ →* MulAut G) p} (hu : h.IsUniversal) :
    Nonempty (fixedPoints Γ E) := by
  obtain ⟨⟨y, hy⟩, -⟩ := hu.exists_path_of_homomorphism hΓ ⟨1, continuous_const⟩
  refine ⟨⟨y, fun γ => (hy γ).trans ?_⟩⟩
  change (1 : G)⁻¹ • y = y
  rw [inv_one, one_smul]

/-- **`(X × E)/G` is a model for `B(Γ, G)`** (tom Dieck, *Transformation Groups*, (8.22),
Exercise 12): if `X → Y` is a universal `(Γ, G/H)`-bundle and `E → B` a universal `(Γ, G)`-bundle,
then `X × E → (X × E)/G` is a universal `(Γ, G)`-bundle. -/
theorem exists_isUniversal_quotientProd [T2Space (G ⧸ H)]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    {h₁ : IsTwistedBundle (1 : Γ →* MulAut (G ⧸ H)) q} (hu₁ : h₁.IsUniversal)
    {h₂ : IsTwistedBundle (1 : Γ →* MulAut G) p} (hu₂ : h₂.IsUniversal) :
    letI := quotientProdAction H X E
    letI := quotientProdActing h₁.twist h₂.twist
    ∃ h : IsTwistedBundle (1 : Γ →* MulAut G) (quotientProdMk H : X × E → _), h.IsUniversal := by
  let := quotientProdAction H X E
  let := quotientProdActing h₁.twist h₂.twist
  have := h₁.continuous_fiber
  have := h₂.continuous_fiber
  have := h₁.continuous_total
  have := h₂.continuous_total
  have : ContinuousSMul G (X × E) :=
    ⟨((QuotientGroup.continuous_mk.comp continuous_fst).smul
      (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  have ht := quotientProd_twist h₁.twist h₂.twist
  let := h₁.action
  let := h₂.action
  have hnum : letI := semidirectAction ht
      IsFamilyNumerable (graphFamily (1 : Γ →* MulAut G)) (X × E) := by
    let := semidirectAction ht
    exact (h₂.isNumerable_iff_isFamilyNumerable.1 hu₂.1).comap
      ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩
  have h : IsTwistedBundle (1 : Γ →* MulAut G) (quotientProdMk H : X × E → _) :=
    isTwistedBundle_orbitProj ht (continuous_trivialTwist Γ G) hnum
  refine ⟨h, h.isUniversal_iff.2 ⟨h.isNumerable_iff_isFamilyNumerable.2 hnum, fun S hS => ?_⟩⟩
  obtain ⟨y₁, k₁, hk₁, a₁, b₁⟩ := hu₁.subgroupContractible
    (map_extendStructure_mem_graphFamily hΓ (ρ := QuotientGroup.mk' H)
      QuotientGroup.continuous_mk hS)
  obtain ⟨y₂, k₂, hk₂, a₂, b₂⟩ := hu₂.subgroupContractible hS
  refine ⟨(y₁, y₂), ⟨fun z => (k₁ (z.1, z.2.1), k₂ (z.1, z.2.2)), by fun_prop⟩, fun t a ha x => ?_,
    fun x => Prod.ext (a₁ _) (a₂ _), fun x => Prod.ext (b₁ _) (b₂ _)⟩
  exact Prod.ext (hk₁ t _ (Subgroup.mem_map_of_mem _ ha) x.1) (hk₂ t _ ha x.2)

end Normal

end TopComb
