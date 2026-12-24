module

public import TopComb.TransformationGroups.BundleExercises.ActingSubgroups
public import TopComb.TransformationGroups.BundleExercises.GraphSubgroups
public import TopComb.LieGroups.Finiteness.QuotientLieGroup

/-!
# Universal bundles for a quotient of the acting group

Let `Γ` be a compact Lie group, `Λ` a closed normal subgroup, `G` a compact group and `p : E → B` a
universal `(Γ, G)`-bundle, where the actions of `Γ` and `G` on `E` commute. Let `Z ⊆ B` be the set
of the points over which `Λ` acts trivially on `E`. Then `Γ/Λ` acts on `Z` and on `p⁻¹(Z)`, and
`p⁻¹(Z) → Z` is a universal `(Γ/Λ, G)`-bundle (`TopComb.exists_isUniversal_fixedPart`).

By the characterization of universal bundles it has to be shown that `p⁻¹(Z) = E^Λ` is numerable for
the graph subgroups of `G × Γ/Λ` and contractible with respect to each of them. The preimage of such
a subgroup in `G × Γ` is a graph subgroup which contains `Λ`, and an equivariant contraction of `E`
preserves `E^Λ`.

This is used for the classifying spaces of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
p. 70.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function

namespace TopComb

open TwistedBundle

/-! ### Actions of a quotient group -/

section QuotientAction

variable {Γ : Type*} [Group Γ] {Λ : Subgroup Γ} [Λ.Normal] {X : Type*} [MulAction Γ X]

/-- If the normal subgroup `Λ` acts trivially on `X`, then `Γ/Λ` acts on `X`. -/
abbrev quotientGroupAction (hX : ∀ a ∈ Λ, ∀ x : X, a • x = x) : MulAction (Γ ⧸ Λ) X :=
  MulAction.compHom X (QuotientGroup.lift Λ (MulAction.toPermHom Γ X) fun a ha ↦
    Equiv.ext fun x ↦ hX a ha x)

/-- The action of a class `γ Λ` is the action of `γ`. -/
theorem mk_smul_quotientGroupAction (hX : ∀ a ∈ Λ, ∀ x : X, a • x = x) (γ : Γ) (x : X) :
    letI := quotientGroupAction hX
    (γ : Γ ⧸ Λ) • x = γ • x :=
  rfl

theorem continuousSMul_quotientGroupAction [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace X] [ContinuousSMul Γ X] (hX : ∀ a ∈ Λ, ∀ x : X, a • x = x) :
    letI := quotientGroupAction hX
    ContinuousSMul (Γ ⧸ Λ) X := by
  let := quotientGroupAction hX
  refine ⟨((QuotientGroup.isOpenQuotientMap_mk (N := Λ)).prodMap
    (IsOpenQuotientMap.id (X := X))).isQuotientMap.continuous_iff.2 ?_⟩
  exact continuous_smul (M := Γ) (X := X)

end QuotientAction

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  (Λ : Subgroup Γ) [Λ.Normal]

variable (G) in
/-- The projection `G × Γ → G × Γ/Λ` of the trivial semidirect products. -/
def quotientActing : G ⋊[(1 : Γ →* MulAut G)] Γ →* G ⋊[(1 : (Γ ⧸ Λ) →* MulAut G)] (Γ ⧸ Λ) :=
  SemidirectProduct.map (MonoidHom.id G) (QuotientGroup.mk' Λ) fun _ ↦ rfl

omit [TopologicalSpace Γ] [TopologicalSpace G] in
theorem quotientActing_mk (g : G) (γ : Γ) : quotientActing G Λ ⟨g, γ⟩ = ⟨g, (γ : Γ ⧸ Λ)⟩ := rfl

theorem continuous_quotientActing : Continuous (quotientActing G Λ) :=
  TwistedBundle.continuous_mk continuous_left (QuotientGroup.continuous_mk.comp continuous_right)

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] [CompactSpace G] [T2Space G]
  {Λ}

omit [IsTopologicalGroup Γ] in
/-- The preimage of a graph subgroup of `G × Γ/Λ` in `G × Γ` is a graph subgroup. -/
theorem comap_quotientActing_mem_graphFamily (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hΛ : IsClosed (Λ : Set Γ)) {S : Subgroup (G ⋊[(1 : (Γ ⧸ Λ) →* MulAut G)] (Γ ⧸ Λ))}
    (hS : S ∈ graphFamily (1 : (Γ ⧸ Λ) →* MulAut G)) :
    S.comap (quotientActing G Λ) ∈ graphFamily (1 : Γ →* MulAut G) := by
  have hQ := isFiniteDimRealLieGroup_quotient hΓ hΛ
  obtain ⟨h1, h2⟩ := (mem_graphFamily_iff hQ (continuous_trivialTwist (Γ ⧸ Λ) G)).1 hS
  exact (mem_graphFamily_iff hΓ (continuous_trivialTwist Γ G)).2
    ⟨h1.preimage (continuous_quotientActing Λ), fun g hg ↦ h2 g hg⟩

/-! ### Numerable spaces -/

/-- Let `X` be numerable for the graph subgroups of `G × Γ`, and let `Q ⊆ X` be an invariant subset
on which `Λ` acts trivially, with an action of `G × Γ/Λ` that extends the action of `G × Γ`. Then
`Q` is numerable for the graph subgroups of `G × Γ/Λ`. -/
theorem isFamilyNumerable_quotientActing (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hΛ : IsClosed (Λ : Set Γ))
    {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    [MulAction (G ⋊[(1 : Γ →* MulAut G)] Γ) X]
    [MulAction (G ⋊[(1 : (Γ ⧸ Λ) →* MulAut G)] (Γ ⧸ Λ)) Q] (i : C(Q, X))
    (hi : ∀ (a : G ⋊[(1 : Γ →* MulAut G)] Γ) (x : Q), i (quotientActing G Λ a • x) = a • i x)
    (hX : IsFamilyNumerable (graphFamily (1 : Γ →* MulAut G)) X) :
    IsFamilyNumerable (graphFamily (1 : (Γ ⧸ Λ) →* MulAut G)) Q := by
  have hQ := isFiniteDimRealLieGroup_quotient hΓ hΛ
  have hs : Surjective (quotientActing G Λ) := by
    rintro ⟨g, γ⟩
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    exact ⟨⟨g, γ⟩, rfl⟩
  have := isTopologicalGroup (continuous_trivialTwist Γ G)
  have := isTopologicalGroup (continuous_trivialTwist (Γ ⧸ Λ) G)
  have : CompactSpace (G ⋊[(1 : Γ →* MulAut G)] Γ) := compactSpace
  have : CompactSpace (G ⋊[(1 : (Γ ⧸ Λ) →* MulAut G)] (Γ ⧸ Λ)) := compactSpace
  have hL := isFiniteDimRealLieGroup (continuous_trivialTwist (Γ ⧸ Λ) G) hQ hG
  have : T2Space (G ⋊[(1 : (Γ ⧸ Λ) →* MulAut G)] (Γ ⧸ Λ)) := hL.1
  have hc := continuous_quotientActing (G := G) Λ
  have ho : IsOpenQuotientMap (quotientActing G Λ) :=
    MonoidHom.isOpenQuotientMap_of_isQuotientMap (hc.isClosedMap.isQuotientMap hc hs)
  have hker (a : G ⋊[(1 : Γ →* MulAut G)] Γ) (x : Q) (ha : quotientActing G Λ a = 1) :
      a • i x = i x := by rw [← hi, ha, one_smul]
  obtain ⟨J, U, K, f, t, -, hK, hfc, hfe, htU, hti⟩ := hX
  refine IsFamilyNumerable.of_posSet (fun j ↦ (t j).comp i) (fun j x ↦ t.nonneg j _)
    (fun x ↦ hasSum_partitionOfUnity t _) (fun j b x ↦ ?_) fun j ↦ ?_
  · obtain ⟨a, rfl⟩ := hs b
    exact (congrArg (t j) (hi a x)).trans (hti j a _)
  -- the points of the local object that are fixed by `Λ`
  let N := (quotientActing G Λ).ker
  let F : SubMulAction (G ⋊[(1 : Γ →* MulAut G)] Γ) ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ K j) :=
    { carrier := {c | ∀ a ∈ N, a • c = c}
      smul_mem' := fun b c hc a ha ↦ by
        have h1 := hc _ ((inferInstance : N.Normal).conj_mem a ha b⁻¹)
        rwa [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at h1 }
  let φ₀ : {φ : G ⋊[(1 : Γ →* MulAut G)] Γ →* Equiv.Perm F // N ≤ φ.ker} :=
    ⟨MulAction.toPermHom _ F, fun a ha ↦ Equiv.ext fun c ↦ Subtype.ext (c.2 a ha)⟩
  let φ := (quotientActing G Λ).liftOfRightInverse _ (rightInverse_surjInv hs) φ₀
  let : MulAction (G ⋊[(1 : (Γ ⧸ Λ) →* MulAut G)] (Γ ⧸ Λ)) F := MulAction.compHom F φ
  have hφ (a : G ⋊[(1 : Γ →* MulAut G)] Γ) (c : F) : quotientActing G Λ a • c = a • c :=
    DFunLike.congr_fun ((quotientActing G Λ).liftOfRightInverse_comp_apply _
      (rightInverse_surjInv hs) φ₀ a) c
  obtain ⟨hKc, hKf⟩ := (mem_graphFamily_iff_free hΓ (continuous_trivialTwist Γ G)).1 (hK j)
  have hFc : IsClosed (F : Set ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ K j)) := by
    have : (F : Set ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ K j)) = ⋂ a ∈ N, {c | a • c = c} := by
      ext c
      simp only [mem_iInter]
      rfl
    rw [this]
    exact isClosed_biInter fun a _ ↦ isClosed_eq (continuous_const_smul a) continuous_id
  have : CompactSpace F := isCompact_iff_compactSpace.1 hFc.isCompact
  have : ContinuousSMul (G ⋊[(1 : (Γ ⧸ Λ) →* MulAut G)] (Γ ⧸ Λ)) F := by
    refine ⟨(ho.prodMap (IsOpenQuotientMap.id (X := F))).isQuotientMap.continuous_iff.2 ?_⟩
    exact (continuous_smul (M := G ⋊[(1 : Γ →* MulAut G)] Γ) (X := F)).congr fun z ↦
      (hφ z.1 z.2).symm
  have hF : IsFamilyNumerable (graphFamily (1 : (Γ ⧸ Λ) →* MulAut G)) F := by
    refine isFamilyNumerable_of_paracompactSpace hL fun c ↦ ?_
    refine (mem_graphFamily_iff hQ (continuous_trivialTwist _ _)).2
      ⟨isClosed_eq (continuous_id.smul continuous_const) continuous_const, fun g hg ↦ ?_⟩
    exact hKf g c.1 (congrArg Subtype.val ((hφ (inl g) c).symm.trans hg))
  have hU (x : Q) (hx : 0 < t j (i x)) : i x ∈ U j := htU j hx.ne'
  refine hF.comap ⟨⟨fun x ↦ ⟨f j ⟨i x.1, hU x.1 x.2⟩, fun a ha ↦ ?_⟩, ?_⟩, fun b x ↦ ?_⟩
  · refine (hfe j a ⟨i x.1, hU x.1 x.2⟩).symm.trans (congrArg (f j) (Subtype.ext ?_))
    exact hker a x.1 ha
  · exact ((hfc j).comp ((i.continuous.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  · obtain ⟨a, rfl⟩ := hs b
    refine Eq.trans (Subtype.ext ?_) (hφ a _).symm
    refine Eq.trans (congrArg (f j) (Subtype.ext ?_)) (hfe j a ⟨i x.1, hU x.1 x.2⟩)
    exact hi a x.1

/-! ### Universal bundles -/

section Universal

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] [MulAction Γ E]
  [MulAction Γ B] {p : E → B} {h : IsTwistedBundle (1 : Γ →* MulAut G) p} {Z : SubMulAction Γ B}

/-- Let `Λ` act trivially on the part of `E` over the `Γ`-subspace `Z` of `B`. The action of `Γ/Λ`
on `Z`. -/
abbrev fixedPartBaseAction (h : IsTwistedBundle (1 : Γ →* MulAut G) p)
    (hZ : ∀ x, p x ∈ Z ↔ ∀ a ∈ Λ, a • x = x) : MulAction (Γ ⧸ Λ) Z :=
  quotientGroupAction fun a ha z ↦ by
    obtain ⟨x, hx⟩ := h.principal.surjective z.1
    refine Subtype.ext ?_
    change a • z.1 = z.1
    rw [← hx, ← h.proj_smul, (hZ x).1 (by rw [hx]; exact z.2) a ha]

/-- The part of `E` over the `Γ`-subspace `Z`, as a `Γ`-subspace. -/
def trivialActionPart (h : IsTwistedBundle (1 : Γ →* MulAut G) p) (Z : SubMulAction Γ B) :
    SubMulAction Γ E where
  carrier := p ⁻¹' Z
  smul_mem' γ x hx := by
    rw [mem_preimage, h.proj_smul]
    exact Z.smul_mem γ hx

/-- The action of `Γ/Λ` on the part of `E` over `Z`. -/
abbrev fixedPartAction (h : IsTwistedBundle (1 : Γ →* MulAut G) p)
    (hZ : ∀ x, p x ∈ Z ↔ ∀ a ∈ Λ, a • x = x) : MulAction (Γ ⧸ Λ) (trivialActionPart h Z) :=
  quotientGroupAction fun a ha x ↦ Subtype.ext ((hZ x.1).1 x.2 a ha)

/-- The action of the structure group on the part of `E` over `Z`. -/
abbrev fixedPartStructureAction (h : IsTwistedBundle (1 : Γ →* MulAut G) p)
    (Z : SubMulAction Γ B) : MulAction G (trivialActionPart h Z) where
  smul g x := ⟨g • x.1, by
    change p (g • x.1) ∈ Z
    rw [h.principal.proj_smul]
    exact x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g g' x := Subtype.ext (mul_smul g g' x.1)

/-- The projection of the part of `E` over `Z`. -/
def fixedPartProj (h : IsTwistedBundle (1 : Γ →* MulAut G) p) (Z : SubMulAction Γ B)
    (x : trivialActionPart h Z) : Z :=
  ⟨p x.1, x.2⟩

/-- **Universal bundles for a quotient of the acting group.** Let `Γ` and `G` be compact Lie groups,
`Λ` a closed normal subgroup of `Γ` and `p : E → B` a universal `(Γ, G)`-bundle. Let `Z` be the set
of the points of `B` over which `Λ` acts trivially on `E`. Then the restriction of `E` to `Z` is a
universal `(Γ/Λ, G)`-bundle. -/
theorem exists_isUniversal_fixedPart (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hΛ : IsClosed (Λ : Set Γ))
    (hu : h.IsUniversal) (hZ : ∀ x, p x ∈ Z ↔ ∀ a ∈ Λ, a • x = x) :
    letI := fixedPartBaseAction h hZ
    letI := fixedPartAction h hZ
    letI := fixedPartStructureAction h Z
    ∃ h' : IsTwistedBundle (1 : (Γ ⧸ Λ) →* MulAut G) (fixedPartProj h Z), h'.IsUniversal := by
  let := fixedPartBaseAction h hZ
  let := fixedPartAction h hZ
  let := fixedPartStructureAction h Z
  have := h.continuous_total
  have := h.continuous_fiber
  have : ContinuousSMul Γ (trivialActionPart h Z) := inferInstance
  have : ContinuousSMul (Γ ⧸ Λ) (trivialActionPart h Z) := continuousSMul_quotientGroupAction _
  have : ContinuousSMul G (trivialActionPart h Z) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have ht (γ : Γ ⧸ Λ) (g : G) (x : trivialActionPart h Z) :
      γ • (g • x) = (1 : (Γ ⧸ Λ) →* MulAut G) γ g • (γ • x) := by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    exact Subtype.ext (h.twist γ g x.1)
  let := h.action
  have hnum : letI := semidirectAction ht
      IsFamilyNumerable (graphFamily (1 : (Γ ⧸ Λ) →* MulAut G)) (trivialActionPart h Z) := by
    let := semidirectAction ht
    exact isFamilyNumerable_quotientActing hΓ hG hΛ ⟨Subtype.val, continuous_subtype_val⟩
      (fun _ _ ↦ rfl) (h.isNumerable_iff_isFamilyNumerable.1 hu.1)
  have hp : IsOpenQuotientMap (fixedPartProj h Z) :=
    h.principal.isOpenQuotientMap.restrictPreimage (Z : Set B)
  have h' : IsTwistedBundle (1 : (Γ ⧸ Λ) →* MulAut G) (fixedPartProj h Z) := by
    refine isTwistedBundle_of_isFamilyNumerable ht (continuous_trivialTwist _ _) hp
      (fun g x ↦ Subtype.ext (h.principal.proj_smul g x.1)) (fun x y hxy ↦ ?_) (fun γ x ↦ ?_) hnum
    · obtain ⟨g, hg⟩ := h.principal.exists_smul_eq (congrArg Subtype.val hxy)
      exact ⟨g, Subtype.ext hg⟩
    · obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
      exact Subtype.ext (h.proj_smul γ x.1)
  refine ⟨h', h'.isUniversal_iff.2 ⟨h'.isNumerable_iff_isFamilyNumerable.2 hnum, fun S hS ↦ ?_⟩⟩
  obtain ⟨y, k, hk, h0, h1⟩ :=
    hu.subgroupContractible (comap_quotientActing_mem_graphFamily hΓ hΛ hS)
  have hmem (a : Γ) (ha : a ∈ Λ) :
      (inr a : G ⋊[(1 : Γ →* MulAut G)] Γ) ∈ S.comap (quotientActing G Λ) := by
    have h2 : quotientActing G Λ (inr a) = 1 :=
      SemidirectProduct.ext rfl ((QuotientGroup.eq_one_iff a).2 ha)
    rw [Subgroup.mem_comap, h2]
    exact S.one_mem
  have hfix (z : unitInterval × E) (hz : p z.2 ∈ Z) : p (k z) ∈ Z := (hZ _).2 fun a ha ↦ by
    have h2 := hk z.1 _ (hmem a ha) z.2
    rw [h.action_inr, h.action_inr, (hZ z.2).1 hz a ha] at h2
    exact h2.symm
  have hy : p y ∈ Z := (hZ y).2 fun a ha ↦ by
    have h2 := SubgroupContractible.smul_eq hk h1 (hmem a ha)
    rwa [h.action_inr] at h2
  refine ⟨⟨y, hy⟩, ⟨fun z ↦ ⟨k (z.1, z.2.1), hfix (z.1, z.2.1) z.2.2⟩, ?_⟩, fun t a ha x ↦ ?_,
    fun x ↦ Subtype.ext (h0 x.1), fun x ↦ Subtype.ext (h1 x.1)⟩
  · exact (k.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · obtain ⟨g, γ⟩ := a
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    exact Subtype.ext (hk t ⟨g, γ⟩ ha x.1)

end Universal

end TopComb
