module

public import TopComb.EquivariantHomotopy.StableSplitting.FixedPointExtension

/-!
# Stable `G`-maps are determined by their fixed points, for adjacent families

Let `G` be a finite group and `H` a subgroup, `N = NH`, `W = N/H`. Let `𝔉` be a family of subgroups
which contains all proper subgroups of `H` but not `H`. Let `Y` be a pointed `G`-space such that
`Y^J` is the base point for `J ∉ 𝔉` not conjugate to `H`, and such that `Y` has a pointed
`K`-equivariant contraction for `K ∈ 𝔉`. Then the map

`ω₀ᴳ(T; Y) → ω₀ᴺ(T; Y) → ω₀ᵂ(T^H; Y^H)`,

restriction followed by the passage to the `H`-fixed points, is injective for each pointed `G`-space
`T` whose suspensions `S^V ∧ T` are pointed `G`-complexes
(`TopComb.StableClasses.fixedPoints_res_injective`).

The two conditions on `Y` are satisfied for the terms of the pair of adjacent families in the proof
of the splitting theorem of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II(7.7).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

universe u

/-! ### Pointed contractions -/

section Contraction

variable {G : Type*} [Group G] {S Y : Type*} [TopologicalSpace S] [MulAction G S] {s₀ : S}
  {hs₀ : ∀ g : G, g • s₀ = s₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}

/-- The pointed `G`-space `Y` has a pointed `L`-equivariant contraction, for a subgroup `L`. -/
def HasPointedContraction (L : Subgroup G) (y₀ : Y) : Prop :=
  ∃ C : C(I × Y, Y), (∀ y, C (0, y) = y) ∧ (∀ y, C (1, y) = y₀) ∧ (∀ t, C (t, y₀) = y₀) ∧
    ∀ t, ∀ k ∈ L, ∀ y, C (t, k • y) = k • C (t, y)

/-- A pointed contraction of `Y` gives one of `S ∧ Y`. -/
theorem HasPointedContraction.smash {L : Subgroup G} (h : HasPointedContraction L y₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) :
    HasPointedContraction L (Smash.base : Smash hs₀ hy₀) := by
  obtain ⟨C, h0, h1, hb, hL⟩ := h
  refine ⟨smashFamily hy₀ hy₀ .snd C (fun _ ↦ rfl) hb, fun p ↦ ?_, fun p ↦ ?_, fun _ ↦ rfl,
    fun t k hk p ↦ ?_⟩
  · induction p using Smash.mk_induction with
    | h s y => exact congrArg (Smash.mk s) (h0 y)
  · induction p using Smash.mk_induction with
    | h s y => exact (congrArg (Smash.mk s) (h1 y)).trans (Smash.mk_right s)
  · induction p using Smash.mk_induction with
    | h s y => exact congrArg (Smash.mk (k • s)) (hL t k hk y)

/-- The fixed point space of a space with a pointed `L`-contraction is contractible. -/
theorem HasPointedContraction.contractibleSpace {L : Subgroup G} (h : HasPointedContraction L y₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) : ContractibleSpace (MulAction.fixedPoints L Y) := by
  obtain ⟨C, h0, h1, -, hL⟩ := h
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨y₀, fun k ↦ hy₀ k⟩, ⟨{
    toFun := fun p ↦ ⟨C (p.1, p.2), fun k ↦ (hL p.1 k k.2 p.2).symm.trans
      (congrArg (fun y ↦ C (p.1, y)) (p.2.2 k))⟩
    continuous_toFun := (C.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun y ↦ Subtype.ext (h0 y)
    map_one_left := fun y ↦ Subtype.ext (h1 y) }⟩⟩

end Contraction

/-- Transport of a model of the fixed point space along an equivariant homeomorphism. -/
def FixedModel.transHomeomorph {K W : Type*} [Group K] [Group W] {φ : K →* W} {Y₀ Y Y' : Type*}
    [TopologicalSpace Y₀] [MulAction W Y₀] [TopologicalSpace Y] [MulAction K Y]
    [TopologicalSpace Y'] [MulAction K Y'] {y₀' : Y₀} {y₀ : Y} {y₁ : Y'}
    (i : FixedModel φ y₀' y₀) (e : Y ≃ₜ Y') (he : ∀ (k : K) y, e (k • y) = k • e y)
    (hb : e y₀ = y₁) : FixedModel φ y₀' y₁ where
  toMap := (⟨e, e.continuous⟩ : C(Y, Y')).comp i.toMap
  map_base := (congrArg e i.map_base).trans hb
  isClosedEmbedding := e.isClosedEmbedding.comp i.isClosedEmbedding
  map_smul k y := (congrArg e (i.map_smul k y)).trans (he k _)
  exists_eq y hy := by
    obtain ⟨y', h⟩ := i.exists_eq (e.symm y) fun k hk ↦ e.injective (by
      rw [he, e.apply_symm_apply, hy k hk])
    exact ⟨y', (congrArg e h).trans (e.apply_symm_apply y)⟩
  isClosed_base := by
    have h := e.isClosedMap _ i.isClosed_base
    rwa [image_singleton, hb] at h

/-- The action of a finite group on a complex representation is continuous. -/
theorem continuousConstSMul_complexRep (G V : Type*) [Group G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] :
    ContinuousConstSMul G V :=
  ⟨fun g ↦ (DistribSMul.toLinearMap ℂ V g).continuous_of_finiteDimensional⟩

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

variable {T₀ Y₀ : Type*} {T : Type u} {Y : Type*} [TopologicalSpace T₀]
  [MulAction (NormalizerQuotient H) T₀] {t₀' : T₀} [TopologicalSpace Y₀]
  [MulAction (NormalizerQuotient H) Y₀] {y₀' : Y₀} [TopologicalSpace T] [MulAction G T] {t₀ : T}
  {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- The relation `IsFixedMap` respects equality of the `K`-maps. -/
theorem IsFixedMap.of_eq {K W : Type*} [Group K] [Group W] {φ : K →* W} {T₀ T Y₀ Y U V : Type*}
    [TopologicalSpace T₀] [MulAction W T₀] [TopologicalSpace T] [MulAction K T]
    [TopologicalSpace Y₀] [MulAction W Y₀] [TopologicalSpace Y] [MulAction K Y] {t₀' : T₀} {t₀ : T}
    {ht₀' : ∀ w : W, w • t₀' = t₀'} {ht₀ : ∀ k : K, k • t₀ = t₀} {y₀' : Y₀} {y₀ : Y}
    {hy₀' : ∀ w : W, w • y₀' = y₀'} {hy₀ : ∀ k : K, k • y₀ = y₀} [NormedAddCommGroup U]
    [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction W U] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V] {j : FixedModel φ t₀' t₀}
    {i : FixedModel φ y₀' y₀} {ι : U →ₗ[ℂ] V} {hι : IsFixedRep φ ι}
    {f f' : PointedEquivariantMap K (RepSuspension K V ht₀) (RepSuspension K V hy₀) Smash.base
      Smash.base}
    {f₀ : PointedEquivariantMap W (RepSuspension W U ht₀') (RepSuspension W U hy₀') Smash.base
      Smash.base} (hf : IsFixedMap j i hι f f₀) (h : f' = f) : IsFixedMap j i hι f' f₀ :=
  h ▸ hf

/-- The restriction to a subgroup is compatible with the stabilization maps on representatives. -/
theorem resMap_stabMap {G T Y U V W : Type*} [Group G] (K : Subgroup G) [TopologicalSpace T]
    [MulAction G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace Y] [MulAction G Y]
    {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V]
    [DistribMulAction G W] (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : PointedEquivariantMap G (RepSuspension G V ht₀) (RepSuspension G V hy₀) Smash.base
      Smash.base) :
    resMap K (stabMap φ hφ f) = stabMap (G := K) φ (fun k p ↦ hφ k p) (resMap K f) :=
  eq_stabMap_of_translate (resFix K ht₀) (resFix K hy₀) φ _ _ fun u z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z', (toRes K ht₀ V).1 z' = z := ⟨_, toRes_ofRes K ht₀ z⟩
    rw [← toRes_translate, resMap_toRes, resMap_toRes, ← toRes_translate, stabMap_translate]

/-- The pointed `G`-space `T` has the property that `S^V ∧ T` is a pointed `G`-complex for each
complex representation `V` of `G`. -/
def IsStablyComplex (ht₀ : ∀ g : G, g • t₀ = t₀) : Prop :=
  ∀ V : ComplexModule G, Nonempty (RelGCWComplex G
    (univ : Set (RepSuspension G V.Space ht₀)) {Smash.base})

/-- The identification of the `N`-space `S^V ∧ T` with the restriction of the `G`-space `S^V ∧ T`,
as a homeomorphism. -/
def ofResHomeomorph {G T : Type*} [Group G] [TopologicalSpace T] [MulAction G T] {t₀ : T}
    (K : Subgroup G) (ht₀ : ∀ g : G, g • t₀ = t₀) (V : Type*)
    [NormedAddCommGroup V] [DistribMulAction G V] :
    RepSuspension K V (resFix K ht₀) ≃ₜ RepSuspension G V ht₀ where
  toFun := (ofRes K ht₀ V).1
  invFun := (toRes K ht₀ V).1
  left_inv := toRes_ofRes K ht₀
  right_inv := ofRes_toRes K ht₀
  continuous_toFun := (ofRes K ht₀ V).1.continuous
  continuous_invFun := (toRes K ht₀ V).1.continuous

/-- Two `G`-maps `S^V ∧ T → S^V ∧ Y` with homotopic maps of `H`-fixed points represent the same
stable map. -/
theorem stableClass_eq_of_isFixedMap [T2Space T] [ContinuousConstSMul G T]
    [ContinuousConstSMul G Y] (hT : IsStablyComplex ht₀)
    {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
    {hy₀' : ∀ w : NormalizerQuotient H, w • y₀' = y₀'}
    {j : FixedModel (weylProj H) t₀' t₀} {i : FixedModel (weylProj H) y₀' y₀}
    {𝔉 : Set (Subgroup G)} (hconj : ∀ L, ∀ g : G, L.map (MulAut.conj g).toMonoidHom ∈ 𝔉 → L ∈ 𝔉)
    (hsub : ∀ L ∈ 𝔉, ∀ L', L' ≤ L → L' ∈ 𝔉) (hH : H ∉ 𝔉) (hlt : ∀ L < H, L ∈ 𝔉)
    (hY1 : ∀ J ∉ 𝔉, (∀ g : G, J ≠ H.map (MulAut.conj g).toMonoidHom) →
      ∀ y : Y, (∀ k ∈ J, k • y = y) → y = y₀)
    (hY2 : ∀ L ∈ 𝔉, HasPointedContraction L y₀) {U : Type*} {V : Type} [NormedAddCommGroup U]
    [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction (NormalizerQuotient H) U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
    [SMulCommClass G ℂ V] {ι : U →ₗ[ℂ] V} {hι : IsFixedRep (weylProj H) ι}
    {f f' : PointedEquivariantMap G (RepSuspension G V ht₀) (RepSuspension G V hy₀) Smash.base
      Smash.base}
    {f₀ f₀' : PointedEquivariantMap (NormalizerQuotient H)
      (RepSuspension (NormalizerQuotient H) U ht₀') (RepSuspension (NormalizerQuotient H) U hy₀')
      Smash.base Smash.base} (hf : IsFixedMap j i hι (resMap 𝒩 f) f₀)
    (hf' : IsFixedMap j i hι (resMap 𝒩 f') f₀') (h : PointedEquivariantHomotopic f₀ f₀') :
    (stableClass (.mk f) : StableClasses ht₀ hy₀) = stableClass (.mk f') := by
  let jV : FixedModel (weylProj H) (Smash.base : RepSuspension _ U ht₀')
      (Smash.base : RepSuspension G V ht₀) := (hι.susp ht₀' (resFix 𝒩 ht₀) j).transHomeomorph
    (ofResHomeomorph 𝒩 ht₀ V) (fun k z ↦ (ofRes 𝒩 ht₀ V).1.map_smul k z) rfl
  let iV : FixedModel (weylProj H) (Smash.base : RepSuspension _ U hy₀')
      (Smash.base : RepSuspension G V hy₀) := (hι.susp hy₀' (resFix 𝒩 hy₀) i).transHomeomorph
    (ofResHomeomorph 𝒩 hy₀ V) (fun k z ↦ (ofRes 𝒩 hy₀ V).1.map_smul k z) rfl
  have hfix : ∀ (g : PointedEquivariantMap G (RepSuspension G V ht₀) (RepSuspension G V hy₀)
      Smash.base Smash.base) (g₀ : PointedEquivariantMap (NormalizerQuotient H)
      (RepSuspension (NormalizerQuotient H) U ht₀') (RepSuspension (NormalizerQuotient H) U hy₀')
      Smash.base Smash.base), IsFixedMap j i hι (resMap 𝒩 g) g₀ →
      ∀ z, iV.toMap (g₀.1 z) = g.1 (jV.toMap z) := fun g g₀ hg z ↦
    (congrArg (ofRes 𝒩 hy₀ V).1 (hg z)).trans (ofRes_toRes 𝒩 hy₀ _)
  -- the source is a complex
  obtain ⟨M, e, he⟩ := exists_complexModule G (OrbitRep 𝒩 × V)
  have heR : ∀ (g : G) p, (e.restrictScalars ℝ) (g • p) = g • (e.restrictScalars ℝ) p := he
  obtain ⟨K⟩ := hT M
  have : ContinuousConstSMul G V := continuousConstSMul_complexRep G V
  have : ContinuousConstSMul G (OrbitRep 𝒩) := continuousConstSMul_complexRep G _
  have : T2Space (RepSuspension G V ht₀) := Smash.t2Space _ _
  have : T2Space (RepSuspension₂ G (OrbitRep 𝒩) V ht₀) := Smash.t2Space _ _
  have : ContinuousConstSMul G (RepSuspension G V ht₀) :=
    have := continuousSMul_repSuspension V ht₀
    inferInstance
  have : ContinuousConstSMul G (RepSuspension G V hy₀) :=
    have := continuousSMul_repSuspension V hy₀
    inferInstance
  have h1 := continuousSMul_repSuspension (OrbitRep 𝒩) (Smash.smul_base (hx₀ :=
    (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞)) (hy₀ := ht₀))
  have h2 := continuousSMul_repSuspension (OrbitRep 𝒩) (Smash.smul_base (hx₀ :=
    (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞)) (hy₀ := hy₀))
  let K' : RelGCWComplex G (univ : Set (RepSuspension₂ G (OrbitRep 𝒩) V ht₀)) {Smash.base} :=
    (K.preimageHomeomorph (sphereSumHomeomorph ht₀ (e.restrictScalars ℝ))
      (sphereSumHomeomorph_smul ht₀ _ heR)).copy preimage_univ.symm (by
        ext p
        exact ((sphereSumHomeomorph ht₀ (e.restrictScalars ℝ)).injective.eq_iff'
          (sphereSumHomeomorph_base ht₀ _)).symm)
  have key := homotopic_of_fixedPoints Smash.smul_base Smash.smul_base Smash.smul_base
    Smash.smul_base jV iV K' hconj hsub hH hlt
    (fun J hJ hJ' p hp ↦ Smash.eq_base_of_fixed (hY1 J hJ hJ') hp)
    (fun L hL ↦ (((hY2 L hL).smash hy₀).smash Smash.smul_base).contractibleSpace Smash.smul_base)
    (hfix f f₀ hf) (hfix f' f₀' hf') h
  have hst : ∀ g : PointedEquivariantMap G (RepSuspension G V ht₀) (RepSuspension G V hy₀)
      Smash.base Smash.base, (stableClass (.mk g) : StableClasses ht₀ hy₀) =
        stableClass (V := M.Space) (.mk ((sphereSumMap hy₀ (e.restrictScalars ℝ) heR).comp
          ((repSmashMap Smash.smul_base Smash.smul_base (OrbitRep 𝒩) g).comp
            (sphereSumInv ht₀ (e.restrictScalars ℝ) heR)))) := fun g ↦
    (stableClass_stab he (.mk g)).symm
  rw [hst f, hst f']
  exact congrArg stableClass (Quotient.sound
    ((PointedEquivariantHomotopic.refl _).comp (key.comp (.refl _))))

/-- **Injectivity of the passage to fixed points for adjacent families.** -/
theorem StableClasses.fixedPoints_res_injective [T2Space T] [ContinuousConstSMul G T]
    [ContinuousConstSMul G Y] (hT : IsStablyComplex ht₀)
    (ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀')
    (hy₀' : ∀ w : NormalizerQuotient H, w • y₀' = y₀')
    (j : FixedModel (weylProj H) t₀' t₀) (i : FixedModel (weylProj H) y₀' y₀)
    {𝔉 : Set (Subgroup G)} (hconj : ∀ L, ∀ g : G, L.map (MulAut.conj g).toMonoidHom ∈ 𝔉 → L ∈ 𝔉)
    (hsub : ∀ L ∈ 𝔉, ∀ L', L' ≤ L → L' ∈ 𝔉) (hH : H ∉ 𝔉) (hlt : ∀ L < H, L ∈ 𝔉)
    (hY1 : ∀ J ∉ 𝔉, (∀ g : G, J ≠ H.map (MulAut.conj g).toMonoidHom) →
      ∀ y : Y, (∀ k ∈ J, k • y = y) → y = y₀)
    (hY2 : ∀ L ∈ 𝔉, HasPointedContraction L y₀) :
    Function.Injective fun z : StableClasses ht₀ hy₀ ↦
      fixedPoints ht₀' hy₀' (weylProj_surjective H) j i (res 𝒩 z) := by
  intro z z' hzz
  obtain ⟨M, c, d, rfl, rfl⟩ := exists_common₂ z z'
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h f' =>
  obtain ⟨N, ι, hι⟩ := exists_fixedRep (weylProj_surjective H) M.Space
  obtain ⟨f₀, hf₀⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') (weylProj_surjective H) j i
    hι (resMap 𝒩 f)
  obtain ⟨f₀', hf₀'⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') (weylProj_surjective H) j i
    hι (resMap 𝒩 f')
  have h1 : (stableClass (.mk f₀) : StableClasses ht₀' hy₀') = stableClass (.mk f₀') := by
    have h2 := fixedPoints_stableClass (weylProj_surjective H) hf₀
    have h3 := fixedPoints_stableClass (weylProj_surjective H) hf₀'
    refine h2.symm.trans (Eq.trans ?_ h3)
    refine Eq.trans ?_ (hzz.trans ?_)
    · exact congrArg _ (res_stableClass 𝒩 (.mk f)).symm
    · exact congrArg _ (res_stableClass 𝒩 (.mk f'))
  obtain ⟨P, hP⟩ := exists_stab_eq h1
  obtain ⟨V, U', ψ, hψ⟩ := exists_restricted_summand (G := G) (H := 𝒩)
    (Inflated (weylProj H) P.Space)
  obtain ⟨R, ιR, hR⟩ := exists_fixedRep (weylProj_surjective H) U'.Space
  obtain ⟨ιV, hV⟩ : ∃ ιV : (R.Space × P.Space) →ₗ[ℂ] V.Space, IsFixedRep (weylProj H) ιV :=
    ⟨_, hR.sum (IsFixedRep.infl (weylProj H) P.Space) hψ⟩
  have hVM := hV.sum hι (e := LinearEquiv.refl ℂ (V.Space × M.Space)) (fun _ _ ↦ rfl)
  have h4 := stab_eq_of_stab_eq hP (LinearEquiv.refl ℂ (R.Space × P.Space)) (fun _ _ ↦ rfl)
    (φ := LinearEquiv.refl ℂ ((R.Space × P.Space) × N.Space)) (fun _ _ ↦ rfl)
  have h5 := hf₀.stab (ιP := ιV) hVM (e₀ := LinearEquiv.refl ℂ ((R.Space × P.Space) × N.Space))
    (fun _ _ ↦ rfl) (e := LinearEquiv.refl ℂ (V.Space × M.Space)) (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl
  have h6 := hf₀'.stab (ιP := ιV) hVM (e₀ := LinearEquiv.refl ℂ ((R.Space × P.Space) × N.Space))
    (fun _ _ ↦ rfl) (e := LinearEquiv.refl ℂ (V.Space × M.Space)) (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl
  rw [← stableClass_stab (φ := LinearEquiv.refl ℂ (V.Space × M.Space)) (fun _ _ ↦ rfl)
    (Quotient.mk _ f), ← stableClass_stab (φ := LinearEquiv.refl ℂ (V.Space × M.Space))
      (fun _ _ ↦ rfl) (Quotient.mk _ f')]
  exact stableClass_eq_of_isFixedMap hT hconj hsub hH hlt hY1 hY2 (j := j) (i := i)
    (hι := hVM)
    (h5.of_eq (resMap_stabMap 𝒩 ((LinearEquiv.refl ℂ (V.Space × M.Space)).restrictScalars ℝ)
      (fun _ _ ↦ rfl) f))
    (h6.of_eq (resMap_stabMap 𝒩 ((LinearEquiv.refl ℂ (V.Space × M.Space)).restrictScalars ℝ)
      (fun _ _ ↦ rfl) f'))
    (Quotient.exact h4)

end TopComb
