module

public import TomDieck.ChapterI.Section8ExercisesUniversal
public import TopComb.TransformationGroups.BundleExercises.ActingSubgroups
public import TopComb.TransformationGroups.BundleExercises.BorelComparisonInverse
public import TopComb.TransformationGroups.BundleExercises.FixedPointComponents
public import TopComb.TransformationGroups.BundleExercises.InducedClassifyingMaps
public import TopComb.TransformationGroups.BundleExercises.NormalSubgroupBundles
public import TopComb.TransformationGroups.BundleExercises.OrbitClassifyingMaps
public import TopComb.TransformationGroups.BundleExercises.PrincipalClassifyingMaps

/-!
# Chapter I, Section 8: exercises on maps of classifying spaces

Exercises of (8.22) of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 65–66).

* `exercise_I_8_22_5`, `exercise_I_8_22_6`: induction and restriction of bundles along a closed
  subgroup of the acting group;
* `exercise_I_8_22_9_ii`, `exercise_I_8_22_9_iii`: the Borel construction of `(Γ, G)`-bundles and
  the homotopy equivalence `EΓ ×_Γ B(Γ, G) → BΓ × BG`;
* `exercise_I_8_22_11`, `exercise_I_8_22_11_maps`, `exercise_I_8_22_11_comp`: the maps `B(ρ)`;
* `exercise_I_8_22_12_maps`, `exercise_I_8_22_12_equivariant`,
  `exercise_I_8_22_12_equivariant_maps`: the maps `BH → BG → B(G/H)`, and the fibration for
  `(Γ, G)`-bundles;
* `exercise_I_8_22_13`: the path components of the fixed point set of a classifying space;
* `exercise_I_8_22_14`, `exercise_I_8_22_14_bijective`: the homomorphism `Hom(H, A) → [BH, BA]`.

All structure groups act from the left. A `(Γ, G)`-bundle is a `(Γ, α, G)`-bundle for the trivial
homomorphism `α`. A map `B(ρ)` is a `Γ`-map which is covered by a `Γ`-map of the total spaces that
is equivariant along `ρ` (`TopComb.CoversAlong`).
-/

public section

noncomputable section

open Set Topology MulAction TauCeti TopComb TopComb.MilnorJoin TopComb.TwistedBundle
open TopComb.AbelianBundle SemidirectProduct Function

namespace TomDieck

section Subgroups

variable {Γ G E B : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] [T2Space G] {Λ : Subgroup Γ}
  [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
  (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hΛ : IsClosed (Λ : Set Γ))

include hΓ hΛ

/-- **Exercise I.(8.22) 5** (p. 65). Let `Λ` be a closed subgroup of the compact Lie group `Γ`. If
`E → B` is a numerable `(Λ, G)`-bundle, then `Γ ×_Λ E → Γ ×_Λ B` is a numerable `(Γ, G)`-bundle. -/
theorem exercise_I_8_22_5 [MulAction Λ E] [MulAction Λ B] {p : E → B}
    (h : IsTwistedBundle (1 : Λ →* MulAut G) p) (hn : h.IsNumerable) :
    letI := twistedProductStructureAction Λ h.twist
    ∃ h' : IsTwistedBundle (1 : Γ →* MulAut G)
      (TwistedProduct.map p h.proj_smul : TwistedProduct Λ E → TwistedProduct Λ B),
        h'.IsNumerable :=
  isNumerable_twistedProduct hΓ hΛ h hn

/-- **Exercise I.(8.22) 6** (p. 65). Let `Λ` be a closed subgroup of the compact Lie group `Γ`. If
`E → B` is a universal `(Γ, G)`-bundle, then `res_Λ E → res_Λ B` is a universal `(Λ, G)`-bundle. -/
theorem exercise_I_8_22_6 [MulAction Γ E] [MulAction Γ B] {p : E → B}
    {h : IsTwistedBundle (1 : Γ →* MulAut G) p} (hu : h.IsUniversal) :
    ∃ h' : IsTwistedBundle (1 : Λ →* MulAut G) p, h'.IsUniversal :=
  ⟨h.restrictActing Λ, hu.restrictActing hΓ hΛ⟩

end Subgroups

section BorelConstruction

/-- **Exercise I.(8.22) 9 (ii)** (p. 66). Let `Γ` be compact. For a numerable `(Γ, G)`-bundle
`E → B` the map `EΓ ×_Γ E → EΓ ×_Γ B` is a numerable principal `G`-bundle. This is natural: for a
bundle map from `E → B` to `E' → B'` over `f`, the bundle `EΓ ×_Γ E` is isomorphic to the bundle
induced from `EΓ ×_Γ E'` along `EΓ ×_Γ f`. -/
theorem exercise_I_8_22_9_ii {Γ G E B : Type*} [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ]
    [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] [MulAction Γ E] [MulAction Γ B]
    {p : E → B} (h : IsTwistedBundle (1 : Γ →* MulAut G) p) (hn : h.IsNumerable) :
    letI := borelStructureAction h.twist
    (ContinuousSMul G (BorelComparison.P Γ E) ∧
      HasEquivariantCharts G (BorelComparison.map h.projMap) ∧
        IsNumerablePrincipal G (BorelComparison.P Γ E)) ∧
    ∀ (E' B' : Type*) [TopologicalSpace E'] [TopologicalSpace B'] [MulAction G E'] [MulAction Γ E']
      [MulAction Γ B'] (p' : E' → B') (h' : IsTwistedBundle (1 : Γ →* MulAut G) p')
      (hn' : h'.IsNumerable) (φ : TwistedBundleMap Γ G p p'),
      letI := borelStructureAction h'.twist
      letI := InducedBundle.mulAction (f := BorelComparison.map φ.baseMap)
        (isNumerable_borelBundle h' hn').2.1.proj_smul
      ∃ e : BorelComparison.P Γ E ≃ₜ
          InducedBundle (BorelComparison.map h'.projMap) (BorelComparison.map φ.baseMap),
        (∀ (g : G) z, e (g • z) = g • e z) ∧ ∀ z, (e z).proj = BorelComparison.map h.projMap z ∧
          (e z).toTotal = BorelComparison.map φ.totalMap z :=
  ⟨isNumerable_borelBundle h hn, fun _ _ _ _ _ _ _ _ h' hn' φ =>
    φ.exists_borel_homeomorph h h' hn hn'⟩

universe u

/-- **Exercise I.(8.22) 9 (iii)** (p. 66). Let `Γ` be compact, let `G` be Hausdorff, and let
`E(Γ, G) → B(Γ, G)` be the universal bundle (8.11).

* The bundle `EΓ ×_Γ E(Γ, G) → EΓ ×_Γ B(Γ, G)` has classifying maps `u : EΓ ×_Γ B(Γ, G) → BG`, and
  any two of them are homotopic.
* If a numerable `(Γ, G)`-bundle `E → B` is classified by `f : B → B(Γ, G)`, that is, if `f` is the
  base map of a bundle map, then `EΓ ×_Γ E → EΓ ×_Γ B` is classified by `u ∘ (EΓ ×_Γ f)`. So
  `[f] ↦ [u ∘ (EΓ ×_Γ f)]` is the transformation `[B, B(Γ, G)]_Γ → [EΓ ×_Γ B, BG]` of (ii).
* The transformation which corresponds to `u` by (8.19) consists of isomorphisms, and the map
  `γ = (p, u) : EΓ ×_Γ B(Γ, G) → BΓ × BG` is a fibre homotopy equivalence over `BΓ`. The map `J` of
  (8.15.1) is an inverse of `γ`; its source `EΓ ×_Γ BG` is identified with `BΓ × BG`. -/
theorem exercise_I_8_22_9_iii (Γ G : Type u) [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ]
    [T2Space G] :
    let α : Γ →* MulAut G := 1
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    letI := trivialAction Γ (Base G)
    let h : IsTwistedBundle α (joinProj α) := joinTwisted continuous_snd
    (∃ u, ClassifiesBorel h u) ∧
    ∀ u : C(BorelComparison.P Γ (JoinBase α), Base G), ClassifiesBorel h u →
      (∀ v, ClassifiesBorel h v → u.Homotopic v) ∧
      (∀ (E B : Type u) [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] [MulAction Γ E]
        [MulAction Γ B] (p : E → B) (h' : IsTwistedBundle α p), h'.IsNumerable →
          ∀ φ : TwistedBundleMap Γ G p (joinProj α),
            ClassifiesBorel h' (u.comp (BorelComparison.map φ.baseMap)) ∧
            ∀ v, ClassifiesBorel h' v →
              v.Homotopic (u.comp (BorelComparison.map φ.baseMap))) ∧
      BorelComparison.IsComparison (BorelComparison.Classes.mk u) ∧
      ∃ (j : ContinuousMap.HomotopyEquiv (Base G) (JoinBase α))
        (J : ContinuousMap.HomotopyEquiv (BalancedProduct Γ (MilnorJoin Γ) (Base G))
          (BalancedProduct Γ (MilnorJoin Γ) (JoinBase α)))
        (γ : FiberHomotopyEquiv (BorelComparison.p Γ (JoinBase α))
          (ContinuousMap.fst : C(Base Γ × Base G, Base Γ))),
        (∀ e b, J (BalancedProduct.mk Γ e b) = BalancedProduct.mk Γ e (j b)) ∧
        γ.toFun = (BorelComparison.p Γ (JoinBase α)).prodMk u ∧
        γ.invFun = J.toFun.comp ((trivialBorel Γ (Base G)).symm : C(_, _)) := by
  intro α
  let := leftAction α (JoinTotal α)
  let := rightAction α (JoinTotal α)
  let := joinBaseAction α
  let := trivialAction Γ (Base G)
  intro h
  have hn : h.IsNumerable := (h.isUniversal_iff.1 (isUniversal_joinProj continuous_snd)).1
  obtain ⟨F, j, J, he, hi, hj, -, hJ⟩ := exists_comparisons Γ G
  refine ⟨hn.exists_classifiesBorel, fun u hu => ⟨fun v hv => hu.homotopic hn hv, ?_, ?_⟩⟩
  · exact fun E B _ _ _ _ _ p h' hn' φ =>
      ⟨hu.comp φ, fun v hv => hu.homotopic_comp hn' φ hv⟩
  · have := continuous_join_base (α := α) continuous_snd
    obtain ⟨h1, γ, h2, h3⟩ := hu.exists_fiberHomotopyEquiv F j.toFun he hi hj J hJ
    exact ⟨h1, j, J, γ, hJ, h2, h3⟩

end BorelConstruction

section Maps

variable {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] [TopologicalSpace Γ]
  [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalGroup Γ] [IsTopologicalGroup G₁]
  [IsTopologicalGroup G₂] [CompactSpace Γ] [T2Space G₂] {E₁ B₁ E₂ B₂ : Type*}
  [TopologicalSpace E₁] [TopologicalSpace B₁] [TopologicalSpace E₂] [TopologicalSpace B₂]
  [MulAction G₁ E₁] [MulAction Γ E₁] [MulAction Γ B₁] [MulAction G₂ E₂] [MulAction Γ E₂]
  [MulAction Γ B₂] {p₁ : E₁ → B₁} {p₂ : E₂ → B₂}
  (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)

include hΓ

/-- **Exercise I.(8.22) 11** (p. 66), first part. Let `Γ` be a compact Lie group, let
`ρ : G₁ → G₂` be a continuous homomorphism, and let `E → B` be a numerable `(Γ, G₁)`-bundle. Then
`G₂ ×_{G₁} E → B` is a numerable `(Γ, G₂)`-bundle. The structure groups act from the left; the book
writes `E ×_{G₁} G₂`. -/
theorem exercise_I_8_22_11 {ρ : G₁ →* G₂} (hρ : Continuous ρ)
    (h : IsTwistedBundle (1 : Γ →* MulAut G₁) p₁) (hn : h.IsNumerable) :
    letI := StructureExtension.actingAction (ρ := ρ) h.twist
    ∃ h' : IsTwistedBundle (1 : Γ →* MulAut G₂)
      (StructureExtension.proj (ρ := ρ) h.principal.proj_smul), h'.IsNumerable :=
  isNumerable_structureExtension hΓ hρ h hn

/-- **Exercise I.(8.22) 11** (p. 66), second part: the maps `B(ρ)`. Let `E₁ → B₁` be a numerable
`(Γ, G₁)`-bundle, for instance a universal one, let `E₂ → B₂` be a universal `(Γ, G₂)`-bundle, and
let `ρ : G₁ → G₂` be a continuous homomorphism. There is a `Γ`-map `B(ρ) : B₁ → B₂` which is covered
by a map `E₁ → E₂` equivariant along `ρ`, and any two of them are `Γ`-homotopic. A `Γ`-map has this
property if and only if it is the base map of a bundle map from `G₂ ×_{G₁} E₁` to `E₂`. -/
theorem exercise_I_8_22_11_maps {h₁ : IsTwistedBundle (1 : Γ →* MulAut G₁) p₁}
    {h₂ : IsTwistedBundle (1 : Γ →* MulAut G₂) p₂} (hn : h₁.IsNumerable) (hu : h₂.IsUniversal)
    {ρ : G₁ →* G₂} (hρ : Continuous ρ) :
    (∃ f : EquivariantMap Γ B₁ B₂, CoversAlong ρ p₁ p₂ f) ∧
      (∀ f₀ f₁ : EquivariantMap Γ B₁ B₂, CoversAlong ρ p₁ p₂ f₀ → CoversAlong ρ p₁ p₂ f₁ →
        EquivariantHomotopic f₀ f₁) ∧
      letI := StructureExtension.actingAction (ρ := ρ) h₁.twist
      ∀ f : EquivariantMap Γ B₁ B₂, CoversAlong ρ p₁ p₂ f ↔ ∃ φ : TwistedBundleMap Γ G₂
        (StructureExtension.proj (ρ := ρ) h₁.principal.proj_smul) p₂, φ.base = f.toContinuousMap :=
  ⟨hu.exists_coversAlong hΓ hρ hn, fun _ _ h₀ h₁ => hu.coversAlong_homotopic hΓ hρ hn h₀ h₁,
    fun f => coversAlong_iff h₁ h₂ f⟩

/-- **Exercise I.(8.22) 11** (p. 66), third part. For continuous homomorphisms `ρ : G₁ → G₂` and
`σ : G₂ → G₃` the maps `B(σ) B(ρ)` and `B(σ ρ)` are `Γ`-homotopic, and `B(id)` is `Γ`-homotopic to
the identity. -/
theorem exercise_I_8_22_11_comp {G₃ E₃ B₃ : Type*} [Group G₃] [TopologicalSpace G₃]
    [IsTopologicalGroup G₃] [T2Space G₃] [TopologicalSpace E₃] [TopologicalSpace B₃]
    [MulAction G₃ E₃] [MulAction Γ E₃] [MulAction Γ B₃] {p₃ : E₃ → B₃}
    {h₁ : IsTwistedBundle (1 : Γ →* MulAut G₁) p₁} {h₂ : IsTwistedBundle (1 : Γ →* MulAut G₂) p₂}
    {h₃ : IsTwistedBundle (1 : Γ →* MulAut G₃) p₃} (hn : h₁.IsNumerable) (hu₂ : h₂.IsUniversal)
    (hu₃ : h₃.IsUniversal) {ρ : G₁ →* G₂} {σ : G₂ →* G₃} (hρ : Continuous ρ) (hσ : Continuous σ) :
    (∀ (f : EquivariantMap Γ B₁ B₂) (k : EquivariantMap Γ B₂ B₃) (l : EquivariantMap Γ B₁ B₃),
      CoversAlong ρ p₁ p₂ f → CoversAlong σ p₂ p₃ k → CoversAlong (σ.comp ρ) p₁ p₃ l →
        EquivariantHomotopic (k.comp f) l) ∧
      ∀ f : EquivariantMap Γ B₂ B₂, CoversAlong (MonoidHom.id G₂) p₂ p₂ f →
        EquivariantHomotopic f (EquivariantMap.id Γ B₂) :=
  ⟨fun _ _ _ hf hk hl =>
      hu₃.coversAlong_homotopic hΓ (ρ := σ.comp ρ) (hσ.comp hρ) hn (hk.comp hf) hl,
    fun _ hf => hu₂.coversAlong_homotopic hΓ continuous_id (h₂.isUniversal_iff.1 hu₂).1 hf
      (CoversAlong.id p₂)⟩

end Maps

section Normal

/-- **Exercise I.(8.22) 12** (p. 66), the maps `BH → BG → B(G/H)`. Let `X` be a universal principal
`G/H`-space and `E` a universal principal `G`-space, as in `exercise_I_8_22_12`.

* Each map `f : (X × E)/G → X/(G/H)` which is covered by a map `X × E → X` equivariant along
  `G → G/H`, that is, each map `Bρ` for the projection `ρ : G → G/H`, is homotopic to the projection
  `BG → B(G/H)` of the fibre bundle.
* If `G → G/H` is numerable, each map `f : E/H → (X × E)/G` which is covered by a map `E → X × E`
  equivariant along `H → G`, that is, each map `Bρ` for the inclusion `ρ : H → G`, is homotopic to
  the inclusion of a fibre `H y ↦ [x₀, y]`. -/
theorem exercise_I_8_22_12_maps {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} [H.Normal] {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [MulAction (G ⧸ H) X] [ContinuousSMul (G ⧸ H) X] [MulAction G E] [ContinuousSMul G E]
    (hX : IsUniversalPrincipal (G ⧸ H) X) (hE : IsUniversalPrincipal G E) :
    letI := quotientProdAction H X E
    (∀ (F : C(X × E, X)) (f f' : C(QuotientProdOrbit H X E, orbitRel.Quotient (G ⧸ H) X)),
      (∀ (g : G) z, F (g • z) = (g : G ⧸ H) • F z) →
        (∀ z, f (quotientProdMk H z) = Quotient.mk _ (F z)) → (f' = quotientProdProj H X E) →
          f.Homotopic f') ∧
      ((letI := cosetRightAction H; IsNumerablePrincipal H G) →
        ∀ (F : C(E, X × E)) (f f' : C(orbitRel.Quotient H E, QuotientProdOrbit H X E)) (x₀ : X),
          (∀ (h : H) y, F (h • y) = (h : G) • F y) →
            (∀ y, f (Quotient.mk _ y) = quotientProdMk H (F y)) →
              (f' = quotientProdInclusion H E x₀) → f.Homotopic f') := by
  let := quotientProdAction H X E
  have hP := isUniversalPrincipal_quotientProd (H := H) (isUniversalPrincipal_iff.1 hX).2 hE
  have : ContinuousSMul G (X × E) :=
    ⟨((QuotientGroup.continuous_mk.comp continuous_fst).smul
      (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  refine ⟨fun F f f' hF hf hf' => ?_, fun hG F f f' x₀ hF hf hf' => ?_⟩
  · refine hX.homotopic_of_semilinear (hasEquivariantCharts_of_numerable hP.1)
      (QuotientGroup.mk' H) (F := F) (F' := ContinuousMap.fst) hF (fun _ _ => rfl) hf fun z => ?_
    rw [hf']
    rfl
  · have hH := hE.restrictSubgroup (isNumerablePrincipal_coset_iff.1 hG)
    refine hP.homotopic_of_semilinear (hasEquivariantCharts_of_numerable hH.1) H.subtype
      (F := F) (F' := (ContinuousMap.const E x₀).prodMk (.id E)) hF (fun h y => ?_) hf fun y => ?_
    · refine Prod.ext ?_ rfl
      change x₀ = ((h : G) : G ⧸ H) • x₀
      rw [(QuotientGroup.eq_one_iff (h : G)).2 h.2, one_smul]
    · rw [hf']
      rfl

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] {H : Subgroup G} [H.Normal]
  {X Y E B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace B] [MulAction (G ⧸ H) X] [MulAction Γ X] [MulAction Γ Y] [MulAction G E]
  [MulAction Γ E] [MulAction Γ B] {q : X → Y} {p : E → B}
  (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)

include hΓ

/-- **Exercise I.(8.22) 12** (p. 66), for `(Γ, G)`-bundles. Let `H` be a normal subgroup of `G` for
which `G/H` is Hausdorff, let `X → Y` be a universal `(Γ, G/H)`-bundle and `E → B` a universal
`(Γ, G)`-bundle, for a compact Lie group `Γ`.

* `X × E → (X × E)/G` is a universal `(Γ, G)`-bundle, so `(X × E)/G` is a model for `B(Γ, G)`;
* the `Γ`-map `(X × E)/G → Y`, that is `B(Γ, G) → B(Γ, G/H)`, is a fibre bundle with fibre `E/H` and
  structure group `G/H`;
* the group `Γ` has fixed points in `X`. For such a point `x₀` the `Γ`-map `H y ↦ [x₀, y]` is an
  embedding of `E/H` onto the fibre over `q x₀`;
* if `G` is a compact Lie group and `H` is closed, then `E → E/H` is a universal `(Γ, H)`-bundle, so
  `E/H` is a model for `B(Γ, H)`. -/
theorem exercise_I_8_22_12_equivariant [T2Space (G ⧸ H)] [T2Space G] [ContinuousSMul G E]
    {h₁ : IsTwistedBundle (1 : Γ →* MulAut (G ⧸ H)) q} (hu₁ : h₁.IsUniversal)
    {h₂ : IsTwistedBundle (1 : Γ →* MulAut G) p} (hu₂ : h₂.IsUniversal) :
    letI := quotientProdAction H X E
    letI := quotientProdActing h₁.twist h₂.twist
    letI := orbitBaseAction (G := H) (X := E) (α := (1 : Γ →* MulAut H)) fun γ g x =>
      h₂.twist γ g x
    let π := quotientProdMap h₁.twist h₂.twist h₁.principal.continuous_proj h₁.principal.proj_smul
      h₁.proj_smul
    (∃ h : IsTwistedBundle (1 : Γ →* MulAut G) (quotientProdMk H : X × E → _), h.IsUniversal) ∧
      (∃ Φ, IsStructureBundle (fun (f : orbitRel.Quotient H E) (a : G ⧸ H) => a⁻¹ • f) π Φ) ∧
      Nonempty (fixedPoints Γ X) ∧
      (∀ x₀ : fixedPoints Γ X, IsEmbedding (quotientProdFiberMap h₁.twist h₂.twist x₀) ∧
        range (quotientProdFiberMap h₁.twist h₂.twist x₀) = π ⁻¹' {q x₀.1}) ∧
      (CompactSpace G → TopologicalGroup.IsFiniteDimRealLieGroup G → IsClosed (H : Set G) →
        ∃ h : IsTwistedBundle (1 : Γ →* MulAut H) (Quotient.mk (orbitRel H E)), h.IsUniversal) :=
  ⟨exists_isUniversal_quotientProd hΓ hu₁ hu₂, isStructureBundle_quotientProdMap h₁ h₂.twist,
    hu₁.nonempty_fixedPoints hΓ, isEmbedding_quotientProdFiberMap h₁ h₂.twist,
    fun _ hG hH => exists_isUniversal_restrictStructure hΓ hG hH hu₂⟩

/-- **Exercise I.(8.22) 12** (p. 66), for `(Γ, G)`-bundles, on the maps. In the situation of
`exercise_I_8_22_12_equivariant` the map `(X × E)/G → Y` is a map `B(ρ)` for the projection
`ρ : G → G/H`, and each other map `B(ρ)` is `Γ`-homotopic to it. The inclusion
`E/H → (X × E)/G` of the fibre is a map `B(ρ)` for the inclusion `ρ : H → G`, and if `G` is a
compact Lie group and `H` is closed, each other map `B(ρ)` is `Γ`-homotopic to it. -/
theorem exercise_I_8_22_12_equivariant_maps [T2Space (G ⧸ H)] [T2Space G]
    {h₁ : IsTwistedBundle (1 : Γ →* MulAut (G ⧸ H)) q} (hu₁ : h₁.IsUniversal)
    {h₂ : IsTwistedBundle (1 : Γ →* MulAut G) p} (hu₂ : h₂.IsUniversal) :
    letI := quotientProdAction H X E
    letI := quotientProdActing h₁.twist h₂.twist
    letI := orbitBaseAction (G := H) (X := E) (α := (1 : Γ →* MulAut H)) fun γ g x =>
      h₂.twist γ g x
    let π := quotientProdMap h₁.twist h₂.twist h₁.principal.continuous_proj h₁.principal.proj_smul
      h₁.proj_smul
    (CoversAlong (QuotientGroup.mk' H) (quotientProdMk H : X × E → _) q π ∧
      ∀ f, CoversAlong (QuotientGroup.mk' H) (quotientProdMk H : X × E → _) q f →
        EquivariantHomotopic f π) ∧
    ∀ x₀ : fixedPoints Γ X,
      CoversAlong H.subtype (Quotient.mk (orbitRel H E)) (quotientProdMk H : X × E → _)
        (quotientProdFiberMap h₁.twist h₂.twist x₀) ∧
      (CompactSpace G → TopologicalGroup.IsFiniteDimRealLieGroup G → IsClosed (H : Set G) →
        ∀ f, CoversAlong H.subtype (Quotient.mk (orbitRel H E)) (quotientProdMk H : X × E → _) f →
          EquivariantHomotopic f (quotientProdFiberMap h₁.twist h₂.twist x₀)) := by
  let := quotientProdAction H X E
  let := quotientProdActing h₁.twist h₂.twist
  let := orbitBaseAction (G := H) (X := E) (α := (1 : Γ →* MulAut H)) fun γ g x => h₂.twist γ g x
  obtain ⟨h, hu⟩ := exists_isUniversal_quotientProd hΓ hu₁ hu₂
  have h3 := coversAlong_quotientProdMap h₁ h₂.twist
  refine ⟨⟨h3, fun f hf => hu₁.coversAlong_homotopic hΓ QuotientGroup.continuous_mk
    (h.isUniversal_iff.1 hu).1 hf h3⟩, fun x₀ => ?_⟩
  have h4 := coversAlong_quotientProdFiberMap (H := H) h₁.twist h₂.twist x₀
  refine ⟨h4, fun _ hG hH f hf => ?_⟩
  obtain ⟨k, hk⟩ := exists_isUniversal_restrictStructure hΓ hG hH hu₂
  exact hu.coversAlong_homotopic hΓ continuous_subtype_val (k.isUniversal_iff.1 hk).1 hf h4

end Normal

/-- **Exercise I.(8.22) 13** (p. 66). Let `G` be a compact Lie group and `Γ` a Hausdorff topological
group, for instance a Lie group, and let `X → B` be a universal `(G, Γ)`-bundle, with the structure
group `Γ`. The path components of the fixed point set `B^G` correspond to the conjugacy classes of
continuous homomorphisms `ρ : G → Γ`: the component of the image of `x` corresponds to the class of
the homomorphism with `g x = ρ(g)⁻¹ x`. -/
theorem exercise_I_8_22_13 {G Γ X B : Type*} [Group G] [Group Γ] [TopologicalSpace G]
    [TopologicalSpace Γ] [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace G] [T2Space Γ]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [TopologicalSpace X] [TopologicalSpace B]
    [MulAction Γ X] [MulAction G X] [MulAction G B] {p : X → B}
    {h : IsTwistedBundle (1 : G →* MulAut Γ) p} (hu : h.IsUniversal) :
    ∃ Φ : ZerothHomotopy {b : B // ∀ g : G, g • b = b} ≃ Quotient (conjugateHomSetoid G Γ),
      ∀ (x : X) (hx : ∀ g : G, g • p x = p x) (ρ : G →ₜ* Γ), (∀ g : G, g • x = (ρ g)⁻¹ • x) →
        Φ (Quotient.mk _ ⟨p x, hx⟩) = Quotient.mk _ ρ :=
  hu.exists_fixedComponentsEquiv hG

section Abelian

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup A]
  [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

attribute [local instance] joinBaseAction continuousAct

local instance : MulAction A (JoinTotal (1 : G →* MulAut A)) := leftAction (1 : G →* MulAut A) _
local instance : MulAction G (JoinTotal (1 : G →* MulAut A)) := rightAction (1 : G →* MulAut A) _

/-- **Exercise I.(8.22) 14** (p. 66), first part. Let `H` be a closed subgroup of the compact Lie
group `G` and `A` an abelian compact Lie group. The homomorphism (8.20) for `X = G/H` may be
identified with `B : Hom(H, A) → [BH, BA]`, `ρ ↦ [Bρ]`: there are an isomorphism
`Θ : Hom(H, A) → [G/H, B(G, A)]_G` and a homotopy equivalence `e : BH → EG ×_G G/H` for which
(8.20), followed by `[EG ×_G G/H, BA] → [BH, BA]`, corresponds to `B`. The class `Θ(ρ)` consists of
the `G`-maps `G/H → B(G, A)` through the image of a point `y` of the universal `(G, A)`-bundle with
`h y = ρ(h)⁻¹ y` for `h ∈ H`. -/
theorem exercise_I_8_22_14 {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    letI := classGroup (G ⧸ H) hG hA
    letI := ordinaryGroup (Borel G (G ⧸ H)) hA
    letI := ordinaryGroup (Base H) hA
    ∃ (Θ : (H →ₜ* A) ≃* EquivariantHomotopyClasses G (G ⧸ H) (ClassifyingSpace G A))
      (e : ContinuousMap.HomotopyEquiv (Base H) (Borel G (G ⧸ H))),
      e.toFun = orbitBorelMap H ∧
      (∀ ρ : H →ₜ* A, (alphaHomotopy (G ⧸ H) hG hA (Θ ρ)).comp (.mk e.toFun) =
        classifyingHom hA ρ) ∧
      ∀ (ρ : H →ₜ* A) (y : JoinTotal (1 : G →* MulAut A))
        (f : EquivariantMap G (G ⧸ H) (ClassifyingSpace G A)),
        (∀ h : H, (h : G) • y = (ρ h)⁻¹ • y) → f ((1 : G) : G ⧸ H) = joinProj _ y →
          Θ ρ = .mk f :=
  exists_orbitClassesEquiv hG hA hH

include hG in
/-- **Exercise I.(8.22) 14** (p. 66), second part. For each compact Lie group `G`, in particular for
a finite group and for a compact connected Lie group, and each abelian compact Lie group `A` the
homomorphism `B : Hom(G, A) → [BG, BA]`, `ρ ↦ [Bρ]`, is an isomorphism. -/
theorem exercise_I_8_22_14_bijective :
    letI := ordinaryGroup (Base G) hA
    (∀ ρ : G →ₜ* A, classifyingHom hA ρ = BorelComparison.Classes.mk (classifyingMap ρ)) ∧
      Bijective (classifyingHom (H := G) hA) :=
  ⟨fun _ => rfl, classifyingHom_bijective hA hG⟩

end Abelian

end TomDieck
