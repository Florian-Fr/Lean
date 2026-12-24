module

public import TopComb.EquivariantHomotopy.StablePairs.ConeExcision
public import TopComb.EquivariantHomotopy.StableTheories.IntegerDegrees
public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyWedges
public import TopComb.EquivariantHomotopy.PairTheories.UnstableAdditivity
public import TopComb.EquivariantHomotopy.StableSplitting.FixedPointInjective
public import TopComb.EquivariantHomotopy.StableTheory.ChangeOfGroups
public import TopComb.GCW.BorelCofibration

/-!
# Excision for the stable equivariant homotopy groups

Let `G` be a finite group and `K` a compact Hausdorff pointed `G`-space. For a pair `(X, A)` of
`G`-spaces and a `G`-subspace `S ⊆ X` such that the closure of `X ∖ S` is contained in the interior
of `A` the inclusion of pairs induces isomorphisms

`ω_nᴳ(K; C((S ∩ A)⁺ → S⁺)) ≅ ω_nᴳ(K; C(A⁺ → X⁺))`, `n ∈ ℤ`

(`TopComb.StablePairs.bijective_stableHomotopyHomology`). The theory `ω_nᴳ(K; -)` on all pointed
`G`-spaces is additive for a compact space `K`
(`TopComb.StablePairs.isAdditive_stableHomotopyHomology`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, pp. 140–150.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory OnePoint TauCeti Module

universe u v w

namespace TopComb.StablePairs

open PointedGSpace GTopPair DegreePair

/-! ### Maps which induce bijections of homotopy sets -/

section Bijection

variable {G : Type*} [Group G] {K X Y X' Y' : Type*} [TopologicalSpace K] [MulAction G K] {k₀ : K}
  [TopologicalSpace X] [MulAction G X] {x₀ : X} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}

variable (K k₀) in
/-- The composition with the pointed `G`-map `γ : X → Y` is a bijection `[K, X]⁰_G → [K, Y]⁰_G`. -/
def IsCompBijective (γ : PointedEquivariantMap G X Y x₀ y₀) : Prop :=
  (∀ f : PointedEquivariantMap G K Y k₀ y₀, ∃ g : PointedEquivariantMap G K X k₀ x₀,
    PointedEquivariantHomotopic (γ.comp g) f) ∧
  ∀ f₀ f₁ : PointedEquivariantMap G K X k₀ x₀,
    PointedEquivariantHomotopic (γ.comp f₀) (γ.comp f₁) → PointedEquivariantHomotopic f₀ f₁

/-- The property is invariant under pointed `G`-homeomorphisms of the source and the target. -/
theorem IsCompBijective.of_homeomorph {γ : PointedEquivariantMap G X Y x₀ y₀}
    {γ' : PointedEquivariantMap G X' Y' x₀' y₀'} (h : IsCompBijective K k₀ γ')
    (a : PointedEquivariantMap G X X' x₀ x₀') (a' : PointedEquivariantMap G X' X x₀' x₀)
    (b : PointedEquivariantMap G Y Y' y₀ y₀') (b' : PointedEquivariantMap G Y' Y y₀' y₀)
    (haa' : ∀ x, a.1 (a'.1 x) = x) (ha'a : ∀ x, a'.1 (a.1 x) = x) (hb : ∀ y, b'.1 (b.1 y) = y)
    (hab : ∀ x, γ'.1 (a.1 x) = b.1 (γ.1 x)) : IsCompBijective K k₀ γ := by
  constructor
  · intro f
    obtain ⟨g, hg⟩ := h.1 (b.comp f)
    refine ⟨a'.comp g, ?_⟩
    have h1 := (PointedEquivariantHomotopic.refl b').comp hg
    have h2 : b'.comp (b.comp f) = f := Subtype.ext (EquivariantMap.ext fun k ↦ hb _)
    have h3 : b'.comp (γ'.comp g) = γ.comp (a'.comp g) :=
      Subtype.ext (EquivariantMap.ext fun k ↦ by
        change b'.1 (γ'.1 (g.1 k)) = γ.1 (a'.1 (g.1 k))
        rw [← haa' (g.1 k), hab, hb, haa'])
    rwa [h2, h3] at h1
  · intro f₀ f₁ hf
    have h1 : ∀ f : PointedEquivariantMap G K X k₀ x₀, b.comp (γ.comp f) = γ'.comp (a.comp f) :=
      fun f ↦ Subtype.ext (EquivariantMap.ext fun k ↦ (hab _).symm)
    have h2 := (PointedEquivariantHomotopic.refl b).comp hf
    rw [h1, h1] at h2
    have h3 := (PointedEquivariantHomotopic.refl a').comp (h.2 _ _ h2)
    have h4 : ∀ f : PointedEquivariantMap G K X k₀ x₀, a'.comp (a.comp f) = f :=
      fun f ↦ Subtype.ext (EquivariantMap.ext fun k ↦ ha'a _)
    rwa [h4, h4] at h3

end Bijection

/-! ### Passage to the stable classes -/

section Stable

variable {G : Type*} [Group G] {K X Y : Type*} [TopologicalSpace K] [MulAction G K] {k₀ : K}
  {hk₀ : ∀ g : G, g • k₀ = k₀} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- If composition with `S^V ∧ β` is bijective on the sets `[S^V ∧ K, S^V ∧ X]⁰_G` for each complex
representation `V`, then `β` induces a bijection `ω₀ᴳ(K; X) → ω₀ᴳ(K; Y)`. -/
theorem bijective_stableClasses_map (β : PointedEquivariantMap G X Y x₀ y₀)
    (h : ∀ M : ComplexModule G, IsCompBijective (RepSuspension G M.Space hk₀) Smash.base
      (repSmashMap hx₀ hy₀ M.Space β)) :
    Function.Bijective (StableClasses.map (.id G k₀) β :
      StableClasses hk₀ hx₀ → StableClasses hk₀ hy₀) := by
  have hmk : ∀ (M : ComplexModule G) (f : PointedEquivariantMap G (RepSuspension G M.Space hk₀)
      (RepSuspension G M.Space hx₀) Smash.base Smash.base),
      repClassesMap (hy₀ := hx₀) (hy₀' := hy₀) M.Space (.id G k₀) β
        (PointedEquivariantHomotopyClasses.mk f) =
          PointedEquivariantHomotopyClasses.mk ((repSmashMap hx₀ hy₀ M.Space β).comp f) := by
    intro M f
    refine congrArg PointedEquivariantHomotopyClasses.mk ?_
    refine Subtype.ext (EquivariantMap.ext fun k ↦ ?_)
    exact congrArg (fun q ↦ (repSmashMap hx₀ hy₀ M.Space β).1 (f.1 (q.1 k)))
      (repSmashMap_id (hx₀ := hk₀) (V := M.Space))
  constructor
  · intro z w hzw
    obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
    obtain ⟨N, d, rfl⟩ := exists_stableClass_eq w
    rw [StableClasses.map_stableClass, StableClasses.map_stableClass, stableClass_eq_iff] at hzw
    obtain ⟨L, U, U', φ, hφ, φ', hφ', h1⟩ := hzw
    have h2 : repClassesMap (hy₀ := hx₀) (hy₀' := hy₀) L.Space (.id G k₀) β (stab φ hφ c) =
        repClassesMap (hy₀ := hx₀) (hy₀' := hy₀) L.Space (.id G k₀) β (stab φ' hφ' d) :=
      (stabClasses_repClassesMap (φ.restrictScalars ℝ) hφ (.id G k₀) β c).symm.trans
        (h1.trans (stabClasses_repClassesMap (φ'.restrictScalars ℝ) hφ' (.id G k₀) β d))
    refine stableClass_eq_iff.2 ⟨L, U, U', φ, hφ, φ', hφ', ?_⟩
    generalize stab φ hφ c = c' at h2 ⊢
    generalize stab φ' hφ' d = d' at h2 ⊢
    induction c' using Quotient.inductionOn with | _ f₀
    induction d' using Quotient.inductionOn with | _ f₁
    refine Quotient.sound ((h L).2 f₀ f₁ ?_)
    exact PointedEquivariantHomotopyClasses.mk_eq_mk_iff.1
      ((hmk L f₀).symm.trans (h2.trans (hmk L f₁)))
  · intro z
    obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
    induction c using Quotient.inductionOn with | _ f
    obtain ⟨g, hg⟩ := (h M).1 f
    refine ⟨stableClass (PointedEquivariantHomotopyClasses.mk g), ?_⟩
    rw [StableClasses.map_stableClass, hmk]
    exact congrArg stableClass (PointedEquivariantHomotopyClasses.mk_eq_mk_iff.2 hg)

end Stable

/-! ### Excision -/

section Excision

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- The base point of the sphere `S^V` of a representation has a contraction as in
`TopComb.StablePairs.Whisker`. -/
theorem nonempty_whisker_onePoint (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousConstSMul G V] :
    Nonempty (Whisker (G := G) (∞ : OnePoint V)) := by
  have := continuousConstSMul_onePoint (G := G) V
  have : ContinuousSMul G (OnePoint V) := continuousSMul_of_discreteTopology G _
  obtain ⟨K, -⟩ := RepSphere.exists_pointedGCWComplex_onePoint G V
  exact Whisker.nonempty onePoint_smul_infty K.isGCofibration

variable {P : GTopPair G} {S : SubMulAction G P.carrier}

theorem isCompBijective_inclCone (h : closure (S : Set P.carrier)ᶜ ⊆ interior P.sub) (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [ContinuousConstSMul G V] {K : Type*} [TopologicalSpace K] [MulAction G K]
    [ContinuousConstSMul G K] [CompactSpace K] [T2Space K] (k₀ : K) :
    IsCompBijective K k₀ (inclCone (P := P) (onePoint_smul_infty (G := G) (X := V)) S) := by
  obtain ⟨W⟩ := nonempty_whisker_onePoint (G := G) V
  exact ⟨exists_homotopic_comp W h, homotopic_of_comp W h⟩

/-- **Excision for the groups** `ω₀ᴳ(S^U ∧ K; S^V ∧ C(A⁺ → X⁺))`, for a compact Hausdorff
pointed `G`-space `K`. -/
theorem bijective_classesMap (h : closure (S : Set P.carrier)ᶜ ⊆ interior P.sub)
    (K : PointedGSpace.{u} G) [CompactSpace K] [T2Space K] [ContinuousConstSMul G K]
    (D : DegreePair G) : Function.Bijective (classesMap (K := K) D
      (coneSpaceMap (withinToPair S P.sub : within S P.sub ⟶ P))) := by
  refine bijective_stableClasses_map _ fun M ↦ ?_
  have hrep : ∀ A : GradedRep G, ContinuousConstSMul G A.Space := fun A ↦
    have := continuousConstSMul_complexRep G A.rep
    inferInstance
  have hU := hrep D.1
  have hV := hrep D.2
  have hM : ContinuousConstSMul G M.Space := continuousConstSMul_complexRep G M.Space
  have h1 : CompactSpace (RepSuspension G D.1.Space K.smul_pt) := compactSpace_repSuspension _ _
  have h2 : T2Space (RepSuspension G D.1.Space K.smul_pt) := Smash.t2Space _ _
  have h3 : ContinuousConstSMul G (RepSuspension G D.1.Space K.smul_pt) :=
    have := continuousSMul_repSuspension D.1.Space K.smul_pt
    inferInstance
  have h4 : CompactSpace (RepSuspension G M.Space (suspBase D.1.Space K.smul_pt)) :=
    compactSpace_repSuspension _ _
  have h5 : T2Space (RepSuspension G M.Space (suspBase D.1.Space K.smul_pt)) := Smash.t2Space _ _
  have h6 : ContinuousConstSMul G (RepSuspension G M.Space (suspBase D.1.Space K.smul_pt)) :=
    have := continuousSMul_repSuspension M.Space (suspBase D.1.Space K.smul_pt)
    inferInstance
  have h7 : SMulCommClass G ℝ (M.Space × D.2.Space) := ⟨fun g r v ↦ Prod.ext
    (smul_comm g (r : ℂ) v.1) (Prod.ext (smul_comm g (r : ℂ) v.2.1) rfl)⟩
  let φ : (M.Space × D.2.Space) ≃ₗ[ℝ] (M.Space × D.2.Space) := LinearEquiv.refl ℝ _
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  refine (isCompBijective_inclCone h (M.Space × D.2.Space) (Smash.base :
    RepSuspension G M.Space (suspBase D.1.Space K.smul_pt))).of_homeomorph
      (sphereSumMap _ φ hφ) (sphereSumInv _ φ hφ) (sphereSumMap _ φ hφ) (sphereSumInv _ φ hφ)
        (Homeomorph.apply_symm_apply _) (Homeomorph.symm_apply_apply _)
          (Homeomorph.symm_apply_apply _) fun x ↦ ?_
  have h8 := sphereSumMap_naturality (hx₀ := (within S P.sub).coneSpace.smul_pt)
    (hy₀ := P.coneSpace.smul_pt) φ hφ (map (coneSpaceMap (withinToPair S P.sub :
      within S P.sub ⟶ P)))
  exact congrArg (fun k : PointedEquivariantMap G _ _ _ _ ↦ k.1 x) h8

/-- **Excision for the stable groups** `ω_nᴳ(K; C(A⁺ → X⁺))`, for a compact Hausdorff pointed
`G`-space `K`: for a `G`-subspace `S` with `closure (X ∖ S) ⊆ interior A` the inclusion
`(S, S ∩ A) → (X, A)` induces isomorphisms. -/
theorem bijective_stableHomotopyHomology (h : closure (S : Set P.carrier)ᶜ ⊆ interior P.sub)
    (K : PointedGSpace.{u} G) [CompactSpace K] [T2Space K] [ContinuousConstSMul G K] (n : ℤ) :
    Function.Bijective ((stableHomotopyHomology ⊤ K).ind n (ObjectProperty.homMk
      (coneSpaceMap (withinToPair S P.sub : within S P.sub ⟶ P)) :
        (⟨(within S P.sub).coneSpace, trivial⟩ : (⊤ : ObjectProperty _).FullSubcategory) ⟶
          ⟨P.coneSpace, trivial⟩)) := by
  have h1 := bijective_classesMap h K (integerPair G n)
  have h2 := h1.comp (bijective_gradedToClasses (K := K) (X := (within S P.sub).coneSpace) n)
  refine (Function.Bijective.of_comp_iff' (bijective_gradedToClasses (K := K) (X := P.coneSpace) n)
    _).1 ?_
  refine (congrArg Function.Bijective (funext fun z ↦ ?_)).mp h2
  exact (gradedToClasses_map (coneSpaceMap (withinToPair S P.sub : within S P.sub ⟶ P)) n z).symm

end Excision

/-- **Additivity**: for a compact pointed `G`-space `K` the unstable theory `ω_nᴳ(K; -)`, `n ∈ ℤ`,
takes arbitrary wedges to direct sums. -/
theorem isAdditive_stableHomotopyHomology {G : Type u} [Group G]
    (K : PointedGSpace.{u} G) [CompactSpace K] :
    (stableHomotopyHomology (⊤ : ObjectProperty (PointedGSpace.{u} G)) K).IsAdditive := by
  refine UnstableHomologyTheory.isAdditive_of_finiteRetract _ (fun _ _ ↦ trivial)
    (fun _ _ _ ↦ trivial) fun n J X _ z ↦ ?_
  obtain ⟨F, hF⟩ := exists_finiteRetract_eq K (fun j ↦ (X j).obj) (integerPair G n)
    (gradedToClasses K _ n z)
  refine ⟨F, (bijective_gradedToClasses n).injective ?_⟩
  exact (gradedToClasses_map (finiteRetract (fun j ↦ (X j).obj) F) n z).trans hF

end TopComb.StablePairs
