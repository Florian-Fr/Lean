module

public import TopComb.EquivariantHomotopy.StableTheoryLie.CompactExcision

/-!
# The stable homology theory on pairs over the continuous representations of a compact group

Let `G` be a compact topological group, for example a compact Lie group, `𝒜` a class of continuous
complex representations of `G`, and `K` a compact Hausdorff pointed `G`-space. For a pair `(X, A)`
of `G`-spaces let `C(A⁺ → X⁺)` be the mapping cone.

* `TopComb.StableOver.bijective_stableHomologyOver`: **excision** for the groups
  `ω_nᴳ(K; C(A⁺ → X⁺))`, `n ∈ ℤ`. For a `G`-subspace `S ⊆ X` such that the closure of `X ∖ S` is
  contained in the interior of `A` the inclusion `(S, S ∩ A) → (X, A)` induces isomorphisms.
* `TopComb.stablePairTheoryOver`: the groups `ω_nᴳ(K; (X, A)) = ω_nᴳ(K; C(A⁺ → X⁺))` form an
  equivariant homology theory on all pairs of `G`-spaces, `TopComb.GHomologyTheory G`.
* `TopComb.isAdditive_stablePairTheoryOver`: this theory is additive.
* `TopComb.stableHomotopyPairs G`: the case `K = S⁰` and `𝒜` the class of all continuous
  representations, the groups `ω_nᴳ(X, A)`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, pp. 140–150.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory OnePoint TauCeti

universe u v

namespace TopComb

open PointedGSpace GTopPair DegreePairOver StablePairs AdmissibleReps

/-! ### Maps which induce bijections of the stable groups -/

section Stable

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {K X Y : Type*} [TopologicalSpace K]
  [MulAction G K] {k₀ : K} {hk₀ : ∀ g : G, g • k₀ = k₀} [TopologicalSpace X] [MulAction G X] {x₀ :
      X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- If composition with `S^V ∧ β` is bijective on the sets `[S^V ∧ K, S^V ∧ X]⁰_G` for each
representation `V` of the class, then `β` induces a bijection `ω₀ᴳ(K; X) → ω₀ᴳ(K; Y)`. -/
theorem StableClassesOver.bijective_mapHom_of_isCompBijective
    (β : PointedEquivariantMap G X Y x₀ y₀)
    (h : ∀ M : ComplexRep G, M ∈ 𝒜 → IsCompBijective (RepSuspension G M hk₀) Smash.base
      (repSmashMap hx₀ hy₀ M β)) :
    Function.Bijective (StableClassesOver.mapHom (.id G k₀) β :
      StableClassesOver 𝒜 hk₀ hx₀ → StableClassesOver 𝒜 hk₀ hy₀) := by
  have hmk : ∀ (M : ComplexRep G) (f : PointedEquivariantMap G (RepSuspension G M hk₀)
      (RepSuspension G M hx₀) Smash.base Smash.base),
      repClassesMap (hy₀ := hx₀) (hy₀' := hy₀) M (.id G k₀) β
        (PointedEquivariantHomotopyClasses.mk f) =
          PointedEquivariantHomotopyClasses.mk ((repSmashMap hx₀ hy₀ M β).comp f) := by
    intro M f
    refine congrArg PointedEquivariantHomotopyClasses.mk ?_
    refine Subtype.ext (EquivariantMap.ext fun k ↦ ?_)
    exact congrArg (fun q ↦ (repSmashMap hx₀ hy₀ M β).1 (f.1 (q.1 k)))
      (repSmashMap_id (hx₀ := hk₀) (V := M))
  constructor
  · intro z w hzw
    induction z using stableClassOver_induction with | _ M hM c
    induction w using stableClassOver_induction with | _ N hN d
    rw [StableClassesOver.mapHom_stableClassOver, StableClassesOver.mapHom_stableClassOver,
      stableClassOver_eq_iff] at hzw
    obtain ⟨U, U', L, hL, e, e', h1⟩ := hzw
    have h2 : repClassesMap (hy₀ := hx₀) (hy₀' := hy₀) L (.id G k₀) β
        (stab e.toEquiv e.map_smul c) =
          repClassesMap (hy₀ := hx₀) (hy₀' := hy₀) L (.id G k₀) β
            (stab e'.toEquiv e'.map_smul d) :=
      (stabClasses_repClassesMap (e.toEquiv.restrictScalars ℝ) e.map_smul (.id G k₀) β c).symm.trans
        (h1.trans (stabClasses_repClassesMap (e'.toEquiv.restrictScalars ℝ) e'.map_smul
          (.id G k₀) β d))
    refine stableClassOver_eq_iff.2 ⟨U, U', L, hL, e, e', ?_⟩
    generalize stab e.toEquiv e.map_smul c = c' at h2 ⊢
    generalize stab e'.toEquiv e'.map_smul d = d' at h2 ⊢
    induction c' using Quotient.inductionOn with | _ f₀
    induction d' using Quotient.inductionOn with | _ f₁
    refine Quotient.sound ((h L hL).2 f₀ f₁ ?_)
    exact PointedEquivariantHomotopyClasses.mk_eq_mk_iff.1
      ((hmk L f₀).symm.trans (h2.trans (hmk L f₁)))
  · intro z
    induction z using stableClassOver_induction with | _ M hM c
    induction c using Quotient.inductionOn with | _ f
    obtain ⟨g, hg⟩ := (h M hM).1 f
    refine ⟨stableClassOver hM (PointedEquivariantHomotopyClasses.mk g), ?_⟩
    rw [StableClassesOver.mapHom_stableClassOver, hmk]
    exact congrArg (stableClassOver hM) (PointedEquivariantHomotopyClasses.mk_eq_mk_iff.2 hg)

end Stable

/-! ### Excision -/

namespace StableOver

variable {G : Type u} [Group G] [TopologicalSpace G] {𝒜 : AdmissibleReps G}

/-- The representations `V ⊕ ℝⁿ` with `V` in a class of continuous representations have a continuous
action. -/
theorem continuousSMul_space (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G) (A : GradedRepOver 𝒜) :
    ContinuousSMul G A.Space := by
  have h1 : ContinuousSMul G A.rep := mem_continuous_iff.1 (h𝒜 A.mem)
  refine ⟨?_⟩
  have h2 : Continuous fun p : G × A.Space ↦ p.1 • p.2.1 :=
    continuous_fst.smul (continuous_fst.comp continuous_snd)
  exact h2.prodMk (continuous_snd.comp continuous_snd)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The action on `S^V ∧ X` is continuous. -/
theorem continuousSMul_repSuspension_of_compactGroup (V : Type*) [NormedAddCommGroup V]
    [DistribMulAction G V] [ContinuousSMul G V]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
    (hx₀ : ∀ g : G, g • x₀ = x₀) : ContinuousSMul G (RepSuspension G V hx₀) := by
  have : ContinuousSMul G (OnePoint V × X) := inferInstance
  infer_instance

variable {P : GTopPair G} {S : SubMulAction G P.carrier}

/-- **Excision for the groups** `ω₀ᴳ(S^U ∧ K; S^V ∧ C(A⁺ → X⁺))`, for a compact group `G`, a class
of continuous representations and a compact Hausdorff pointed `G`-space `K`. -/
theorem bijective_classesMap_coneSpace (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (h : closure (S : Set P.carrier)ᶜ ⊆ interior P.sub) (K : PointedGSpace.{u} G) [CompactSpace K]
    [T2Space K] [ContinuousSMul G K] (D : DegreePairOver 𝒜) :
    Function.Bijective (classesMap (K := K) D
      (coneSpaceMap (withinToPair S P.sub : within S P.sub ⟶ P))) := by
  refine StableClassesOver.bijective_mapHom_of_isCompBijective _ fun M hM ↦ ?_
  have hU := continuousSMul_space h𝒜 D.1
  have hV := continuousSMul_space h𝒜 D.2
  have hM : ContinuousSMul G M := mem_continuous_iff.1 (h𝒜 hM)
  have h1 : CompactSpace (RepSuspension G D.1.Space K.smul_pt) := compactSpace_repSuspension _ _
  have h2 : T2Space (RepSuspension G D.1.Space K.smul_pt) := Smash.t2Space _ _
  have h3 : ContinuousSMul G (RepSuspension G D.1.Space K.smul_pt) :=
    continuousSMul_repSuspension_of_compactGroup _ _
  have h4 : CompactSpace (RepSuspension G M (suspBase D.1.Space K.smul_pt)) :=
    compactSpace_repSuspension _ _
  have h5 : T2Space (RepSuspension G M (suspBase D.1.Space K.smul_pt)) := Smash.t2Space _ _
  have h6 : ContinuousSMul G (RepSuspension G M (suspBase D.1.Space K.smul_pt)) :=
    continuousSMul_repSuspension_of_compactGroup _ _
  have h7 : SMulCommClass G ℝ (M × D.2.Space) := ⟨fun g r v ↦ Prod.ext
    (smul_comm g (r : ℂ) v.1) (Prod.ext (smul_comm g (r : ℂ) v.2.1) rfl)⟩
  let φ : (M × D.2.Space) ≃ₗ[ℝ] (M × D.2.Space) := LinearEquiv.refl ℝ _
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  refine (isCompBijective_inclCone_of_compactGroup h (M × D.2.Space) (Smash.base :
    RepSuspension G M (suspBase D.1.Space K.smul_pt))).of_homeomorph
      (sphereSumMap _ φ hφ) (sphereSumInv _ φ hφ) (sphereSumMap _ φ hφ) (sphereSumInv _ φ hφ)
        (Homeomorph.apply_symm_apply _) (Homeomorph.symm_apply_apply _)
          (Homeomorph.symm_apply_apply _) fun x ↦ ?_
  have h8 := sphereSumMap_naturality (hx₀ := (within S P.sub).coneSpace.smul_pt)
    (hy₀ := P.coneSpace.smul_pt) φ hφ (map (coneSpaceMap (withinToPair S P.sub :
      within S P.sub ⟶ P)))
  exact congrArg (fun k : PointedEquivariantMap G _ _ _ _ ↦ k.1 x) h8

/-- **Excision for the stable groups** `ω_nᴳ(K; C(A⁺ → X⁺))`, for a compact group `G` and a compact
Hausdorff pointed `G`-space `K`: for a `G`-subspace `S` with `closure (X ∖ S) ⊆ interior A` the
inclusion `(S, S ∩ A) → (X, A)` induces isomorphisms. -/
theorem bijective_stableHomologyOver (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (h : closure (S : Set P.carrier)ᶜ ⊆ interior P.sub) (K : PointedGSpace.{u} G) [CompactSpace K]
    [T2Space K] [ContinuousSMul G K] (n : ℤ) :
    Function.Bijective ((stableHomologyOver 𝒜 ⊤ K).ind n (ObjectProperty.homMk
      (coneSpaceMap (withinToPair S P.sub : within S P.sub ⟶ P)) :
        (⟨(within S P.sub).coneSpace, trivial⟩ : (⊤ : ObjectProperty _).FullSubcategory) ⟶
          ⟨P.coneSpace, trivial⟩)) := by
  have h1 := bijective_classesMap_coneSpace h𝒜 h K (integerPairOver 𝒜 n)
  have h2 := h1.comp (bijective_gradedToClassesOver (K := K)
    (X := (within S P.sub).coneSpace) n)
  refine (Function.Bijective.of_comp_iff' (bijective_gradedToClassesOver (𝒜 := 𝒜) (K := K)
    (X := P.coneSpace) n) _).1 ?_
  refine (congrArg Function.Bijective (funext fun z ↦ ?_)).mp h2
  exact (gradedToClassesOver_map (coneSpaceMap
    (withinToPair S P.sub : within S P.sub ⟶ P)) n z).symm

end StableOver

/-! ### The theory on pairs -/

instance {G : Type u} [Group G] : T2Space (pointedZeroSphere G) :=
  inferInstanceAs (T2Space (PUnit ⊕ Unit))

instance {G : Type u} [Group G] [TopologicalSpace G] : ContinuousSMul G (pointedZeroSphere G) := by
  have h : ∀ (g : G) (x : pointedZeroSphere G), g • x = x := by
    rintro g (_ | _) <;> rfl
  exact ⟨continuous_snd.congr fun p ↦ (h p.1 p.2).symm⟩

section Pairs

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {𝒜 : AdmissibleReps G} (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G) (K : PointedGSpace.{u} G)
  [CompactSpace K] [T2Space K] [ContinuousSMul G K]

include h𝒜 in
/-- **The stable groups of the mapping cones satisfy excision**, for a compact group `G` and a
compact Hausdorff pointed `G`-space `K`. -/
theorem isConeExcisive_stableHomologyOver :
    (stableHomologyOver 𝒜 (⊤ : ObjectProperty (PointedGSpace.{u} G)) K).IsConeExcisive :=
  fun n _ _ h ↦ StableOver.bijective_stableHomologyOver h𝒜 h K n

/-- **The stable equivariant homotopy groups of pairs** `ω_nᴳ(K; (X, A)) = ω_nᴳ(K; C(A⁺ → X⁺))`,
`n ∈ ℤ`, over a class of continuous representations of a compact group `G`, as a homology theory on
all pairs of `G`-spaces. -/
def stablePairTheoryOver : GHomologyTheory.{u} G :=
  (stableHomologyOver 𝒜 ⊤ K).pairTheory (isConeExcisive_stableHomologyOver h𝒜 K)

/-- **The homology theory `ω_*ᴳ(K; -)` on pairs is additive.** -/
theorem isAdditive_stablePairTheoryOver : (stablePairTheoryOver h𝒜 K).IsAdditive :=
  UnstableHomologyTheory.isAdditive_pairTheory _ (isAdditive_stableHomologyOver 𝒜 ⊤ K)

/-- **The groups of a space**: `ω_nᴳ(K; X⁺) ≅ ω_nᴳ(K; (X, ∅))`. -/
def stablePairTheoryOverSpaceEquiv (n : ℤ) (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] :
    GradedStableClassesOver 𝒜 K.smul_pt (addBasepoint X : PointedGSpace.{u} G).smul_pt n ≃+
      ((stablePairTheoryOver h𝒜 K).h n).obj (ofSpace X) :=
  (stableHomologyOver 𝒜 ⊤ K).pairSpaceEquiv n X

/-- **The groups of a cofibration**: `ω_nᴳ(K; (X, A)) ≅ ω_nᴳ(K; X/A)` for a closed
`G`-cofibration `A ⊆ X`. -/
def stablePairTheoryOverQuotEquiv (n : ℤ) (P : GTopPair G)
    (hP : IsGCofibration G (P.sub : Set P.carrier)) :
    ((stablePairTheoryOver h𝒜 K).h n).obj P ≃+
      GradedStableClassesOver 𝒜 K.smul_pt P.quotSpace.smul_pt n :=
  UnstableHomologyTheory.pairQuotEquiv (stableHomologyOver 𝒜 ⊤ K) n P hP

variable (G) in
/-- **The equivariant stable homotopy groups of pairs** `ω_nᴳ(X, A)`, `n ∈ ℤ`, of a compact group
`G`, for example a compact Lie group: the theory on pairs over all continuous representations with
`K = S⁰`. -/
def stableHomotopyPairs : GHomologyTheory.{u} G :=
  stablePairTheoryOver (le_refl (AdmissibleReps.continuous G)) (pointedZeroSphere G)

variable (G) in
/-- **Stable equivariant homotopy `ω_*ᴳ` is an additive homology theory on pairs.** -/
theorem isAdditive_stableHomotopyPairs : (stableHomotopyPairs G).IsAdditive :=
  isAdditive_stablePairTheoryOver _ _

end Pairs

end TopComb
