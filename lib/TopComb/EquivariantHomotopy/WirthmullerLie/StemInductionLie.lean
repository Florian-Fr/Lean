module

public import TopComb.BurnsideRingLie.Functoriality
public import TopComb.EquivariantHomotopy.StableStemLie.BurnsideIso
public import TopComb.EquivariantHomotopy.WirthmullerLie.InducedSphereMaps

/-!
# The extension homomorphism `ω₀ᴴ → ω₀ᴳ` for compact Lie groups

Let `H` be a closed subgroup of a compact Lie group `G`. The extension homomorphism
`ẽ : ω₀ᴴ → ω₀ᴳ` is the transfer of the orbit `G/H` for `X = Y = S⁰` (T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 244).

* `TopComb.exists_tangent_representation`: there is an `H`-module `L` with an invariant norm which
  is isomorphic to the tangent representation of `G/H`.
* `TopComb.stemInductionOver hL hθ`: the extension homomorphism, defined with `L`.
* `TopComb.stemInductionOver_stemClassOver`: its value at the class of a pointed `H`-map
  `f : S^U → S^U` is the class of `(g(v + w), u) ↦ (g w^, g f(g⁻¹ u))`.
* `TopComb.stemDegreeOver_stemInductionOver_stemIndexLie`: `d_K(ẽ I(X)) = χ((G ×_H X)^K)`.
* `TopComb.stemInductionOver_burnsideStemEquivLie`: `I_G e = ẽ I_H`.
* `TopComb.stemInductionLie H`: the extension homomorphism for some choice of the data; it does not
  depend on the choice (`TopComb.stemInductionLie_eq`).
* `TopComb.discreteRingEquiv_stemInductionLie`: the comparison with `TopComb.stemInduction` for
  finite groups.
-/

@[expose] public section

noncomputable section

open Set Topology Module Manifold TauCeti

open scoped ContDiff

namespace TopComb

open AdmissibleReps StableClassesOver LieBurnsideRing

attribute [local instance] realSMulCommClass_of_complex

/-! ### The tangent representation with an invariant norm -/

/-- **The tangent representation of `G/H` with an invariant norm**: there are a finite-dimensional
`H`-module `L` with an `H`-invariant norm and an equivariant isomorphism of `L` with the tangent
space of `G/H` at the coset of `1`. -/
theorem exists_tangent_representation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    [I.Boundaryless] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
    [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : NormedSpace ℝ L) (_ : FiniteDimensional ℝ L)
      (_ : DistribMulAction H L) (_ : SMulCommClass H ℝ L)
      (θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H), (∀ (h : H) (l : L), ‖h • l‖ = ‖l‖) ∧
        letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  let A := Subgroup.QuotientModelSpace I H
  let _ : DistribMulAction H A := cosetIsotropyAction I hH
  have : SMulCommClass H ℝ A := smulCommClass_cosetIsotropyAction I hH
  have : ContinuousSMul H A := continuousSMul_cosetIsotropyAction I hH
  have hb : HasBoundedOrbits H A := hasBoundedOrbits_of_compactSpace H A
  let _ : Norm (InvariantlyNormed H A) := ⟨InvariantlyNormed.supNorm H (A := A)⟩
  let _ : NormedAddCommGroup (InvariantlyNormed H A) :=
    NormedAddCommGroup.ofCore (InvariantlyNormed.core hb)
  let _ : NormedSpace ℝ (InvariantlyNormed H A) := NormedSpace.ofCore (InvariantlyNormed.core hb)
  let θ : InvariantlyNormed H A ≃ₗ[ℝ] A := LinearEquiv.refl ℝ A
  exact ⟨InvariantlyNormed H A, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, θ, fun h l ↦ InvariantlyNormed.supNorm_smul (A := A) h l, fun _ _ ↦ rfl⟩

/-! ### The sphere `S⁰` for `G` and for `H` -/

/-- The identification of `ω₀ᴴ` with the group `ω₀ᴴ(S⁰; S⁰)` in which `S⁰` is considered as the
restriction of a `G`-space, over a class `ℬ` of representations of `H`. -/
def subgroupStemEquivOver {G : Type} [Group G] (H : Subgroup G) (ℬ : AdmissibleReps H) :
    StableStemOver ℬ ≃+ StableClassesOver ℬ (resFix H (smul_infty_sphereZero G))
      (resFix H (smul_infty_sphereZero G)) :=
  mapAddEquiv (sphereZeroToSubgroup H) (sphereZeroToGroup H) (sphereZeroToGroup H)
    (sphereZeroToSubgroup H) (.refl _) (.refl _) (.refl _) (.refl _)

/-- The class of `f : S^V → S^V` corresponds to the class of `f ∧ id` on `S^V ∧ S⁰`. -/
theorem subgroupStemEquivOver_stemClassOver {G : Type} [Group G] (H : Subgroup G)
    {ℬ : AdmissibleReps H} {V : ComplexRep H} (hV : V ∈ ℬ) (f : SphereSelfMap H V) :
    subgroupStemEquivOver H ℬ (stemClassOver hV f) =
      stableClassOver hV (.mk (subgroupSmashMap H f)) := by
  refine (mapHom_stableClassOver _ _ hV _).trans (congrArg (stableClassOver hV) ?_)
  exact congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun _ _ ↦ rfl)

/-! ### The extension homomorphism -/

section Induction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} [CompactSpace H]
  {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H} (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)

/-- **The extension homomorphism** `ẽ : ω₀ᴴ → ω₀ᴳ` for a closed subgroup `H` of a compact Lie group
`G` (T. tom Dieck, *Transformation Groups*, p. 244): the transfer of the orbit `G/H` for
`X = Y = S⁰`. Here `L` is a normed `H`-module which is isomorphic to the tangent representation of
`G/H`. -/
def stemInductionOver :
    StableStemOver (AdmissibleReps.continuous H) →+ StableStemOver (AdmissibleReps.continuous G) :=
  (orbitTransferLie hL hθ).comp (subgroupStemEquivOver H _).toAddMonoidHom

/-- **The extension homomorphism on representatives**: for representations `V` and `U` of `G` and a
tubular neighbourhood of an orbit `G/H` in `V`, the class of a pointed `H`-map `f : S^U → S^U` is
mapped to the class of the induced map `(g(v + w), u) ↦ (g w^, g f(g⁻¹ u))` of `S^{V ⊕ U}`. -/
theorem stemInductionOver_stemClassOver {s : LocalSection H L} (hs : IsTangentSection I hH θ s)
    {V : ComplexRep G} (hV : V ∈ AdmissibleReps.continuous G) [ContinuousSMul G V] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W]
    [SMulCommClass H ℝ W] (T : OrbitTube s V W) {U : ComplexRep G}
    (hU : U ∈ AdmissibleReps.continuous G) [ContinuousSMul G U] (f : SphereSelfMap H U) :
    stemInductionOver hL hθ (stemClassOver (V := U.res H.subtype)
      (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU)) f) =
        stemClassOver (V := V.prod U) (AdmissibleReps.prod_mem hV hU) (T.inducedSphereMap f) := by
  refine (congrArg (orbitTransferLie hL hθ) (subgroupStemEquivOver_stemClassOver H
    (V := U.res H.subtype) _ f)).trans ?_
  refine (orbitTransferLie_stableClassOver hL hθ hs hV T hU (subgroupSmashMap H f)).trans ?_
  exact congrArg (fun F ↦ stableClassOver (V := V.prod U) (AdmissibleReps.prod_mem hV hU)
    (PointedEquivariantHomotopyClasses.mk F)) (smashZeroMap_ofSmashZero _).symm

/-- **The extension homomorphism and II.(6.9)** (T. tom Dieck, *Transformation Groups*, p. 244):
if `z ∈ ω₀ᴴ` corresponds under the isomorphism `ω₀ᴳ(G/H⁺; S⁰) ≅ ω₀ᴴ` of II.(6.9) to the class of
`F : S^U ∧ G/H⁺ → S^U ∧ S⁰`, then `ẽ z` is the class of the composite of the transfer map
`S^V ∧ (S^U ∧ S⁰) → S^V ∧ (S^U ∧ G/H⁺)` with `id ∧ F`. Here `G/H⁺` is written `G₊ ∧_H S⁰`. -/
theorem stemInductionOver_inducedEquivOfIsClosed {s : LocalSection H L}
    (hs : IsTangentSection I hH θ s) {V : ComplexRep G} (hV : V ∈ AdmissibleReps.continuous G)
    [ContinuousSMul G V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DistribMulAction H W] [SMulCommClass H ℝ W] (T : OrbitTube s V W)
    {U : ComplexRep G} (hU : U ∈ AdmissibleReps.continuous G) [ContinuousSMul G U]
    (F : PointedEquivariantMap G
      (RepSuspension G U (PointedInduced.smul_base (H := H)
        (x₀ := (OnePoint.infty : SphereZero G))))
      (RepSuspension G U (smul_infty_sphereZero G)) Smash.base Smash.base) :
    stemInductionOver hL hθ ((subgroupStemEquivOver H _).symm
      (inducedEquivOfIsClosed hH (stableClassOver hU (.mk F)))) =
        stableClassOver (V := V.prod U) (AdmissibleReps.prod_mem hV hU) (assocClasses
          (.mk ((repSmashMap (suspBase U PointedInduced.smul_base)
            (suspBase U (smul_infty_sphereZero G)) V F).comp
              (T.orbitTransferMap (smul_infty_sphereZero G) U)))) :=
  (congrArg (orbitTransferLie hL hθ) ((subgroupStemEquivOver H _).apply_symm_apply _)).trans
    (orbitTransferLie_inducedEquivOfIsClosed hL hθ hs hV T hU F)

/-! ### The degrees of the extension of an index -/

/-- The dimension of the fixed point sets is at least `2` for a sum with a trivial complex line. -/
theorem two_le_finrank_prod_line {G V U : Type} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [DistribMulAction G U] [SMulCommClass G ℂ U] [SMulCommClass G ℝ V]
    (K : Subgroup G) : 2 ≤ finrank ℝ (repFixed (V × (TrivialLine G × U)) K) := by
  have : FiniteDimensional ℝ U := FiniteDimensional.complexToReal U
  have : FiniteDimensional ℝ (TrivialLine G) := FiniteDimensional.complexToReal (TrivialLine G)
  let j : repFixed (TrivialLine G × U) K →ₗ[ℝ] repFixed (V × (TrivialLine G × U)) K :=
    { toFun := fun z ↦ ⟨(0, z.1), fun g hg ↦ Prod.ext (smul_zero g) (z.2 g hg)⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun c _ ↦ Subtype.ext (Prod.ext (smul_zero c).symm rfl) }
  have hj : Function.Injective j := fun z w h ↦
    Subtype.ext (congrArg (fun p : repFixed (V × (TrivialLine G × U)) K ↦ p.1.2) h)
  exact (two_le_finrank_line K).trans (LinearMap.finrank_le_finrank_of_injective hj)

/-- **The degrees of the extension of an index** (T. tom Dieck, *Transformation Groups*, p. 244):
for a compact `H`-ENR `X` and each subgroup `K` of `G`, `d_K(ẽ I(X)) = χ((G ×_H X)^K)`. -/
theorem stemDegreeOver_stemInductionOver_stemIndexLie {X : Type} [TopologicalSpace X]
    [MulAction H X] [CompactSpace X] (h : IsGENR H X) (K : Subgroup G) :
    stemDegreeOver (AdmissibleReps.continuous G) K (stemInductionOver hL hθ (stemIndexLie h)) =
      fixedEulerChar K (TwistedProduct H X) := by
  obtain ⟨V', hV', d, hd⟩ : ∃ (V' : ComplexRep H) (hV' : V' ∈ AdmissibleReps.continuous H)
      (d : RetractionData H X V'), stemIndexLie h = stemClassOver hV' d.indexMap :=
    ⟨_, (exists_continuous_retractionData h).choose_spec.1, _, rfl⟩
  obtain ⟨U', hU', A, ⟨e⟩⟩ := AdmissibleReps.isCofinalAlong_continuous hH V' hV'
  obtain ⟨s, hs, ⟨V, hV, W, T⟩⟩ := exists_isTangentSection hL hθ
  have := T.smulCommClass
  let U : ComplexRep G := (ComplexRep.line G).prod U'
  have hU : U ∈ AdmissibleReps.continuous G := AdmissibleReps.line_prod_mem hU'
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 hU
  have := V.smulCommClass_real
  have := U.smulCommClass_real
  have := U'.smulCommClass_real
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ U := FiniteDimensional.complexToReal U
  let e' : (((ComplexRep.line H).prod A).prod V').Iso (U.res H.subtype) :=
    ⟨(LinearEquiv.prodAssoc ℂ (TrivialLine H) A V').trans
      ((LinearEquiv.refl ℂ (TrivialLine H)).prodCongr e.toEquiv),
        fun g p ↦ Prod.ext rfl (e.map_smul g (p.1.2, p.2))⟩
  have hU' : U.res H.subtype ∈ AdmissibleReps.continuous H :=
    AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU)
  let f : SphereSelfMap H U := sphereSmash e'.real e'.map_smul (.id H _) d.indexMap
  have hf : stemIndexLie h = stemClassOver (V := U.res H.subtype) hU' f :=
    hd.trans (stemClassOver_id_smash hU' e' d.indexMap).symm
  let d' : IndexNeighbourhood f (range fun x ↦ e'.real (0, d.incl x)) :=
    d.indexNeighbourhood e'.real e'.map_smul
  have hK : 2 ≤ finrank ℝ (repFixed (V × U) K) := two_le_finrank_prod_line K
  rw [hf, stemInductionOver_stemClassOver hL hθ hs hV T hU f]
  refine (stemDegreeOver_stemClassOver (V := V.prod U) _ (zero_lt_two.trans_le hK) _).trans ?_
  refine T.sphereFixedDegree_inducedSphereMap d' ?_ ?_ ?_ hK
  · exact e'.real.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_const.prodMk d.continuous_incl)
  · exact fun x y hxy ↦ d.injective_incl (congrArg Prod.snd (e'.real.injective hxy))
  · intro g x
    refine Eq.trans ?_ (e'.map_smul g _)
    exact congrArg e'.real (Prod.ext (smul_zero g).symm (d.incl_smul g x))

section Finite

variable [DiscreteTopology G] [Finite G]

/-- **The extension homomorphism for finite groups**: for a finite group `G` the homomorphism
`stemInductionOver` corresponds to the extension homomorphism `stemInduction H`. -/
theorem discreteRingEquiv_stemInductionOver (z : StableStemOver (AdmissibleReps.continuous H)) :
    StableStemOver.discreteRingEquiv (stemInductionOver hL hθ z) =
      stemInduction H (StableStemOver.discreteRingEquiv z) :=
  (discreteEquiv_orbitTransferLie hL hθ (subgroupStemEquivOver H _ z)).trans
    (congrArg (stemTransfer H) (discreteEquiv_mapHom _ _ z))

end Finite

end Induction

/-! ### Comparison with the Burnside ring -/

section Burnside

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {H : SubgroupSpace G}

section Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  [ChartedSpace M G] [LieGroup I ∞ G] {hH : IsClosed (H.toSubgroup : Set G)} {L : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [DistribMulAction H.toSubgroup L] [SMulCommClass H.toSubgroup ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H.toSubgroup}
  (hL : ∀ (h : H.toSubgroup) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H.toSubgroup) l, θ (h • l) = h • θ l)

/-- **`I_G e = ẽ I_H`** (T. tom Dieck, *Transformation Groups*, IV.(2.15), p. 244) for a closed
subgroup `H` of a compact Lie group `G`: the extension homomorphism `ẽ : ω₀ᴴ → ω₀ᴳ` corresponds to
the homomorphism `e : A(H) → A(G)`, `[X] ↦ [G ×_H X]`, of the Burnside rings. -/
theorem stemInductionOver_burnsideStemEquivLie (x : LieBurnsideRing H.toSubgroup) :
    stemInductionOver hL hθ (burnsideStemEquivLie H.toSubgroup x) =
      burnsideStemEquivLie G (ind H x) := by
  obtain ⟨X, rfl⟩ := ofGENR_surjective x
  refine stableStemLie_ext fun K ↦ ?_
  rw [burnsideStemEquivLie_ofGENR, stemDegreeOver_stemInductionOver_stemIndexLie,
    stemDegreeOver_burnsideStemEquivLie, ind_ofGENR, mark_ofGENR]
  rfl

end Data

variable (H) in
/-- A compact Lie group `G` has a smooth structure, and for each closed subgroup `H` there is a
normed `H`-module `L` which is isomorphic to the tangent representation of `G/H`; hence there is a
homomorphism `stemInductionOver`. -/
theorem exists_eq_stemInductionOver :
    ∃ (e : StableStemOver (AdmissibleReps.continuous H.toSubgroup) →+
      StableStemOver (AdmissibleReps.continuous G)) (d : ℕ)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) (_ : LieGroup (𝓡 d) ∞ G) (L : Type)
      (_ : NormedAddCommGroup L) (_ : NormedSpace ℝ L) (_ : FiniteDimensional ℝ L)
      (_ : DistribMulAction H.toSubgroup L) (_ : SMulCommClass H.toSubgroup ℝ L)
      (θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace (𝓡 d) H.toSubgroup)
      (hL : ∀ (h : H.toSubgroup) (l : L), ‖h • l‖ = ‖l‖)
      (hθ : letI := cosetIsotropyAction (𝓡 d) H.isClosed_toSubgroup
        ∀ (h : H.toSubgroup) l, θ (h • l) = h • θ l), e = stemInductionOver hL hθ := by
  obtain ⟨_, d, cs, hd⟩ := hG.out
  have hd' : LieGroup (𝓡 d) ∞ G := hd
  obtain ⟨L, i₁, i₂, i₃, i₄, i₅, θ, hL, hθ⟩ :=
    exists_tangent_representation (𝓡 d) H.isClosed_toSubgroup
  exact ⟨_, d, cs, hd', L, i₁, i₂, i₃, i₄, i₅, θ, hL, hθ, rfl⟩

variable (H) in
/-- **The extension homomorphism** `ẽ : ω₀ᴴ → ω₀ᴳ` (T. tom Dieck, *Transformation Groups*, p. 244)
for a closed subgroup `H` of a compact Lie group `G`: the homomorphism `stemInductionOver` for some
choice of a smooth structure of `G` and of a normed module `L` which is isomorphic to the tangent
representation of `G/H`. It does not depend on the choice (`stemInductionLie_eq`). -/
def stemInductionLie : StableStemOver (AdmissibleReps.continuous H.toSubgroup) →+
    StableStemOver (AdmissibleReps.continuous G) :=
  (exists_eq_stemInductionOver H).choose

/-- **`I_G e = ẽ I_H`** (T. tom Dieck, *Transformation Groups*, IV.(2.15), p. 244) for a closed
subgroup `H` of a compact Lie group `G`. -/
theorem stemInductionLie_burnsideStemEquivLie (x : LieBurnsideRing H.toSubgroup) :
    stemInductionLie H (burnsideStemEquivLie H.toSubgroup x) =
      burnsideStemEquivLie G (ind H x) := by
  obtain ⟨d, _, _, L, _, _, _, _, _, θ, hL, hθ, h⟩ := (exists_eq_stemInductionOver H).choose_spec
  exact (DFunLike.congr_fun h _).trans (stemInductionOver_burnsideStemEquivLie hL hθ x)

/-- The extension homomorphism is determined by its values at the elements `I_H(x)`. -/
theorem eq_stemInductionLie {e : StableStemOver (AdmissibleReps.continuous H.toSubgroup) →+
    StableStemOver (AdmissibleReps.continuous G)}
    (he : ∀ x, e (burnsideStemEquivLie H.toSubgroup x) = burnsideStemEquivLie G (ind H x)) :
    e = stemInductionLie H := by
  refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := (burnsideStemEquivLie H.toSubgroup).surjective z
  rw [he, stemInductionLie_burnsideStemEquivLie]

/-- **Independence of the choices**: the extension homomorphism is the same for all smooth
structures of `G`, for all normed modules `L` and for all isomorphisms of `L` with the tangent
representation of `G/H`. -/
theorem stemInductionLie_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    [I.Boundaryless] [ChartedSpace M G] [LieGroup I ∞ G] {hH : IsClosed (H.toSubgroup : Set G)}
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [DistribMulAction H.toSubgroup L] [SMulCommClass H.toSubgroup ℝ L]
    {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H.toSubgroup}
    (hL : ∀ (h : H.toSubgroup) (l : L), ‖h • l‖ = ‖l‖)
    (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H.toSubgroup) l, θ (h • l) = h • θ l) :
    stemInductionOver hL hθ = stemInductionLie H :=
  eq_stemInductionLie (stemInductionOver_burnsideStemEquivLie hL hθ)

/-- **The extension of an index**: `ẽ I(X) = I(G ×_H X)` for each compact `H`-ENR `X`. -/
theorem stemInductionLie_stemIndexLie (X : CompactGENR H.toSubgroup) :
    stemInductionLie H (stemIndexLie X.isGENR) = stemIndexLie (X.ind H).isGENR := by
  rw [← burnsideStemEquivLie_ofGENR, stemInductionLie_burnsideStemEquivLie, ind_ofGENR,
    burnsideStemEquivLie_ofGENR]

/-- **The degrees of the extension** (T. tom Dieck, *Transformation Groups*, p. 244): for a closed
subgroup `K` with finite `NK/K`, `d_K(ẽ z) = ∑ d_{g⁻¹Kg}(z)`, the sum over the finite set of the
cosets `gH ∈ (G/H)^K`. -/
theorem stemDegreeOver_stemInductionLie (K : SubgroupSpace G)
    (hK : Finite (NormalizerQuotient K.toSubgroup))
    (z : StableStemOver (AdmissibleReps.continuous H.toSubgroup)) :
    stemDegreeOver (AdmissibleReps.continuous G) K.toSubgroup (stemInductionLie H z) =
      ∑ᶠ q : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
        stemDegreeOver (AdmissibleReps.continuous H.toSubgroup)
          (H.restrict ((q : G ⧸ H.toSubgroup).out⁻¹ • K)).toSubgroup z := by
  obtain ⟨x, rfl⟩ := (burnsideStemEquivLie H.toSubgroup).surjective z
  rw [stemInductionLie_burnsideStemEquivLie, stemDegreeOver_burnsideStemEquivLie, mark_ind H K hK]
  exact finsum_congr fun q ↦ (stemDegreeOver_burnsideStemEquivLie _ x).symm

/-- The extension homomorphism is `0` if the group `NH/H` is infinite. -/
theorem stemInductionLie_eq_zero (hH : Infinite (NormalizerQuotient H.toSubgroup)) :
    stemInductionLie H = 0 :=
  (eq_stemInductionLie fun x ↦ by rw [ind_eq_zero H hH, AddMonoidHom.zero_apply,
    AddMonoidHom.zero_apply, map_zero]).symm

/-- **The extension homomorphism for finite groups**: for a finite group `G` the homomorphism
`stemInductionLie H` corresponds to the extension homomorphism `stemInduction H`. -/
theorem discreteRingEquiv_stemInductionLie [Finite G] [DiscreteTopology G]
    (z : StableStemOver (AdmissibleReps.continuous H.toSubgroup)) :
    StableStemOver.discreteRingEquiv (stemInductionLie H z) =
      stemInduction H.toSubgroup (StableStemOver.discreteRingEquiv z) := by
  obtain ⟨d, _, _, L, _, _, _, _, _, θ, hL, hθ, h⟩ := (exists_eq_stemInductionOver H).choose_spec
  exact (congrArg _ (DFunLike.congr_fun h z)).trans (discreteRingEquiv_stemInductionOver hL hθ z)

end Burnside

end TopComb
