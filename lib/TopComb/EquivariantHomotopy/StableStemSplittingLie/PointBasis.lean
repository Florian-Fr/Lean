module

public import TopComb.EquivariantHomotopy.StableComplexes.ComponentBasis
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.PointClasses
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.WeylSummands

/-!
# The basis of `ω₀ᴳ(X⁺)` for a compact Lie group

Let `G` be a compact Lie group and `X` a Hausdorff `G`-space such that the path components of the
fixed point sets `X^H` are open, for example a `G`-complex.

* `TopComb.LiePlusClasses.exists_basis_weylSummand`: for finite `W = NH/H` the group
  `ω₀ᵂ((EW × X^H)⁺)` is free abelian, with a basis indexed by the path components of `X^H/W`.
* `TopComb.lieComponentBasis`: the group `ω₀ᴳ(X⁺)` is free abelian. A basis consists of the elements
  `x(f) = f_* tr_H(1)`, where `f : G/H → X` runs through those isomorphism classes of objects of the
  component category `π₀(G, X)` for which `NH/H` is finite.

By `TopComb.ComponentClass.lieTransferElement_eq_zero` the elements `x(f)` with infinite `NH/H` are
zero. For a finite group `G` all groups `NH/H` are finite.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 7, p. 160.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module

open scoped ContDiff Manifold DirectSum

universe v

namespace TopComb

/-- The members of the basis of a direct sum which is given by bases of the summands. -/
theorem dfinsuppBasis_apply {ι R : Type*} [DecidableEq ι] {M : ι → Type*} [Semiring R]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {η : ι → Type*}
    (b : ∀ i, Basis (η i) R (M i)) (i : ι) (x : η i) :
    DFinsupp.basis b ⟨i, x⟩ = DFinsupp.single i (b i x) := by
  classical
  refine (DFinsupp.basis b).repr.injective (((DFinsupp.basis b).repr_self _).trans ?_)
  refine (LinearEquiv.eq_symm_apply (sigmaFinsuppLequivDFinsupp R)).2 ?_
  refine (sigmaFinsuppEquivDFinsupp_single ⟨i, x⟩ (1 : R)).trans ?_
  refine Eq.trans ?_ (DFinsupp.mapRange_single (hf := fun i ↦ map_zero (b i).repr)).symm
  rw [(b i).repr_self]

/-- Let homomorphisms `f_i : M_i → N` of abelian groups define an isomorphism `⨁ M_i ≅ N`. Then
bases of the groups `M_i` define a basis of `N`. -/
theorem exists_basis_of_bijective_toAddMonoid {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] {N : Type*} [AddCommGroup N] {f : ∀ i, M i →+ N}
    (hf : Function.Bijective (DirectSum.toAddMonoid f)) {η : ι → Type*}
    (b : ∀ i, Basis (η i) ℤ (M i)) :
    ∃ B : Basis (Σ i, η i) ℤ N, ∀ i x, B ⟨i, x⟩ = f i (b i x) := by
  let Φ : (⨁ i, M i) ≃+ N := AddEquiv.ofBijective _ hf
  let B₀ : Basis (Σ i, η i) ℤ (⨁ i, M i) := DFinsupp.basis b
  refine ⟨B₀.map Φ.toIntLinearEquiv, fun i x ↦ ?_⟩
  rw [Basis.map_apply]
  exact (congrArg Φ (dfinsuppBasis_apply b i x)).trans (DirectSum.toAddMonoid_of f i _)

/-- A point of the space `X^H` is an element of the fixed point set. -/
theorem coe_mem_fixedSet {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G}
    (x : fixedPoints H X) : x.1 ∈ fixedSet H X := fun h hh ↦ x.2 ⟨h, hh⟩

namespace LiePlusClasses

/-! ### Finite groups -/

section Finite

variable {W : Type} [Group W] [Finite W] [TopologicalSpace W] [DiscreteTopology W]
  {X : Type v} [TopologicalSpace X] [MulAction W X] [ContinuousSMul W X]

omit [ContinuousSMul W X] in
/-- For a finite group `W` the element `x(f)` of the `W`-map `f : W → X`, `f(w) = wx`, corresponds
to the image of the class of the orbit `W`. -/
theorem discreteEquiv_symm_pointClass (x : X) :
    (StableClassesOver.discreteEquiv.symm (TopComb.pointClass.{0} ⊥ x (bot_smul_eq x)) :
      LiePlusClasses W X) = StableClassesOver.mapHom (.id W _) (freeOrbitMap x)
        (StableClassesOver.unitOrbitClass.{0} W) := by
  refine StableClassesOver.discreteEquiv.symm_apply_eq.2 ?_
  refine (pointClass_eq_map isOrbitPoint_one x (bot_smul_eq x)).trans ?_
  refine Eq.trans ?_ (StableClassesOver.discreteEquiv_mapHom _ _ _).symm
  refine congrArg _ ?_
  exact (StableClassesOver.discreteEquiv.apply_symm_apply _).symm

/-- **The group** `ω₀ᵂ((EW × X)⁺)` for a finite group `W` and a Hausdorff `W`-space `X` with open
path components, for example a `W`-complex, is free abelian with a basis indexed by the path
components of `X/W`. The basis element of the component of `Wx` is the image of the class of the
orbit `W` under `w ↦ w(e, x)`, for each point `e ∈ EW` (T. tom Dieck, *Transformation Groups*,
II.(8.13), Exercise 6, p. 160). -/
theorem exists_basis_classifying_prod [T2Space X] {E : Type} [TopologicalSpace E] [MulAction W E]
    (hE : IsFamilyClassifying {(⊥ : Subgroup W)} E) (hX : ∀ x : X, IsOpen (pathComponent x)) :
    ∃ b : Basis (ZerothHomotopy (orbitRel.Quotient W X)) ℤ (LiePlusClasses W (E × X)),
      ∀ (e : E) (x : X), b (orbitPathComponent W x) =
        StableClassesOver.mapHom (.id W _) (freeOrbitMap (e, x))
          (StableClassesOver.unitOrbitClass.{0} W) := by
  obtain ⟨b, hb⟩ := TopComb.exists_basis_classifying_prod hE hX
  refine ⟨b.map StableClassesOver.discreteEquiv.symm.toIntLinearEquiv, fun e x ↦ ?_⟩
  rw [Basis.map_apply, hb e x]
  exact discreteEquiv_symm_pointClass (e, x)

end Finite

/-! ### The summands -/

section Summands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {X : Type v} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The summand of** `H`: a basis of `ω₀ᵂ((EW × X^H)⁺)`, `W = NH/H`, is indexed by the path
components of `X^H/W` if `W` is finite, and it is empty if `W` is infinite. The image of the basis
element of the component of `Wx` under the splitting map is `x(f)` for `f : G/H → X`,
`gH ↦ g x`. -/
theorem exists_basis_weylSummand (hX : HasOpenFixedComponents G X)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
    [ChartedSpace M G] [LieGroup I ∞ G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    (A : NormalizerTangent I H) {E : Type} [TopologicalSpace E] [MulAction (NormalizerQuotient H) E]
    [ContinuousSMul (NormalizerQuotient H) E]
    (hE : IsFamilyClassifying {(⊥ : Subgroup (NormalizerQuotient H))} E) :
    ∃ b : Basis {_c : ZerothHomotopy (orbitRel.Quotient (NormalizerQuotient H) (fixedPoints H X)) //
        Finite (NormalizerQuotient H)} ℤ
          (LiePlusClasses (NormalizerQuotient H) (E × fixedPoints H X)),
      ∀ (hf : Finite (NormalizerQuotient H)) (x : fixedPoints H X),
        weylSplitting A E X (b ⟨orbitPathComponent _ x, hf⟩) =
          pointClass H hH x.1 (coe_mem_fixedSet x) := by
  by_cases hf : Finite (NormalizerQuotient H)
  · have := discreteTopology_normalizerQuotient hH
    have := continuousSMul_weyl_fixedPoints H X
    obtain ⟨b, hb⟩ := exists_basis_classifying_prod hE (hX H)
    refine ⟨b.reindex (Equiv.subtypeUnivEquiv fun _ ↦ hf).symm, fun _ x ↦ ?_⟩
    have := isCompact_iff_compactSpace.1 hH.isCompact
    obtain ⟨L, _, _, _, _, _, θ, hL, hθ⟩ := exists_tangent_representation I hH
    obtain ⟨e⟩ : Nonempty E := hE.nonempty_carrier (mem_singleton _)
    refine (congrArg (weylSplitting A E X) ((Basis.reindex_apply _ _ _).trans (hb e x))).trans ?_
    exact (weylSplitting_map_unitOrbitClass A hL hθ e x).trans
      (StableClassesOver.orbitPointClass_eq_pointClass hL hθ x.1 _)
  · have : Infinite (NormalizerQuotient H) := not_finite_iff_infinite.1 hf
    have : Subsingleton (LiePlusClasses (NormalizerQuotient H) (E × fixedPoints H X)) :=
      ⟨fun a b ↦ (weylSummand_eq_zero E X hG.out hH hE a).trans
        (weylSummand_eq_zero E X hG.out hH hE b).symm⟩
    have : IsEmpty {_c : ZerothHomotopy (orbitRel.Quotient (NormalizerQuotient H)
        (fixedPoints H X)) // Finite (NormalizerQuotient H)} := ⟨fun c ↦ hf c.2⟩
    exact ⟨Basis.empty _, fun h ↦ (hf h).elim⟩

end Summands

end LiePlusClasses

/-! ### The basis -/

section Basis

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {X : Type v} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- A basis indexed by the conjugacy classes `(H_j)` with finite `W_j = NH_j/H_j` and the path
components of the orbit spaces `X^{H_j}/W_j`. -/
theorem exists_basis_sigma (hX : HasOpenFixedComponents G X) {J : Type*} {H : J → Subgroup G}
    (hH : IsClosedConjugacyRepresentatives H) :
    ∃ b : Basis (Σ j, {_c : ZerothHomotopy (orbitRel.Quotient (NormalizerQuotient (H j))
        (fixedPoints (H j) X)) // Finite (NormalizerQuotient (H j))}) ℤ (LiePlusClasses G X),
      ∀ j (hf : Finite (NormalizerQuotient (H j))) (x : fixedPoints (H j) X),
        b ⟨j, orbitPathComponent _ x, hf⟩ =
          LiePlusClasses.pointClass (H j) (hH.isClosed j) x.1 (coe_mem_fixedSet x) := by
  classical
  obtain ⟨-, d, cs, hd⟩ := id hG.out
  have hd' : LieGroup (𝓡 d) ∞ G := hd
  let A (j : J) : NormalizerTangent (𝓡 d) (H j) :=
    (NormalizerTangent.nonempty _ (hH.isClosed j)).some
  have hE (j : J) := isFamilyClassifying_familyClassifyingSpace
    {(⊥ : Subgroup (NormalizerQuotient (H j)))}
  choose b hb using fun j ↦ LiePlusClasses.exists_basis_weylSummand hX (hH.isClosed j) (A j) (hE j)
  obtain ⟨B, hB⟩ := exists_basis_of_bijective_toAddMonoid
    (LiePlusClasses.bijective_sum_weylSplitting A _ X hG.out hH hE) b
  exact ⟨B, fun j hf x ↦ (hB j _).trans (hb j hf x)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [T2Space X]
  [ContinuousSMul G X] hG in
/-- Points of `X^H` are joined in `X^H` if and only if they are joined in the subspace `X^H`. -/
theorem joinedIn_fixedSet_iff {H : Subgroup G} (x y : fixedPoints H X) :
    JoinedIn (fixedSet H X) x.1 y.1 ↔ Joined x y := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨⟨⟨fun t ↦ ⟨γ t, fun h ↦ hγ t h h.2⟩, γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩⟩
  · rintro ⟨γ⟩
    exact ⟨γ.map continuous_subtype_val, fun t ↦ coe_mem_fixedSet (γ t)⟩

omit [CompactSpace G] [T2Space G] [T2Space X] hG in
/-- Each class in `π₀(G, X)` is the class of a point of `X^{H_j}` for one of the representatives
`H_j` of the conjugacy classes of closed subgroups. -/
theorem exists_eq_ofPoint_of_representatives {J : Type*} {H : J → Subgroup G}
    (hH : IsClosedConjugacyRepresentatives H) (c : ComponentClass G X) :
    ∃ (j : J) (x : fixedPoints (H j) X),
      c = ComponentClass.ofPoint (H j) (hH.isClosed j) (coe_mem_fixedSet x) := by
  obtain ⟨K, hK, y, hy, rfl⟩ := c.exists_eq_ofPoint
  obtain ⟨j, g, hg⟩ := hH.exists_eq K hK
  have hg' (k : G) : k ∈ H j ↔ g * k * g⁻¹ ∈ K := by
    rw [hg]
    exact (Subgroup.mem_map_iff_mem (MulEquiv.injective (MulAut.conj g))).symm
  have hy' : g⁻¹ • y ∈ fixedSet (H j) X := smul_mem_fixedSet (fun k hk ↦ by
    rw [inv_inv]; exact (hg' k).1 hk) hy
  exact ⟨j, ⟨g⁻¹ • y, fun h ↦ hy' h h.2⟩, (ComponentClass.ofPoint_eq_ofPoint_iff.2
    ⟨g⁻¹, fun k ↦ by rw [inv_inv]; exact hg' k, JoinedIn.refl hy'⟩).symm⟩

omit [T2Space G] [CompactSpace G] [T2Space X] hG in
/-- For closed `H` the classes in `π₀(G, X)` of the maps `gH ↦ g x` and `gH ↦ g y`, `x, y ∈ X^H`,
are equal if and only if `x` and `y` define the same path component of `X^H/W`, `W = NH/H`. -/
theorem ofPoint_eq_iff_orbitPathComponent (hX : HasOpenFixedComponents G X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (x y : fixedPoints H X) :
    ComponentClass.ofPoint H hH (coe_mem_fixedSet x) =
        ComponentClass.ofPoint H hH (coe_mem_fixedSet y) ↔
      orbitPathComponent (NormalizerQuotient H) x =
        orbitPathComponent (NormalizerQuotient H) y := by
  have := continuousSMul_weyl_fixedPoints H X
  rw [ComponentClass.ofPoint_eq_ofPoint_iff]
  refine Iff.trans ?_ (Quotient.eq (r := pathSetoid _)).symm
  refine Iff.trans ?_ (joined_orbit_iff (hX H)).symm
  constructor
  · rintro ⟨g, hg, hj⟩
    refine ⟨((⟨g, Subgroup.mem_normalizer_iff''.2 hg⟩ : Subgroup.normalizer (H : Set G)) :
      NormalizerQuotient H), ?_⟩
    exact (joinedIn_fixedSet_iff x _).1 hj
  · rintro ⟨w, hw⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨n, Subgroup.mem_normalizer_iff''.1 n.2, (joinedIn_fixedSet_iff x
      ((n : NormalizerQuotient H) • y)).2 hw⟩

omit [T2Space G] [CompactSpace G] [T2Space X] hG in
/-- The index set of the basis: the classes of the objects `f : G/H → X` of `π₀(G, X)` with finite
`NH/H` correspond to the pairs of a class `(H_j)` with finite `W_j` and a path component of
`X^{H_j}/W_j`. -/
theorem bijective_ofPoint (hX : HasOpenFixedComponents G X) {J : Type*} {H : J → Subgroup G}
    (hH : IsClosedConjugacyRepresentatives H)
    (x : ∀ s : Σ j, {_c : ZerothHomotopy (orbitRel.Quotient (NormalizerQuotient (H j))
      (fixedPoints (H j) X)) // Finite (NormalizerQuotient (H j))}, fixedPoints (H s.1) X)
    (hx : ∀ s, orbitPathComponent _ (x s) = s.2.1) :
    Function.Bijective fun s : Σ j, {_c : ZerothHomotopy (orbitRel.Quotient
        (NormalizerQuotient (H j)) (fixedPoints (H j) X)) // Finite (NormalizerQuotient (H j))} ↦
      (⟨.ofPoint (H s.1) (hH.isClosed s.1) (coe_mem_fixedSet (x s)), s.2.2⟩ :
        {c : ComponentClass G X // c.orbitType.HasFiniteWeylGroup}) := by
  constructor
  · intro s s' h
    have h1 := congrArg Subtype.val h
    obtain ⟨g, hg, -⟩ := ComponentClass.ofPoint_eq_ofPoint_iff.1 h1
    have h2 : s.1 = s'.1 := hH.eq_of_conj _ _ g (by
      ext k
      rw [hg, Subgroup.mem_map]
      refine ⟨fun h ↦ ⟨_, h, ?_⟩, ?_⟩
      · change g * (g⁻¹ * k * g) * g⁻¹ = k
        group
      · rintro ⟨a, ha, rfl⟩
        change g⁻¹ * (g * a * g⁻¹) * g ∈ _
        convert ha using 1
        group)
    obtain ⟨j, c, hf⟩ := s
    obtain ⟨j', c', hf'⟩ := s'
    obtain rfl : j = j' := h2
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    have h3 := (ofPoint_eq_iff_orbitPathComponent hX (hH.isClosed j) (x ⟨j, c, hf⟩)
      (x ⟨j, c', hf'⟩)).1 h1
    have h4 := hx ⟨j, c, hf⟩
    have h5 := hx ⟨j, c', hf'⟩
    exact h4.symm.trans (h3.trans h5)
  · rintro ⟨c, hc⟩
    obtain ⟨j, y, rfl⟩ := exists_eq_ofPoint_of_representatives hH c
    exact ⟨⟨j, orbitPathComponent _ y, hc⟩, Subtype.ext
      ((ofPoint_eq_iff_orbitPathComponent hX (hH.isClosed j) _ y).2 (hx ⟨j, _, hc⟩))⟩

/-- **The basis of** `ω₀ᴳ(X⁺)`, for a compact Lie group `G` and a Hausdorff `G`-space `X` such that
the path components of the fixed point sets are open; see `TopComb.lieComponentBasis`. -/
theorem exists_lieComponentBasis (hX : HasOpenFixedComponents G X) :
    ∃ b : Basis {c : ComponentClass G X // c.orbitType.HasFiniteWeylGroup} ℤ (LiePlusClasses G X),
      ∀ c, b c = c.1.lieTransferElement := by
  obtain ⟨J, H, hH⟩ := IsClosedConjugacyRepresentatives.exists_representatives G
  obtain ⟨B, hB⟩ := exists_basis_sigma hX hH
  have hx (s : Σ j, {_c : ZerothHomotopy (orbitRel.Quotient (NormalizerQuotient (H j))
      (fixedPoints (H j) X)) // Finite (NormalizerQuotient (H j))}) :
      ∃ x : fixedPoints (H s.1) X, orbitPathComponent _ x = s.2.1 := by
    obtain ⟨j, c, hf⟩ := s
    obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact ⟨x, rfl⟩
  choose x hx using hx
  have hF := bijective_ofPoint hX hH x hx
  refine ⟨B.reindex (Equiv.ofBijective _ hF), fun c ↦ ?_⟩
  obtain ⟨s, rfl⟩ := hF.2 c
  rw [Basis.reindex_apply, Equiv.ofBijective_symm_apply_apply]
  refine Eq.trans ?_ ((hB s.1 s.2.2 (x s)).trans
    (ComponentClass.lieTransferElement_ofPoint _ _).symm)
  refine congrArg B (Sigma.ext rfl (heq_of_eq (Subtype.ext (hx s).symm)))

/-- **The basis of** `ω₀ᴳ(X⁺)`, for a compact Lie group `G` and a Hausdorff `G`-space `X` such that
the path components of the fixed point sets are open: the elements `x(f) = f_* tr_H(1)`, where
`f : G/H → X` runs through the isomorphism classes of objects of `π₀(G, X)` with finite `NH/H`
(T. tom Dieck, *Transformation Groups*, II.(8.13), Exercise 7, p. 160). -/
def lieComponentBasis (hX : HasOpenFixedComponents G X) :
    Basis {c : ComponentClass G X // c.orbitType.HasFiniteWeylGroup} ℤ (LiePlusClasses G X) :=
  (exists_lieComponentBasis hX).choose

/-- The members of the basis are the elements `x(f)`. -/
theorem lieComponentBasis_apply (hX : HasOpenFixedComponents G X)
    (c : {c : ComponentClass G X // c.orbitType.HasFiniteWeylGroup}) :
    lieComponentBasis hX c = c.1.lieTransferElement :=
  (exists_lieComponentBasis hX).choose_spec c

end Basis

end TopComb
