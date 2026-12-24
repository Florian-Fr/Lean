module

public import TomDieck.ChapterII.Section7Lie
public import TopComb.EquivariantHomotopy.StableComplexes.FreeSpaces
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.FiniteStems
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.FreePowersLie
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.OrbitMaps

/-!
# tom Dieck, Chapter II, Section 8: the splitting of `ω₀ᴳ` for compact Lie groups

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, (8.1)–(8.3) and
(8.5), pp. 156–158, and Exercises 6, 7 and 8 of (8.13), p. 160, for a compact Lie group `G`. The
case of finite groups is in `TomDieck.ChapterII.Section8Splitting` and
`TomDieck.ChapterII.Section8ExercisesComplexes`.

For a closed subgroup `H` of `G` let `W = NH/H` (`TopComb.NormalizerQuotient H`), and let `EW` be a
classifying space of the family `{1}` of subgroups of `W`.

* The group `ω₀ᴳ(X⁺) = ω₀ᴳ(S⁰; X⁺)`, `S⁰ = pt⁺`, over the continuous representations of `G` is
  `TopComb.LiePlusClasses G X`, and the ring `ω₀ᴳ` of (8.4) is
  `TopComb.StableStemOver (AdmissibleReps.continuous G)`, as in `TomDieck.ChapterII.Section8Lie`.
  The isomorphism of `ω₀ᴳ(pt⁺; pt⁺)` with this ring is `TopComb.zeroStemEquivLie G`.
* The smooth structure of `G` is given by a model `I`, and `A : TopComb.NormalizerTangent I H` is
  the tangent representation of `G/NH` with an invariant norm, as in
  `TomDieck.ChapterII.Section7Lie`.
* A compact Lie group `W` has dimension zero if and only if it is finite. The two cases of (8.2) are
  stated for infinite `W` and for finite `W`.
* For finite `W` the element `1_H ∈ ω₀ᵂ(EW⁺)` is `TopComb.LiePlusClasses.freeUnit e`, for a point
  `e ∈ EW`; it does not depend on `e` (`TomDieck.unit_II_8_2_unique_lie`).

**The basis elements in Exercises 7 and 8.** For a `G`-map `f : G/H → X` with infinite `NH/H` one
has `x(f) = 0` (`TomDieck.exercise_II_8_13_7_zero_lie`), and the elements `x(f)` for the isomorphism
classes of maps `f` with finite `NH/H` form a basis of `ω₀ᴳ(X⁺)`. For finite groups `G` these are
all classes. For an infinite group `G` the group `ω₀ᴳ(G⁺)` of the free orbit is zero
(`TomDieck.exercise_II_8_13_7_free_lie`).
-/

@[expose] public section

noncomputable section

open Set Topology Module MulAction TauCeti TopComb TopComb.AdmissibleReps
open scoped ContDiff Manifold DirectSum

namespace TomDieck

universe u v w

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]

/-! ### The splitting of `ω₀ᴳ`, p. 156 -/

section Splitting

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G]

/-- **The map** `ζ_H : ω₀ᵂ(EW⁺) → ω₀ᴳ`, `W = NH/H`, of (8.1) for a compact Lie group `G`: the map
`ζ_H` of p. 153 for `X = S⁰` and `n = 0`, where `EW⁺ = EW⁺ ∧ (S⁰)^H`, with values in the ring
`ω₀ᴳ`. -/
def zeta_II_8_lie {H : Subgroup G} (A : NormalizerTangent I H) (EW : Type) [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW] :
    LiePlusClasses (NormalizerQuotient H) EW →+ StableStemOver (continuous G) :=
  (zeroStemEquivLie G).toAddMonoidHom.comp
    ((zeta_II_7_lie (ZeroSphere.fix.{0} G) A EW (.ofNat 0) : StableClassesOver _ _ _ →+ _).comp
      (halfSmashZeroSphereEquivLie H EW).toAddMonoidHom)

/-- The map `ζ_H` for `X = S⁰` is the map `TopComb.stemSplittingLie` of the library. -/
theorem zeta_II_8_lie_eq {H : Subgroup G} (A : NormalizerTangent I H) (EW : Type)
    [TopologicalSpace EW] [MulAction (NormalizerQuotient H) EW]
    [ContinuousSMul (NormalizerQuotient H) EW] : zeta_II_8_lie A EW = stemSplittingLie A EW :=
  AddMonoidHom.ext fun z ↦ congrArg (fun F : GradedStableClassesOver _ _ _ (.ofNat 0) →+ _ ↦
    zeroStemEquivLie G (F (halfSmashZeroSphereEquivLie H EW z)))
      (zeta_II_7_lie_eq (ZeroSphere.fix.{0} G) A EW (.ofNat 0))

variable {J : Type w} {H : J → Subgroup G} (A : ∀ j, NormalizerTangent I (H j)) (EW : J → Type)
  [∀ j, TopologicalSpace (EW j)] [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)]

/-- **Display II(8.1)**, p. 156, for a compact Lie group `G`: if `H j`, `j ∈ J`, is a complete set
of representatives of the conjugacy classes of closed subgroups of `G`, then the map
`(ζ_H) : ⨁_{(H)} ω₀^{WH}(EWH⁺) → ω₀ᴳ` is an isomorphism. -/
theorem display_II_8_1_lie [DecidableEq J] (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) :
    Function.Bijective (DirectSum.toAddMonoid (fun j ↦ zeta_II_8_lie (A j) (EW j)) :
      (⨁ j, LiePlusClasses (NormalizerQuotient (H j)) (EW j)) →+
        StableStemOver (continuous G)) := by
  simp only [zeta_II_8_lie_eq]
  exact bijective_sum_stemSplittingLie A EW (isFiniteDimRealLieGroup_of_lieGroup I G) hH hEW

/-- **The basis** `(x_H)` **of** `ω₀ᴳ`, p. 156, for a compact Lie group `G`: the group `ω₀ᴳ` is free
abelian, and the elements `x_H = ζ_H(1_H)`, `(H) ∈ φ(G)`, form a basis. Here `H` runs through those
members of a complete set of representatives of the conjugacy classes of closed subgroups for which
`WH` is finite. -/
theorem basis_II_8_splitting_lie (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) (e : ∀ j, EW j) :
    ∃ b : Basis {j // Finite (NormalizerQuotient (H j))} ℤ (StableStemOver (continuous G)),
      ∀ j (hf : Finite (NormalizerQuotient (H j)))
        (_ : DiscreteTopology (NormalizerQuotient (H j))),
        b ⟨j, hf⟩ = zeta_II_8_lie (A j) (EW j)
          (LiePlusClasses.freeUnit (W := NormalizerQuotient (H j)) (e j)) := by
  classical
  simp only [zeta_II_8_lie_eq]
  exact exists_basis_stemSplittingLie A EW (isFiniteDimRealLieGroup_of_lieGroup I G) hH hEW e

end Splitting

/-! ### The groups `ω₀ᵂ(EW⁺)`, p. 156 -/

section Summands

variable {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {EW : Type} [TopologicalSpace EW] [MulAction W EW]

/-- **Proposition II(8.2)**, p. 156, first case: `ω₀ᵂ(EW⁺) = 0` for a compact Lie group `W` of
positive dimension, that is, for an infinite compact Lie group `W`. -/
theorem proposition_II_8_2_infinite_lie [CompactSpace W] [Infinite W]
    (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    (hEW : IsFamilyClassifying {(⊥ : Subgroup W)} EW) (z : LiePlusClasses W EW) : z = 0 :=
  LiePlusClasses.eq_zero_of_classifying hW hEW z

omit [IsTopologicalGroup W] in
/-- **Proposition II(8.2)**, p. 156, second case: if `W` has dimension zero, that is, if `W` is
finite, then the group `ω₀ᵂ(EW⁺)` is infinite cyclic, and `1_H` is a generator. -/
theorem proposition_II_8_2_finite_lie [ContinuousSMul W EW] [Finite W] [DiscreteTopology W]
    (hEW : IsFamilyClassifying {(⊥ : Subgroup W)} EW) (e : EW) :
    ∃ φ : ℤ ≃+ LiePlusClasses W EW,
      ∀ n : ℤ, φ n = n • LiePlusClasses.freeUnit (W := W) e :=
  ⟨AddEquiv.ofBijective (zmultiplesHom _ (LiePlusClasses.freeUnit (W := W) e))
    (LiePlusClasses.bijective_zsmul_freeUnit hEW e), fun _ ↦ rfl⟩

omit [IsTopologicalGroup W] in
/-- **The definition of** `1_H`, p. 157: for finite `W` the element `1_H` is the image of the class
of the identity under `ω₀ → ω₀ᵂ(W⁺) → ω₀ᵂ(EW⁺)`. The first map is the extension homomorphism (6.13)
for the trivial subgroup of `W`; the second one is induced by `W → EW`, `w ↦ we`. -/
theorem unit_II_8_2_lie [Finite W] [DiscreteTopology W] (e : EW) :
    LiePlusClasses.freeUnit (W := W) e = StableClassesOver.mapHom (.id W _) (freeOrbitMap e)
      (StableClassesOver.discreteEquiv.symm
        (StableClasses.orbitExtension (ZeroSphere.fix.{0} W) isOrbitPoint_one
          (StableClasses.classOfMap _ _ (.id (⊥ : Subgroup W) _)))) := rfl

omit [IsTopologicalGroup W] in
/-- For finite `W` the element `1_H ∈ ω₀ᵂ(EW⁺)` does not depend on the point `e` of `EW`. -/
theorem unit_II_8_2_unique_lie [ContinuousSMul W EW] [Finite W] [DiscreteTopology W]
    (hEW : IsFamilyClassifying {(⊥ : Subgroup W)} EW) (e e' : EW) :
    LiePlusClasses.freeUnit (W := W) e = LiePlusClasses.freeUnit (W := W) e' := by
  refine StableClassesOver.discreteEquiv.injective ?_
  have h (e : EW) : StableClassesOver.discreteEquiv (LiePlusClasses.freeUnit (W := W) e) =
      freeUnit.{0} (W := W) e :=
    (StableClassesOver.discreteEquiv_mapHom _ _ _).trans (congrArg (StableClasses.map _ _)
      (StableClassesOver.discreteEquiv.apply_symm_apply _))
  rw [h, h]
  exact IsFamilyClassifying.freeUnit_eq hEW e e'

end Summands

section FreePowers

variable {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [ChartedSpace M W]
  [LieGroup I ∞ W] [T2Space W] [CompactSpace W] {h₀ : IsClosed ((⊥ : Subgroup W) : Set W)}
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [DistribMulAction (⊥ : Subgroup W) T] [SMulCommClass (⊥ : Subgroup W) ℝ T]
  {θ : T ≃ₗ[ℝ] Subgroup.QuotientModelSpace I (⊥ : Subgroup W)}
  (hT : ∀ (h : (⊥ : Subgroup W)) (l : T), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I h₀; ∀ (h : (⊥ : Subgroup W)) l, θ (h • l) = h • θ l)

/-- **Display II(8.3)**, p. 156, for a compact Lie group `W`: let `T` be the tangent space of `W` at
the unit element. For each integer `q` the groups `ω_qᵂ((W^{p+1})⁺)`, with the diagonal action, and
`ω_q(S^T ∧ (W^p)⁺)` are isomorphic. The isomorphism is the inverse of (6.14) for the trivial
subgroup of `W`, together with the homeomorphisms `W₊ ∧ (W^p)⁺ ≅ (W × W^p)⁺`, `[w, y] ↦ (w, w y)`,
see `TopComb.freeProductEquivLie_apply`, and `W × W^p ≅ W^{p+1}`,
`(w, y) ↦ (w, y_1, …, y_p)`. The group on the right hand side is the equivariant one for the trivial
subgroup of `W`. -/
theorem display_II_8_3_lie (p : ℕ) (q : ℤ) :
    ∃ φ : GradedStableClassesOver (continuous W) (ZeroSphere.fix.{u} W)
      (AddBasepoint.smul_base (G := W) (Z := Fin (p + 1) → W)) q ≃+
        GradedStableClassesOver (continuous (⊥ : Subgroup W))
          (resFix (⊥ : Subgroup W) (ZeroSphere.fix.{u} W)) (suspBase T (resFix (⊥ : Subgroup W)
            (AddBasepoint.smul_base (G := W) (Z := Fin p → W)))) q,
    ∀ z, φ.symm z = GradedStableClassesOver.mapHom (.id W _) (AddBasepoint.map (consPower W p)) q
      (freeProductEquivLie hT hθ (Fin p → W) (ZeroSphere.fix.{u} W) q z) :=
  ⟨freePowerEquivLie hT hθ (ZeroSphere.fix.{u} W) p q, fun _ ↦ rfl⟩

variable (I W) in
omit [T2Space W] [IsTopologicalGroup W] in
/-- The data in `display_II_8_3_lie` exist: the tangent space `T` of `W` at the unit element has a
norm which is invariant under the trivial group. -/
theorem tangent_II_8_3_lie (h₀ : IsClosed ((⊥ : Subgroup W) : Set W)) :
    ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : NormedSpace ℝ T) (_ : FiniteDimensional ℝ T)
      (_ : DistribMulAction (⊥ : Subgroup W) T) (_ : SMulCommClass (⊥ : Subgroup W) ℝ T)
      (θ : T ≃ₗ[ℝ] Subgroup.QuotientModelSpace I (⊥ : Subgroup W)),
        (∀ (h : (⊥ : Subgroup W)) (l : T), ‖h • l‖ = ‖l‖) ∧
          letI := cosetIsotropyAction I h₀; ∀ (h : (⊥ : Subgroup W)) l, θ (h • l) = h • θ l :=
  exists_tangent_representation I h₀

end FreePowers

/-! ### Proposition (8.5), p. 157 -/

section Index

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {H : Subgroup G}
  (A : NormalizerTangent I H) (hH : IsClosed (H : Set G)) [Finite (NormalizerQuotient H)]
  [DiscreteTopology (NormalizerQuotient H)] {EW : Type} [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW] (e : EW)

/-- **Proposition II(8.5)**, p. 157, for a compact Lie group `G`: let `H` be a closed subgroup such
that `WH` is finite. Then the image of `1_H ∈ ω₀^{WH}(EWH⁺)` under `ζ_H` is the index `I(G/H)`. -/
theorem proposition_II_8_5_lie :
    zeta_II_8_lie A EW (LiePlusClasses.freeUnit (W := NormalizerQuotient H) e) =
      stemIndexLie (CompactGENR.orbit hG.out H hH).isGENR := by
  rw [zeta_II_8_lie_eq]
  exact stemSplittingLie_freeUnit_eq_stemIndexLie A EW hH e

/-- **The isomorphism** `I : A(G) → ω₀ᴳ` of (8.4) sends the class of `G/H` to `x_H = ζ_H(1_H)`,
p. 157, for a closed subgroup `H` of a compact Lie group `G` with finite `WH`. -/
theorem display_II_8_4_basis_lie :
    burnsideStemEquivLie G (LieBurnsideRing.orbit (SubgroupSpace.mk H hH)) =
      zeta_II_8_lie A EW (LiePlusClasses.freeUnit (W := NormalizerQuotient H) e) := by
  rw [zeta_II_8_lie_eq]
  exact (stemSplittingLie_freeUnit A EW hH e).symm

end Index

/-! ### Exercises (8.13), p. 160 -/

section Exercise6

variable {W : Type} [Group W] [TopologicalSpace W] {X : Type u} [TopologicalSpace X] [MulAction W X]
  [ContinuousSMul W X] {EW : Type} [TopologicalSpace EW] [MulAction W EW]

/-- **Exercise II(8.13), 6**, p. 160, first part: let `W` be an infinite compact Lie group. Then
`ω₀ᵂ((EW × X)⁺) = 0` for each `W`-complex `X`. -/
theorem exercise_II_8_13_6_infinite_lie [IsTopologicalGroup W] [CompactSpace W] [Infinite W]
    (hW : TopologicalGroup.IsFiniteDimRealLieGroup W) (K : GCWComplex W (univ : Set X))
    (hEW : IsFamilyClassifying {(⊥ : Subgroup W)} EW) (z : LiePlusClasses W (EW × X)) : z = 0 := by
  have := K.t2Space
  have : T2Space X := (Homeomorph.Set.univ X).t2Space
  exact LiePlusClasses.eq_zero_of_classifying_prod hW hEW z

/-- **Exercise II(8.13), 6**, p. 160, second part, for the groups over the continuous
representations: for a finite group `W` and a `W`-complex `X` the group `ω₀ᵂ((EW × X)⁺)` is free
abelian, and the generators correspond to the path components of `X/W`, which are its components.
The generator of the component of `Wx` is the image of the class of the orbit `W` under
`w ↦ (we, wx)`, for each `e ∈ EW`. -/
theorem exercise_II_8_13_6_finite_lie [Finite W] [DiscreteTopology W] [ContinuousSMul W EW]
    (K : GCWComplex W (univ : Set X)) (hEW : IsFamilyClassifying {(⊥ : Subgroup W)} EW) :
    ∃ b : Basis (ZerothHomotopy (orbitRel.Quotient W X)) ℤ (LiePlusClasses W (EW × X)),
      ∀ (e : EW) (x : X), b (orbitPathComponent W x) =
        LiePlusClasses.freeUnit (W := W) (e, x) := by
  have := K.t2Space_of_univ
  exact LiePlusClasses.exists_basis_classifying_prod hEW K.isOpen_pathComponent

end Exercise6

section Exercise7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The element** `x(f) = f_* tr_H(1) ∈ ω₀ᴳ(X⁺)` of II(8.13), Exercise 7, for a closed subgroup
`H` of a compact Lie group `G` and a `G`-map `f : G/H → X`. The element `tr_H(1) ∈ ω₀ᴳ((G/H)⁺)` is
the image of the class of the `H`-map `S⁰ → (G/H)⁺` with the value `eH` under the transfer
`ω₀ᴴ((G/H)⁺) → ω₀ᴳ((G/H)⁺)` of the orbit `G/H`. -/
def transferElement_II_8_13_7_lie {H : Subgroup G} (hH : IsClosed (H : Set G))
    (f : EquivariantMap G (G ⧸ H) X) : LiePlusClasses G X :=
  liePlusHom f (LiePlusClasses.pointClass H hH ((1 : G) : G ⧸ H) (unitCoset_mem_fixedSet H))

/-- **Exercise II(8.13), 7**, p. 160, for a compact Lie group `G` and a `G`-complex `X`: the group
`ω₀ᴳ(X⁺)` is free abelian on the elements `x(f) = f_* tr_H(1)`, where `f : G/H → X` runs through
those isomorphism classes of objects of `π₀(G, X)` for which `NH/H` is finite. -/
theorem exercise_II_8_13_7_lie (K : GCWComplex G (univ : Set X)) :
    ∃ b : Basis {c : ComponentClass G X // c.orbitType.HasFiniteWeylGroup} ℤ (LiePlusClasses G X),
      ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)) (f : EquivariantMap G (G ⧸ H) X)
        (hf : (ComponentClass.mk ⟨H, hH, .mk f⟩).orbitType.HasFiniteWeylGroup),
        b ⟨.mk ⟨H, hH, .mk f⟩, hf⟩ = transferElement_II_8_13_7_lie hH f := by
  have := K.t2Space
  have : T2Space X := (Homeomorph.Set.univ X).t2Space
  exact ⟨lieComponentBasis (K.hasOpenFixedComponents_lie hG.out), fun _ hH f _ ↦
    (lieComponentBasis_apply _ _).trans (ComponentClass.lieTransferElement_mk hH f)⟩

/-- Exercise II(8.13), 7, p. 160, in a more general form: `X` is a Hausdorff `G`-space such that the
path components of the fixed point sets `X^H` are open in `X^H`. -/
theorem exercise_II_8_13_7_spaces_lie [T2Space X]
    (hX : ∀ (H : Subgroup G) (y : fixedPoints H X), IsOpen (pathComponent y)) :
    ∃ b : Basis {c : ComponentClass G X // c.orbitType.HasFiniteWeylGroup} ℤ (LiePlusClasses G X),
      ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)) (f : EquivariantMap G (G ⧸ H) X)
        (hf : (ComponentClass.mk ⟨H, hH, .mk f⟩).orbitType.HasFiniteWeylGroup),
        b ⟨.mk ⟨H, hH, .mk f⟩, hf⟩ = transferElement_II_8_13_7_lie hH f :=
  ⟨lieComponentBasis hX, fun _ hH f _ ↦
    (lieComponentBasis_apply _ _).trans (ComponentClass.lieTransferElement_mk hH f)⟩

omit [ContinuousSMul G X] in
/-- **The elements** `x(f)` **with infinite Weyl group**: if `NH/H` is infinite, then `x(f) = 0` for
each `G`-map `f : G/H → X`. -/
theorem exercise_II_8_13_7_zero_lie {H : Subgroup G} (hH : IsClosed (H : Set G))
    [Infinite (NormalizerQuotient H)] (f : EquivariantMap G (G ⧸ H) X) :
    transferElement_II_8_13_7_lie hH f = 0 := by
  rw [transferElement_II_8_13_7_lie, LiePlusClasses.pointClass_eq_zero, map_zero]

omit [T2Space G] hG in
/-- For an infinite compact Lie group `G` and the `G`-complex `X = G`, which consists of one free
orbit, the group `ω₀ᴳ(X⁺)` is zero. The category `π₀(G, X)` has one isomorphism class of objects
`f : G/H → X`, with `H = 1`. -/
theorem exercise_II_8_13_7_free_lie [T2Space G] [Infinite G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (z : LiePlusClasses G G) : z = 0 :=
  LiePlusClasses.eq_zero_of_free hG (fun _ _ h ↦ mul_eq_right.1 h) z

end Exercise7

section Exercise8

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {H K : Subgroup G} (hH : IsClosed (H : Set G))

include hH in
/-- The isomorphism `ω₀ᴳ((G/H)⁺; (G/K)⁺) ≅ ω₀ᴴ((G/K)⁺)` of II(8.13), Exercise 8, for a closed
subgroup `H` of a compact Lie group `G`: restriction to `H` followed by the map induced by the
inclusion `S⁰ → (G/H)⁺` of the point `eH`. -/
theorem isomorphism_II_8_13_8_lie :
    ∃ φ : StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := G ⧸ H))
      (AddBasepoint.smul_base (G := G) (Z := G ⧸ K)) ≃+
        StableClassesOver (continuous H) (ZeroSphere.fix.{0} H)
          (resFix H (AddBasepoint.smul_base (G := G) (Z := G ⧸ K))),
      ∀ z, φ z = StableClassesOver.mapHom (unitCosetMap H) (.id H _)
        (StableClassesOver.resHomSubgroup H z : StableClassesOver (continuous H)
          (resFix H (AddBasepoint.smul_base (G := G) (Z := G ⧸ H)))
            (resFix H (AddBasepoint.smul_base (G := G) (Z := G ⧸ K)))) :=
  ⟨orbitSourceEquivLie hH _, orbitSourceEquivLie_apply hH _⟩

/-- **Exercise II(8.13), 8**, p. 160, for closed subgroups `H` and `K` of a compact Lie group `G`: a
`ℤ`-basis of the group `ω₀ᴳ((G/H)⁺; (G/K)⁺)` of stable `G`-maps `G/H → G/K`. It is indexed by the
isomorphism classes of those `H`-maps `f : H/L → G/K`, `L` a closed subgroup of `H`, for which
`N_H L/L` is finite; these classes correspond to the pairs of a subgroup `L` and a path component of
`(G/K)^L` up to conjugation by `H`. The member of the class of `f` corresponds to the element
`x(f) ∈ ω₀ᴴ((G/K)⁺)` of Exercise 7. -/
theorem exercise_II_8_13_8_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) :
    have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
    have : Fact (TopologicalGroup.IsFiniteDimRealLieGroup H) :=
      ⟨isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH⟩
    ∃ b : Basis {c : ComponentClass H (G ⧸ K) // c.orbitType.HasFiniteWeylGroup} ℤ
      (StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := G ⧸ H))
        (AddBasepoint.smul_base (G := G) (Z := G ⧸ K))),
      ∀ (L : Subgroup H) (hL : IsClosed (L : Set H)) (f : EquivariantMap H (H ⧸ L) (G ⧸ K))
        (hf : (ComponentClass.mk ⟨L, hL, .mk f⟩).orbitType.HasFiniteWeylGroup),
        orbitSourceEquivLie hH _ (b ⟨.mk ⟨L, hL, .mk f⟩, hf⟩) =
          transferElement_II_8_13_7_lie hL f := by
  intro _ _
  have : T2Space (G ⧸ K) := by
    have : IsClosed (K : Set G) := hK
    infer_instance
  exact ⟨orbitMapBasisLie hH ((hasOpenFixedComponents_quotient hG hK).subgroup H),
    fun L hL f hf ↦ (orbitSourceEquivLie_orbitMapBasisLie hH _ _).trans
      (ComponentClass.lieTransferElement_mk hL f)⟩

end Exercise8

/-! ### Finite groups -/

section Finite

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [DiscreteTopology G] [Finite G]

/-- For a finite group `G` the map `ζ_H` is the map `TopComb.stemSplitting`, which is the map
`TomDieck.zeta_II_8` of `TomDieck.ChapterII.Section8Splitting`. -/
theorem finite_II_8_lie [ChartedSpace M G] [LieGroup I ∞ G] {H : Subgroup G}
    (A : NormalizerTangent I H) (EW : Type) [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]
    (z : LiePlusClasses (NormalizerQuotient H) EW) :
    StableClassesOver.toStableClasses (continuous G) _ _ (zeta_II_8_lie A EW z) =
      stemSplitting H EW (StableClassesOver.discreteEquiv z) := by
  rw [zeta_II_8_lie_eq]
  exact toStableClasses_stemSplittingLie A EW z

/-- For a finite group `G` the elements `x(f)` of Exercise 7 are the elements `TopComb.pointClass`
of `TomDieck.ChapterII.Section8Splitting`. -/
theorem finite_II_8_13_7_lie [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (f : EquivariantMap G (G ⧸ H) X)
    (hx : f ((1 : G) : G ⧸ H) ∈ fixedSet H X) :
    StableClassesOver.discreteEquiv (transferElement_II_8_13_7_lie hH f) =
      pointClass.{0} H (f ((1 : G) : G ⧸ H)) hx := by
  rw [transferElement_II_8_13_7_lie, LiePlusClasses.liePlusHom_pointClass]
  exact LiePlusClasses.discreteEquiv_pointClass H hH _ hx

end Finite

end TomDieck
