module

public import TopComb.AdditiveInvariant.PointedClassesLie.AddedBasePoints

/-!
# Smash products of complexes of finite type for compact Lie groups

Let `G` be a compact Lie group and let `𝔄_G` be the class of finite-dimensional pointed
`G`-complexes `X` with finitely many orbit types and finitely generated homology groups
`H_n(X^H; ℤ)`. The smash product of two members of `𝔄_G`, formed in the category of delta-generated
spaces, has no given cell structure if `G` is not finite. It has the pointed `G`-homotopy type of a
member of `𝔄_G`. The proof writes `X` up to homotopy as the mapping cone of `{x₀}⁺ → X⁺`, and in the
same way `Y`; since `∧` commutes with mapping cones, the statement is reduced to
`A⁺ ∧ B⁺ = (A × B)⁺`.

* `PointedGSpace.IsFiniteTypeGComplex.isFiniteTypeGSpace_deltaSmash`: the theorem;
* `PointedGSpace.IsDeltaFiniteTypeGSpace`: the class of the delta-generated `G`-spaces of the
  pointed `G`-homotopy type of a member of `𝔄_G`;
* `PointedGSpace.isDeltaSmashClass_isDeltaFiniteTypeGSpace`: this class is closed under smash
  products;
* `ConeGroup.deltaFiniteTypeEquiv`: the two classes have the same universal additive invariant;
* `ConeGroup.finiteTypeCommRing`: the commutative ring `K(𝔄_G)`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

namespace TopComb

open PointedGSpace GHomologyTheory

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The diagonal action on the product is continuous, for a compact Lie group. -/
theorem DeltaProd.continuousSMul_of_lie [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [ContinuousSMul G X]
    [ContinuousSMul G Y] : ContinuousSMul G (DeltaProd X Y) := by
  have := hG.isTopologicalGroup
  have := hG.deltaGeneratedSpace
  exact ⟨DeltaProd.continuous_mk
    (_root_.continuous_fst.smul (DeltaProd.continuous_fst.comp _root_.continuous_snd))
    (_root_.continuous_fst.smul (DeltaProd.continuous_snd.comp _root_.continuous_snd))⟩

namespace PointedGSpace

/-- The action on a smash product is continuous, for a compact Lie group. -/
theorem continuousSMul_deltaSmash_of_lie [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (X Y : PointedGSpace.{0} G)
    [ContinuousSMul G X] [ContinuousSMul G Y] : ContinuousSMul G (deltaSmash X Y) := by
  have := hG.isTopologicalGroup
  have : ContinuousSMul G (DeltaProd X Y) := DeltaProd.continuousSMul_of_lie hG
  exact inferInstanceAs (ContinuousSMul G (Collapse (deltaWedge X Y)))

/-- Pointed `G`-complexes are delta-generated, for a compact Lie group `G`. -/
theorem IsFiniteTypeGComplex.deltaGeneratedSpace [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : PointedGSpace.{0} G}
    (hX : IsFiniteTypeGComplex X) : DeltaGeneratedSpace X := by
  have := hX.continuousSMul
  obtain ⟨K, -⟩ := hX.exists_complex
  have : DiscreteTopology ({X.pt} : Set X) := inferInstance
  have : DeltaGeneratedSpace ({X.pt} : Set X) := ⟨continuous_of_discreteTopology⟩
  exact K.deltaGeneratedSpace_univ hG

end PointedGSpace

omit [TopologicalSpace G] in
/-- An unpointed `G`-homotopy equivalence gives a pointed one after adding base points. -/
theorem GHomotopyEquivalent.homotopyEquivalent_addBasepoint {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] [MulAction G A] [MulAction G B] (h : GHomotopyEquivalent G A B) :
    HomotopyEquivalent (addBasepoint A : PointedGSpace.{0} G) (addBasepoint B) := by
  obtain ⟨f, g, ⟨F, hF, hF0, hF1⟩, F', hF', hF0', hF1'⟩ := h
  let f' : EquivariantMap G A B := ⟨f.1, f.2⟩
  let g' : EquivariantMap G B A := ⟨g.1, g.2⟩
  refine ⟨plusHom f', plusHom g', ?_, ?_⟩
  · rw [← plusHom_comp, ← plusHom_id]
    exact plusHom_homotopic ⟨⟨F, hF0, hF1⟩, fun t g x ↦ hF g t x⟩
  · rw [← plusHom_comp, ← plusHom_id]
    exact plusHom_homotopic ⟨⟨F', hF0', hF1'⟩, fun t g x ↦ hF' g t x⟩

variable [CompactSpace G]

/-- **Products of complexes of finite type**: for a compact Lie group `G`, the product of two
finite-dimensional `G`-complexes of finite type, in the category of delta-generated spaces, is
`G`-homotopy equivalent to such a complex. -/
theorem IsBoundedFiniteType.exists_gHomotopyEquivalent_deltaProd
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] [MulAction G A] [MulAction G B] (hA : IsBoundedFiniteType G A)
    (hB : IsBoundedFiniteType G B) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E), IsBoundedFiniteType G E ∧
      GHomotopyEquivalent G (DeltaProd A B) E := by
  have := hG.isTopologicalGroup
  have := hA.continuousSMul
  have := hB.continuousSMul
  have : ContinuousSMul G (DeltaProd A B) := DeltaProd.continuousSMul_of_lie hG
  obtain ⟨E, _, _, hE, he⟩ :=
    hA.toIsBoundedGComplex.exists_gHomotopyEquivalent_deltaProd hG hB.toIsBoundedGComplex
  have := hE.continuousSMul
  refine ⟨E, _, _, ⟨hE, fun H hH ↦ ?_⟩, he⟩
  obtain ⟨f, g, -, h⟩ := id he
  exact (isFinitelyGenerated_integralFixedPointHomology_iff H E).1
    (IsFinitelyGenerated.of_domination g f h
      ((isFinitelyGenerated_integralFixedPointHomology_iff H (DeltaProd A B)).2
        (finite_singH_fixedPoints_deltaProd H (hA.finite_homology H hH)
          (hB.finite_homology H hH))))

namespace PointedGSpace

omit [CompactSpace G] in
/-- The class of the spaces of the homotopy type of a member of `𝔄_G` is closed under homotopy
equivalences. -/
theorem IsFiniteTypeGSpace.congr {X Y : PointedGSpace.{0} G} [ContinuousSMul G X]
    (h : HomotopyEquivalent X Y) (hY : IsFiniteTypeGSpace Y) : IsFiniteTypeGSpace X := by
  obtain ⟨-, Z, hZ, e⟩ := hY
  exact ⟨inferInstance, Z, hZ, h.trans e⟩

/-- The product `A⁺ ∧ B⁺`. -/
theorem isFiniteTypeGSpace_deltaSmash_plus_plus
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] [MulAction G A] [MulAction G B] [DeltaGeneratedSpace A]
    (hA : IsBoundedFiniteType G A) (hB : IsBoundedFiniteType G B) :
    IsFiniteTypeGSpace (deltaSmash (addBasepoint A : PointedGSpace.{0} G) (addBasepoint B)) := by
  have := hG.isTopologicalGroup
  have := hA.continuousSMul
  have := hB.continuousSMul
  have : ContinuousSMul G (addBasepoint A : PointedGSpace.{0} G) := continuousSMul_sum
  have : ContinuousSMul G (addBasepoint B : PointedGSpace.{0} G) := continuousSMul_sum
  have := continuousSMul_deltaSmash_of_lie hG (addBasepoint A : PointedGSpace.{0} G)
    (addBasepoint B)
  obtain ⟨E, _, _, hE, he⟩ := hA.exists_gHomotopyEquivalent_deltaProd hG hB
  exact .congr ((HomotopyEquivalent.of_iso (deltaSmashPlusIso A B)).trans
    he.homotopyEquivalent_addBasepoint) hE.isFiniteTypeGSpace_addBasepoint

omit [CompactSpace G] in
/-- The base point of a member of `𝔄_G`, as a complex without base point. -/
theorem isBoundedFiniteType_basePoint (X : PointedGSpace.{0} G) [ContinuousSMul G X] :
    IsBoundedFiniteType G (basePointPair X).sub := by
  let P : PointedGSpace.{0} G := ⟨(basePointPair X).sub, ⟨X.pt, rfl⟩, fun g ↦
    Subtype.ext (X.smul_pt g)⟩
  have : Subsingleton P := ⟨fun x y ↦ Subtype.ext (x.2.trans y.2.symm)⟩
  exact (isFiniteTypeGComplex_of_subsingleton P).isBoundedFiniteType

/-- A smash product with a member of `𝔄_G`, which is up to homotopy the mapping cone of
`{y₀}⁺ → Y⁺`. -/
theorem IsFiniteTypeGComplex.deltaSmash_of_plus
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {S Y : PointedGSpace.{0} G}
    [ContinuousSMul G S] (hY : IsFiniteTypeGComplex Y)
    (h : ∀ {B : Type} [TopologicalSpace B] [MulAction G B] [DeltaGeneratedSpace B],
      IsBoundedFiniteType G B → IsFiniteTypeGSpace (deltaSmash S (addBasepoint B))) :
    IsFiniteTypeGSpace (deltaSmash S Y) := by
  have := hG.isTopologicalGroup
  have := hY.continuousSMul
  have := hY.deltaGeneratedSpace hG
  have := continuousSMul_deltaSmash_of_lie hG S Y
  let P := basePointPair Y
  have : Subsingleton P.sub := ⟨fun x y ↦ Subtype.ext (x.2.trans y.2.symm)⟩
  have : DeltaGeneratedSpace P.sub := ⟨continuous_of_discreteTopology⟩
  have : DeltaGeneratedSpace P.carrier := hY.deltaGeneratedSpace hG
  have h₁ : DeltaGeneratedSpace (addBasepoint P.sub : PointedGSpace.{0} G) :=
    inferInstanceAs (DeltaGeneratedSpace (P.sub ⊕ Unit))
  have h₂ : DeltaGeneratedSpace (addBasepoint P.carrier : PointedGSpace.{0} G) :=
    inferInstanceAs (DeltaGeneratedSpace (P.carrier ⊕ Unit))
  obtain ⟨K, -⟩ := hY.exists_complex
  refine .congr (((HomotopyEquivalent.refl S).deltaSmash
    (homotopyEquivalent_cone_basePointIncl Y K.isGCofibration)).trans
      (.of_iso (deltaSmashConeIso S P.plusIncl))) ?_
  exact isConeClass_isFiniteTypeGSpace.cone _ (h (isBoundedFiniteType_basePoint Y))
    (h hY.isBoundedFiniteType)

/-- **Smash products.** Let `G` be a compact Lie group. The smash product of two finite-dimensional
pointed `G`-complexes with finitely many orbit types and finitely generated homology groups
`H_n(X^H; ℤ)`, formed in the category of delta-generated spaces, has the pointed `G`-homotopy type
of such a complex. -/
theorem IsFiniteTypeGComplex.isFiniteTypeGSpace_deltaSmash
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X Y : PointedGSpace.{0} G}
    (hX : IsFiniteTypeGComplex X) (hY : IsFiniteTypeGComplex Y) :
    IsFiniteTypeGSpace (deltaSmash X Y) := by
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  refine hY.deltaSmash_of_plus hG fun {B} _ _ _ hB ↦ ?_
  have := hB.continuousSMul
  have : ContinuousSMul G (addBasepoint B : PointedGSpace.{0} G) := continuousSMul_sum
  have := continuousSMul_deltaSmash_of_lie hG X (addBasepoint B)
  refine .congr (.of_iso (deltaSmashComm X (addBasepoint B))) ?_
  exact hX.deltaSmash_of_plus hG fun {A} _ _ _ hA ↦
    isFiniteTypeGSpace_deltaSmash_plus_plus hG hB hA

/-- `S⁰` belongs to `𝔄_G`. -/
theorem isFiniteTypeGComplex_sphereZero_of_topologicalGroup (G : Type) [Group G]
    [TopologicalSpace G] : IsFiniteTypeGComplex (sphereZero.{0} G) where
  continuousSMul := ⟨continuous_snd⟩
  exists_complex := ⟨sphereZeroComplex G, 1, by simp [sphereZeroComplex]⟩
  finite_orbitTypes := by
    have : Finite (sphereZero.{0} G) := inferInstanceAs (Finite (PUnit.{1} ⊕ PUnit.{1}))
    exact (finite_range (orbitTypeOf G : sphereZero.{0} G → OrbitType G)).subset
      fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  finite_homology H _ n := by
    have : DiscreteTopology (sphereZero.{0} G) :=
      inferInstanceAs (DiscreteTopology (PUnit.{1} ⊕ PUnit.{1}))
    have : Finite (sphereZero.{0} G) := inferInstanceAs (Finite (PUnit.{1} ⊕ PUnit.{1}))
    exact finite_singH_of_finite _ n

/-! ### The class closed under homotopy equivalences -/

/-- The delta-generated pointed `G`-spaces of the pointed `G`-homotopy type of a member of
`𝔄_G`. -/
def IsDeltaFiniteTypeGSpace (X : PointedGSpace.{0} G) : Prop :=
  DeltaGeneratedSpace X ∧ IsFiniteTypeGSpace X

/-- The members of `𝔄_G` belong to the class. -/
theorem IsFiniteTypeGComplex.isDeltaFiniteTypeGSpace
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : PointedGSpace.{0} G}
    (hX : IsFiniteTypeGComplex X) : IsDeltaFiniteTypeGSpace X :=
  ⟨hX.deltaGeneratedSpace hG, hX.isFiniteTypeGSpace⟩

/-- **The class is closed under smash products**, for a compact Lie group `G`. -/
theorem isDeltaSmashClass_isDeltaFiniteTypeGSpace
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsDeltaSmashClass (IsDeltaFiniteTypeGSpace (G := G)) where
  deltaGenerated hX := hX.1
  sphereZero := (isFiniteTypeGComplex_sphereZero_of_topologicalGroup G).isDeltaFiniteTypeGSpace hG
  smash {X Y} hX hY := by
    obtain ⟨-, _, X', hX', e⟩ := hX
    obtain ⟨-, _, Y', hY', e'⟩ := hY
    have := continuousSMul_deltaSmash_of_lie hG X Y
    exact ⟨inferInstance, .congr (e.deltaSmash e') (hX'.isFiniteTypeGSpace_deltaSmash hG hY')⟩

end PointedGSpace

/-! ### The ring -/

namespace ConeGroup

/-- **The two classes have the same universal additive invariant.** -/
def deltaFiniteTypeEquiv (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ConeGroup (IsFiniteTypeGComplex (G := G)) ≃+
      ConeGroup (IsDeltaFiniteTypeGSpace (G := G)) :=
  homotopyTypeEquiv (fun _ h ↦ h.isDeltaFiniteTypeGSpace hG) fun _ h ↦ h.2.2

/-- The isomorphism maps `k(X)` to `k(X)`. -/
theorem deltaFiniteTypeEquiv_univ (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (X : ObjectProperty.FullSubcategory (IsFiniteTypeGComplex (G := G))) :
    deltaFiniteTypeEquiv hG ((univ _).k X) =
      (univ _).k ⟨X.obj, X.property.isDeltaFiniteTypeGSpace hG⟩ :=
  homotopyTypeEquiv_univ _ _ X

/-- A commutative ring structure carried along an isomorphism of abelian groups. The additive
structure is not changed. -/
@[instance_reducible]
def commRingOfAddEquiv {A B : Type*} [S : AddCommGroup A] [CommRing B] (e : A ≃+ B) :
    CommRing A :=
  { S with
    mul := fun a b ↦ e.symm (e a * e b)
    one := e.symm 1
    zero_mul := fun a ↦ by
      change e.symm (e 0 * e a) = 0
      rw [map_zero, zero_mul, map_zero]
    mul_zero := fun a ↦ by
      change e.symm (e a * e 0) = 0
      rw [map_zero, mul_zero, map_zero]
    left_distrib := fun a b c ↦ by
      change e.symm (e a * e (b + c)) = e.symm (e a * e b) + e.symm (e a * e c)
      rw [map_add, mul_add, map_add]
    right_distrib := fun a b c ↦ by
      change e.symm (e (a + b) * e c) = e.symm (e a * e c) + e.symm (e b * e c)
      rw [map_add, add_mul, map_add]
    mul_assoc := fun a b c ↦ by
      change e.symm (e (e.symm (e a * e b)) * e c) = e.symm (e a * e (e.symm (e b * e c)))
      rw [e.apply_symm_apply, e.apply_symm_apply, mul_assoc]
    one_mul := fun a ↦ by
      change e.symm (e (e.symm 1) * e a) = a
      rw [e.apply_symm_apply, one_mul, e.symm_apply_apply]
    mul_one := fun a ↦ by
      change e.symm (e a * e (e.symm 1)) = a
      rw [e.apply_symm_apply, mul_one, e.symm_apply_apply]
    mul_comm := fun a b ↦ congrArg e.symm (mul_comm (e a) (e b)) }

/-- **The commutative ring `K(𝔄_G)`** for a compact Lie group `G`, with the product
`k(X) k(Y) = k(Z)`, where `Z` is a member of `𝔄_G` of the pointed `G`-homotopy type of `X ∧ Y`. -/
@[instance_reducible]
def finiteTypeCommRing (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    CommRing (ConeGroup (IsFiniteTypeGComplex (G := G))) :=
  letI := deltaCommRing (isDeltaSmashClass_isDeltaFiniteTypeGSpace hG)
  commRingOfAddEquiv (deltaFiniteTypeEquiv hG)

/-- The unit of the ring `K(𝔄_G)` is `k(S⁰)`. -/
theorem finiteTypeCommRing_one (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (finiteTypeCommRing hG).one =
      (univ _).k ⟨_, isFiniteTypeGComplex_sphereZero_of_topologicalGroup G⟩ := by
  let R := deltaCommRing (isDeltaSmashClass_isDeltaFiniteTypeGSpace hG)
  refine (deltaFiniteTypeEquiv hG).symm_apply_eq.2 ?_
  rw [deltaFiniteTypeEquiv_univ]
  rfl

/-- **The product of the ring `K(𝔄_G)`**: `k(X) k(Y) = k(Z)` for every member `Z` of `𝔄_G` of the
pointed `G`-homotopy type of `X ∧ Y`. -/
theorem finiteTypeCommRing_mul (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (X Y Z : ObjectProperty.FullSubcategory (IsFiniteTypeGComplex (G := G)))
    (h : HomotopyEquivalent Z.obj (deltaSmash X.obj Y.obj)) :
    (finiteTypeCommRing hG).mul ((univ _).k X) ((univ _).k Y) = (univ _).k Z := by
  let hD := isDeltaSmashClass_isDeltaFiniteTypeGSpace hG
  let R := deltaCommRing hD
  refine (deltaFiniteTypeEquiv hG).symm_apply_eq.2 ?_
  rw [deltaFiniteTypeEquiv_univ, deltaFiniteTypeEquiv_univ, deltaFiniteTypeEquiv_univ]
  exact (univ_deltaMul_univ hD _ _).trans ((univ _).k_congr h.symm)

end ConeGroup

end TopComb
