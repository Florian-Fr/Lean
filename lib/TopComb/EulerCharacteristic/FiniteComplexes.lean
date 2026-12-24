module

public import TopComb.EulerCharacteristic.OrbitPowers
public import TopComb.AdditiveInvariant.GComplex.SmashRing
public import TopComb.AdditiveInvariant.Over.FiniteType
public import TopComb.AdditiveInvariant.Over.TrivialFactor

@[expose] public section

/-!
# Finite `G`-complexes in the group of compact `G`-ENRs

T. tom Dieck, *Transformation Groups*, Chapter IV, pp. 230–231. For a compact Lie group `G` every
finite `G`-complex is a compact `G`-ENR.

* `fixedOrbitEulerChar_eq_eulerChar`: for a finite `G`-complex `Y` the Euler characteristic of
  `Y^K/NK` in Čech cohomology is the one of the finite complex `Y^K/NK`.
* `EulerClassGroup.exists_finiteGComplex`: every element of `U'(G)` is the class of a finite
  `G`-complex.
* `EulerClassGroup.universalEquiv`: the isomorphism `ι : U'(G) ≅ U(G)` with `ι(u'(Y)) = u(Y⁺)` for
  finite `G`-complexes `Y`.
* `EulerClassGroup.of_prod_congr`: for a compact `G`-ENR `X` and finite `G`-complexes `Y`, `Y'` with
  `u'(Y) = u'(Y')` one has `u'(X × Y) = u'(X × Y')`.
* `EulerClassGroup.mulHom`: the biadditive multiplication of `U'(G)` with
  `u'(X) u'(Y) = u'(X × Y)` for finite `G`-complexes `X`, `Y`; it is commutative with unit
  `u'(G/G)`.
* `EulerClassGroup.universalEquiv_mul`: for a finite group `G`, `ι` is multiplicative.
-/

noncomputable section

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

namespace EulerClassGroup

/-- The class of a finite `G`-complex in `U'(G)`. -/
def ofComplex (Y : FiniteGComplex G) : EulerClassGroup G :=
  of (CompactGENR.ofFiniteGComplex hG.out Y)

/-- **Products with a compact `G`-ENR as an additive invariant**: for a compact `G`-ENR `X`, the
assignment `Y ↦ u'(X × Y)` is an additive invariant of finite `G`-complexes `Y`. -/
def prodInvariant (X : CompactGENR G) : FiniteAdditiveInvariant G (EulerClassGroup G) where
  toFun Y := of (X.prod hG.out (CompactGENR.ofFiniteGComplex hG.out Y))
  congr' f hf := ext_eulerHom fun _ hK =>
    (productEulerInvariant hG.out X.isGENR hK).congr' f hf
  union' hA hB := ext_eulerHom fun K hK => by
    rw [map_add, map_add]
    exact (productEulerInvariant hG.out X.isGENR hK).union' hA hB
  empty' Y hY := ext_eulerHom fun K hK => by
    rw [map_zero]
    exact (productEulerInvariant hG.out X.isGENR hK).empty' Y hY

/-- The one-point space, as a compact `G`-ENR. -/
def point : CompactGENR G :=
  CompactGENR.trivial hG.out PUnit.{u + 1} (isGENR_of_isPretransitive (G := PUnit.{u + 1})
    isFiniteDimRealLieGroup_punit).isENR

theorem of_point_prod (X : CompactGENR G) : of (point.prod hG.out X) = of X :=
  of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K (Homeomorph.punitProd X) fun _ _ => rfl

theorem of_prod_comm (X Y : CompactGENR G) :
    of (X.prod hG.out Y) = of (Y.prod hG.out X) :=
  of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K (Homeomorph.prodComm X Y) fun _ _ => rfl

/-- **The class of a finite `G`-complex as an additive invariant.** -/
theorem prodInvariant_point (Y : FiniteGComplex G) : prodInvariant point Y = ofComplex Y :=
  of_point_prod _

variable [IsTopologicalGroup G] [T2Space G] [FiniteFixedOrbits G]

/-- The homomorphism `U(G) → U'(G)` with `u(Y⁺) ↦ u'(X × Y)` for a compact `G`-ENR `X`. -/
def prodHom (X : CompactGENR G) : UniversalAdditiveGroup G →+ EulerClassGroup G :=
  UniversalAdditiveGroup.lift (prodInvariant X).pointed

omit [FiniteFixedOrbits G] in
@[simp] theorem prodHom_of_plus (X : CompactGENR G) (Y : FiniteGComplex G) :
    prodHom X (UniversalAdditiveGroup.of G Y.plus) =
      of (X.prod hG.out (CompactGENR.ofFiniteGComplex hG.out Y)) := by
  rw [prodHom, UniversalAdditiveGroup.lift_of, FiniteAdditiveInvariant.pointed_plus]
  rfl

omit [FiniteFixedOrbits G] in
theorem prodHom_point_orbitClass (o : ClosedOrbitType G) :
    prodHom point (UniversalAdditiveGroup.orbitClass o) = orbitClass o := by
  rw [UniversalAdditiveGroup.orbitClass, prodHom_of_plus, of_point_prod]
  rfl

variable (G) in
/-- **The isomorphism `ι : U'(G) ≅ U(G)`** (tom Dieck, Chapter IV, pp. 230–231) with
`ι(u'(G/H)) = u(G/H⁺)`. -/
def universalEquiv : EulerClassGroup G ≃+ UniversalAdditiveGroup G :=
  ((basis G).equiv (UniversalAdditiveGroup.basis G) (Equiv.refl _)).toAddEquiv

theorem universalEquiv_orbitClass (o : ClosedOrbitType G) :
    universalEquiv G (orbitClass o) = UniversalAdditiveGroup.orbitClass o := by
  rw [← basis_apply, ← UniversalAdditiveGroup.basis_apply]
  exact (basis G).equiv_apply o (UniversalAdditiveGroup.basis G) (Equiv.refl _)

theorem prodHom_point (x : UniversalAdditiveGroup G) :
    prodHom point x = (universalEquiv G).symm x := by
  have h : (prodHom point).toIntLinearMap =
      ((universalEquiv G).symm : UniversalAdditiveGroup G →+ EulerClassGroup G).toIntLinearMap := by
    refine (UniversalAdditiveGroup.basis G).ext fun o => ?_
    rw [UniversalAdditiveGroup.basis_apply]
    refine (prodHom_point_orbitClass o).trans ?_
    exact ((universalEquiv G).symm_apply_eq.2 (universalEquiv_orbitClass o).symm).symm
  exact LinearMap.congr_fun h x

/-- **`ι(u'(Y)) = u(Y⁺)`** for finite `G`-complexes `Y` (tom Dieck, Chapter IV, p. 230). -/
theorem universalEquiv_ofComplex (Y : FiniteGComplex G) :
    universalEquiv G (ofComplex Y) = UniversalAdditiveGroup.of G Y.plus := by
  rw [← (universalEquiv G).eq_symm_apply, ← prodHom_point, prodHom_of_plus, of_point_prod]
  rfl

/-- **Products with finite complexes** (part of tom Dieck IV(1.13)): for a compact `G`-ENR `X` and a
finite `G`-complex `Y`, the class `u'(X × Y)` depends only on `X` and the class `u'(Y)`. -/
theorem of_prod_congr (X : CompactGENR G) {Y Y' : FiniteGComplex G}
    (h : ofComplex Y = ofComplex Y') :
    of (X.prod hG.out (CompactGENR.ofFiniteGComplex hG.out Y)) =
      of (X.prod hG.out (CompactGENR.ofFiniteGComplex hG.out Y')) := by
  rw [← prodHom_of_plus, ← prodHom_of_plus, ← universalEquiv_ofComplex, h,
    universalEquiv_ofComplex]

omit [IsTopologicalGroup G] [T2Space G] [FiniteFixedOrbits G] in
/-- **Every element of `U'(G)` is the class of a finite `G`-complex.** -/
theorem exists_finiteGComplex (x : EulerClassGroup G) :
    ∃ Y : FiniteGComplex G, ofComplex Y = x := by
  have := hG.out.isTopologicalGroup
  have := hG.out.t2Space
  let S : AddSubgroup (EulerClassGroup G) :=
    { carrier := range ofComplex
      add_mem' := by
        rintro _ _ ⟨Y, rfl⟩ ⟨Z, rfl⟩
        exact ⟨Y.sum Z, of_eq_of_iff.2 fun K _ =>
          fixedOrbitEulerChar_congr K (Homeomorph.refl _) fun _ y => by cases y <;> rfl⟩
      zero_mem' := ⟨FiniteGComplex.emptyComplex G, ext_eulerHom fun K hK => by
        rw [map_zero]
        have : IsEmpty (CompactGENR.ofFiniteGComplex hG.out (FiniteGComplex.emptyComplex G)) :=
          inferInstanceAs (IsEmpty (FiniteGComplex.emptyComplex G).space)
        exact fixedOrbitEulerChar_of_isEmpty K⟩
      neg_mem' := by
        rintro _ ⟨Y, rfl⟩
        refine ⟨Y.prodTrivial negComplex, of_eq_of_iff.2 fun K _ => ?_⟩
        let _ : MulAction G negComplex.{u}.space :=
          { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
        exact fixedOrbitEulerChar_congr K (Y.prodTrivialHomeomorph negComplex) fun g y =>
          Y.prodTrivialHomeomorph_smul negComplex g y }
  have h : (Submodule.span ℤ (range (orbitClass : ClosedOrbitType G → EulerClassGroup G))) ≤
      AddSubgroup.toIntSubmodule S := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    exact ⟨FiniteGComplex.orbit o.1.out o.2, rfl⟩
  rw [span_orbitClass] at h
  exact h (Submodule.mem_top (x := x))

/-! ### The multiplication -/

/-- For a finite `G`-complex `X`, the homomorphism `u'(Y) ↦ u'(X × Y)`; as a function of `X` it is
an additive invariant. -/
def mulInvariant : FiniteAdditiveInvariant G (EulerClassGroup G →+ EulerClassGroup G) :=
  have key : ∀ (X Y : FiniteGComplex G),
      (prodHom (CompactGENR.ofFiniteGComplex hG.out X)).comp (universalEquiv G).toAddMonoidHom
        (ofComplex Y) = prodInvariant (CompactGENR.ofFiniteGComplex hG.out Y) X := fun X Y => by
    change prodHom _ (universalEquiv G (ofComplex Y)) = _
    rw [universalEquiv_ofComplex, prodHom_of_plus]
    exact of_prod_comm _ _
  { toFun := fun X =>
      (prodHom (CompactGENR.ofFiniteGComplex hG.out X)).comp (universalEquiv G).toAddMonoidHom
    congr' := fun f hf => AddMonoidHom.ext fun y => by
      obtain ⟨Y, rfl⟩ := exists_finiteGComplex y
      rw [key, key]
      exact (prodInvariant (CompactGENR.ofFiniteGComplex hG.out Y)).congr' f hf
    union' := fun hA hB => AddMonoidHom.ext fun y => by
      obtain ⟨Y, rfl⟩ := exists_finiteGComplex y
      rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, key, key, key, key]
      exact (prodInvariant (CompactGENR.ofFiniteGComplex hG.out Y)).union' hA hB
    empty' := fun X hX => AddMonoidHom.ext fun y => by
      obtain ⟨Y, rfl⟩ := exists_finiteGComplex y
      rw [key]
      exact (prodInvariant (CompactGENR.ofFiniteGComplex hG.out Y)).empty' X hX }

variable (G) in
/-- **The multiplication of `U'(G)`** (part of tom Dieck IV(1.13)): the biadditive map with
`u'(X) u'(Y) = u'(X × Y)` for finite `G`-complexes `X`, `Y`. -/
def mulHom : EulerClassGroup G →+ EulerClassGroup G →+ EulerClassGroup G :=
  (UniversalAdditiveGroup.lift (mulInvariant (G := G)).pointed).comp
    (universalEquiv G).toAddMonoidHom

/-- `u'(X) u'(Y) = u'(X × Y)` for finite `G`-complexes `X`, `Y`. -/
theorem mulHom_ofComplex (X Y : FiniteGComplex G) : mulHom G (ofComplex X) (ofComplex Y) =
    of ((CompactGENR.ofFiniteGComplex hG.out X).prod hG.out
      (CompactGENR.ofFiniteGComplex hG.out Y)) := by
  change UniversalAdditiveGroup.lift (mulInvariant (G := G)).pointed
    (universalEquiv G (ofComplex X)) (ofComplex Y) = _
  rw [universalEquiv_ofComplex, UniversalAdditiveGroup.lift_of,
    FiniteAdditiveInvariant.pointed_plus]
  change prodHom _ (universalEquiv G (ofComplex Y)) = _
  rw [universalEquiv_ofComplex, prodHom_of_plus]

/-- The multiplication of `U'(G)` is determined by its values on finite `G`-complexes. -/
theorem eq_mulHom (μ : EulerClassGroup G →+ EulerClassGroup G →+ EulerClassGroup G)
    (h : ∀ X Y : FiniteGComplex G, μ (ofComplex X) (ofComplex Y) =
      of ((CompactGENR.ofFiniteGComplex hG.out X).prod hG.out
        (CompactGENR.ofFiniteGComplex hG.out Y))) : μ = mulHom G := by
  refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => ?_
  obtain ⟨X, rfl⟩ := exists_finiteGComplex x
  obtain ⟨Y, rfl⟩ := exists_finiteGComplex y
  rw [h, mulHom_ofComplex]

/-- The multiplication of `U'(G)` is commutative. -/
theorem mulHom_comm (x y : EulerClassGroup G) : mulHom G x y = mulHom G y x := by
  obtain ⟨X, rfl⟩ := exists_finiteGComplex x
  obtain ⟨Y, rfl⟩ := exists_finiteGComplex y
  rw [mulHom_ofComplex, mulHom_ofComplex, of_prod_comm]

/-- The class of the one-point space is a unit for the multiplication of `U'(G)`. -/
theorem point_mulHom (y : EulerClassGroup G) : mulHom G (of point) y = y := by
  obtain ⟨Y, rfl⟩ := exists_finiteGComplex y
  have h : of (point (G := G)) = ofComplex (FiniteGComplex.orbit (⊤ : Subgroup G) isClosed_univ) :=
    of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K
      { toFun := fun _ => ((1 : G) : G ⧸ (⊤ : Subgroup G))
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => QuotientGroup.subsingleton_quotient_top.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
      fun _ _ => QuotientGroup.subsingleton_quotient_top.elim _ _
  rw [h, mulHom_ofComplex]
  let _ : Unique (FiniteGComplex.orbit (⊤ : Subgroup G) isClosed_univ).space :=
    { default := ((1 : G) : G ⧸ (⊤ : Subgroup G))
      uniq := fun _ => QuotientGroup.subsingleton_quotient_top.elim _ _ }
  exact of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K
    (Homeomorph.uniqueProd (FiniteGComplex.orbit (⊤ : Subgroup G) isClosed_univ).space Y.space)
    fun _ _ => rfl

/-! ### Comparison with the Euler characteristic of finite complexes -/

/-- `ι` is compatible with the homomorphisms `χ(X^K/NK)`. -/
theorem orbitEulerHom_universalEquiv {K : Subgroup G} (hK : IsClosed (K : Set G))
    (x : EulerClassGroup G) :
    orbitEulerHom hK (universalEquiv G x) = eulerHom hK x := by
  have h : ((orbitEulerHom hK).comp (universalEquiv G).toAddMonoidHom).toIntLinearMap =
      (eulerHom hK).toIntLinearMap := by
    refine (basis G).ext fun o => ?_
    rw [basis_apply]
    change orbitEulerHom hK (universalEquiv G (orbitClass o)) = eulerHom hK (orbitClass o)
    rw [universalEquiv_orbitClass, UniversalAdditiveGroup.orbitEulerHom_orbitClass,
      eulerHom_orbitClass]
  exact LinearMap.congr_fun h x

/-- **Čech and cellular Euler characteristics**: for a finite `G`-complex `Y` and a closed subgroup
`K`, the number `χ(Y^K/NK)` defined by Čech cohomology is the Euler characteristic of the finite CW
complex `Y^K/NK`. -/
theorem _root_.TopComb.FiniteGComplex.fixedOrbitEulerChar_eq_eulerChar (Y : FiniteGComplex G)
    {K : Subgroup G} (hK : IsClosed (K : Set G))
    [TauCeti.FiniteCWType (FixedOrbitSpace K Y.space)] :
    fixedOrbitEulerChar K Y.space = TauCeti.eulerChar (FixedOrbitSpace K Y.space) := by
  have h := orbitEulerHom_universalEquiv hK (ofComplex Y)
  rw [universalEquiv_ofComplex, orbitEulerHom_of,
    PointedFiniteGComplex.orbitEuler_eq_cellSum, FiniteGComplex.cellSum_plus] at h
  rw [Y.eulerChar_fixedOrbitSpace hK]
  exact h.symm

end EulerClassGroup

/-! ### Finite groups -/

namespace EulerClassGroup

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **`ι` is multiplicative** (tom Dieck IV(1.13) for finite groups): for a finite group `G`, the
isomorphism `ι : U'(G) ≅ U(G)` carries the product induced by the cartesian product to the product
induced by the smash product. -/
theorem universalEquiv_mulHom (x y : EulerClassGroup G) :
    universalEquiv G (mulHom G x y) = universalEquiv G x * universalEquiv G y := by
  obtain ⟨X, rfl⟩ := exists_finiteGComplex x
  obtain ⟨Y, rfl⟩ := exists_finiteGComplex y
  have h : mulHom G (ofComplex X) (ofComplex Y) = ofComplex (X.prod Y) := mulHom_ofComplex X Y
  rw [h, universalEquiv_ofComplex, universalEquiv_ofComplex, universalEquiv_ofComplex]
  refine (UniversalAdditiveGroup.burnsideEquiv G).injective ?_
  rw [UniversalAdditiveGroup.burnsideEquiv_mul, UniversalAdditiveGroup.burnsideEquiv_of,
    UniversalAdditiveGroup.burnsideEquiv_of, UniversalAdditiveGroup.burnsideEquiv_of,
    FiniteGComplex.cellSum_plus, FiniteGComplex.cellSum_plus, FiniteGComplex.cellSum_plus,
    FiniteGComplex.cellSum_prod]

end EulerClassGroup

end TopComb
