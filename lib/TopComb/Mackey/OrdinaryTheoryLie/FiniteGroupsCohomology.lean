module

public import TopComb.Mackey.CoefficientSystems.CohomologyClassification
public import TopComb.Mackey.OrdinaryTheoryLie.CohomologyClassification
public import TopComb.Mackey.OrdinaryTheoryLie.FiniteGroups

/-!
# The classification of ordinary cohomology theories for finite groups

* `EquivariantCohomologyTheory.pullback`: a functor from pairs of `G`-spaces to pairs of
  `G'`-spaces (`PairPullback G G'`) pulls cohomology theories back;
  `EquivariantCohomologyTheory.toGCohomologyTheory` is the case of the underlying pairs;
* `EquivariantCohomologyTheory.existsUnique_transformationOn`: for a finite group `G` every
  homomorphism of the coefficient systems of two ordinary cohomology theories extends uniquely to a
  transformation on the finite relative `G`-complexes. The theories are not assumed to be additive;
* `CoefficientCohom.eq_classify`: for additive theories this transformation is
  `CoefficientCohom.classify`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Function

namespace TopComb

universe u v

/-! ### Pulling back cohomology theories -/

namespace EquivariantCohomologyTheory

section Pullback

variable {G : Type u} [Group G] [TopologicalSpace G] {G' : Type u} [Group G']
  (E : EquivariantCohomologyTheory.{u, v} G')

theorem bijective_pull_iso (q : ℤ) {P Q : GSpacePair G'} (e : P ≅ Q) :
    Bijective (E.pull q e.hom) :=
  bijective_iff_has_inverse.2 ⟨E.pull q e.inv, E.pull_inv_hom q e, E.pull_hom_inv q e⟩

/-- **The cohomology theory for `G` which is pulled back** from a cohomology theory for `G'` along a
functor of pairs. -/
def pullback (Φ : PairPullback G G') : GCohomologyTheory.{u, v} G where
  h q := Φ.F.op ⋙ E.h q ⋙ forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}
  δ q :=
    { app := fun P => AddCommGrpCat.ofHom
        ((E.cobd q (Φ.F.obj P.unop)).comp (E.pull q (Φ.subIso P.unop).inv))
      naturality := fun P Q f => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
        refine Eq.trans ?_ (E.cobd_pull q (Φ.F.map f.unop) _)
        refine congrArg (E.cobd q _) ((E.pull_pull q _ _ x).trans (Eq.trans ?_
          (E.pull_pull q _ _ x).symm))
        exact congrArg (fun r => E.pull q r x) (Φ.sub_naturality f.unop).symm }
  exact_pair q P := by
    refine exact_of_ladder_of_bijective (f := E.cobd q (Φ.F.obj P))
      (g := E.fromPair (q + 1) (Φ.F.obj P)) (E.pull q (Φ.subIso P).hom) id
      (E.pull (q + 1) (Φ.spaceIso P).hom) (fun x => ?_) (fun x => ?_)
      (E.bijective_pull_iso q (Φ.subIso P)).2 bijective_id
      (E.bijective_pull_iso _ (Φ.spaceIso P)).1 (E.ex_pair q _)
    · exact congrArg (E.cobd q _) (E.pull_inv_hom q (Φ.subIso P) x)
    · refine Eq.trans ?_ (E.pull_pull _ _ _ x).symm
      exact congrArg (fun r => E.pull (q + 1) r x)
        ((Iso.inv_comp_eq _).1 (Φ.proj_comp P))
  exact_space q P := by
    refine exact_of_ladder_of_bijective (f := E.fromPair q (Φ.F.obj P))
      (g := E.pull q ((GSpacePair.subToSpace G').app (Φ.F.obj P))) id
      (E.pull q (Φ.spaceIso P).hom) (E.pull q (Φ.subIso P).hom) (fun x => ?_) (fun x => ?_)
      surjective_id (E.bijective_pull_iso q (Φ.spaceIso P))
      (E.bijective_pull_iso _ (Φ.subIso P)).1 (E.ex_space q _)
    · refine Eq.trans ?_ (E.pull_pull _ _ _ x).symm
      exact congrArg (fun r => E.pull q r x) ((Iso.inv_comp_eq _).1 (Φ.proj_comp P))
    · refine (E.pull_pull q _ _ x).trans (Eq.trans ?_ (E.pull_pull q _ _ x).symm)
      refine congrArg (fun r => E.pull q r x) ?_
      rw [← Iso.inv_comp_eq, ← Category.assoc]
      exact (congrArg (· ≫ (Φ.spaceIso P).hom) (Φ.incl_comp P)).trans (by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact_sub q P := by
    refine exact_of_ladder_of_bijective
      (f := E.pull q ((GSpacePair.subToSpace G').app (Φ.F.obj P))) (g := E.cobd q (Φ.F.obj P))
      (E.pull q (Φ.spaceIso P).hom) (E.pull q (Φ.subIso P).hom) (AddMonoidHom.id _)
      (fun x => ?_) (fun x => ?_) (E.bijective_pull_iso q (Φ.spaceIso P)).2
      (E.bijective_pull_iso q (Φ.subIso P)) injective_id (E.ex_sub q _)
    · refine (E.pull_pull q _ _ x).trans (Eq.trans ?_ (E.pull_pull q _ _ x).symm)
      refine congrArg (fun r => E.pull q r x) ?_
      rw [← Iso.inv_comp_eq, ← Category.assoc]
      exact (congrArg (· ≫ (Φ.spaceIso P).hom) (Φ.incl_comp P)).trans (by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    · exact congrArg (E.cobd q _) (E.pull_inv_hom q (Φ.subIso P) x)
  homotopy q _ _ _ _ H :=
    congrArg (forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}).map (E.homotopy q (Φ.homotopy H))
  excision q P S hS := by
    obtain ⟨A, hA, e, hcl, he⟩ := Φ.excision P S hS
    change Bijective (E.pull q (Φ.F.map (GTopPair.withinToPair S P.sub)))
    have h1 : ⇑(E.pull q (Φ.F.map (GTopPair.withinToPair S P.sub))) =
        E.pull q e.hom ∘ E.pull q ((Φ.F.obj P).exciseIncl A hA) := by
      rw [he]
      exact funext fun x => (E.pull_pull q _ _ x).symm
    rw [h1]
    exact (E.bijective_pull_iso q e).comp (E.excision q _ A hA hcl)

end Pullback

/-- **An equivariant cohomology theory for the group `G` without topology gives one for the
topological group `G`**: it is evaluated on the underlying pairs. -/
def toGCohomologyTheory {G : Type u} [Group G] [TopologicalSpace G]
    (E : EquivariantCohomologyTheory.{u, v} G) : GCohomologyTheory.{u, v} G :=
  E.pullback (PairPullback.underlying G)

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {E E' : EquivariantCohomologyTheory.{u, v} G}

open EquivariantHomologyTheory (IsFiniteRelComplex isFiniteRelComplex_underlying_iff
  isFiniteRelComplex_discrete homogeneousOrbit orbitDiscrete)

/-- The cohomology theory for the discrete topological group `G` is ordinary if the given theory is
ordinary. -/
theorem isOrdinary_toGCohomologyTheory [IsTopologicalGroup G]
    (hE : E.IsOrdinary) : E.toGCohomologyTheory.IsOrdinary := fun q H _ hq => by
  have := hE q H hq
  exact (E.bijective_pull_iso q (underlyingOrbitIso H)).injective.subsingleton

/-! ### Transformations -/

/-- A transformation on the finite relative `G`-complexes gives a transformation of the theories for
the topological group `G`. -/
def TransformationOn.toGCohomologyTheory (t : TransformationOn E E' IsFiniteRelComplex) :
    GCohomologyTheory.TransformationOn E.toGCohomologyTheory E'.toGCohomologyTheory
      (GTopPair.IsComplexPair False) where
  app q P hP := t.app q (underlyingPair P) (isFiniteRelComplex_underlying_iff.2 hP)
  naturality q _ _ f hP hQ x := t.naturality q (isFiniteRelComplex_underlying_iff.2 hP)
    (isFiniteRelComplex_underlying_iff.2 hQ) (underlyingMap f) x
  app_d q P hP hA x := by
    have hA' := isFiniteRelComplex_underlying_iff.2 hA
    have hA'' := EquivariantHomologyTheory.IsFiniteRelComplex.of_iso
      ((PairPullback.underlying G).subIso P) hA'
    refine (t.app_δ q _ (isFiniteRelComplex_underlying_iff.2 hP) hA'' _).trans ?_
    exact congrArg (E'.cobd q _)
      (t.naturality q hA'' hA' ((PairPullback.underlying G).subIso P).inv x)

/-- A transformation of the theories for the topological group `G` on the finite relative
`G`-complexes gives a transformation of the given theories. -/
def _root_.TopComb.GCohomologyTheory.TransformationOn.toEquivariant
    (t : GCohomologyTheory.TransformationOn E.toGCohomologyTheory E'.toGCohomologyTheory
      (GTopPair.IsComplexPair False)) : TransformationOn E E' IsFiniteRelComplex where
  app q P hP := t.app q P.toGTopPair (isFiniteRelComplex_underlying_iff.1 hP)
  naturality q _ _ hP hQ f x := t.naturality q (GSpacePair.toGTopPairMap f)
    (isFiniteRelComplex_underlying_iff.1 hP) (isFiniteRelComplex_underlying_iff.1 hQ) x
  app_δ q P hP hA x := by
    let i := (PairPullback.underlying G).subIso P.toGTopPair
    let j : GTopPair.ofSpace P.toGTopPair.sub ⟶ ((GSpacePair.absSub G).obj P).toGTopPair :=
      ⟨⟨i.hom.toMap, fun g x => i.hom.map_smul g x⟩, fun _ hx => i.hom.mapsTo hx⟩
    have hA' : (GTopPair.ofSpace P.toGTopPair.sub).IsComplexPair False :=
      isFiniteRelComplex_underlying_iff.1
        (EquivariantHomologyTheory.IsFiniteRelComplex.of_iso i.symm hA)
    have h1 := t.app_d q P.toGTopPair (isFiniteRelComplex_underlying_iff.1 hP) hA'
      (E.pull q i.hom x)
    have h2 := t.naturality q j hA' (isFiniteRelComplex_underlying_iff.1 hA) x
    have h3 : E.cobd q P (E.pull q i.inv (E.pull q i.hom x)) = E.cobd q P x :=
      congrArg (E.cobd q P) (E.pull_inv_hom q i x)
    refine (congrArg (t.app (q + 1) P.toGTopPair _) h3).symm.trans (h1.trans ?_)
    refine (congrArg (E'.toGCohomologyTheory.d q P.toGTopPair) h2).trans ?_
    exact congrArg (E'.cobd q P) (E'.pull_inv_hom q i _)

theorem TransformationOn.toEquivariant_toGCohomologyTheory
    (t : TransformationOn E E' IsFiniteRelComplex) : t.toGCohomologyTheory.toEquivariant = t := rfl

variable [Finite G] [IsTopologicalGroup G] (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)

include hE hE'

/-- **Uniqueness of transformations on the finite relative `G`-complexes** for a finite group: two
transformations of ordinary cohomology theories which agree on the homogeneous spaces in degree `0`
are equal. The theories are not assumed to be additive. -/
theorem TransformationOn.eq_of_discrete {t t' : TransformationOn E E' IsFiniteRelComplex}
    (h : ∀ (H : Subgroup G) x, t.app 0 (GSpacePair.discrete (G ⧸ H)) (isFiniteRelComplex_discrete H)
      x = t'.app 0 (GSpacePair.discrete (G ⧸ H)) (isFiniteRelComplex_discrete H) x) : t = t' := by
  refine congrArg GCohomologyTheory.TransformationOn.toEquivariant
    (?_ : t.toGCohomologyTheory = t'.toGCohomologyTheory)
  refine GCohomologyTheory.TransformationOn.eq_of_orbit GTopPair.isCellularClass_isComplexPair
    (isOrdinary_toGCohomologyTheory hE) (isOrdinary_toGCohomologyTheory hE') fun H x => ?_
  have hH := isFiniteRelComplex_underlying_iff.2
    (GTopPair.isCellularClass_isComplexPair.orbit (a := False) H)
  refine (E'.bijective_pull_iso 0 (underlyingOrbitIso H.sub)).1 ?_
  exact (t.naturality 0 (isFiniteRelComplex_discrete H.sub) hH _ x).symm.trans
    ((h H.sub _).trans (t'.naturality 0 (isFiniteRelComplex_discrete H.sub) hH _ x))

omit [IsTopologicalGroup G] hE hE' in
/-- The morphism of transitive `G`-sets of a `G`-map between homogeneous spaces. -/
def orbitSetHom {H K : Subgroup G} (f : G ⧸ H →[G] G ⧸ K) :
    homogeneousOrbit H ⟶ homogeneousOrbit K :=
  ⟨FinGSet.homOf (X := (homogeneousOrbit H).obj) (Y := (homogeneousOrbit K).obj) f⟩

omit hE hE' in
/-- The homomorphism of the coefficient systems of the theories for the topological group `G` given
by a homomorphism of coefficient systems on the transitive `G`-sets. -/
def _root_.TopComb.CoefficientCohom.toCoefficients (f : CoefficientCohom E E'.coefficientSystem) :
    E.toGCohomologyTheory.coefficients ⟶ E'.toGCohomologyTheory.coefficients where
  app H := AddCommGrpCat.ofHom ((E'.pull 0 (underlyingOrbitIso H.unop.sub).inv).comp
    ((f.app (homogeneousOrbit H.unop.sub)).comp (E.pull 0 (underlyingOrbitIso H.unop.sub).hom)))
  naturality K H g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    let g' := orbitSetHom ⟨OrbitCat.toMap g.unop, (OrbitCat.toMap g.unop).map_smul⟩
    have h1 := f.naturality g' (E.pull 0 (underlyingOrbitIso K.unop.sub).hom x)
    have h2 : E.pull 0 (underlyingOrbitIso H.unop.sub).hom
        (E.pull 0 (underlyingMap (GTopPair.ofMap (OrbitCat.toMap g.unop))) x) =
        E.pull 0 (GSpacePair.discreteMap (BurnsideCat.toHom g'.hom))
          (E.pull 0 (underlyingOrbitIso K.unop.sub).hom x) :=
      (E.pull_pull ..).trans (E.pull_pull 0 (GSpacePair.discreteMap (BurnsideCat.toHom g'.hom))
        (underlyingOrbitIso K.unop.sub).hom x).symm
    refine (congrArg (fun y => E'.pull 0 (underlyingOrbitIso H.unop.sub).inv
      (f.app (homogeneousOrbit H.unop.sub) y)) h2).trans ?_
    refine (congrArg (E'.pull 0 (underlyingOrbitIso H.unop.sub).inv) h1).trans ?_
    exact (E'.pull_pull 0 (underlyingOrbitIso H.unop.sub).inv
      (GSpacePair.discreteMap (BurnsideCat.toHom g'.hom)) _).trans (E'.pull_pull 0
        (underlyingMap (GTopPair.ofMap (OrbitCat.toMap g.unop)))
        (underlyingOrbitIso K.unop.sub).inv _).symm

/-- **Ordinary cohomology theories for a finite group are determined by their coefficients**: every
homomorphism of the coefficient systems extends uniquely to a transformation on the finite relative
`G`-complexes. The theories are not assumed to be additive. -/
theorem existsUnique_transformationOn (f : CoefficientCohom E E'.coefficientSystem) :
    ∃! t : TransformationOn E E' IsFiniteRelComplex, ∀ (S : OrbitSets G)
      (hP : IsFiniteRelComplex (GSpacePair.discrete S.obj.V))
      (x : (E.h 0).obj (op (GSpacePair.discrete S.obj.V))),
        t.app 0 (GSpacePair.discrete S.obj.V) hP x = f.app S x := by
  obtain ⟨t, ht, -⟩ := GCohomologyTheory.existsUnique_transformationOn
    GTopPair.isCellularClass_isComplexPair (isOrdinary_toGCohomologyTheory hE)
    (isOrdinary_toGCohomologyTheory hE') f.toCoefficients
  have h1 : ∀ (H : Subgroup G) (x : (E.h 0).obj (op (GSpacePair.discrete (G ⧸ H)))),
      t.toEquivariant.app 0 (GSpacePair.discrete (G ⧸ H)) (isFiniteRelComplex_discrete H) x =
        f.app (homogeneousOrbit H) x := fun H x => by
    let K : OrbitCat G := ⟨H, isClosed_discrete _⟩
    obtain ⟨x, rfl⟩ := (E.bijective_pull_iso 0 (underlyingOrbitIso H)).2 x
    have hH := isFiniteRelComplex_underlying_iff.2
      (GTopPair.isCellularClass_isComplexPair.orbit (a := False) K)
    refine (t.toEquivariant.naturality 0 (isFiniteRelComplex_discrete H) hH
      (underlyingOrbitIso H).hom x).trans ?_
    exact (congrArg (E'.pull 0 (underlyingOrbitIso H).hom) (ht K x)).trans
      (E'.pull_hom_inv 0 (underlyingOrbitIso H) _)
  refine ⟨t.toEquivariant, fun S hP x => ?_, fun t' ht' => ?_⟩
  · let H := MulAction.stabilizer G (FinGSet.orbitBase S)
    let e := orbitDiscrete S
    let e' : homogeneousOrbit H ⟶ S :=
      ⟨FinGSet.homOf (X := (homogeneousOrbit H).obj) (Y := S.obj)
        ⟨e.hom.toMap, fun g x => e.hom.map_smul g x⟩⟩
    refine (E'.bijective_pull_iso 0 e).1 ?_
    refine (t.toEquivariant.naturality 0 (isFiniteRelComplex_discrete H) hP e.hom x).symm.trans ?_
    exact (h1 H _).trans (f.naturality e' x)
  · exact TransformationOn.eq_of_discrete hE hE' fun H x =>
      (ht' (homogeneousOrbit H) (isFiniteRelComplex_discrete H) x).trans (h1 H x).symm

omit hE hE' [IsTopologicalGroup G] in
/-- **Comparison of the two constructions.** For additive theories a transformation on the finite
relative `G`-complexes which extends the homomorphism `f` of coefficient systems is the
transformation `CoefficientCohom.classify` which is constructed with cochain complexes. -/
theorem _root_.TopComb.CoefficientCohom.eq_classify
    {E E' : EquivariantCohomologyTheory.{u, max u v} G} (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)
    (hA : E.IsAdditive) (hA' : E'.IsAdditive) (f : CoefficientCohom E E'.coefficientSystem)
    (t : TransformationOn E E' IsFiniteRelComplex)
    (ht : ∀ (S : OrbitSets G) (hP : IsFiniteRelComplex (GSpacePair.discrete S.obj.V))
      (x : (E.h 0).obj (op (GSpacePair.discrete S.obj.V))),
        t.app 0 (GSpacePair.discrete S.obj.V) hP x = f.app S x) :
    t = CoefficientCohom.classify.{u, max u v, v} hE hA hE' hA' f := by
  have : IsTopologicalGroup G := {}
  exact (existsUnique_transformationOn hE hE' f).unique ht
    (CoefficientCohom.classify_discrete.{u, max u v, v} hE hA hE' hA' f)

end EquivariantCohomologyTheory

end TopComb
