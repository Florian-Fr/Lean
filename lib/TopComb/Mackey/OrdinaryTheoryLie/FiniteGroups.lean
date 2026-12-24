module

public import TopComb.Mackey.OrdinaryTheoryLie.Classification

/-!
# The classification of ordinary homology theories for finite groups

For a finite group `G` with the discrete topology the equivariant homology theories on pairs of
`G`-spaces (`EquivariantHomologyTheory G`) and the finite relative `G`-complexes are compared with
the corresponding notions for topological groups.

* `isFiniteRelComplex_underlying_iff`: a pair is a finite relative `G`-complex in the one sense if
  and only if it is one in the other sense;
* `EquivariantHomologyTheory.isOrdinary_toGHomologyTheory`: the theory for the topological group is
  ordinary if the given theory is ordinary;
* `EquivariantHomologyTheory.TransformationOn.toGHomologyTheory`: transformations on the finite
  relative `G`-complexes give transformations of the theories for the topological group;
* `CoefficientHom.eq_toGHomologyTheory_classify`: the transformation which the theorem for
  topological groups assigns to a homomorphism of coefficient systems is `CoefficientHom.classify`;
* `EquivariantHomologyTheory.existsUnique_transformationOn`: the extension is unique among the
  transformations which are defined on the finite relative `G`-complexes only.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### Pairs -/

section Pairs

/-- The functor from pairs of `G`-spaces for the topological group `G` to pairs of `G`-spaces for
the group `G` without topology. -/
abbrev underlyingPair (P : GTopPair G) : GSpacePair G := (PairPullback.underlying G).F.obj P

/-- The map of underlying pairs of a map of pairs. -/
abbrev underlyingMap {P Q : GTopPair G} (f : P ⟶ Q) : underlyingPair P ⟶ underlyingPair Q :=
  (PairPullback.underlying G).F.map f

variable [DiscreteTopology G]

/-- For a discrete group `G` every pair of `G`-spaces is the underlying pair of a pair for the
topological group `G`. -/
def GSpacePair.toGTopPair (P : GSpacePair G) : GTopPair G where
  carrier := P.carrier
  continuousAction := ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  sub := ⟨P.sub, fun g _ hx => P.smul_mem g hx⟩

/-- For a discrete group `G` the maps of the underlying pairs are maps of pairs. -/
def GSpacePair.toGTopPairMap {P Q : GSpacePair G} (f : P ⟶ Q) : P.toGTopPair ⟶ Q.toGTopPair where
  toMap := ⟨f.toMap, fun g x => f.map_smul g x⟩
  mapsTo _ hx := f.mapsTo hx

theorem GSpacePair.underlyingPair_toGTopPair (P : GSpacePair G) :
    underlyingPair P.toGTopPair = P := rfl

theorem GSpacePair.underlyingMap_toGTopPairMap {P Q : GSpacePair G} (f : P ⟶ Q) :
    underlyingMap (toGTopPairMap f) = f := rfl

/-- The underlying pair of the homogeneous space `G/H` is `G/H` with the discrete topology. -/
def underlyingOrbitIso [IsTopologicalGroup G] (H : Subgroup G) :
    (GSpacePair.discrete (G ⧸ H) : GSpacePair G) ≅ underlyingPair (GTopPair.ofSpace (G ⧸ H)) :=
  haveI : DiscreteTopology (GSpacePair.discrete (G ⧸ H) : GSpacePair G).carrier := ⟨rfl⟩
  haveI : DiscreteTopology (underlyingPair (GTopPair.ofSpace (G ⧸ H) : GTopPair G)).carrier :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  GSpacePair.isoOfDiscrete (Equiv.refl (G ⧸ H)) (fun _ _ => rfl) fun _ => Iff.rfl

end Pairs

namespace EquivariantHomologyTheory

theorem IsFiniteRelComplex.of_iso {P Q : GSpacePair G} (e : P ≅ Q) (hP : IsFiniteRelComplex P) :
    IsFiniteRelComplex Q :=
  let ⟨X, i₁, i₂, i₃, C, D, K, hK, ⟨e'⟩⟩ := hP
  ⟨X, i₁, i₂, i₃, C, D, K, hK, ⟨e' ≪≫ e⟩⟩

/-- **The finite relative `G`-complexes** in the sense of pairs of spaces with an action of the
finite group `G` are those in the sense of topological groups. -/
theorem isFiniteRelComplex_underlying_iff {P : GTopPair G} :
    IsFiniteRelComplex (underlyingPair P) ↔ P.IsComplexPair False := by
  constructor
  · rintro ⟨X, _, _, _, C, D, K, hK, ⟨e⟩⟩
    let S : SubMulAction G X := ⟨C, fun g _ hx => K.smul_mem g hx⟩
    let K' : RelGCWComplex.{u, u} G (S : Set X) D := K
    let Q : GTopPair G := ⟨S, ⟨(↑) ⁻¹' D, fun g x hx => K.smul_mem_base g hx⟩⟩
    have hQ : Q.IsComplexPair False :=
      ⟨K'.toSubtype, (K'.isFiniteOr_of_finite hK).toSubtype⟩
    let i : Q ≅ P :=
      { hom := ⟨⟨e.hom.toMap, fun g x => e.hom.map_smul g x⟩, fun _ hx => e.hom.mapsTo hx⟩
        inv := ⟨⟨e.inv.toMap, fun g x => e.inv.map_smul g x⟩, fun _ hx => e.inv.mapsTo hx⟩
        hom_inv_id := GTopPair.hom_ext fun x =>
          congrArg (fun f : K.spacePair ⟶ K.spacePair => f.toMap x) e.hom_inv_id
        inv_hom_id := GTopPair.hom_ext fun x =>
          congrArg (fun f : underlyingPair P ⟶ underlyingPair P => f.toMap x) e.inv_hom_id }
    exact hQ.of_iso i
  · rintro ⟨K, hK⟩
    refine ⟨P.carrier, inferInstance, inferInstance, inferInstance, univ, P.sub, K,
      hK.finite_cells.resolve_left id, ⟨?_⟩⟩
    exact
      { hom := ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl, fun h => h⟩
        inv := ⟨⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl, fun h => h⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }

variable {E E' : EquivariantHomologyTheory.{u, v} G}

/-- The homology theory for the discrete topological group `G` is ordinary if the given theory is
ordinary. -/
theorem isOrdinary_toGHomologyTheory [DiscreteTopology G] [IsTopologicalGroup G]
    (hE : E.IsOrdinary) : E.toGHomologyTheory.IsOrdinary := fun q H _ hq => by
  have := hE q H hq
  exact (E.bijective_push_iso q (underlyingOrbitIso H)).surjective.subsingleton

/-! ### Transformations -/

/-- A transformation on the finite relative `G`-complexes gives a transformation of the theories for
the topological group `G`. -/
def TransformationOn.toGHomologyTheory
    (t : TransformationOn E E' IsFiniteRelComplex) :
    GHomologyTheory.TransformationOn E.toGHomologyTheory E'.toGHomologyTheory
      (GTopPair.IsComplexPair False) where
  app q P hP := t.app q (underlyingPair P) (isFiniteRelComplex_underlying_iff.2 hP)
  naturality q _ _ f hP hQ x := t.naturality q (isFiniteRelComplex_underlying_iff.2 hP)
    (isFiniteRelComplex_underlying_iff.2 hQ) (underlyingMap f) x
  app_d q P hP hA x := by
    have hA' := isFiniteRelComplex_underlying_iff.2 hA
    have hA'' := IsFiniteRelComplex.of_iso ((PairPullback.underlying G).subIso P) hA'
    refine (t.naturality q hA'' hA' ((PairPullback.underlying G).subIso P).inv _).trans ?_
    exact congrArg (E'.push q _) (t.app_δ q _ (isFiniteRelComplex_underlying_iff.2 hP) hA'' x)

theorem TransformationOn.toGHomologyTheory_injective [DiscreteTopology G] :
    Injective (TransformationOn.toGHomologyTheory (E := E) (E' := E')) := fun t t' h => by
  have h1 : t.app = t'.app := funext fun q => funext fun P => funext fun hP =>
    congrArg (fun s : GHomologyTheory.TransformationOn E.toGHomologyTheory E'.toGHomologyTheory
      (GTopPair.IsComplexPair False) => s.app q P.toGTopPair
        (isFiniteRelComplex_underlying_iff.1 (show IsFiniteRelComplex P from hP))) h
  cases t
  cases t'
  cases h1
  rfl

variable [Finite G] [DiscreteTopology G] [IsTopologicalGroup G] (hE : E.IsOrdinary)
  (hE' : E'.IsOrdinary)

include hE hE'

/-- **Uniqueness of transformations on the finite relative `G`-complexes** for a finite group: two
transformations of ordinary theories which agree on the homogeneous spaces in degree `0` are
equal. -/
theorem TransformationOn.eq_of_discrete {t t' : TransformationOn E E' IsFiniteRelComplex}
    (h : ∀ (H : Subgroup G) x, t.app 0 (GSpacePair.discrete (G ⧸ H)) (isFiniteRelComplex_discrete H)
      x = t'.app 0 (GSpacePair.discrete (G ⧸ H)) (isFiniteRelComplex_discrete H) x) : t = t' := by
  refine toGHomologyTheory_injective ?_
  refine GHomologyTheory.TransformationOn.eq_of_orbit GTopPair.isCellularClass_isComplexPair
    (isOrdinary_toGHomologyTheory hE) (isOrdinary_toGHomologyTheory hE') False.elim False.elim
    fun H x => ?_
  obtain ⟨x, rfl⟩ := (E.bijective_push_iso 0 (underlyingOrbitIso H.sub)).2 x
  have hH := isFiniteRelComplex_underlying_iff.2
    (GTopPair.isCellularClass_isComplexPair.orbit (a := False) H)
  exact (t.naturality 0 (isFiniteRelComplex_discrete H.sub) hH (underlyingOrbitIso H.sub).hom
    x).trans ((congrArg (E'.push 0 _) (h H.sub x)).trans (t'.naturality 0
      (isFiniteRelComplex_discrete H.sub) hH (underlyingOrbitIso H.sub).hom x).symm)

/-- **Ordinary homology theories for a finite group are determined by their coefficients**: every
homomorphism of the coefficient systems extends uniquely to a transformation on the finite relative
`G`-complexes. -/
theorem existsUnique_transformationOn (f : CoefficientHom E.coefficientSystem E') :
    ∃! t : TransformationOn E E' IsFiniteRelComplex, ∀ (S : OrbitSets G)
      (hP : IsFiniteRelComplex (GSpacePair.discrete S.obj.V)) (m : E.coefficientSystem.obj S),
        t.app 0 (GSpacePair.discrete S.obj.V) hP m = f.app S m :=
  ⟨f.classify hE hE', f.classify_discrete hE hE', fun _ ht =>
    TransformationOn.eq_of_discrete hE hE' fun H x =>
      (ht (homogeneousOrbit H) (isFiniteRelComplex_discrete H) x).trans
        (f.classify_discrete hE hE' (homogeneousOrbit H) (isFiniteRelComplex_discrete H) x).symm⟩

/-- **Comparison of the two constructions.** Let `s` be a transformation of the theories for the
topological group `G`, for instance the one given by
`GHomologyTheory.existsUnique_transformationOn`. If it extends the homomorphism `f` of coefficient
systems, it is the transformation `CoefficientHom.classify` which is constructed with chain
complexes. -/
theorem _root_.TopComb.CoefficientHom.eq_toGHomologyTheory_classify
    (f : CoefficientHom E.coefficientSystem E') (s : GHomologyTheory.TransformationOn
      E.toGHomologyTheory E'.toGHomologyTheory (GTopPair.IsComplexPair False))
    (hs : ∀ (H : Subgroup G) (hH : (GTopPair.ofSpace (G ⧸ H)).IsComplexPair False)
      (x : (E.h 0).obj (GSpacePair.discrete (G ⧸ H))),
      s.app 0 _ hH (E.push 0 (underlyingOrbitIso H).hom x) =
        E'.push 0 (underlyingOrbitIso H).hom (f.app (homogeneousOrbit H) x)) :
    s = (f.classify hE hE').toGHomologyTheory := by
  refine GHomologyTheory.TransformationOn.eq_of_orbit GTopPair.isCellularClass_isComplexPair
    (isOrdinary_toGHomologyTheory hE) (isOrdinary_toGHomologyTheory hE') False.elim False.elim
    fun H x => ?_
  obtain ⟨x, rfl⟩ := (E.bijective_push_iso 0 (underlyingOrbitIso H.sub)).2 x
  have hH := isFiniteRelComplex_underlying_iff.2
    (GTopPair.isCellularClass_isComplexPair.orbit (a := False) H)
  refine (hs H.sub _ x).trans ?_
  refine Eq.trans ?_ ((f.classify hE hE').naturality 0 (isFiniteRelComplex_discrete H.sub) hH
    (underlyingOrbitIso H.sub).hom x).symm
  exact congrArg (E'.push 0 _)
    (f.classify_discrete hE hE' (homogeneousOrbit H.sub) (isFiniteRelComplex_discrete H.sub) x).symm

end EquivariantHomologyTheory

end TopComb
