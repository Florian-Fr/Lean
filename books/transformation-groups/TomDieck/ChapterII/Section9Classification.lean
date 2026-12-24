module

public import TopComb.Mackey.CoefficientSystems.CohomologyClassification

/-!
# Chapter II, Section 9: ordinary theories and their coefficient systems

T. tom Dieck, *Transformation Groups*, II §9, p. 161: an ordinary equivariant homology theory is
determined on the finite `G`-complexes by its coefficient system, and dually for cohomology. The
conventions are those of `TomDieck.ChapterII.Section9Bredon` and
`TomDieck.ChapterII.Section9Uniqueness`. In addition:

* `G` is a finite group with the discrete topology.
* `OrbitSets G` is the category of the transitive finite `G`-sets; it is equivalent to the orbit
  category with the objects `G/H`, and `homogeneousOrbit H` is `G/H`. The coefficient system of `E`
  is the functor `S ↦ E_0(S)`, or `S ↦ E^0(S)`, on it.
* `CoefficientHom N E` are the natural transformations `N(S) → E_0(S)`, and `CoefficientCohom E M`
  the natural transformations `E^0(S) → M(S)`.
* `IsFiniteRelComplex P` says that the pair `P` is isomorphic to a finite relative `G`-complex.
* `TransformationOn E E' p` are the transformations of theories on the pairs with the property `p`:
  homomorphisms in all degrees, natural for all `G`-maps of such pairs and compatible with the
  connecting homomorphisms.
* In cohomology the theories are additive (`IsAdditive`): the cohomology of a topological sum is the
  product of the cohomology groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopComb TopComb.GSpacePair

namespace TomDieck

universe u w w'

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

section Homology

open EquivariantHomologyTheory

variable {E : EquivariantHomologyTheory.{u, w} G} {E' : EquivariantHomologyTheory.{u, w'} G}
  (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)

/-- **The transformation of a homomorphism of coefficient systems** (p. 161): every natural
transformation `E_0(G/H) → E'_0(G/H)` of the coefficient systems of two ordinary equivariant
homology theories induces a transformation `E → E'` of homology theories on the finite relative
`G`-complexes. -/
def transformation_II_9_homology (f : CoefficientHom E.coefficientSystem E') :
    TransformationOn E E' IsFiniteRelComplex :=
  f.classify hE hE'

/-- The transformation is the given homomorphism on the homogeneous spaces, and it is an isomorphism
on all finite relative `G`-complexes if the homomorphism of coefficient systems is one (p. 161). -/
theorem theorem_II_9_homology (f : CoefficientHom E.coefficientSystem E') :
    (∀ (S : OrbitSets G) (hS : IsFiniteRelComplex (discrete S.obj.V))
      (m : (E.h 0).obj (discrete S.obj.V)),
        (transformation_II_9_homology hE hE' f).app 0 (discrete S.obj.V) hS m = f.app S m) ∧
    ((∀ H : Subgroup G, Function.Bijective (f.app (homogeneousOrbit H))) →
      ∀ (q : ℤ) (P : GSpacePair G) (hP : IsFiniteRelComplex P),
        Function.Bijective ((transformation_II_9_homology hE hE' f).app q P hP)) :=
  ⟨fun S hS m => f.classify_discrete hE hE' S hS m,
    fun hf q _ hP => f.bijective_classify hE hE' hf q hP⟩

include hE hE' in
/-- **An ordinary equivariant homology theory is determined by its coefficient system** (p. 161):
if the coefficient systems of `E` and `E'` are isomorphic, there are isomorphisms
`E_q(X, A) ≅ E'_q(X, A)` for all finite relative `G`-complexes which form a transformation of
homology theories and are the given isomorphism on the homogeneous spaces. -/
theorem theorem_II_9_homology_determined (f : CoefficientHom E.coefficientSystem E')
    (hf : ∀ H : Subgroup G, Function.Bijective (f.app (homogeneousOrbit H))) :
    ∃ φ : TransformationOn E E' IsFiniteRelComplex,
      (∀ (H : Subgroup G) (hS : IsFiniteRelComplex (discrete (homogeneousOrbit H).obj.V))
        (m : (E.h 0).obj (discrete (homogeneousOrbit H).obj.V)),
          φ.app 0 (discrete (homogeneousOrbit H).obj.V) hS m = f.app (homogeneousOrbit H) m) ∧
      ∀ (q : ℤ) (P : GSpacePair G) (hP : IsFiniteRelComplex P),
        Function.Bijective (φ.app q P hP) :=
  ⟨transformation_II_9_homology hE hE' f,
    fun H => (theorem_II_9_homology hE hE' f).1 (homogeneousOrbit H),
    (theorem_II_9_homology hE hE' f).2 hf⟩

include hE hE' in
/-- **Uniqueness** (p. 161): two transformations of ordinary equivariant homology theories on the
pairs of `G`-spaces which agree on the coefficient systems agree on all finite relative
`G`-complexes. -/
theorem theorem_II_9_homology_unique (φ φ' : Transformation E E')
    (h : ∀ (H : Subgroup G) x, φ.app 0 (discrete (G ⧸ H)) x = φ'.app 0 (discrete (G ⧸ H)) x)
    (q : ℤ) (P : GSpacePair G) (hP : IsFiniteRelComplex P) (x : (E.h q).obj P) :
    φ.app q P x = φ'.app q P x :=
  Transformation.eq_of_finite hE hE' φ φ' h hP q x

omit [TopologicalSpace G] [DiscreteTopology G] in
include hE in
/-- **Every covariant coefficient system belongs to an ordinary homology theory** (p. 161): the
homology with coefficients in `N` is an ordinary equivariant homology theory with the groups
`N(S) ≅ H_0(S; N)`, and every homomorphism from `N` to the coefficient system of an ordinary theory
`E` is induced by a transformation `H_*(-; N) → E` on all pairs of `G`-spaces. -/
theorem theorem_II_9_homology_exists (N : OrbitSets G ⥤ ModuleCat.{w'} ℤ) :
    (CoefficientSystem.homologyTheory N).IsOrdinary ∧
    (∀ S, Function.Bijective (CoefficientHom.unit N S)) ∧
    ∀ f : CoefficientHom N E, ∃ φ : Transformation (CoefficientSystem.homologyTheory N) E,
      ∀ (S : OrbitSets G) (m : N.obj S),
        φ.app 0 (discrete S.obj.V) (CoefficientHom.unit N S m) = f.app S m :=
  ⟨CoefficientSystem.isOrdinary_homologyTheory N, CoefficientHom.bijective_unit,
    fun f => ⟨f.transformation hE, f.transformation_unit hE⟩⟩

end Homology

section Cohomology

open EquivariantCohomologyTheory
open EquivariantHomologyTheory (homogeneousOrbit IsFiniteRelComplex)

variable {E : EquivariantCohomologyTheory.{u, w} G}
  {E' : EquivariantCohomologyTheory.{u, max u w'} G}
  (hE : E.IsOrdinary) (hA : E.IsAdditive) (hE' : E'.IsOrdinary) (hA' : E'.IsAdditive)

/-- **The transformation of a homomorphism of coefficient systems, for cohomology** (p. 161), for
additive ordinary theories on the finite relative `G`-complexes. -/
def transformation_II_9_cohomology (f : CoefficientCohom E E'.coefficientSystem) :
    TransformationOn E E' IsFiniteRelComplex :=
  CoefficientCohom.classify.{u, w, w'} hE hA hE' hA' f

/-- The transformation is the given homomorphism on the homogeneous spaces, and it is an isomorphism
on all finite relative `G`-complexes if the homomorphism of coefficient systems is one (p. 161). -/
theorem theorem_II_9_cohomology (f : CoefficientCohom E E'.coefficientSystem) :
    (∀ (S : OrbitSets G) (hS : IsFiniteRelComplex (discrete S.obj.V))
      (x : (E.h 0).obj (op (discrete S.obj.V))),
        (transformation_II_9_cohomology.{u, w, w'} hE hA hE' hA' f).app 0 (discrete S.obj.V) hS x =
          f.app S x) ∧
    ((∀ H : Subgroup G, Function.Bijective (f.app (homogeneousOrbit H))) →
      ∀ (q : ℤ) (P : GSpacePair G) (hP : IsFiniteRelComplex P), Function.Bijective
        ((transformation_II_9_cohomology.{u, w, w'} hE hA hE' hA' f).app q P hP)) :=
  ⟨fun S hS x => CoefficientCohom.classify_discrete.{u, w, w'} hE hA hE' hA' f S hS x,
    fun hf q _ hP => CoefficientCohom.bijective_classify.{u, w, w'} hE hA hE' hA' f hf q hP⟩

include hE hA hE' hA' in
/-- **An additive ordinary equivariant cohomology theory is determined by its coefficient system**
(p. 161): if the coefficient systems of `E` and `E'` are isomorphic, there are isomorphisms
`E^q(X, A) ≅ E'^q(X, A)` for all finite relative `G`-complexes which form a transformation of
cohomology theories and are the given isomorphism on the homogeneous spaces. -/
theorem theorem_II_9_cohomology_determined (f : CoefficientCohom E E'.coefficientSystem)
    (hf : ∀ H : Subgroup G, Function.Bijective (f.app (homogeneousOrbit H))) :
    ∃ φ : TransformationOn E E' IsFiniteRelComplex,
      (∀ (H : Subgroup G) (hS : IsFiniteRelComplex (discrete (homogeneousOrbit H).obj.V))
        (x : (E.h 0).obj (op (discrete (homogeneousOrbit H).obj.V))),
          φ.app 0 (discrete (homogeneousOrbit H).obj.V) hS x = f.app (homogeneousOrbit H) x) ∧
      ∀ (q : ℤ) (P : GSpacePair G) (hP : IsFiniteRelComplex P),
        Function.Bijective (φ.app q P hP) :=
  ⟨transformation_II_9_cohomology.{u, w, w'} hE hA hE' hA' f,
    fun H => (theorem_II_9_cohomology.{u, w, w'} hE hA hE' hA' f).1 (homogeneousOrbit H),
    (theorem_II_9_cohomology.{u, w, w'} hE hA hE' hA' f).2 hf⟩

include hE hA hE' hA' in
/-- **Uniqueness, for cohomology** (p. 161): two transformations of additive ordinary equivariant
cohomology theories on the pairs of `G`-spaces which agree on the coefficient systems agree on all
finite relative `G`-complexes. -/
theorem theorem_II_9_cohomology_unique (φ φ' : Transformation E E')
    (h : ∀ (H : Subgroup G) x, φ.app 0 (discrete (G ⧸ H)) x = φ'.app 0 (discrete (G ⧸ H)) x)
    (q : ℤ) (P : GSpacePair G) (hP : IsFiniteRelComplex P) (x : (E.h q).obj (op P)) :
    φ.app q P x = φ'.app q P x :=
  Transformation.eq_of_finite.{u, w, w'} hE hA hE' hA' φ φ' h hP q x

omit [TopologicalSpace G] [DiscreteTopology G] in
include hE hA in
/-- **Every contravariant coefficient system belongs to an ordinary cohomology theory** (p. 161):
the cohomology with coefficients in `M` is an ordinary equivariant cohomology theory with the groups
`M(S) ≅ H^0(S; M)`, and every homomorphism from the coefficient system of an additive ordinary
theory `E` to `M` is induced by a transformation `E → H^*(-; M)` on all pairs of `G`-spaces. -/
theorem theorem_II_9_cohomology_exists (M : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{max u w'} ℤ) :
    (CoefficientSystem.cohomologyTheory.{u, w'} M).IsOrdinary ∧
    (∀ S, Function.Bijective (CoefficientCohom.unit.{u, w'} M S)) ∧
    ∀ f : CoefficientCohom E M,
      ∃ φ : Transformation E (CoefficientSystem.cohomologyTheory.{u, w'} M),
        ∀ (S : OrbitSets G) (x : (E.h 0).obj (op (discrete S.obj.V))),
          φ.app 0 (discrete S.obj.V) x = CoefficientCohom.unit.{u, w'} M S (f.app S x) :=
  ⟨CoefficientSystem.isOrdinary_cohomologyTheory M, CoefficientCohom.bijective_unit,
    fun f => ⟨f.transformation hE hA, f.transformation_eq_unit hE hA⟩⟩

end Cohomology

end TomDieck
