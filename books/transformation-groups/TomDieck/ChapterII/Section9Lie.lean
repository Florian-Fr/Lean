module

public import TopComb.Mackey.OrdinaryTheoryLie.FiniteGroupsCohomology

/-!
# Chapter II, Section 9: ordinary theories and their coefficient systems for topological groups

T. tom Dieck, *Transformation Groups*, II §9, p. 161: an ordinary equivariant homology theory is
determined on the finite `G`-complexes by its coefficient system, and dually for cohomology. Here
`G` is an arbitrary topological group, in particular a compact Lie group. The case of finite groups
is in `TomDieck.ChapterII.Section9Classification`; it is compared with the present statements in
`theorem_II_9_homology_finite` and `theorem_II_9_cohomology_finite`.

* `GTopPair G` is the category of the pairs `(X, A)` of `G`-spaces, where the action map
  `G × X → X` is continuous. `GHomologyTheory G` and `GCohomologyTheory G` are the equivariant
  homology and cohomology theories on it (exact sequence of a pair, homotopy invariance, excision).
  They are not assumed to be additive.
* `IsOrdinary` is the dimension axiom `h_q(G/H) = 0`, `h^q(G/H) = 0` for `q ≠ 0` and all closed
  subgroups `H` of `G`.
* `OrbitCat G` is the orbit category with the objects `G/H` for closed subgroups `H` and the
  `G`-maps between them. The coefficient system `h.coefficients` is the covariant functor
  `G/H ↦ h_0(G/H)` on it, and `E.coefficients` the contravariant functor `G/H ↦ E^0(G/H)`.
* `P.IsSubcomplexPair False` says that `P = (X, A)` is a finite `G`-complex `X` with a subcomplex
  `A`, and `P.IsComplexPair False` that `P` is a finite relative `G`-complex, where `A` is any
  `G`-space. The parameter `True` in place of `False` allows any number of cells in finitely many
  dimensions.
* `TransformationOn h k C` are the natural transformations of theories on the pairs in the class
  `C`: homomorphisms in all degrees, natural for all `G`-maps of such pairs and compatible with the
  connecting homomorphisms. `hC.orbit H` states that `(G/H, ∅)` is in `C`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopComb TopComb.GTopPair

namespace TomDieck

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Homology -/

section Homology

open GHomologyTheory

variable {h k : GHomologyTheory.{v} G} (hh : h.IsOrdinary) (hk : k.IsOrdinary)

include hh hk

/-- **Homomorphisms of coefficient systems extend uniquely** (p. 161) for a topological group `G`:
every homomorphism `φ` of the coefficient systems of two ordinary equivariant homology theories is
the restriction to the homogeneous spaces of exactly one natural transformation `h → k` of homology
theories on the finite `G`-complexes with a subcomplex. -/
theorem theorem_II_9_homology_lie (φ : h.coefficients ⟶ k.coefficients) :
    ∃! t : TransformationOn h k (IsSubcomplexPair False),
      ∀ (H : OrbitCat G) (x : (h.h 0).obj (ofSpace (G ⧸ H.sub))),
        t.app 0 _ (isCellularClass_isSubcomplexPair.orbit H) x = coefficientMap φ H x :=
  existsUnique_transformationOn isCellularClass_isSubcomplexPair φ hh hk False.elim False.elim

/-- **An ordinary equivariant homology theory is determined by its coefficient system** (p. 161) for
a topological group `G`: an isomorphism `φ` of the coefficient systems of `h` and `k` extends
uniquely to an isomorphism `h ≅ k` of homology theories on the finite `G`-complexes with a
subcomplex, that is, to a pair of transformations inverse to each other. -/
theorem theorem_II_9_homology_determined_lie (φ : h.coefficients ≅ k.coefficients) :
    ∃! t : TransformationOn h k (IsSubcomplexPair False) ×
        TransformationOn k h (IsSubcomplexPair False),
      (∀ (H : OrbitCat G) x, t.1.app 0 _ (isCellularClass_isSubcomplexPair.orbit H) x =
        coefficientMap φ.hom H x) ∧
      (∀ q P hP x, t.2.app q P hP (t.1.app q P hP x) = x) ∧
        ∀ q P hP x, t.1.app q P hP (t.2.app q P hP x) = x :=
  existsUnique_equiv isCellularClass_isSubcomplexPair hh hk False.elim False.elim φ

/-- **Uniqueness** (p. 161) for a topological group `G`: two transformations of ordinary equivariant
homology theories on the finite `G`-complexes with a subcomplex are equal if they agree on
`h_0(G/H)` for all closed subgroups `H`. -/
theorem theorem_II_9_homology_unique_lie
    {t t' : TransformationOn h k (IsSubcomplexPair False)}
    (ht : ∀ (H : OrbitCat G) (x : (h.h 0).obj (ofSpace (G ⧸ H.sub))),
      t.app 0 _ (isCellularClass_isSubcomplexPair.orbit H) x =
        t'.app 0 _ (isCellularClass_isSubcomplexPair.orbit H) x) : t = t' :=
  TransformationOn.eq_of_orbit isCellularClass_isSubcomplexPair hh hk False.elim False.elim ht

/-- The statement for the finite relative `G`-complexes `(X, A)`, where `A` is any `G`-space: every
homomorphism of the coefficient systems extends uniquely, and the extension is an isomorphism on all
these pairs if the homomorphism is an isomorphism. -/
theorem theorem_II_9_homology_relative_lie (φ : h.coefficients ⟶ k.coefficients) :
    ∃! t : TransformationOn h k (IsComplexPair False),
      (∀ (H : OrbitCat G) (x : (h.h 0).obj (ofSpace (G ⧸ H.sub))),
        t.app 0 _ (isCellularClass_isComplexPair.orbit H) x = coefficientMap φ H x) ∧
      ((∀ H, Function.Bijective (coefficientMap φ H)) →
        ∀ q P hP, Function.Bijective (t.app q P hP)) := by
  obtain ⟨t, ht, hu⟩ := existsUnique_transformationOn isCellularClass_isComplexPair φ hh hk
    False.elim False.elim
  refine ⟨t, ⟨ht, fun hφ => t.bijective_of_orbit isCellularClass_isComplexPair hh hk False.elim
    False.elim fun H => ?_⟩, fun t' h' => hu t' h'.1⟩
  exact (funext (ht H) : ⇑(t.app 0 _ (isCellularClass_isComplexPair.orbit H)) = _) ▸ hφ H

/-- **Additive theories on the `G`-complexes of finite dimension.** If the two ordinary theories are
additive, every homomorphism of the coefficient systems extends uniquely to a transformation on the
finite-dimensional `G`-complexes with a subcomplex, which may have infinitely many cells. -/
theorem theorem_II_9_homology_additive_lie (ha : h.IsAdditive) (ha' : k.IsAdditive)
    (φ : h.coefficients ⟶ k.coefficients) :
    ∃! t : TransformationOn h k (IsSubcomplexPair True),
      ∀ (H : OrbitCat G) (x : (h.h 0).obj (ofSpace (G ⧸ H.sub))),
        t.app 0 _ (isCellularClass_isSubcomplexPair.orbit H) x = coefficientMap φ H x :=
  existsUnique_transformationOn isCellularClass_isSubcomplexPair φ hh hk (fun _ => ha)
    fun _ => ha'

end Homology

/-! ### Cohomology -/

section Cohomology

open GCohomologyTheory

variable {E F : GCohomologyTheory.{u, v} G} (hE : E.IsOrdinary) (hF : F.IsOrdinary)

include hE hF

/-- **Homomorphisms of coefficient systems extend uniquely, for cohomology** (p. 161) and a
topological group `G`: every homomorphism `φ` of the coefficient systems of two ordinary equivariant
cohomology theories is the restriction to the homogeneous spaces of exactly one natural
transformation `E → F` of cohomology theories on the finite `G`-complexes with a subcomplex. -/
theorem theorem_II_9_cohomology_lie (φ : E.coefficients ⟶ F.coefficients) :
    ∃! t : TransformationOn E F (IsSubcomplexPair False),
      ∀ (H : OrbitCat G) (x : (E.h 0).obj (op (ofSpace (G ⧸ H.sub)))),
        t.app 0 _ (isCellularClass_isSubcomplexPair.orbit H) x = coefficientMap φ H x :=
  existsUnique_transformationOn isCellularClass_isSubcomplexPair hE hF φ

/-- **An ordinary equivariant cohomology theory is determined by its coefficient system** (p. 161)
for a topological group `G`: an isomorphism of the coefficient systems of `E` and `F` extends
uniquely to an isomorphism `E ≅ F` of cohomology theories on the finite `G`-complexes with a
subcomplex. -/
theorem theorem_II_9_cohomology_determined_lie (φ : E.coefficients ≅ F.coefficients) :
    ∃! t : TransformationOn E F (IsSubcomplexPair False) ×
        TransformationOn F E (IsSubcomplexPair False),
      (∀ (H : OrbitCat G) x, t.1.app 0 _ (isCellularClass_isSubcomplexPair.orbit H) x =
        coefficientMap φ.hom H x) ∧
      (∀ q P hP x, t.2.app q P hP (t.1.app q P hP x) = x) ∧
        ∀ q P hP x, t.1.app q P hP (t.2.app q P hP x) = x :=
  existsUnique_equiv isCellularClass_isSubcomplexPair hE hF φ

/-- **Uniqueness, for cohomology** (p. 161) and a topological group `G`: two transformations of
ordinary equivariant cohomology theories on the finite `G`-complexes with a subcomplex are equal if
they agree on `E^0(G/H)` for all closed subgroups `H`. -/
theorem theorem_II_9_cohomology_unique_lie
    {t t' : TransformationOn E F (IsSubcomplexPair False)}
    (ht : ∀ (H : OrbitCat G) (x : (E.h 0).obj (op (ofSpace (G ⧸ H.sub)))),
      t.app 0 _ (isCellularClass_isSubcomplexPair.orbit H) x =
        t'.app 0 _ (isCellularClass_isSubcomplexPair.orbit H) x) : t = t' :=
  TransformationOn.eq_of_orbit isCellularClass_isSubcomplexPair hE hF ht

/-- The statement for the finite relative `G`-complexes `(X, A)`, where `A` is any `G`-space: every
homomorphism of the coefficient systems extends uniquely, and the extension is an isomorphism on all
these pairs if the homomorphism is an isomorphism. -/
theorem theorem_II_9_cohomology_relative_lie (φ : E.coefficients ⟶ F.coefficients) :
    ∃! t : TransformationOn E F (IsComplexPair False),
      (∀ (H : OrbitCat G) (x : (E.h 0).obj (op (ofSpace (G ⧸ H.sub)))),
        t.app 0 _ (isCellularClass_isComplexPair.orbit H) x = coefficientMap φ H x) ∧
      ((∀ H, Function.Bijective (coefficientMap φ H)) →
        ∀ q P hP, Function.Bijective (t.app q P hP)) := by
  obtain ⟨t, ht, hu⟩ := existsUnique_transformationOn isCellularClass_isComplexPair hE hF φ
  refine ⟨t, ⟨ht, fun hφ => t.bijective_of_orbit isCellularClass_isComplexPair hE hF fun H => ?_⟩,
    fun t' h' => hu t' h'.1⟩
  exact (funext (ht H) : ⇑(t.app 0 _ (isCellularClass_isComplexPair.orbit H)) = _) ▸ hφ H

end Cohomology

/-! ### Finite groups -/

section Finite

variable [Finite G] [DiscreteTopology G]

open EquivariantHomologyTheory (IsFiniteRelComplex homogeneousOrbit)

/-- **Comparison with the statement for finite groups.** Let `E` and `E'` be ordinary homology
theories for a finite group `G` in the sense of `TomDieck.ChapterII.Section9Classification`. They
give ordinary homology theories for the topological group `G`, and a transformation `s` of the
latter on the finite relative `G`-complexes which extends the homomorphism `f` of coefficient
systems is `f.classify`, the transformation of `theorem_II_9_homology`. -/
theorem theorem_II_9_homology_finite {E E' : EquivariantHomologyTheory.{u, v} G}
    (hE : E.IsOrdinary) (hE' : E'.IsOrdinary) :
    E.toGHomologyTheory.IsOrdinary ∧ E'.toGHomologyTheory.IsOrdinary ∧
      ∀ (f : CoefficientHom E.coefficientSystem E')
        (s : E.toGHomologyTheory.TransformationOn E'.toGHomologyTheory (IsComplexPair False)),
        (∀ (H : Subgroup G) (hH : (ofSpace (G ⧸ H)).IsComplexPair False)
          (x : (E.h 0).obj (GSpacePair.discrete (G ⧸ H))),
          s.app 0 _ hH (E.push 0 (underlyingOrbitIso H).hom x) =
            E'.push 0 (underlyingOrbitIso H).hom (f.app (homogeneousOrbit H) x)) →
        s = (f.classify hE hE').toGHomologyTheory :=
  ⟨EquivariantHomologyTheory.isOrdinary_toGHomologyTheory hE,
    EquivariantHomologyTheory.isOrdinary_toGHomologyTheory hE',
    fun f s hs => f.eq_toGHomologyTheory_classify hE hE' s hs⟩

/-- **Cohomology for finite groups without additivity.** Every homomorphism of the coefficient
systems of two ordinary cohomology theories for a finite group, in the sense of
`TomDieck.ChapterII.Section9Classification`, extends uniquely to a transformation on the finite
relative `G`-complexes. For additive theories it is the transformation of
`theorem_II_9_cohomology`, by `TopComb.CoefficientCohom.eq_classify`. -/
theorem theorem_II_9_cohomology_finite {E E' : EquivariantCohomologyTheory.{u, v} G}
    (hE : E.IsOrdinary) (hE' : E'.IsOrdinary) (f : CoefficientCohom E E'.coefficientSystem) :
    ∃! t : EquivariantCohomologyTheory.TransformationOn E E' IsFiniteRelComplex,
      ∀ (S : OrbitSets G) (hP : IsFiniteRelComplex (GSpacePair.discrete S.obj.V))
        (x : (E.h 0).obj (op (GSpacePair.discrete S.obj.V))),
          t.app 0 (GSpacePair.discrete S.obj.V) hP x = f.app S x :=
  EquivariantCohomologyTheory.existsUnique_transformationOn hE hE' f

end Finite

end TomDieck
