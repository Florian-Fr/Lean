module

public import TomDieck.ChapterI.Section8Abelian
public import TopComb.TransformationGroups.Lashof

/-!
# Chapter I, Section 8. The Lashof–May–Segal theorem

T. tom Dieck, *Transformation Groups*, I (8.21), p. 65.

On a `G`-complex the comparison is an isomorphism on all bundle classes.
For the groups of numerable bundles and the homotopy classes of classifying
maps, the same conclusion holds on every space with a continuous action.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.AbelianBundle

namespace TomDieck

variable {G A X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

include hG hA in
/-- **Theorem I (8.21) (Lashof–May–Segal).** For a `G`-complex and compact Lie
groups `G` and `A` with `A` abelian, change of base to the Borel construction
is an isomorphism on all bundle classes. -/
theorem theorem_I_8_21 (K : GCWComplex G (Set.univ : Set X)) :
    Function.Bijective (alpha G X A) := by
  have : T2Space G := hG.1
  exact Lashof.alpha_bijective_of_complex hA K

/-- **I (8.21)** as an isomorphism of abelian groups. -/
def isomorphism_I_8_21 (K : GCWComplex G (Set.univ : Set X)) :
    Classes G X A ≃* Classes Unit (Borel G X) A :=
  MulEquiv.ofBijective _ (theorem_I_8_21 hG hA K)

/-- The isomorphism acts on geometric bundles by the diagonal quotient. -/
theorem theorem_I_8_21_geometric (K : GCWComplex G (Set.univ : Set X))
    {E : Type*} [TopologicalSpace E] [MulAction A E] [MulAction G E] {p : E → X}
    (h : IsTwistedBundle (1 : G →* MulAut A) p) :
    letI := borelAction h
    isomorphism_I_8_21 hG hA K (bundleClass h) = bundleClass (borelBundle h) :=
  display_I_8_20_geometric h

include hG hA in
/-- **I (8.21), geometric surjectivity.** Every principal `A`-bundle over
the Borel construction is isomorphic over the base to the Borel construction
of an equivariant bundle, here given by its realized bundle coordinates. -/
theorem theorem_I_8_21_descent (K : GCWComplex G (Set.univ : Set X))
    {F : Type*} [TopologicalSpace F] [MulAction A F] [ContinuousSMul A F] {q : F → Borel G X}
    (h : HasEquivariantCharts A q) :
    ∃ d : Data G X A, letI := Data.Total.action d
      letI := borelAction (Data.Total.bundle d)
      ∃ f : Borel G d.Total ≃ₜ F, (∀ z, q (f z) = borelProjection (Data.Total.bundle d) z) ∧
        ∀ (a : A) z, f (a • z) = a • f z := by
  have : T2Space G := hG.1
  have := Lashof.t2_of_complex K
  have := Lashof.paracompact_of_complex K
  exact Lashof.exists_borel_iso hA h

variable (X)

/-- **I (8.21), numerable bundles.** The homomorphism of I (8.20) is
bijective without the cell structure hypothesis. -/
theorem theorem_I_8_21_numerable : Function.Bijective (alpha_I_8_20 X hG hA) :=
  Lashof.alphaNumerable_bijective X hG hA

/-- **I (8.21), classifying spaces.** The comparison on equivariant and
ordinary homotopy classes of classifying maps is an isomorphism. -/
theorem theorem_I_8_21_classifying :
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    Function.Bijective (alphaHomotopy X hG hA) :=
  Lashof.alphaHomotopy_bijective X hG hA

end TomDieck
