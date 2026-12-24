module

public import TopComb.Smith.ExercisesIIIFiniteGeneration
public import TopComb.Cech.ExercisesIIITopVanishing
public import TopComb.Cech.ExercisesIIIEulerChar
public import TopComb.Cech.ExercisesIIIMinimalCovering

/-!
# Chapter III: Exercises 1, 6, 9 and 13

Bredon, *Introduction to Compact Transformation Groups*, pp. 166–169.

For complexes, chains are TauCeti's ordered chains for the canonical orbit-compatible vertex
order (`TopComb.Smith.orbitLinearOrder`), as in Sections III.2 and III.3; "finite-dimensional" is
`K.dimension < ⊤`; "`H(K; ℤ)` is finitely generated" is read as: every `H_i(K; ℤ)` is a finitely
generated abelian group (for `K` finite-dimensional, `H_i(K; ℤ) = 0` above the dimension).

For spaces, `G` is a finite group acting on a paracompact Hausdorff space `X` by homeomorphisms,
`A ⊆ X` is closed and invariant, and "finitistic" is `TopComb.Cech.Finitistic X` together with
`ParacompactSpace X` and `T2Space X`, as in Section III.7. `Ȟⁱ(Y, B; ℤ)` is
`TopComb.Cech.cohomology PUnit.{1} Y B Cech.intCoeff i`; `(X/G, A/G)` is the orbit space
`MulAction.orbitRel.Quotient G X` with the image of `A`. "`Ȟ*(X, A; ℤ)` is finitely generated" is
`TopComb.Cech.IsFGCohomology X A`: every `Ȟⁱ(X, A; ℤ)` is finitely generated and
`Ȟⁱ(X, A; ℤ) = 0` for large `i`.

* Exercise III.1: `exercise_III_1` (complexes) and `exercise_III_1_cech` (finitistic spaces, for
  pairs).
* Exercise III.6: `exercise_III_6`. A `G`-covering is `TopComb.Cech.GCovering G X` (self-indexed,
  invariant, `U ∩ gU ≠ ∅ ⇒ gU = U`, p. 133); "locally finite" is `LocallyFinite` of the family
  of members; "minimal" is `Cech.GCovering.IsMinimal` (no proper invariant subcollection covers
  `X`); `K(𝒰)/G` is the quotient complex `K(𝒰).quotient G`, which for regular `𝒰` is the orbit
  complex (Proposition III.6.2); the self-indexed `𝒰_G` is `Cech.GCovering.orbitCovering 𝒰`.
* Exercise III.9: `exercise_III_9`.
* Exercise III.13: `exercise_III_13`.
-/

@[expose] public section

noncomputable section

open TauCeti AbstractSimplicialComplex TopComb TopComb.Smith MulAction CategoryTheory
open scoped Pointwise

namespace CompactTransformationGroups

universe u

/-- **Exercise III.1**, first part (p. 166). For a finite group `G` and a regular `G`-complex `K` of
finite dimension, finite generation of `H(K; ℤ)` implies that of `H(K/G; ℤ)`. -/
theorem exercise_III_1 {V : Type u} (K : AbstractSimplicialComplex V) (G : Type*) [Group G]
    [Fintype G] [MulAction G V] [IsRegularAction K G] (hK : K.dimension < ⊤)
    (hf : letI := orbitLinearOrder G V
      ∀ i, Module.Finite ℤ ((relChainComplex K ⊥ ℤ).homology i)) (i : ℕ) :
    letI := orbitQuotientLinearOrder G V
    Module.Finite ℤ ((relChainComplex (K.quotient G) ⊥ ℤ).homology i) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have h := module_finite_quotient_homology_int (K := K) (L := ⊥) (G := G) (fun _ h => h.elim)
    (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hf i
  rwa [preQuotient_bot] at h

/-- **Exercise III.1**, second part (p. 166), the form in cohomology for finitistic `G`-spaces: for
a finite group `G` and a closed invariant subset `A` of a finitistic `G`-space `X`, finite
generation of `Ȟ*(X, A; ℤ)` implies that of `Ȟ*(X/G, A/G; ℤ)`. -/
theorem exercise_III_1_cech {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X}
    (hX : Cech.Finitistic X) (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A)
    (h : Cech.IsFGCohomology X A) :
    Cech.IsFGCohomology (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A) :=
  Cech.isFGCohomology_quotient hX hAc hA h

/-- **Exercise III.6** (p. 167). A locally finite regular `G`-covering `𝒰` of a `G`-space `X`
contains a minimal invariant covering, and for minimal `𝒰` one has `K(𝒰)/G ≅ K(𝒰_G)`, with `𝒰_G`
self-indexed: the orbit of `U` goes to `U* = π(U)`, and the faces correspond. Regularity is not
used, and local finiteness only for the first part. -/
theorem exercise_III_6 {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (𝒰 : Cech.GCovering G X)
    (hlf : LocallyFinite fun U : 𝒰.sets => (U : Set X)) :
    (∃ 𝒱 : Cech.GCovering G X, 𝒱.sets ⊆ 𝒰.sets ∧ 𝒱.IsMinimal) ∧
    (𝒰.IsMinimal → ∃ e : orbitRel.Quotient G 𝒰.Vertex ≃ 𝒰.orbitCovering.Vertex,
      (∀ o, (e o).val = 𝒰.orbitSet o) ∧
      ∀ s, s ∈ 𝒰.nerve.quotient G ↔ s.map e.toEmbedding ∈ 𝒰.orbitCovering.nerve) :=
  ⟨𝒰.exists_isMinimal hlf, fun h => ⟨Cech.GCovering.orbitCoveringVertexEquiv h,
    Cech.GCovering.orbitCoveringVertexEquiv_val h,
    Cech.GCovering.nerve_quotient_iso_orbitCovering h⟩⟩

/-- **Exercise III.9** (p. 168). For a finite group `G` and a closed invariant subset `A` of a
finitistic `G`-space `X`: if `Ȟⁱ(X, A; ℤ) = 0` in all degrees `i > n`, then `Ȟⁱ(X/G, A/G; ℤ) = 0` in
all degrees `i > n`. -/
theorem exercise_III_9 {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X}
    (hX : Cech.Finitistic X) (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A) {n : ℕ}
    (hint : ∀ i, n < i → Subsingleton (Cech.cohomology PUnit.{1} X A Cech.intCoeff.{u} i)) :
    ∀ i, n < i → Subsingleton (Cech.cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) Cech.intCoeff.{u} i) :=
  Cech.subsingleton_quotient_cohomology_int_gt hX hAc hA hint

/-- **Exercise III.13** (p. 169). If a group `G` of prime order `p` acts on a finitistic space `X`
with `Ȟ*(X; ℤ)` finitely generated, and acts trivially on `Ȟ*(X; ℤ)`, then `χ(X) = χ(X^G)`. Here
`χ` is the Euler characteristic of mod `p` Čech cohomology, which for `X` is the Euler
characteristic of `Ȟ*(X; ℤ)` (`Cech.gradedEulerChar_eq_intEulerChar`). The sum for `X^G` is
finite: the ranks of `Ȟⁱ(X; ℤ_p)` are finite and vanish for large `i`, and by Theorem III.7.10
(`theorem_III_7_10`) so do those of `Ȟⁱ(X^G; ℤ_p)`. -/
theorem exercise_III_13 {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {p : ℕ}
    [Fact p.Prime] (hG : Nat.card G = p) (hX : Cech.Finitistic X)
    (hfg : Cech.IsFGCohomology X ∅)
    (htriv : ∀ (g : G) (i : ℕ), Cech.smulCohomologyMap Cech.intCoeff.{u} i
      (fun g : G => (Set.smul_set_empty (a := g) (β := X)).subset) g = 𝟙 _) :
    gradedEulerChar (ZMod p) (fun j => (Cech.cohomology PUnit.{1} X ∅
        (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) =
      gradedEulerChar (ZMod p) (fun j => (Cech.cohomology PUnit.{1} ↥(fixedPoints G X)
        (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) :=
  (Cech.gradedEulerChar_fixedPoints_eq hG hX hfg htriv).symm

end CompactTransformationGroups
