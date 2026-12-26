module

public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Jacobson.Ring
public import TopComb.FaceRingLocalCohomology.MathlibComparison

/-!
# Local cohomology of finite length

A module over a finitely generated commutative algebra over a field `k` has finite length if and
only if its dimension over `k` is finite. So Schenzel's characterization of Buchsbaum complexes can
be stated with the length of the local cohomology modules of the face ring over the polynomial ring.

* `TopComb.FaceRingLocalCohomology.isFiniteLength_iff_finite`: finite length and finite dimension.
* `TopComb.FaceRingLocalCohomology.isFiniteLength_localCohomology_iff`: the condition on links.
* `TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_isFiniteLength_localCohomology`: **Buchsbaum
  complexes**: `K` is Buchsbaum over `k` if and only if the local cohomology of `k[K]` has finite
  length below the top degree.

## References

* P. Schenzel, *On the number of faces of simplicial complexes and the purity of Frobenius*, Math.
  Z. 178 (1981), 125–142.
-/

public section

open MvPolynomial PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.SetChain

universe u w

namespace TopComb.FaceRingLocalCohomology

section Length

variable {k A M : Type*} [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]

/-- A module of finite length over a finitely generated algebra over a field has finite dimension.
-/
theorem finite_of_isFiniteLength [Algebra.FiniteType k A] (h : IsFiniteLength A M) :
    ∀ [Module k M] [IsScalarTower k A M], Module.Finite k M := by
  induction h with
  | of_subsingleton => exact inferInstance
  | @of_simple_quotient M _ _ N hN _ ih =>
    intro _ _
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hN
    have h1 : Module.Finite k (N.restrictScalars k) := ih
    let := Ideal.Quotient.field m
    have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
    have h2 : Module.Finite k (M ⧸ N.restrictScalars k) :=
      Module.Finite.equiv (e.restrictScalars k).symm
    exact Module.Finite.of_submodule_quotient (N.restrictScalars k)

/-- A module over a finitely generated algebra over a field has finite length if and only if it has
finite dimension. -/
theorem isFiniteLength_iff_finite [Algebra.FiniteType k A] [Module k M] [IsScalarTower k A M] :
    IsFiniteLength A M ↔ Module.Finite k M :=
  ⟨fun h => finite_of_isFiniteLength h, fun _ => isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩⟩

/-- The preceding statement for the structure of a vector space given by the restriction of
scalars. -/
theorem isFiniteLength_iff_finite_restrictScalars [Algebra.FiniteType k A] :
    IsFiniteLength A M ↔ Module.Finite k (RestrictScalars k A M) :=
  let : Module k M := Module.compHom M (algebraMap k A)
  have : IsScalarTower k A M := IsScalarTower.of_compHom k A M
  isFiniteLength_iff_finite

end Length

variable {ι : Type w} [Fintype ι] [LinearOrder ι] {k : Type u} [Field k]
  {K : PreAbstractSimplicialComplex ι} {i : ℕ}

omit [LinearOrder ι] in
/-- The local cohomology of the face ring has finite length over the polynomial ring if and only if
it has finite dimension over `k`. -/
theorem isFiniteLength_localCohomology_iff_finite : IsFiniteLength (MvPolynomial ι k)
    ((localCohomology (Ideal.span (Set.range (X : ι → MvPolynomial ι k))) i).obj
      (ModuleCat.of (MvPolynomial ι k) (K.StanleyReisnerRing k))) ↔
        Module.Finite k (FaceLocalCohomology k K i) :=
  isFiniteLength_iff_finite_restrictScalars

/-- The local cohomology `H^i_𝔪(k[K])` has finite length if and only if for every nonempty face `σ`
with at most `i` vertices the reduced homology of the link of `σ` vanishes in the degree
`i - |σ| - 1`. -/
theorem isFiniteLength_localCohomology_iff : IsFiniteLength (MvPolynomial ι k)
    ((localCohomology (Ideal.span (Set.range (X : ι → MvPolynomial ι k))) i).obj
      (ModuleCat.of (MvPolynomial ι k) (K.StanleyReisnerRing k))) ↔
        ∀ σ ∈ K, σ.card ≤ i → Acyc k (augFaces (link K σ)) (i - σ.card) :=
  isFiniteLength_localCohomology_iff_finite.trans finite_faceLocalCohomology_iff

/-- **Buchsbaum complexes and local cohomology** (P. Schenzel, 1981). A complex `K` of dimension `d`
is Buchsbaum over `k` if and only if `H^i_𝔪(k[K])` has finite length for all `i ≤ d`. -/
theorem isBuchsbaum_iff_isFiniteLength_localCohomology {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) : IsBuchsbaum k K ↔ ∀ i < d + 1,
      IsFiniteLength (MvPolynomial ι k)
        ((localCohomology (Ideal.span (Set.range (X : ι → MvPolynomial ι k))) i).obj
          (ModuleCat.of (MvPolynomial ι k) (K.StanleyReisnerRing k))) :=
  (isBuchsbaum_iff_finite_faceLocalCohomology hd hσ).trans (forall₂_congr fun _ _ =>
    isFiniteLength_localCohomology_iff_finite.symm)

end TopComb.FaceRingLocalCohomology
