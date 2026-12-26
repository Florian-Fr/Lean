module

public import TopComb.FaceRingLocalCohomology.Finiteness
public import TopComb.FaceRingLocalCohomology.LocalCohomology

/-!
# The local cohomology of face rings

Hochster's formula and its consequences for the local cohomology of a face ring, stated for
Mathlib's functor `localCohomology`. Let `K` be a complex on a finite set of vertices, `k` a field,
and `𝔪` the ideal of the variables of the polynomial ring in the vertices.

* `TopComb.FaceRingLocalCohomology.FaceLocalCohomology`: the local cohomology `H^i_𝔪(k[K])` as a
  vector space over `k`.
* `TopComb.FaceRingLocalCohomology.faceLocalCohomologyEquiv`: **Hochster's formula**.
* `TopComb.FaceRingLocalCohomology.subsingleton_faceLocalCohomology_iff`: vanishing.
* `TopComb.FaceRingLocalCohomology.ringIsCohenMacaulay_iff_faceLocalCohomology`: Cohen–Macaulay face
  rings.
* `TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_finite_faceLocalCohomology` and
  `TopComb.FaceRingLocalCohomology.finrank_faceLocalCohomology_of_isBuchsbaum`: Buchsbaum complexes.

## References

* R. P. Stanley, *Combinatorics and commutative algebra*, second edition, 1996, Chapter II.
* P. Schenzel, *On the number of faces of simplicial complexes and the purity of Frobenius*, Math.
  Z. 178 (1981), 125–142.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain TopComb.FaceRing

universe u w

namespace TopComb.FaceRingLocalCohomology

variable {ι : Type w} [Fintype ι] [LinearOrder ι] {k : Type u} [Field k]
  {K : PreAbstractSimplicialComplex ι} {i : ℕ}

omit [Fintype ι] [LinearOrder ι] in
variable (k K i) in
/-- The local cohomology `H^i_𝔪(k[K])` of the face ring with support in the ideal of the variables
of the polynomial ring, as a vector space over `k`. -/
abbrev FaceLocalCohomology : Type max u w :=
  RestrictScalars k (MvPolynomial ι k)
    ((localCohomology (Ideal.span (Set.range (X : ι → MvPolynomial ι k))) i).obj
      (ModuleCat.of (MvPolynomial ι k) (K.StanleyReisnerRing k)))

variable (k K i) in
/-- The local cohomology of the face ring and the Čech complex of the variables. -/
def faceLocalCohomologyEquivCech : FaceLocalCohomology k K i ≃ₗ[k]
    cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i :=
  let e := localCohomologyEquivCechX k (K.StanleyReisnerRing k) i
  { toFun := fun y => e y
    map_add' := fun _ _ => map_add e _ _
    map_smul' := fun a _ => (map_smul e (algebraMap k (MvPolynomial ι k) a) _).trans
      (algebraMap_smul (MvPolynomial ι k) a _)
    invFun := fun z => e.symm z
    left_inv := fun y => e.symm_apply_apply y
    right_inv := fun z => e.apply_symm_apply z }

variable (k K i) in
/-- **Hochster's formula** (M. Hochster) for the local cohomology of a face ring: `H^i_𝔪(k[K])` is
the direct sum over the exponents `b ∈ ℕ^ι` with `|supp b| ≤ i` of the reduced cohomology of the
link of `supp b` in the degree `i - |supp b| - 1`; links of sets that are not faces do not
contribute. -/
def faceLocalCohomologyEquiv :
    FaceLocalCohomology k K i ≃ₗ[k] DirectSum (HochsterIndex ι i) (linkCohomology k K i) :=
  (faceLocalCohomologyEquivCech k K i).trans (cechCohomologyEquiv k K i)

/-- The local cohomology `H^i_𝔪(k[K])` vanishes if and only if for every face `σ` with at most `i`
vertices, including the empty face, the reduced homology of the link of `σ` vanishes in the degree
`i - |σ| - 1`. -/
theorem subsingleton_faceLocalCohomology_iff : Subsingleton (FaceLocalCohomology k K i) ↔
    ∀ σ ∈ augFaces K, σ.card ≤ i → Acyc k (augFaces (link K σ)) (i - σ.card) :=
  (faceLocalCohomologyEquivCech k K i).toEquiv.subsingleton_congr.trans
    subsingleton_cechCohomology_iff_acyc

/-- **Depth and local cohomology.** The depth of the face ring is at least `r` if and only if its
local cohomology vanishes in all degrees below `r`. -/
theorem natCast_le_faceDepth_iff_faceLocalCohomology {r : ℕ} :
    (r : ℕ∞) ≤ faceDepth k K ↔ ∀ i < r, Subsingleton (FaceLocalCohomology k K i) :=
  natCast_le_faceDepth_iff_cechCohomology.trans (forall₂_congr fun i _ =>
    (faceLocalCohomologyEquivCech k K i).toEquiv.subsingleton_congr.symm)

/-- **Cohen–Macaulay face rings and local cohomology.** Let `K` have dimension `d`. The ring `k[K]`
is Cohen–Macaulay if and only if `H^i_𝔪(k[K])` vanishes for all `i ≤ d`. -/
theorem ringIsCohenMacaulay_iff_faceLocalCohomology {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) : TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k) ↔
      ∀ i < d + 1, Subsingleton (FaceLocalCohomology k K i) :=
  (ringIsCohenMacaulay_iff_cechCohomology hd hσ).trans (forall₂_congr fun i _ =>
    (faceLocalCohomologyEquivCech k K i).toEquiv.subsingleton_congr.symm)

/-- The local cohomology `H^i_𝔪(k[K])` has finite dimension over `k` if and only if for every
nonempty face `σ` with at most `i` vertices the reduced homology of the link of `σ` vanishes in the
degree `i - |σ| - 1`. -/
theorem finite_faceLocalCohomology_iff : Module.Finite k (FaceLocalCohomology k K i) ↔
    ∀ σ ∈ K, σ.card ≤ i → Acyc k (augFaces (link K σ)) (i - σ.card) :=
  (Module.Finite.equiv_iff (faceLocalCohomologyEquivCech k K i)).trans finite_cechCohomology_iff

/-- **Buchsbaum complexes and local cohomology** (P. Schenzel, 1981). A complex `K` of dimension `d`
is Buchsbaum over `k` if and only if `H^i_𝔪(k[K])` has finite dimension for all `i ≤ d`. -/
theorem isBuchsbaum_iff_finite_faceLocalCohomology {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) :
    IsBuchsbaum k K ↔ ∀ i < d + 1, Module.Finite k (FaceLocalCohomology k K i) :=
  (isBuchsbaum_iff_finite_cechCohomology hd hσ).trans (forall₂_congr fun i _ =>
    (Module.Finite.equiv_iff (faceLocalCohomologyEquivCech k K i)).symm)

/-- **The local cohomology of the face ring of a Buchsbaum complex** (P. Schenzel, 1981). For
`i ≤ d`, where `d` is the dimension of `K`, the dimension of `H^i_𝔪(k[K])` is that of
`H̃_{i-1}(K; k)`. -/
theorem finrank_faceLocalCohomology_of_isBuchsbaum (h : IsBuchsbaum k K) {d : ℕ}
    (hpure : K.IsPure d) (hne : K ≠ ⊥) (hi : i < d + 1) :
    Module.finrank k (FaceLocalCohomology k K i) =
      Module.finrank k (homologyOfCard k (augFaces K) i) :=
  (faceLocalCohomologyEquivCech k K i).finrank_eq.trans
    (finrank_cechCohomology_of_isBuchsbaum h hpure hne hi)

end TopComb.FaceRingLocalCohomology
