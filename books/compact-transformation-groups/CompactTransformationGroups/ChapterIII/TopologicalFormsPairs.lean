module

public import TopComb.Smith.ExercisesIIIPairForms

/-!
# Chapter III, Sections 4 and 5: topological forms for pairs

Beyond the numbered results: the forms of Theorems III.4.3 and III.5.2 for an invariant
subcomplex `L` of `K`, in the relative singular homology of the realization. `G` acts simplicially
on a finite-dimensional complex `K` (`K.dimension < ⊤`) and `L` is an invariant subcomplex
(`TopComb.Smith.IsInvariant`). The polyhedron `|L| ⊆ |K|` is the set of points of `|K|` whose
support is a face of `L` (`TopComb.Smith.polyhedron`); the fixed pair is `(|K|^G, |K|^G ∩ |L|)`
and the orbit pair is `(|K|/G, |L|/G)`, with `|L|/G` the image of `|L|` in `|K|/G`. Relative
singular homology `H_i(X, A; R)` is TauCeti's singular homology of the pair `TopPair.ofSubset A`
(`TopComb.Smith.singularPairHomology`).

As for `L = ∅` (`ChapterIII/TopologicalForms.lean`), the forms are stated for simplicial actions
and proved on the second barycentric subdivision, which is regular and in which `L` becomes a full
subcomplex. For full subcomplexes, relative simplicial and relative singular homology have the
same ranks, by the long exact sequences of the pairs and the naturality of TauCeti's
`orderedSimplicialHomologyIsoSingularHomology`.

* Theorem III.4.3 for `(|K|, |L|)`: `theorem_III_4_3_realization_pair`.
* Theorem III.5.2 for `(|K|, |L|)`: `theorem_III_5_2_realization_pair`.
-/

@[expose] public section

noncomputable section

open TauCeti AbstractSimplicialComplex TopComb TopComb.Smith

namespace CompactTransformationGroups

variable {V : Type} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
  (G : Type*) [Group G] [MulAction G V] [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ}
  [Fact p.Prime]

/-- **Theorem III.4.3 in singular homology** (p. 127). Let `G` be a group of prime order `p`
acting simplicially on a finite-dimensional complex `K`, and let `L` be an invariant subcomplex.
Assume that the total rank of `H(|K|, |L|; 𝔽_p)` is finite and let `χ(|K|, |L|)` be the Euler
characteristic of the pair. Then the total ranks of `H(|K|^G, |L|^G; 𝔽_p)` and
`H(|K|/G, |L|/G; 𝔽_p)` are finite and `χ(|K|, |L|) + (p − 1) χ(|K|^G, |L|^G) = p χ(|K|/G, |L|/G)`.
In particular, `χ(|K|^G, |L|^G) ≡ χ(|K|, |L|) (mod p)`. -/
theorem theorem_III_4_3_realization_pair (hG : Nat.card G = p) (hK : K.dimension < ⊤)
    (hfin : ∑' j, rankENat (ZMod p)
      (singularPairHomology (ZMod p) K.Realization (polyhedron K L) j) < ⊤) :
    letI := realizationMulAction K G
    ∑' j, rankENat (ZMod p) (singularPairHomology (ZMod p)
        (MulAction.fixedPoints G K.Realization) (Subtype.val ⁻¹' polyhedron K L) j) < ⊤ ∧
      ∑' j, rankENat (ZMod p) (singularPairHomology (ZMod p)
        (MulAction.orbitRel.Quotient G K.Realization) (Quotient.mk _ '' polyhedron K L) j) < ⊤ ∧
      singularPairEulerChar (ZMod p) K.Realization (polyhedron K L) +
          ((p : ℤ) - 1) * singularPairEulerChar (ZMod p) (MulAction.fixedPoints G K.Realization)
            (Subtype.val ⁻¹' polyhedron K L) =
        (p : ℤ) * singularPairEulerChar (ZMod p) (MulAction.orbitRel.Quotient G K.Realization)
          (Quotient.mk _ '' polyhedron K L) ∧
      singularPairEulerChar (ZMod p) (MulAction.fixedPoints G K.Realization)
          (Subtype.val ⁻¹' polyhedron K L) ≡
        singularPairEulerChar (ZMod p) K.Realization (polyhedron K L) [ZMOD p] :=
  singular_floyd_euler_pair K L G hG (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hfin

/-- **Theorem III.5.2 in singular homology** (p. 130). Let `G` be a `p`-group (`p` prime)
acting simplicially on a finite-dimensional complex `K`, and let `L` be an invariant subcomplex.
If `(|K|, |L|)` is a mod `p` homology `n`-disk, then `(|K|^G, |L|^G)` is a mod `p` homology
`r`-disk for some `0 ≤ r ≤ n`. If `p` is odd, then `n − r` is even. -/
theorem theorem_III_5_2_realization_pair [Finite G] (hG : IsPGroup p G) (hK : K.dimension < ⊤)
    {n : ℕ} (hD : IsSingularModHomologyDisk p K.Realization (polyhedron K L) n) :
    letI := realizationMulAction K G
    ∃ r ≤ n, IsSingularModHomologyDisk p (MulAction.fixedPoints G K.Realization)
        (Subtype.val ⁻¹' polyhedron K L) r ∧ (p ≠ 2 → Even (n - r)) :=
  singular_fixed_isModHomologyDisk_pair K L G hG
    (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hD

end CompactTransformationGroups
