module

public import TopComb.Smith.Singular

/-!
# Chapter III, Sections 4 and 5: topological forms

Beyond the numbered results: the forms of Theorems III.4.3, III.5.1, III.5.2 and III.5.4 for the
singular homology of the realization `|K|`, of its fixed set `|K|^G` and of its orbit space
`|K|/G`, and the fixed-point theorem for `p`-groups. `G` acts simplicially on a
finite-dimensional complex `K` (`K.dimension < ⊤`), and `G` acts on `|K|` by the realized action
(`AbstractSimplicialComplex.realizationMulAction`); `|K|^G` is the subspace
`MulAction.fixedPoints G K.Realization` and `|K|/G` the quotient space
`MulAction.orbitRel.Quotient G K.Realization`. Singular homology `H_i(X; R)` is Mathlib's
`AlgebraicTopology.singularHomologyFunctor` (`TopComb.Smith.singularHomologyModule`).

The book proves its theorems for regular `G`-complexes and notes that every simplicial action
becomes regular on the second barycentric subdivision, so that "an assumption of regularity is no
loss of generality from the topological viewpoint" (p. 117). Accordingly the topological forms are
stated for simplicial actions: they are proved for the second barycentric subdivision, whose
realization is `G`-homeomorphic to `|K|`, through `|K^G| ≅ |K|^G`, `|K/G| ≅ |K|/G` (p. 117) and the
comparison of simplicial with singular homology (TauCeti's
`orderedSimplicialHomologyIsoSingularHomology`). The simplicial statements of Sections 4 and 5
compute homology with the canonical orbit-compatible vertex order; the topological forms involve
no vertex order. Singular homology is taken in `Type`, so the vertex type `V` is in `Type` here.

The forms here concern `L = ∅`; the forms of Theorems III.4.3 and III.5.2 for pairs are in
`TopologicalFormsPairs.lean`.

* Theorem III.4.3 for `|K|`: `theorem_III_4_3_realization`.
* Theorem III.5.1 for `|K|`: `theorem_III_5_1_realization`.
* Theorem III.5.2 for `|K|` (`L = ∅`, p. 131): `theorem_III_5_2_realization`.
* Theorem III.5.4 for `|K|`: `theorem_III_5_4_realization`.
* The fixed-point theorem for `p`-groups: `exists_fixedPoint_of_isPGroup`.
-/

@[expose] public section

noncomputable section

open TauCeti AbstractSimplicialComplex TopComb TopComb.Smith

namespace CompactTransformationGroups

variable {V : Type} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]
  [K.IsSimplicialAction G] {p : ℕ} [Fact p.Prime]

/-- **Theorem III.4.3 in singular homology** (p. 127). Let `G` be a group of prime order
`p` acting simplicially on a finite-dimensional complex `K` such that the total rank of
`H(|K|; 𝔽_p)` is finite. Then the total ranks of `H(|K|^G; 𝔽_p)` and `H(|K|/G; 𝔽_p)` are finite,
and `χ(|K|) + (p − 1) χ(|K|^G) = p χ(|K|/G)`. In particular, `χ(|K|^G) ≡ χ(|K|) (mod p)`. -/
theorem theorem_III_4_3_realization (hG : Nat.card G = p) (hK : K.dimension < ⊤)
    (hfin : ∑' j, rankENat (ZMod p) (singularHomologyModule (ZMod p) K.Realization j) < ⊤) :
    letI := realizationMulAction K G
    ∑' j, rankENat (ZMod p)
        (singularHomologyModule (ZMod p) (MulAction.fixedPoints G K.Realization) j) < ⊤ ∧
      ∑' j, rankENat (ZMod p)
        (singularHomologyModule (ZMod p) (MulAction.orbitRel.Quotient G K.Realization) j) < ⊤ ∧
      singularEulerChar (ZMod p) K.Realization +
          ((p : ℤ) - 1) * singularEulerChar (ZMod p) (MulAction.fixedPoints G K.Realization) =
        (p : ℤ) * singularEulerChar (ZMod p) (MulAction.orbitRel.Quotient G K.Realization) ∧
      singularEulerChar (ZMod p) (MulAction.fixedPoints G K.Realization) ≡
        singularEulerChar (ZMod p) K.Realization [ZMOD p] :=
  singular_floyd_euler K G hG (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hfin

/-- **Theorem III.5.1 in singular homology** (p. 129). If `G` is a `p`-group (`p` prime)
acting simplicially on a finite-dimensional complex `K` and `|K|` is a mod `p` homology
`n`-sphere, then `|K|^G` is a mod `p` homology `r`-sphere for some `−1 ≤ r ≤ n` (where `r = −1`
means that `|K|^G` is empty). If `p` is odd, then `n − r` is even. -/
theorem theorem_III_5_1_realization [Finite G] (hG : IsPGroup p G) (hK : K.dimension < ⊤)
    {n : ℕ} (hS : IsSingularModHomologySphere p K.Realization n) :
    letI := realizationMulAction K G
    (IsEmpty (MulAction.fixedPoints G K.Realization) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsSingularModHomologySphere p (MulAction.fixedPoints G K.Realization) r ∧
        (p ≠ 2 → Even (n - r)) :=
  singular_fixed_isModHomologySphere K G hG (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK)
    hS

/-- **Theorem III.5.2 in singular homology, for `L = ∅`** (p. 130; the case `L = ∅`, `n = 0` is
noted on p. 131). If `G` is a `p`-group acting simplicially on a
finite-dimensional complex `K` and `|K|` is mod `p` acyclic, then `|K|^G` is nonempty and mod `p`
acyclic. -/
theorem theorem_III_5_2_realization [Finite G] (hG : IsPGroup p G) (hK : K.dimension < ⊤)
    (hac : IsSingularModAcyclic p K.Realization) :
    letI := realizationMulAction K G
    Nonempty (MulAction.fixedPoints G K.Realization) ∧
      IsSingularModAcyclic p (MulAction.fixedPoints G K.Realization) := by
  let _ := realizationMulAction K G
  have hK' := AbstractSimplicialComplex.dimension_lt_top_iff.mp hK
  obtain ⟨x, hx⟩ := Smith.exists_fixedPoint_of_isPGroup K G hG hK' hac
  exact ⟨⟨⟨x, hx⟩⟩, singular_fixed_isModAcyclic K G hG hK' hac⟩

/-- **Theorem III.5.4 in singular homology** (p. 131). Let `G` be a finite group acting
simplicially on a finite-dimensional complex `K`. If `|K|` is acyclic over the integers, then so
is `|K|/G`. -/
theorem theorem_III_5_4_realization [Fintype G] (hK : K.dimension < ⊤)
    (hac : IsSingularAcyclic ℤ K.Realization) :
    letI := realizationMulAction K G
    IsSingularAcyclic ℤ (MulAction.orbitRel.Quotient G K.Realization) :=
  singular_quotient_isAcyclic K G (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hac

/-- **The fixed-point theorem for `p`-groups** (p. 131). A finite `p`-group acting simplicially
on a finite-dimensional complex `K` whose realization is mod `p` acyclic has a fixed point in
`|K|` (the case `L = ∅`, `n = 0` of Theorem III.5.2, noted on p. 131). -/
theorem exists_fixedPoint_of_isPGroup [Finite G] (hG : IsPGroup p G) (hK : K.dimension < ⊤)
    (hac : IsSingularModAcyclic p K.Realization) :
    letI := realizationMulAction K G
    ∃ x : K.Realization, ∀ g : G, g • x = x :=
  Smith.exists_fixedPoint_of_isPGroup K G hG (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK)
    hac

end CompactTransformationGroups
