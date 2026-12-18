module

public import TopComb.Smith.CohomologyRank

/-!
# Chapter III: cohomology forms of Sections 4 and 5

Bredon, *Introduction to Compact Transformation Groups*, pp. 126–132. The book notes (p. 129) that
the results of Sections 4 and 5 can be proved in cohomology in the same way. Cohomology has
coefficients in `𝔽_p`, the module `TopComb.Smith.fieldCoeff (ZMod p)` (`ZMod p` lifted to the
universe of the chains);
`H^i(K, L; 𝔽_p)` is `TopComb.Smith.relCohomology`, `H^i_ρ(K, L; 𝔽_p)` is
`TopComb.Smith.smithCohomology` and `H^i(K^G, L^G; 𝔽_p)` is `TopComb.Smith.fixedCohomology`.
`χ(K, L) = ∑ (−1)^i rk H^i(K, L; 𝔽_p)` is `TopComb.Smith.cohomologyEulerChar`. A mod `p`
cohomology `n`-sphere (`n`-disk) is `TopComb.Smith.IsModCohomologySphere`
(`TopComb.Smith.IsModCohomologyDisk`). As in Sections 4 and 5, homology and cohomology are
computed with the canonical orbit-compatible vertex order and "finite-dimensional" is
`K.dimension < ⊤`.

* Theorem III.4.1 in cohomology: `theorem_III_4_1_cohomology`.
* Theorem III.4.3 in cohomology: `theorem_III_4_3_cohomology`.
* Theorem III.5.1 in cohomology: `theorem_III_5_1_cohomology`.
* Theorem III.5.2 in cohomology: `theorem_III_5_2_cohomology`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex TopComb TopComb.Smith

namespace CompactTransformationGroups

universe u

section Section4

variable {V : Type u} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
  (G : Type*) [Group G] [MulAction G V] [IsRegularAction K G] [IsInvariant L G]
  {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) (g : G) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hG hg in
/-- **Theorem III.4.1 in cohomology** (pp. 126 and 129). Suppose that `K` is a
finite-dimensional regular `G`-complex and that `L ⊂ K` is an invariant subcomplex. Then, for
any integer `n ≥ 0` and any `ρ = τ^i`, `1 ≤ i ≤ p − 1`,
`rk H^n_ρ(K, L) + ∑_{i ≥ n} rk H^i(K^G, L^G) ≤ ∑_{i ≥ n} rk H^i(K, L)`.
In particular, if the right-hand side is finite, then so is the left-hand side, and so is
`rk H^i(K*, L* ∪ K^G)` for all `i ≥ n`. -/
theorem theorem_III_4_1_cohomology (hLK : L ≤ K.toPreAbstractSimplicialComplex)
    (hK : K.dimension < ⊤) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    rankENat (ZMod p) (smithCohomology K L p g i (fieldCoeff.{0, u} (ZMod p)) n) +
        ∑' j : Set.Ici n,
          rankENat (ZMod p) (fixedCohomology K L p G (fieldCoeff.{0, u} (ZMod p)) j) ≤
      ∑' j : Set.Ici n,
        rankENat (ZMod p) (relCohomology K L (ZMod p) (fieldCoeff.{0, u} (ZMod p)) j) ∧
    (∑' j : Set.Ici n,
        rankENat (ZMod p) (relCohomology K L (ZMod p) (fieldCoeff.{0, u} (ZMod p)) j) < ⊤ →
      rankENat (ZMod p) (smithCohomology K L p g i (fieldCoeff.{0, u} (ZMod p)) n) +
          ∑' j : Set.Ici n,
            rankENat (ZMod p) (fixedCohomology K L p G (fieldCoeff.{0, u} (ZMod p)) j) < ⊤ ∧
        ∀ j, n ≤ j → rankENat (ZMod p) (relCohomology (K.quotient G)
          (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)
            (fieldCoeff.{0, u} (ZMod p)) j) < ⊤) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have hS := SmithHypotheses.of_isRegularAction (K := K) hG hg
  have hK' := AbstractSimplicialComplex.dimension_lt_top_iff.mp hK
  have h := floyd_rank_inequality_cohomology (L := L) (fieldCoeff.{0, u} (ZMod p)) hS hK' hi hip n
  exact ⟨h, fun hfin => ⟨lt_of_le_of_lt h hfin, fun j hj =>
    lt_of_le_of_lt (rank_quotientSupCohomology_le _ hS hLK hK' hj) hfin⟩⟩

include hG in
/-- **Theorem III.4.3 in cohomology** (pp. 127 and 129). Suppose that `K` is a
finite-dimensional regular `G`-complex and `L ⊂ K` an invariant subcomplex. Assume that
`rk H^*(K, L; 𝔽_p) < ∞` and let `χ(K, L) = ∑ (−1)^i rk H^i(K, L; 𝔽_p)`. Then the Euler
characteristics of `(K^G, L^G)` and `(K*, L*)` are defined (their total ranks are finite), and
`χ(K, L) + (p − 1) χ(K^G, L^G) = p χ(K*, L*)`. In particular,
`χ(K^G, L^G) ≡ χ(K, L) (mod p)`. -/
theorem theorem_III_4_3_cohomology (hLK : L ≤ K.toPreAbstractSimplicialComplex)
    (hK : K.dimension < ⊤)
    (hfin : letI := orbitLinearOrder G V
      ∑' j, rankENat (ZMod p) (relCohomology K L (ZMod p) (fieldCoeff.{0, u} (ZMod p)) j) < ⊤) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    ∑' j, rankENat (ZMod p) (fixedCohomology K L p G (fieldCoeff.{0, u} (ZMod p)) j) < ⊤ ∧
      ∑' j, rankENat (ZMod p) (relCohomology (K.quotient G) (preQuotient G L) (ZMod p)
        (fieldCoeff.{0, u} (ZMod p)) j) < ⊤ ∧
      cohomologyEulerChar (relCochainComplex K L (ZMod p) (fieldCoeff.{0, u} (ZMod p))) +
          ((p : ℤ) - 1) * cohomologyEulerChar (relCochainComplex (fixedComplex G K)
            (preFixedComplex G L) (ZMod p) (fieldCoeff.{0, u} (ZMod p))) =
        (p : ℤ) * cohomologyEulerChar (relCochainComplex (K.quotient G) (preQuotient G L)
          (ZMod p) (fieldCoeff.{0, u} (ZMod p))) ∧
      cohomologyEulerChar (relCochainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)
          (fieldCoeff.{0, u} (ZMod p))) ≡
        cohomologyEulerChar (relCochainComplex K L (ZMod p) (fieldCoeff.{0, u} (ZMod p)))
          [ZMOD p] := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  have hS := SmithHypotheses.of_isRegularAction (K := K) hG hg
  have hK' := AbstractSimplicialComplex.dimension_lt_top_iff.mp hK
  have h := floyd_euler_cohomology hS hLK hK' hfin
  exact ⟨h.1, h.2.1, h.2.2, floyd_euler_cohomology_modEq hS hLK hK' hfin⟩

end Section4

section Section5

variable {V : Type u} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [Finite G]
  [MulAction G V] [IsRegularAction K G] {p : ℕ} [Fact p.Prime]

/-- **Theorem III.5.1 in cohomology** (pp. 129 and 132). If `G` is a `p`-group (`p` prime) and
`K` is a finite-dimensional regular `G`-complex which is a mod `p` cohomology `n`-sphere, then
`K^G` is a mod `p` cohomology `r`-sphere for some `−1 ≤ r ≤ n` (where `r = −1` means that `K^G`
is empty). If `p` is odd, then `n − r` is even. -/
theorem theorem_III_5_1_cohomology (hG : IsPGroup p G) (hK : K.dimension < ⊤) {n : ℕ}
    (hS : letI := orbitLinearOrder G V; IsModCohomologySphere p K n) :
    letI := orbitLinearOrder G V
    (IsEmpty (MulAction.fixedPoints G V) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsModCohomologySphere p (fixedComplex G K) r ∧ (p ≠ 2 → Even (n - r)) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  exact fixed_isModCohomologySphere hG K
    (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA')
    (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hS

/-- **Theorem III.5.2 in cohomology** (pp. 130 and 132). Let `G` be a `p`-group (`p` prime),
`K` a finite-dimensional regular `G`-complex and `L` an invariant subcomplex. If `(K, L)` is a
mod `p` cohomology `n`-disk, then `(K^G, L^G)` is a mod `p` cohomology `r`-disk for some
`0 ≤ r ≤ n`. If `p` is odd, then `n − r` is even. -/
theorem theorem_III_5_2_cohomology (L : PreAbstractSimplicialComplex V) [IsInvariant L G]
    (hG : IsPGroup p G) (hK : K.dimension < ⊤) {n : ℕ}
    (hD : letI := orbitLinearOrder G V; IsModCohomologyDisk p K L n) :
    letI := orbitLinearOrder G V
    ∃ r ≤ n, IsModCohomologyDisk p (fixedComplex G K) (preFixedComplex G L) r ∧
      (p ≠ 2 → Even (n - r)) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  exact fixed_isModCohomologyDisk hG K L
    (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA')
    (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hD

end Section5


end CompactTransformationGroups
