module

public import TopComb.Smith.Floyd

/-!
# Chapter III, Section 4: Euler characteristics and ranks

Bredon, *Introduction to Compact Transformation Groups*, pp. 126–129. As in Section 3, `G` is a
group of prime order `p` with generator `g`, acting regularly on `K`, `L ⊆ K` is an invariant
subcomplex, `K* = K/G`, and homology has coefficients in `𝔽_p`. `rk H_i(K, L)` is the rank in
`ℕ∞` (`TopComb.rankENat`), so that infinite ranks are allowed as in the book; `K` is
finite-dimensional when `K.dimension < ⊤` (TauCeti's dimension, the supremum of the face
dimensions). The Euler characteristic `χ(K, L) = ∑ (−1)^i rk H_i(K, L; 𝔽_p)` is
`TopComb.homologyEulerChar`.

* Theorem III.4.1: `theorem_III_4_1`.
* Theorem III.4.3: `theorem_III_4_3`.
* Beyond the numbered results: Theorem III.4.3 for finite complexes, proved by counting simplices
  (`eulerChar_formula_of_finite`; p. 127, without the Smith sequences).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex TopComb TopComb.Smith

namespace CompactTransformationGroups

universe u

variable {V : Type u} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
  (G : Type*) [Group G] [MulAction G V] [IsRegularAction K G] [IsInvariant L G]
  {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) (g : G) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hG hg in
/-- **Theorem III.4.1** (p. 126). Suppose that `K` is a finite-dimensional regular
`G`-complex and that `L ⊂ K` is an invariant subcomplex. Then, for any integer `n ≥ 0` and any
`ρ = τ^i`, `1 ≤ i ≤ p − 1`,
`rk H^ρ_n(K, L) + ∑_{i ≥ n} rk H_i(K^G, L^G) ≤ ∑_{i ≥ n} rk H_i(K, L)`.
In particular, if the right-hand side is finite, then so is the left-hand side, and so is
`rk H_i(K*, L* ∪ K^G)` for all `i ≥ n`. -/
theorem theorem_III_4_1 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hK : K.dimension < ⊤)
    {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    rankENat (ZMod p) (smithHomology K L p g i n) +
        ∑' j : Set.Ici n, rankENat (ZMod p) (fixedHomology K L p G j) ≤
      ∑' j : Set.Ici n, rankENat (ZMod p) (relHomology K L p j) ∧
    (∑' j : Set.Ici n, rankENat (ZMod p) (relHomology K L p j) < ⊤ →
      rankENat (ZMod p) (smithHomology K L p g i n) +
          ∑' j : Set.Ici n, rankENat (ZMod p) (fixedHomology K L p G j) < ⊤ ∧
        ∀ j, n ≤ j → rankENat (ZMod p) ((relChainComplex (K.quotient G)
          (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)).homology j) < ⊤) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have hS := SmithHypotheses.of_isRegularAction (K := K) hG hg
  have hK' := AbstractSimplicialComplex.dimension_lt_top_iff.mp hK
  have h := floyd_rank_inequality (L := L) hS hK' hi hip n
  exact ⟨h, fun hfin => ⟨lt_of_le_of_lt h hfin, fun j hj =>
    lt_of_le_of_lt (rank_quotientSupHomology_le hS hLK hK' hj) hfin⟩⟩

include hG in
/-- **Theorem III.4.3** (p. 127). Suppose that `K` is a finite-dimensional regular
`G`-complex and `L ⊂ K` an invariant subcomplex. Assume that `rk H(K, L; 𝔽_p) < ∞` and let
`χ(K, L) = ∑ (−1)^i rk H_i(K, L; 𝔽_p)`. Then the Euler characteristics of `(K^G, L^G)` and
`(K*, L*)` are defined (their total ranks are finite), and
`χ(K, L) + (p − 1) χ(K^G, L^G) = p χ(K*, L*)`. In particular, `χ(K^G, L^G) ≡ χ(K, L) (mod p)`. -/
theorem theorem_III_4_3 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hK : K.dimension < ⊤)
    (hfin : letI := orbitLinearOrder G V
      ∑' j, rankENat (ZMod p) (relHomology K L p j) < ⊤) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    ∑' j, rankENat (ZMod p) (fixedHomology K L p G j) < ⊤ ∧
      ∑' j, rankENat (ZMod p)
        ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology j) < ⊤ ∧
      homologyEulerChar (relChainComplex K L (ZMod p)) +
          ((p : ℤ) - 1) *
            homologyEulerChar (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)) =
        (p : ℤ) * homologyEulerChar (relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)) ∧
      homologyEulerChar (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)) ≡
        homologyEulerChar (relChainComplex K L (ZMod p)) [ZMOD p] := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  have hS := SmithHypotheses.of_isRegularAction (K := K) hG hg
  have hK' := AbstractSimplicialComplex.dimension_lt_top_iff.mp hK
  exact ⟨(floyd_euler hS hLK hK' hfin).1, (floyd_euler hS hLK hK' hfin).2.1,
    (floyd_euler hS hLK hK' hfin).2.2, floyd_euler_modEq hS hLK hK' hfin⟩

include hG in
/-- **Theorem III.4.3 for finite complexes, by counting simplices** (p. 127). For a
finite regular `G`-complex `K` and an invariant subcomplex `L ⊂ K`,
`χ(K, L) + (p − 1) χ(K^G, L^G) = p χ(K*, L*)` (coefficients in `𝔽_p`). The simplices of `K` not
fixed by `G` fall into orbits of `p` simplices, the simplices of `K*` are the orbits, and the
Euler characteristic of a finite complex is the alternating count of its simplices. -/
theorem eulerChar_formula_of_finite [Finite V] (hLK : L ≤ K.toPreAbstractSimplicialComplex) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    homologyEulerChar (relChainComplex K L (ZMod p)) +
        ((p : ℤ) - 1) *
          homologyEulerChar (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)) =
      (p : ℤ) * homologyEulerChar (relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  exact floyd_euler_of_finite hLK hG (ZMod p)

end CompactTransformationGroups
