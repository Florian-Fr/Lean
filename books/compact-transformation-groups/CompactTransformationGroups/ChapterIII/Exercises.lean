module

public import TopComb.Smith.QuotientSphere
public import TopComb.Smith.FreeCyclic
public import TopComb.Smith.EdgeCondition

/-!
# Chapter III: exercises

Bredon, *Introduction to Compact Transformation Groups*, pp. 166–167. Chains are TauCeti's ordered
chains for the canonical orbit-compatible vertex order (`TopComb.Smith.orbitLinearOrder`), as in
Sections III.2 and III.3; "finite-dimensional" is `K.dimension < ⊤`.

* Exercise III.3, mod `p` part: `exercise_III_3`.
* Exercise III.4: `exercise_III_4`.
* Exercise III.5: `exercise_III_5`.
-/

@[expose] public section

noncomputable section

open TauCeti AbstractSimplicialComplex TopComb TopComb.Smith

namespace CompactTransformationGroups

universe u v

section QuotientSphere

variable {V : Type u} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
  (G : Type*) [Group G] [MulAction G V] [IsRegularAction K G] [IsInvariant L G]
  {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) (g : G) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hG hg in
/-- **Exercise III.3**, mod `p` part (p. 167). Let `K` be a finite-dimensional regular
`G`-complex which is a mod `p` homology `n`-sphere, and suppose that `K^G` is a mod `p` homology
`r`-sphere, `r < n`. Then `H_i(K/G; 𝔽_p) ≅ 𝔽_p` for `i = 0` and for `r + 2 ≤ i ≤ n`, and
`H_i(K/G; 𝔽_p) = 0` otherwise; here `≅ 𝔽_p` and `= 0` are stated as rank `1` and rank `0`. The
case `r = −1` is `K^G = ∅`, where the formula reads `H_i(K/G; 𝔽_p) ≅ 𝔽_p` for `0 ≤ i ≤ n`. -/
theorem exercise_III_3 (hK : K.dimension < ⊤) {n : ℕ}
    (hsph : letI := orbitLinearOrder G V; IsModHomologySphere p K n) :
    letI := orbitQuotientLinearOrder G V
    (IsEmpty (MulAction.fixedPoints G V) → ∀ i : ℕ,
      rankENat (ZMod p) ((relChainComplex (K.quotient G) ⊥ (ZMod p)).homology i) =
        if i ≤ n then 1 else 0) ∧
    ∀ r < n, (letI := orbitLinearOrder G V; IsModHomologySphere p (fixedComplex G K) r) →
      ∀ i : ℕ, rankENat (ZMod p) ((relChainComplex (K.quotient G) ⊥ (ZMod p)).homology i) =
        if i = 0 ∨ (r + 2 ≤ i ∧ i ≤ n) then 1 else 0 := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have hS := SmithHypotheses.of_isRegularAction (K := K) hG hg
  have hK' := AbstractSimplicialComplex.dimension_lt_top_iff.mp hK
  exact ⟨fun _ i => rankENat_quotient_homology_of_isEmpty hS hK' hsph i,
    fun _ hrn hfix i => rankENat_quotient_homology_of_sphere hS hK' hsph hfix hrn i⟩

end QuotientSphere

section Exercise4

variable {V : Type u} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
  (G : Type*) [Group G] [Fintype G] [MulAction G V] [IsRegularAction K G] [IsInvariant L G]
  (g : G) (hg : ∀ h : G, h ∈ Subgroup.zpowers g) (R : Type v) [CommRing R]

include hg in
/-- **Exercise III.4** (p. 167). Let `G` be cyclic with generator `g`, `τ = 1 − g` and
`σ = 1 + g + ⋯ + g^{|G|−1}`, acting on the chains `C_n(K, L; R)` with coefficients in any
commutative ring `R`. If `G` has prime order and `L ⊇ K^G`, or if `G` acts freely on the set of
simplices of `K` not in `L`, then for `ρ = τ, ρ̄ = σ` and for `ρ = σ, ρ̄ = τ` the sequence 3.1
`0 → ρ̄C(K, L) → C(K, L) → ρC(K, L) → 0` is exact (here `C(K^G, L^G) = 0`). -/
theorem exercise_III_4 (n : ℕ)
    (hcase : ((Nat.card G).Prime ∧ fixedSubcomplex G K.toPreAbstractSimplicialComplex ≤ L) ∨
      ∀ h : G, ∀ s ∈ K, s ∉ L → s.map ⟨(h • ·), MulAction.injective h⟩ = s → h = 1) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    (Function.Injective (LinearMap.range (1 - chainRep (K := K) (L := L) R n g)).subtype ∧
        Function.Exact (LinearMap.range (1 - chainRep (K := K) (L := L) R n g)).subtype
          (normMap (K := K) (L := L) (G := G) R n).rangeRestrict ∧
        Function.Surjective (normMap (K := K) (L := L) (G := G) R n).rangeRestrict) ∧
      (Function.Injective (LinearMap.range (normMap (K := K) (L := L) (G := G) R n)).subtype ∧
        Function.Exact (LinearMap.range (normMap (K := K) (L := L) (G := G) R n)).subtype
          (1 - chainRep (K := K) (L := L) R n g).rangeRestrict ∧
        Function.Surjective (1 - chainRep (K := K) (L := L) R n g).rangeRestrict) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have hmono : SmulStrictMonoOnFaces K G :=
    smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA'
  rcases hcase with ⟨hp, hKL⟩ | hfree
  · exact smithSequence_exact_of_fixed_le hg hp IsRegularAction.conditionA' hmono hKL
  · refine smithSequence_exact_of_free hg hmono fun h c hc => ?_
    refine hfree h c.cell.1.1 c.cell.1.2 c.notMem ?_
    simpa only [RelCell.smul_cell_val] using congrArg (fun c : RelCell K L n => c.cell.1.1) hc

end Exercise4

section Exercise5

variable {V : Type u} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]
  [K.IsSimplicialAction G]

/-- **Exercise III.5** (p. 167). Consider the condition that whenever `(u, v)` and `(gu, v)` are
edges of `K` then `gu = u` or `gv = v` (`TopComb.Smith.EdgeCondition`; an edge `(u, v)` is a
pair of vertices of a common simplex, `u = v` allowed). This condition implies regularity, but
not conversely, and it always holds for the action on the second barycentric subdivision of
`K`. -/
theorem exercise_III_5 :
    (EdgeCondition K G → IsRegularAction K G) ∧
      (∃ (W H : Type) (_ : Group H) (_ : MulAction H W) (K' : AbstractSimplicialComplex W),
        Finite W ∧ Finite H ∧ IsRegularAction K' H ∧ ¬ EdgeCondition K' H) ∧
      letI := faceMulAction K G
      haveI : K.barycentricSubdivision.IsSimplicialAction G :=
        IsSimplicialAction.barycentricSubdivision
      letI := faceMulAction K.barycentricSubdivision G
      EdgeCondition K.barycentricSubdivision.barycentricSubdivision G :=
  ⟨isRegularAction_of_edgeCondition, exists_isRegularAction_not_edgeCondition,
    edgeCondition_sd_sd⟩

end Exercise5

end CompactTransformationGroups
