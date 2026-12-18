module

public import TopComb.Smith.SpecialHomology
public import TopComb.Smith.Cochains

/-!
# Chapter III, Section 3: Transformations of prime period

Bredon, *Introduction to Compact Transformation Groups*, pp. 122–126. `G` is a group of prime
order `p` (`Nat.card G = p`) with a fixed generator `g`, acting regularly on a simplicial complex
`K` (possibly infinite), and `L` is an invariant subcomplex. Coefficients are `𝔽_p = ZMod p`.
Chains are TauCeti's ordered chains for the canonical orbit-compatible order
(`TopComb.Smith.orbitLinearOrder`), so that `G` permutes oriented simplices without signs, as in
the book (p. 126).

Notation of the library (`TopComb.Smith`): `τ = 1 − g` on `C_n(K, L; 𝔽_p)` is `tauChain p g n`;
for `ρ = τ^i` the chain complex `ρ C(K, L)` is `smithChainComplex K L p g i`, and `σ = τ^{p−1}`
(`TopComb.Smith.tauOp_pow_pred`: `τ^{p−1} = 1 + g + ⋯ + g^{p−1}`). The map
`i : ρ̄ C(K, L) ⊕ C(K^G, L^G) → C(K, L)` is `smithSumInclusion`, `ρ : C(K, L) → ρ C(K, L)` is
`smithProjection`. `K* = K/G` is `K.quotient G`, `L*` is `preQuotient G L`, and `K^G ∪ L*` is the
image `preQuotient G (fixedSupSubcomplex G K L)` of the subcomplex `K^G ∪ L` of `K`.

* Theorem III.3.1: `theorem_III_3_1`.
* Definition III.3.2 (the Smith special homology groups `H^ρ(K, L; 𝔽_p)`):
  `TopComb.Smith.smithHomology`; `smithHomology_eq` unfolds it.
* Theorem III.3.3 (the Smith sequence): `theorem_III_3_3`.
* (3.4): `equation_III_3_4`; (3.5): `equation_III_3_5`; (3.6): `equation_III_3_6`;
  (3.7): `equation_III_3_7`; (3.8): `equation_III_3_8`.
* Cohomology with coefficients in a module `A` over `𝔽_p` is the homology of the cochains
  `Hom(C, A)` (`TopComb.Smith.relCohomology`, `TopComb.Smith.smithCohomology`,
  `TopComb.Smith.fixedCohomology`). (3.9): `equation_III_3_9`; (3.10): `equation_III_3_10`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex TopComb TopComb.Smith HomologicalComplex

namespace CompactTransformationGroups

universe u

variable {V : Type u} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
  (G : Type*) [Group G] [MulAction G V] [IsRegularAction K G] [IsInvariant L G]
  {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) (g : G) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

/-- **Theorem III.3.1** (p. 122). For `ρ = τ^i`, `1 ≤ i ≤ p − 1`, and `ρ̄ = τ^{p−i}`,
`0 → ρ̄ C(K, L) ⊕ C(K^G, L^G) → C(K, L) → ρ C(K, L) → 0` (coefficients in `𝔽_p`) is an exact
sequence of chain complexes, where `i` is the sum of the inclusions and `ρ : c ↦ ρc`. -/
theorem theorem_III_3_1 {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    (smithShortComplex K L p (SmithHypotheses.of_isRegularAction (K := K) hG hg) hi
      (hip.trans (Nat.sub_le p 1))).ShortExact := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  exact smithShortComplex_shortExact _ hi hip

omit [Fact p.Prime] in
/-- **Definition III.3.2** (p. 123). For `ρ = τ^i`, the Smith special homology group
`H^ρ_n(K, L; 𝔽_p)` is the homology of the chain complex `ρ C(K, L; 𝔽_p)` (not of
`ρ C(K, L; ℤ) ⊗ 𝔽_p`). -/
theorem smithHomology_eq [LinearOrder V] (i n : ℕ) :
    smithHomology K L p g i n = (smithChainComplex K L p g i).homology n :=
  rfl

/-- **Theorem III.3.3** (p. 123). For `ρ = τ^i`, `1 ≤ i ≤ p − 1`, there is an exact
triangle `H(K, L) → H^ρ(K, L) → H^ρ̄(K, L) ⊕ H(K^G, L^G) → H(K, L)` (coefficients in `𝔽_p`),
where `i_*` and `ρ_*` have degree `0` and `δ_*` has degree `−1`. -/
theorem theorem_III_3_3 {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    Function.Exact (smithHomologyInclusion (K := K) (L := L) (p := p) g (p - i) n)
        (smithHomologyProjection g i n) ∧
      Function.Exact (smithHomologyProjection (K := K) (L := L) g i (n + 1))
        (smithConnecting (SmithHypotheses.of_isRegularAction (K := K) hG hg) hi hip n) ∧
      Function.Exact
        (smithConnecting (L := L) (SmithHypotheses.of_isRegularAction (K := K) hG hg) hi hip n)
        (smithHomologyInclusion g (p - i) n) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have hS := SmithHypotheses.of_isRegularAction (K := K) hG hg
  exact ⟨exact_smithInclusion_smithProjection hS hi hip n,
    exact_smithProjection_smithConnecting hS hi hip n,
    exact_smithConnecting_smithInclusion hS hi hip n⟩

include hG hg in
/-- **(3.4)** (p. 124). `σ : C(K, L; 𝔽_p) → C(K, L; 𝔽_p)` has the same kernel as the
composition `C(K, L) → C(K, K^G ∪ L) → C(K*, K^G ∪ L*)`, so that its image is isomorphic, as a
chain complex, to `C(K*, K^G ∪ L*; 𝔽_p)` via `σc ↦ πj(c)`; hence
`H^σ(K, L; 𝔽_p) ≅ H(K*, K^G ∪ L*; 𝔽_p)`. -/
theorem equation_III_3_4 (hLK : L ≤ K.toPreAbstractSimplicialComplex) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    (∀ n, LinearMap.ker (tauChain (K := K) (L := L) p g n ^ (p - 1)) =
      LinearMap.ker (quotientFixedChainMap (K := K) (L := L) (G := G) (ZMod p) n)) ∧
    ∃ e : smithChainComplex K L p g (p - 1) ≅
        relChainComplex (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p),
      (∀ n (x : RelChain K L (ZMod p) n), (e.hom.f n).hom ⟨(tauChain p g n ^ (p - 1)) x, x, rfl⟩ =
        quotientFixedChainMap (ZMod p) n x) ∧
      ∀ n, Nonempty (smithHomology K L p g (p - 1) n ≅
        (relChainComplex (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L))
          (ZMod p)).homology n) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have hS := SmithHypotheses.of_isRegularAction (K := K) hG hg
  refine ⟨fun n => ?_, (sigmaChainIso hLK hS).symm, fun n x => ?_, fun n =>
    ⟨smithHomologySigmaIso hLK hS n⟩⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.congr_fun (sigma_eq_comp hLK hS) x,
      ← LinearMap.comp_assoc, LinearMap.comp_apply]
    exact ⟨fun h => (injective_iff_map_eq_zero _).mp (sigma_lift_injective hLK hS) _ h,
      fun h => by rw [h, map_zero]⟩
  · exact sigmaChainEquiv_symm_sigma hLK hS x

/-- **(3.5)** (p. 124). The ladder from the Smith sequence of `ρ = σ`
(`0 → τ C(K, L) ⊕ C(K^G, L^G) → C(K, L) → σ C(K, L) → 0`) to the sequence
`0 → C(K^G ∪ L*, L*) → C(K*, L*) → C(K*, K^G ∪ L*) → 0` of the triple commutes, with vertical
maps `0 + incl`, `π` and the isomorphism of (3.4); the bottom row is exact. Here
`C(K^G ∪ L*, L*)` is `C(K^G, L^G)`, mapped to `C(K*, L*)` by the inclusion followed by the
orbit map (the identification of `K^G` with its copy in `K*`). -/
theorem equation_III_3_5 (hLK : L ≤ K.toPreAbstractSimplicialComplex) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    smithSumInclusion (K := K) (L := L) (p := p) g (p - (p - 1)) ≫
        quotientChainComplexMap (G := G) (ZMod p) =
      prodChainComplex.snd _ _ ≫ quotientFixedInclusion (ZMod p) ∧
    smithProjection (K := K) (L := L) (p := p) g (p - 1) ≫
        (sigmaChainIso hLK (SmithHypotheses.of_isRegularAction (K := K) hG hg)).inv =
      quotientChainComplexMap (G := G) (ZMod p) ≫ quotientTripleProj K L G (ZMod p) ∧
    (quotientTripleShortComplex (K := K) (L := L) (G := G) hLK (ZMod p)).ShortExact := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  exact ⟨smithSquare_3_5_left, smithSquare_3_5_right hLK _,
    quotientTripleShortComplex_shortExact hLK _⟩

include hG hg in
/-- **(3.6)** (p. 124). For `p > 2` the ladder from the Smith sequence of `ρ = σ` to that
of `ρ = τ`, with vertical maps `τ^{p−2} ⊕ 0`, `τ^{p−2}` and the inclusion `σC ⊆ τC`,
commutes. -/
theorem equation_III_3_6 (hp : 2 < p) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    smithSumInclusion (K := K) (L := L) (p := p) g 1 ≫ relChainComplexTauPow g (p - 2) =
      (prodChainComplex.fst _ _ ≫ smithPowMap g (p - 2) (by omega) ≫ prodChainComplex.inl _ _) ≫
        smithSumInclusion g (p - 1) ∧
    smithProjection (K := K) (L := L) (p := p) g (p - 1) ≫ smithSigmaInclusion g (by omega) =
      relChainComplexTauPow g (p - 2) ≫ smithProjection g 1 := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  exact ⟨smithSquare_3_6_left (SmithHypotheses.of_isRegularAction (K := K) hG hg) hp,
    smithSquare_3_6_right hp⟩

/-- **(3.7)** (p. 124). The ladder from the Smith sequence of `ρ = τ` to that of `ρ = σ`,
with vertical maps `incl ⊕ 1`, `1` and `τ^{p−2}`, commutes. -/
theorem equation_III_3_7 [LinearOrder V] :
    smithSumInclusion (K := K) (L := L) (p := p) g (p - 1) ≫ 𝟙 _ =
      (prodChainComplex.fst _ _ ≫ smithSigmaInclusion g (j := 1)
          (Nat.le_sub_one_of_lt (Fact.out : p.Prime).one_lt) ≫ prodChainComplex.inl _ _ +
        prodChainComplex.snd _ _ ≫ prodChainComplex.inr _ _) ≫ smithSumInclusion g 1 ∧
    smithProjection (K := K) (L := L) (p := p) g 1 ≫ smithPowMap g (p - 2)
        (by have := (Fact.out : p.Prime).two_le; omega) =
      𝟙 _ ≫ smithProjection g (p - 1) :=
  ⟨smithSquare_3_7_left, smithSquare_3_7_right⟩

/-- **(3.8)** (p. 125). `0 → σ C(K, L) → τ^j C(K, L) → τ^{j+1} C(K, L) → 0` is exact for
`1 ≤ j ≤ p − 1`; hence the exact triangle `H^{τ^j}(K, L) → H^{τ^{j+1}}(K, L) → H^σ(K, L) →
H^{τ^j}(K, L)` (the map `H^{τ^{j+1}} → H^σ` of degree `−1`, the others of degree `0`). -/
theorem equation_III_3_8 {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p - 1) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    ∃ hS : (smithTauShortComplex K L p (SmithHypotheses.of_isRegularAction (K := K) hG hg)
        hjp).ShortExact,
      ∀ n, Function.Exact (homologyMap (smithSigmaInclusion (K := K) (L := L) g hjp) n).hom
          (homologyMap (smithTau (K := K) (L := L) (p := p) g j) n).hom ∧
        Function.Exact (homologyMap (smithTau (K := K) (L := L) (p := p) g j) (n + 1)).hom
          (hS.δ (n + 1) n rfl).hom ∧
        Function.Exact (hS.δ (n + 1) n rfl).hom
          (homologyMap (smithSigmaInclusion (K := K) (L := L) g hjp) n).hom := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have hS := smithTauShortComplex_shortExact (L := L)
    (SmithHypotheses.of_isRegularAction (K := K) hG hg) hj hjp
  exact ⟨hS, fun n => ⟨shortExact_exact_homologyMap₂ hS n, shortExact_exact_homologyMap₃ hS n,
    shortExact_exact_homologyMap₁ hS n⟩⟩

/-- **(3.9)** (p. 125). For `ρ = τ^i`, `1 ≤ i ≤ p − 1`, the Smith sequence dualizes to an exact
triangle `H^*(K, L) → H^*_ρ̄(K, L) ⊕ H^*(K^G, L^G) → H^*_ρ(K, L) → H^*(K, L)` of cohomology
groups, where `i^*` and `ρ^*` have degree `0` and `δ^*` has degree `+1`; the coefficients are any
module `A` over `𝔽_p`. -/
theorem equation_III_3_9 (A : ModuleCat.{u} (ZMod p)) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1)
    (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    Function.Exact (smithCohomologyProjection (K := K) (L := L) A g i n)
        (smithCohomologyInclusion A g (p - i) n) ∧
      Function.Exact (smithCohomologyInclusion (K := K) (L := L) A g (p - i) n)
        (smithCohomologyConnecting A (SmithHypotheses.of_isRegularAction (K := K) hG hg) hi hip
          n) ∧
      Function.Exact
        (smithCohomologyConnecting (L := L) A (SmithHypotheses.of_isRegularAction (K := K) hG hg)
          hi hip n)
        (smithCohomologyProjection A g i (n + 1)) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have hS := SmithHypotheses.of_isRegularAction (K := K) hG hg
  exact ⟨exact_smithCohomologyProjection_inclusion A hS hi hip n,
    exact_smithCohomologyInclusion_connecting A hS hi hip n,
    exact_smithCohomologyConnecting_projection A hS hi hip n⟩

include hG hg in
/-- **(3.10)** (p. 125). `H^*_σ(K, L) ≅ H^*(K*, K^G ∪ L*)`, dual to (3.4), for cohomology with
coefficients in any module `A` over `𝔽_p`. -/
theorem equation_III_3_10 (hLK : L ≤ K.toPreAbstractSimplicialComplex)
    (A : ModuleCat.{u} (ZMod p)) (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    Nonempty (smithCohomology K L p g (p - 1) A n ≅
      relCohomology (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p) A n) :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  ⟨smithCohomologySigmaIso hLK (SmithHypotheses.of_isRegularAction (K := K) hG hg) A n⟩

end CompactTransformationGroups
