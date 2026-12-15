module

public import TopComb.Smith.Spheres
public import TopComb.Smith.QuotientVanishing

/-!
# Chapter III, Section 5: Smith theorems and acyclic orbit spaces

Bredon, *Introduction to Compact Transformation Groups*, pp. 129–132. Homology is computed with
the canonical orbit-compatible vertex order (`TopComb.Smith.orbitLinearOrder`,
`TopComb.Smith.orbitQuotientLinearOrder`); "finite-dimensional" is `K.dimension < ⊤`.

Homology spheres and disks (pp. 129–130). `G` is a finite `p`-group (`IsPGroup p G`) acting
regularly on a finite-dimensional complex `K`, and homology has coefficients in `𝔽_p`. `K` is a
mod `p` homology `n`-sphere when `H(K; 𝔽_p) ≅ H(Sⁿ; 𝔽_p)` (`TopComb.Smith.IsModHomologySphere`),
and `(K, L)` is a mod `p` homology `n`-disk when `H_i(K, L; 𝔽_p) = 0` for `i ≠ n` and
`H_n(K, L; 𝔽_p) ≅ 𝔽_p` (`TopComb.Smith.IsModHomologyDisk`). The sphere of dimension `−1` is the
empty complex.

Acyclic orbit spaces (pp. 131–132). `G` is a finite group acting regularly on `K`. `K` is
*acyclic over `R`* (`TopComb.Smith.IsAcyclic K R`) when its reduced homology vanishes:
`H_i(K; R) = 0` for `i ≥ 1`, and the augmentation `C_0(K; R) → R` is onto with kernel the
boundaries (so `K` is nonempty and `H_0(K; R) ≅ R`). For an invariant subcomplex `L` of `K`
(`hLK : L ≤ K.toPreAbstractSimplicialComplex`) and a subgroup `P` of `G`, `(K^P, L^P)` is
`(fixedComplex P K, preFixedComplex P L)` and `(K*, L*)` is `(K.quotient G, preQuotient G L)`;
`H_i = 0` is stated as `Subsingleton`.

* Theorem III.5.1: `theorem_III_5_1`.
* Theorem III.5.2: `theorem_III_5_2`.
* Theorem III.5.4: `theorem_III_5_4`.
* Theorem III.5.5: `theorem_III_5_5`.
-/

@[expose] public section

noncomputable section

open TauCeti AbstractSimplicialComplex TopComb TopComb.Smith

namespace CompactTransformationGroups

universe u

section Spheres

variable {V : Type u} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [Finite G]
  [MulAction G V] [IsRegularAction K G] {p : ℕ} [Fact p.Prime]

/-- **Theorem III.5.1** (p. 129). If `G` is a `p`-group (`p` prime) and `K` is a
finite-dimensional regular `G`-complex which is a mod `p` homology `n`-sphere, then `K^G` is a
mod `p` homology `r`-sphere for some `−1 ≤ r ≤ n` (where `r = −1` means that `K^G` is empty). If
`p` is odd, then `n − r` is even. -/
theorem theorem_III_5_1 (hG : IsPGroup p G) (hK : K.dimension < ⊤) {n : ℕ}
    (hS : letI := orbitLinearOrder G V; IsModHomologySphere p K n) :
    letI := orbitLinearOrder G V
    (IsEmpty (MulAction.fixedPoints G V) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsModHomologySphere p (fixedComplex G K) r ∧ (p ≠ 2 → Even (n - r)) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  exact fixed_isModHomologySphere _ rfl hG K
    (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA')
    (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hS

/-- **Theorem III.5.2** (p. 130). Let `G` be a `p`-group (`p` prime), `K` a
finite-dimensional regular `G`-complex and `L` an invariant subcomplex. If `(K, L)` is a mod `p`
homology `n`-disk, then `(K^G, L^G)` is a mod `p` homology `r`-disk for some `0 ≤ r ≤ n`. If `p`
is odd, then `n − r` is even. -/
theorem theorem_III_5_2 (L : PreAbstractSimplicialComplex V) [IsInvariant L G]
    (hG : IsPGroup p G) (hK : K.dimension < ⊤) {n : ℕ}
    (hD : letI := orbitLinearOrder G V; IsModHomologyDisk p K L n) :
    letI := orbitLinearOrder G V
    ∃ r ≤ n, IsModHomologyDisk p (fixedComplex G K) (preFixedComplex G L) r ∧
      (p ≠ 2 → Even (n - r)) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  exact fixed_isModHomologyDisk _ rfl hG K L
    (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA')
    (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hD

end Spheres

/-- **Theorem III.5.4** (p. 131). Let `G` be any finite group and let `K` be a
finite-dimensional regular `G`-complex. Suppose that `K` is acyclic over the integers. Then `K/G`
is also acyclic over the integers. -/
theorem theorem_III_5_4 {V : Type u} (K : AbstractSimplicialComplex V) (G : Type*) [Group G]
    [Fintype G] [MulAction G V] [IsRegularAction K G] (hK : K.dimension < ⊤)
    (hac : letI := orbitLinearOrder G V; IsAcyclic K ℤ) :
    letI := orbitQuotientLinearOrder G V
    IsAcyclic (K.quotient G) ℤ :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  isAcyclic_quotient (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hac

/-- **Theorem III.5.5** (p. 132). Let `K` be a regular `G`-complex, `G` finite, and let
`L` be an invariant subcomplex. Assume that for a given prime `p`, `H_i(K^P, L^P; ℤ_p) = 0` for all
`i ≤ n` and all `p`-subgroups `P` of `G` (including `P = {e}`). Then `H_i(K*, L*; ℤ_p) = 0` for
`i ≤ n`. Moreover, if this holds for all primes `p` and also `H_i(K, L; ℤ) = 0` for `i ≤ n`, then
`H_i(K*, L*; ℤ) = 0` for `i ≤ n`. -/
theorem theorem_III_5_5 {V : Type u} (K : AbstractSimplicialComplex V) (G : Type*) [Group G]
    [Fintype G] [MulAction G V] [IsRegularAction K G] (L : PreAbstractSimplicialComplex V)
    [IsInvariant L G] (hLK : L ≤ K.toPreAbstractSimplicialComplex) (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    (∀ p : ℕ, p.Prime →
      (∀ P : Subgroup G, IsPGroup p P → ∀ i ≤ n, Subsingleton
        ((relChainComplex (fixedComplex P K) (preFixedComplex P L) (ZMod p)).homology i)) →
      ∀ i ≤ n, Subsingleton
        ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology i)) ∧
    ((∀ p : ℕ, p.Prime → ∀ P : Subgroup G, IsPGroup p P → ∀ i ≤ n, Subsingleton
        ((relChainComplex (fixedComplex P K) (preFixedComplex P L) (ZMod p)).homology i)) →
      (∀ i ≤ n, Subsingleton ((relChainComplex K L ℤ).homology i)) →
      ∀ i ≤ n, Subsingleton ((relChainComplex (K.quotient G) (preQuotient G L) ℤ).homology i)) :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  ⟨fun p hp hyp => haveI : Fact p.Prime := ⟨hp⟩
      quotient_subsingleton_homology_of_pSubgroups hLK p n hyp,
    fun hyp hint => quotient_subsingleton_homology_int_of_pSubgroups hLK n hyp hint⟩

end CompactTransformationGroups
