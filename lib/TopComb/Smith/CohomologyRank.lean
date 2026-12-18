module

public import TopComb.Smith.Cochains
public import TopComb.Smith.Floyd
public import TopComb.Smith.Spheres
public import TopComb.Smith.RankEngine
public import TauCeti.Algebra.Homology.Kronecker
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky

@[expose] public section

/-!
# Ranks of cohomology and the cohomology forms of Sections III.4 and III.5

Bredon, *Introduction to Compact Transformation Groups*, p. 129: "There is no difficulty in
proving these results, and those of the next section, using cohomology rather than homology."

* **Ranks of cohomology over a field** (`Smith.rankENat_cohomology_eq`,
  `Smith.finrank_cohomology_eq`): for a chain complex `X` of vector spaces over a field `k`, the
  Kronecker map is an isomorphism `H^n(Hom(X, k)) ≅ Hom(H_n(X), k)`
  (`Smith.cohomologyDualEquiv`), and the dual of a vector space has the same rank in `ℕ∞` (the
  Erdős–Kaplansky theorem for infinite rank). The coefficient module `k` is
  `Smith.fieldCoeff k`, the field lifted to the universe of the chains.
* **Theorem III.4.1 in cohomology** (`Smith.floyd_rank_inequality_cohomology`), for any
  coefficient module `A` over `𝔽_p`: Floyd's descending induction (`TopComb.floyd_engine`)
  applied to the cohomology Smith sequence (3.9); with (3.10),
  `Smith.rank_quotientSupCohomology_le`.
* **Theorem III.4.3 in cohomology** (`Smith.floyd_euler_cohomology`), with
  `χ(K, L) = ∑ (−1)^i rk H^i(K, L; 𝔽_p)` (`Smith.cohomologyEulerChar`).
* **Theorems III.5.1 and III.5.2 in cohomology** (`Smith.fixed_isModCohomologySphere`,
  `Smith.fixed_isModCohomologyDisk`) for mod `p` cohomology spheres and disks
  (`Smith.IsModCohomologySphere`, `Smith.IsModCohomologyDisk`).
-/

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex HomologicalComplex

namespace TopComb.Smith

universe u v w

section Kronecker

/-- **The ring as a coefficient module** in the universe `max v w`: `ULift k`, so that it can
be the coefficient object of cochains of complexes in `ModuleCat.{max v w} k` (the book's `𝔽_p`
for `k = ZMod p`). -/
abbrev fieldCoeff (k : Type v) [Ring k] : ModuleCat.{max v w} k :=
  ModuleCat.of k (ULift.{w} k)

variable (k : Type v) [Field k]

/-- **Every vector space is an injective module** (Baer's criterion: an ideal of a field is `0`
or the field). -/
theorem module_injective_of_field (M : Type w) [AddCommGroup M] [Module k M] :
    Module.Injective k M :=
  Module.Baer.injective fun I g => by
    rcases Ideal.eq_bot_or_top I with rfl | rfl
    · refine ⟨0, fun x hx => ?_⟩
      obtain rfl := (Submodule.mem_bot k).1 hx
      rw [(Submodule.mk_eq_zero _ hx).2 rfl, map_zero, map_zero]
    · exact ⟨g ∘ₗ (LinearEquiv.ofTop (⊤ : Ideal k) rfl).symm.toLinearMap, fun _ _ => rfl⟩

instance : Injective (fieldCoeff.{v, w} k) :=
  have := module_injective_of_field k (ULift.{w} k)
  Module.injective_object_of_injective_module k (ULift.{w} k)

variable {k}

/-- **The Kronecker isomorphism** `H^n(Hom(X, k)) ≅ Hom(H_n(X), k)` for a chain complex `X` of
vector spaces over `k`: the universal coefficient theorem for a field. -/
def cohomologyDualEquiv (X : ChainComplex (ModuleCat.{max v w} k) ℕ) (n : ℕ) :
    (X.linearYonedaObj k (fieldCoeff.{v, w} k)).homology n ≃ₗ[k]
      Module.Dual k (X.homology n) :=
  (TauCeti.ChainComplex.kroneckerEquiv k X (fieldCoeff.{v, w} k) n).trans
    (ModuleCat.homLinearEquiv.trans (LinearEquiv.congrRight ULift.moduleEquiv))

/-- **The dual of a vector space has the same rank in `ℕ∞`**: equal finite ranks, and infinite
rank for the dual of a space of infinite rank (Erdős–Kaplansky). -/
theorem rankENat_dual (M : Type w) [AddCommGroup M] [Module k M] :
    rankENat k (Module.Dual k M) = rankENat k M := by
  by_cases h : FiniteDimensional k M
  · rw [rankENat_eq_finrank, rankENat_eq_finrank, Subspace.dual_finrank_eq]
  · have hM : Cardinal.aleph0 ≤ Module.rank k M := by
      rw [← not_lt]
      exact fun hlt => h (Module.rank_lt_aleph0_iff.mp hlt)
    have hD := lift_rank_lt_rank_dual hM
    have hD' : Cardinal.aleph0 ≤ Module.rank k (Module.Dual k M) := by
      refine le_trans ?_ hD.le
      rw [← Cardinal.lift_aleph0.{v, w}]
      exact Cardinal.lift_le.mpr hM
    rw [rankENat, rankENat, Cardinal.toENat_eq_top.mpr hM, Cardinal.toENat_eq_top.mpr hD']

/-- **`rk H^n(Hom(X, k)) = rk H_n(X)`** in `ℕ∞`, for a chain complex `X` of vector spaces over a
field `k`. -/
theorem rankENat_cohomology_eq (X : ChainComplex (ModuleCat.{max v w} k) ℕ) (n : ℕ) :
    rankENat k ((X.linearYonedaObj k (fieldCoeff.{v, w} k)).homology n) =
      rankENat k (X.homology n) := by
  rw [← rankENat_dual (X.homology n)]
  exact rankENat_congr (cohomologyDualEquiv X n)

/-- **`dim H^n(Hom(X, k)) = dim H_n(X)`** (both `0` in infinite dimension). -/
theorem finrank_cohomology_eq (X : ChainComplex (ModuleCat.{max v w} k) ℕ) (n : ℕ) :
    Module.finrank k ((X.linearYonedaObj k (fieldCoeff.{v, w} k)).homology n) =
      Module.finrank k (X.homology n) := by
  rw [(cohomologyDualEquiv X n).finrank_eq, Subspace.dual_finrank_eq]

/-- `H^n(Hom(X, k))` is finite-dimensional when `H_n(X)` is. -/
theorem finiteDimensional_cohomology (X : ChainComplex (ModuleCat.{max v w} k) ℕ) (n : ℕ)
    [FiniteDimensional k (X.homology n)] :
    FiniteDimensional k ((X.linearYonedaObj k (fieldCoeff.{v, w} k)).homology n) :=
  (cohomologyDualEquiv X n).symm.finiteDimensional

/-- **The Euler characteristic of a cochain complex** `∑ (−1)^j dim H^j(X)` (a `finsum`). -/
def cohomologyEulerChar (X : CochainComplex (ModuleCat.{w} k) ℕ) : ℤ :=
  ∑ᶠ j : ℕ, (-1) ^ j * (Module.finrank k (X.homology j) : ℤ)

/-- The Euler characteristic of `Hom(X, k)` is that of `X`. -/
theorem cohomologyEulerChar_eq_homologyEulerChar (X : ChainComplex (ModuleCat.{max v w} k) ℕ) :
    cohomologyEulerChar (X.linearYonedaObj k (fieldCoeff.{v, w} k)) = homologyEulerChar X :=
  finsum_congr fun j => by rw [finrank_cohomology_eq]

end Kronecker

section Vanishing

variable {R : Type v} [Ring R]

/-- The homology of a cochain complex vanishes in a degree where the complex vanishes. -/
theorem subsingleton_cohomology_of_subsingleton (X : CochainComplex (ModuleCat.{w} R) ℕ)
    (n : ℕ) (h : Subsingleton (X.X n)) : Subsingleton (X.homology n) :=
  ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ (X.sc n)
    (@ModuleCat.isZero_of_subsingleton _ _ (X.X n) h))

/-- The cochains `Hom(X_n, A)` vanish where `X_n` vanishes. -/
theorem subsingleton_linearYonedaObj {R : Type v} [CommRing R]
    (X : ChainComplex (ModuleCat.{w} R) ℕ) (A : ModuleCat.{w} R) (n : ℕ)
    (h : Subsingleton (X.X n)) : Subsingleton ((X.linearYonedaObj R A).X n) :=
  ⟨fun f g => ModuleCat.hom_ext (LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero])⟩

end Vanishing

section RankInequality

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ} {g : G} (A : ModuleCat.{u} (ZMod p))
  {N : ℕ}

theorem subsingleton_relCohomology (hN : ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hn : N ≤ n) :
    Subsingleton (relCohomology K L (ZMod p) A n) :=
  subsingleton_cohomology_of_subsingleton _ n
    (subsingleton_linearYonedaObj _ A n (subsingleton_relChain (L := L) _ hN hn))

theorem subsingleton_smithCohomology (i : ℕ) (hN : ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hn : N ≤ n) :
    Subsingleton (smithCohomology K L p g i A n) := by
  refine subsingleton_cohomology_of_subsingleton _ n (subsingleton_linearYonedaObj _ A n ?_)
  have := subsingleton_relChain (L := L) (ZMod p) hN hn
  exact (inferInstance : Subsingleton (smithChains (K := K) (L := L) p g i n))

omit [K.IsSimplicialAction G] [IsInvariant L G] in
theorem subsingleton_fixedCohomology (hN : ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hn : N ≤ n) :
    Subsingleton (fixedCohomology K L p G A n) :=
  subsingleton_relCohomology A (card_le_of_mem_fixedComplex hN) hn

variable [Fact p.Prime]

/-- The inequality of the cohomology Smith sequence (Bredon, (3.9)): exactness of
`H^m(K, L) → H^m_ρ(K, L) ⊕ H^m(K^G, L^G) → H^{m+1}_ρ̄(K, L)` gives
`rk H^m_ρ + rk H^m(K^G, L^G) ≤ rk H^{m+1}_ρ̄ + rk H^m(K, L)`. -/
theorem rank_smithCohomology_step (hS : SmithHypotheses K p g) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) (m : ℕ) :
    rankENat (ZMod p) (smithCohomology K L p g i A m) +
        rankENat (ZMod p) (fixedCohomology K L p G A m) ≤
      rankENat (ZMod p) (smithCohomology K L p g (p - i) A (m + 1)) +
        rankENat (ZMod p) (relCohomology K L (ZMod p) A m) := by
  have h := rankENat_le_of_exact
    (exact_smithCohomologyInclusion_connecting (L := L) A hS (i := p - i) (by omega) (by omega) m)
  rw [rankENat_prod] at h
  rw [show p - (p - i) = i by omega] at h
  rw [add_comm (rankENat (ZMod p) (smithCohomology K L p g (p - i) A (m + 1)))]
  exact h

/-- **Theorem III.4.1 in cohomology** (Bredon, pp. 126 and 129): for a finite-dimensional
complex, `ρ = τ^i`, `1 ≤ i ≤ p − 1`, and any coefficient module `A` over `𝔽_p`,
`rk H^n_ρ(K, L; A) + ∑_{j ≥ n} rk H^j(K^G, L^G; A) ≤ ∑_{j ≥ n} rk H^j(K, L; A)` in `ℕ∞`. -/
theorem floyd_rank_inequality_cohomology (hS : SmithHypotheses K p g)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    rankENat (ZMod p) (smithCohomology K L p g i A n) +
        ∑' j : Set.Ici n, rankENat (ZMod p) (fixedCohomology K L p G A j) ≤
      ∑' j : Set.Ici n, rankENat (ZMod p) (relCohomology K L (ZMod p) A j) := by
  obtain ⟨N, hN⟩ := hK
  refine floyd_engine (a := fun i m => rankENat (ZMod p) (smithCohomology K L p g i A m))
    (fun i hi hip m => rank_smithCohomology_step A hS hi hip m) ⟨N, fun i _ _ j hj => ?_⟩ hi hip n
  have := subsingleton_smithCohomology (L := L) (g := g) A i hN hj
  exact rankENat_eq_zero

/-- The rank of `H^n_ρ` is bounded by the total rank of `H^*(K, L; A)` above `n`. -/
theorem rank_smithCohomology_le (hS : SmithHypotheses K p g) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    rankENat (ZMod p) (smithCohomology K L p g i A n) ≤
      ∑' j : Set.Ici n, rankENat (ZMod p) (relCohomology K L (ZMod p) A j) :=
  le_trans le_self_add (floyd_rank_inequality_cohomology A hS hK hi hip n)

end RankInequality

section Quotient

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime]
  {g : G} (A : ModuleCat.{u} (ZMod p))

/-- **Theorem III.4.1 in cohomology**, last statement (Bredon, p. 127): by (3.10),
`rk H^j(K*, L* ∪ K^G; A) ≤ ∑_{i ≥ n} rk H^i(K, L; A)` for `j ≥ n`. -/
theorem rank_quotientSupCohomology_le (hS : SmithHypotheses K p g)
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n j : ℕ}
    (hnj : n ≤ j) :
    rankENat (ZMod p) (relCohomology (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L))
      (ZMod p) A j) ≤
      ∑' i : Set.Ici n, rankENat (ZMod p) (relCohomology K L (ZMod p) A i) := by
  have hp2 := (Fact.out : p.Prime).two_le
  rw [← rankENat_congr (smithCohomologySigmaIso hLK hS A j).toLinearEquiv]
  refine (rank_smithCohomology_le A hS hK (by omega) le_rfl j).trans ?_
  obtain ⟨N, hN⟩ := hK
  have hv : ∀ i, N ≤ i → rankENat (ZMod p) (relCohomology K L (ZMod p) A i) = 0 := fun i hi => by
    have := subsingleton_relCohomology (L := L) A hN hi
    exact rankENat_eq_zero
  rw [tsum_Ici_eq_sum_Ico (f := fun i => rankENat (ZMod p) (relCohomology K L (ZMod p) A i)) j N hv,
    tsum_Ici_eq_sum_Ico (f := fun i => rankENat (ZMod p) (relCohomology K L (ZMod p) A i)) n N hv]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hnj)

end Quotient

section FieldCoefficients

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ} [Fact p.Prime] {g : G}

/-- `rk H^n(K, L; 𝔽_p) = rk H_n(K, L; 𝔽_p)`. -/
theorem rankENat_relCohomology (n : ℕ) :
    rankENat (ZMod p) (relCohomology K L (ZMod p) (fieldCoeff.{0, u} (ZMod p)) n) =
      rankENat (ZMod p) (relHomology K L p n) :=
  rankENat_cohomology_eq _ n

/-- `rk H^n_ρ(K, L; 𝔽_p) = rk H^ρ_n(K, L; 𝔽_p)`. -/
theorem rankENat_smithCohomology (i n : ℕ) :
    rankENat (ZMod p) (smithCohomology K L p g i (fieldCoeff.{0, u} (ZMod p)) n) =
      rankENat (ZMod p) (smithHomology K L p g i n) :=
  rankENat_cohomology_eq _ n

omit [K.IsSimplicialAction G] [IsInvariant L G] in
/-- `rk H^n(K^G, L^G; 𝔽_p) = rk H_n(K^G, L^G; 𝔽_p)`. -/
theorem rankENat_fixedCohomology (n : ℕ) :
    rankENat (ZMod p) (fixedCohomology K L p G (fieldCoeff.{0, u} (ZMod p)) n) =
      rankENat (ZMod p) (fixedHomology K L p G n) :=
  rankENat_cohomology_eq _ n

end FieldCoefficients

section Euler

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime]
  {g : G}

/-- **Theorem III.4.3 in cohomology** (Bredon, pp. 127 and 129): for a finite-dimensional
regular `G`-complex `K`, an invariant subcomplex `L ⊆ K` and `rk H^*(K, L; 𝔽_p) < ∞`, the groups
`H^*(K^G, L^G; 𝔽_p)` and `H^*(K*, L*; 𝔽_p)` have finite rank, and
`χ(K, L) + (p − 1) χ(K^G, L^G) = p χ(K*, L*)` for the cohomological Euler characteristics. -/
theorem floyd_euler_cohomology (hS : SmithHypotheses K p g)
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p)
      (relCohomology K L (ZMod p) (fieldCoeff.{0, u} (ZMod p)) j) < ⊤) :
    ∑' j, rankENat (ZMod p) (fixedCohomology K L p G (fieldCoeff.{0, u} (ZMod p)) j) < ⊤ ∧
      ∑' j, rankENat (ZMod p) (relCohomology (K.quotient G) (preQuotient G L) (ZMod p)
        (fieldCoeff.{0, u} (ZMod p)) j) < ⊤ ∧
      cohomologyEulerChar (relCochainComplex K L (ZMod p) (fieldCoeff.{0, u} (ZMod p))) +
          ((p : ℤ) - 1) * cohomologyEulerChar (relCochainComplex (fixedComplex G K)
            (preFixedComplex G L) (ZMod p) (fieldCoeff.{0, u} (ZMod p))) =
        (p : ℤ) * cohomologyEulerChar (relCochainComplex (K.quotient G) (preQuotient G L)
          (ZMod p) (fieldCoeff.{0, u} (ZMod p))) := by
  have hfin' : ∑' j, rankENat (ZMod p) (relHomology K L p j) < ⊤ := by
    simpa only [rankENat_relCohomology] using hfin
  have h := floyd_euler hS hLK hK hfin'
  refine ⟨?_, ?_, ?_⟩
  · simpa only [rankENat_fixedCohomology] using h.1
  · calc _ = ∑' j, rankENat (ZMod p)
          ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology j) :=
          tsum_congr fun j => rankENat_cohomology_eq _ j
      _ < ⊤ := h.2.1
  · rw [cohomologyEulerChar_eq_homologyEulerChar, cohomologyEulerChar_eq_homologyEulerChar,
      cohomologyEulerChar_eq_homologyEulerChar]
    exact h.2.2

/-- **Theorem III.4.3 in cohomology**, the congruence: `χ(K^G, L^G) ≡ χ(K, L) (mod p)` for the
cohomological Euler characteristics. -/
theorem floyd_euler_cohomology_modEq (hS : SmithHypotheses K p g)
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p)
      (relCohomology K L (ZMod p) (fieldCoeff.{0, u} (ZMod p)) j) < ⊤) :
    cohomologyEulerChar (relCochainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)
        (fieldCoeff.{0, u} (ZMod p))) ≡
      cohomologyEulerChar (relCochainComplex K L (ZMod p) (fieldCoeff.{0, u} (ZMod p)))
        [ZMOD p] := by
  simp only [rankENat_relCohomology] at hfin
  rw [cohomologyEulerChar_eq_homologyEulerChar, cohomologyEulerChar_eq_homologyEulerChar]
  exact floyd_euler_modEq hS hLK hK hfin

end Euler

section Spheres

variable (p : ℕ)

/-- `K` is a **mod `p` cohomology `n`-sphere** (Bredon, pp. 129 and 132):
`H^*(K; 𝔽_p) ≅ H^*(Sⁿ; 𝔽_p)`, that is, `H^i(K; 𝔽_p)` has rank `1` for `i = 0` and `i = n`
(rank `2` in degree `0` if `n = 0`) and `0` otherwise. -/
def IsModCohomologySphere {κ : Type u} [LinearOrder κ] (K : AbstractSimplicialComplex κ)
    (n : ℕ) : Prop :=
  ∀ i, rankENat (ZMod p) (relCohomology K ⊥ (ZMod p) (fieldCoeff.{0, u} (ZMod p)) i) =
    (((if i = 0 then 1 else 0) + (if i = n then 1 else 0) : ℕ) : ℕ∞)

/-- `(K, L)` is a **mod `p` cohomology `n`-disk**: `H^i(K, L; 𝔽_p) = 0` for `i ≠ n` and
`H^n(K, L; 𝔽_p) ≅ 𝔽_p`. -/
def IsModCohomologyDisk {κ : Type u} [LinearOrder κ] (K : AbstractSimplicialComplex κ)
    (L : PreAbstractSimplicialComplex κ) (n : ℕ) : Prop :=
  ∀ i, rankENat (ZMod p) (relCohomology K L (ZMod p) (fieldCoeff.{0, u} (ZMod p)) i) =
    ((if i = n then 1 else 0 : ℕ) : ℕ∞)

variable {p} [Fact p.Prime]

/-- A mod `p` cohomology sphere is a mod `p` homology sphere, and conversely. -/
theorem isModCohomologySphere_iff {κ : Type u} [LinearOrder κ] (K : AbstractSimplicialComplex κ)
    (n : ℕ) : IsModCohomologySphere p K n ↔ IsModHomologySphere p K n := by
  simp only [IsModCohomologySphere, IsModHomologySphere, relCohomology, rankENat_cohomology_eq]

/-- A mod `p` cohomology disk is a mod `p` homology disk, and conversely. -/
theorem isModCohomologyDisk_iff {κ : Type u} [LinearOrder κ] (K : AbstractSimplicialComplex κ)
    (L : PreAbstractSimplicialComplex κ) (n : ℕ) :
    IsModCohomologyDisk p K L n ↔ IsModHomologyDisk p K L n := by
  simp only [IsModCohomologyDisk, IsModHomologyDisk, relCohomology, rankENat_cohomology_eq]

/-- **Theorem III.5.1 in cohomology** (Bredon, pp. 129 and 132): if `G` is a `p`-group and `K`
is a finite-dimensional regular `G`-complex which is a mod `p` cohomology `n`-sphere, then `K^G`
is empty (and `n` is odd if `p` is odd) or a mod `p` cohomology `r`-sphere for some `r ≤ n`, with
`n − r` even if `p` is odd. -/
theorem fixed_isModCohomologySphere {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {ι : Type u} [LinearOrder ι] [MulAction G ι] (K : AbstractSimplicialComplex ι)
    [IsRegularAction K G] (hmono : SmulStrictMonoOnFaces K G) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    {n : ℕ} (hsph : IsModCohomologySphere p K n) :
    (IsEmpty (MulAction.fixedPoints G ι) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsModCohomologySphere p (fixedComplex G K) r ∧ (p ≠ 2 → Even (n - r)) := by
  simp only [isModCohomologySphere_iff] at hsph ⊢
  exact fixed_isModHomologySphere _ rfl hG K hmono hK hsph

/-- **Theorem III.5.2 in cohomology** (Bredon, pp. 130 and 132): if `G` is a `p`-group, `K` a
finite-dimensional regular `G`-complex, `L` an invariant subcomplex and `(K, L)` a mod `p`
cohomology `n`-disk, then `(K^G, L^G)` is a mod `p` cohomology `r`-disk for some `r ≤ n`, with
`n − r` even if `p` is odd. -/
theorem fixed_isModCohomologyDisk {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {ι : Type u} [LinearOrder ι] [MulAction G ι] (K : AbstractSimplicialComplex ι)
    [IsRegularAction K G] (L : PreAbstractSimplicialComplex ι) [IsInvariant L G]
    (hmono : SmulStrictMonoOnFaces K G) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hdisk : IsModCohomologyDisk p K L n) :
    ∃ r ≤ n, IsModCohomologyDisk p (fixedComplex G K) (preFixedComplex G L) r ∧
      (p ≠ 2 → Even (n - r)) := by
  simp only [isModCohomologyDisk_iff] at hdisk ⊢
  exact fixed_isModHomologyDisk _ rfl hG K L hmono hK hdisk

end Spheres

end TopComb.Smith
