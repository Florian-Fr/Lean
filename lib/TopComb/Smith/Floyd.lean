module

public import TopComb.Smith.SpecialHomology
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Data.ENat.BigOperators
public import TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex

@[expose] public section

/-!
# Floyd's theorems on ranks and Euler characteristics

Bredon, *Introduction to Compact Transformation Groups*, Section III.4 (pp. 126–129). `G` has
prime order `p`, acts regularly on a finite-dimensional (possibly infinite) complex `K`, and `L` is
an invariant subcomplex; coefficients are `𝔽_p` and ranks are taken in `ℕ∞`
(`TopComb.rankENat`), so that infinite ranks are allowed.

* **Theorem III.4.1** (`Smith.floyd_rank_inequality`): for `ρ = τ^i`, `1 ≤ i ≤ p − 1`,
  `rk H^ρ_n(K, L) + ∑_{j ≥ n} rk H_j(K^G, L^G) ≤ ∑_{j ≥ n} rk H_j(K, L)`. The proof is the book's
  chain of inequalities (4.2), arranged as a descending induction on `n` in which no cancellation
  in `ℕ∞` is needed (`Smith.rank_smithHomology_add_sum_le`).
* **Theorem III.4.3** (`Smith.floyd_euler`): if moreover `rk H(K, L) < ∞`, then
  `rk H(K^G, L^G) < ∞`, `rk H(K*, L*) < ∞` and `χ(K, L) + (p − 1) χ(K^G, L^G) = p χ(K*, L*)`,
  so that `χ(K^G, L^G) ≡ χ(K, L) (mod p)`.
-/

noncomputable section

open Finsupp CategoryTheory TauCeti AbstractSimplicialComplex HomologicalComplex

namespace TopComb.Smith

universe u

section Vanishing

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {N n : ℕ}

/-- A complex whose faces have at most `N` vertices has no cells of dimension `≥ N`. -/
theorem isEmpty_relCell (hN : ∀ s ∈ K, s.card ≤ N) (hn : N ≤ n) : IsEmpty (RelCell K L n) :=
  ⟨fun c => by have := hN _ c.cell.1.2; have := c.cell.2; omega⟩

theorem subsingleton_relChain (R : Type*) [Ring R] (hN : ∀ s ∈ K, s.card ≤ N) (hn : N ≤ n) :
    Subsingleton (RelChain K L R n) := by
  have := isEmpty_relCell (L := L) hN hn
  infer_instance

variable [LinearOrder ι]

theorem subsingleton_relHomology (R : Type*) [Ring R] (hN : ∀ s ∈ K, s.card ≤ N) (hn : N ≤ n) :
    Subsingleton ((relChainComplex K L R).homology n) :=
  subsingleton_homology_of_subsingleton _ n (subsingleton_relChain (L := L) R hN hn)

variable {G : Type*} [Group G] [MulAction G ι] [K.IsSimplicialAction G] [IsInvariant L G]
  {p : ℕ}

theorem subsingleton_smithHomology (g : G) (i : ℕ) (hN : ∀ s ∈ K, s.card ≤ N) (hn : N ≤ n) :
    Subsingleton (smithHomology K L p g i n) := by
  refine subsingleton_homology_of_subsingleton _ n ?_
  have := subsingleton_relChain (L := L) (ZMod p) hN hn
  exact (inferInstance : Subsingleton (smithChains (K := K) (L := L) p g i n))

omit [LinearOrder ι] [K.IsSimplicialAction G] [IsInvariant L G] in
/-- The faces of `K^G` are faces of `K`. -/
theorem card_le_of_mem_fixedComplex (hN : ∀ s ∈ K, s.card ≤ N) :
    ∀ s ∈ fixedComplex G K, s.card ≤ N := fun s hs => by
  rw [mem_fixedComplex_iff] at hs
  simpa using hN _ hs

omit [LinearOrder ι] [K.IsSimplicialAction G] [IsInvariant L G] in
/-- The faces of `K/G` are images of faces of `K`. -/
theorem card_le_of_mem_quotient (hN : ∀ s ∈ K, s.card ≤ N) :
    ∀ s ∈ K.quotient G, s.card ≤ N := fun s hs => by
  classical
  obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hs
  exact Finset.card_image_le.trans (hN σ hσ)

end Vanishing

section RankInequality

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ} [Fact p.Prime] {g : G}

/-- The inequality of the Smith sequence (Bredon, p. 127): exactness of
`H^{ρ̄}_{m+1} → H^ρ_m ⊕ H_m(K^G, L^G) → H_m(K, L)` gives
`rk H^ρ_m + rk H_m(K^G, L^G) ≤ rk H^{ρ̄}_{m+1} + rk H_m(K, L)`. -/
theorem rank_smithHomology_step (hS : SmithHypotheses K p g) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) (m : ℕ) :
    rankENat (ZMod p) (smithHomology K L p g i m) + rankENat (ZMod p) (fixedHomology K L p G m) ≤
      rankENat (ZMod p) (smithHomology K L p g (p - i) (m + 1)) +
        rankENat (ZMod p) (relHomology K L p m) := by
  have h := rankENat_le_of_exact
    (exact_smithConnecting_smithInclusion (L := L) hS (i := p - i) (by omega) (by omega) m)
  rw [rankENat_prod] at h
  rwa [show p - (p - i) = i by omega] at h

/-- **Floyd's inequality, finite form** (Bredon, (4.2)): if the faces of `K` have at most `N`
vertices, then for every `m` and every `ρ = τ^i`,
`rk H^ρ_m + ∑_{m ≤ j < N} rk H_j(K^G, L^G) ≤ ∑_{m ≤ j < N} rk H_j(K, L)` in `ℕ∞`. -/
theorem rank_smithHomology_add_sum_le (hS : SmithHypotheses K p g) (N : ℕ)
    (hN : ∀ s ∈ K, s.card ≤ N) (m : ℕ) :
    ∀ i, 1 ≤ i → i ≤ p - 1 →
      rankENat (ZMod p) (smithHomology K L p g i m) +
          ∑ j ∈ Finset.Ico m N, rankENat (ZMod p) (fixedHomology K L p G j) ≤
        ∑ j ∈ Finset.Ico m N, rankENat (ZMod p) (relHomology K L p j) := by
  induction h : N - m generalizing m with
  | zero =>
    intro i _ _
    have hm : N ≤ m := by omega
    have := subsingleton_smithHomology (L := L) (p := p) g i hN hm
    rw [Finset.Ico_eq_empty_of_le hm, Finset.sum_empty, Finset.sum_empty, add_zero,
      rankENat_eq_zero]
  | succ k ih =>
    intro i hi hip
    have hm : m < N := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hm, Finset.sum_eq_sum_Ico_succ_bot hm]
    have h1 := rank_smithHomology_step (L := L) hS hi hip m
    have h2 := ih (m + 1) (by omega) (p - i) (by omega) (by omega)
    calc rankENat (ZMod p) (smithHomology K L p g i m) +
          (rankENat (ZMod p) (fixedHomology K L p G m) +
            ∑ j ∈ Finset.Ico (m + 1) N, rankENat (ZMod p) (fixedHomology K L p G j))
        = (rankENat (ZMod p) (smithHomology K L p g i m) +
            rankENat (ZMod p) (fixedHomology K L p G m)) +
            ∑ j ∈ Finset.Ico (m + 1) N, rankENat (ZMod p) (fixedHomology K L p G j) := by
          rw [add_assoc]
      _ ≤ (rankENat (ZMod p) (smithHomology K L p g (p - i) (m + 1)) +
            rankENat (ZMod p) (relHomology K L p m)) +
            ∑ j ∈ Finset.Ico (m + 1) N, rankENat (ZMod p) (fixedHomology K L p G j) := by
          gcongr
      _ = rankENat (ZMod p) (relHomology K L p m) +
            (rankENat (ZMod p) (smithHomology K L p g (p - i) (m + 1)) +
              ∑ j ∈ Finset.Ico (m + 1) N, rankENat (ZMod p) (fixedHomology K L p G j)) := by
          rw [add_comm (rankENat (ZMod p) (smithHomology K L p g (p - i) (m + 1))), add_assoc]
      _ ≤ rankENat (ZMod p) (relHomology K L p m) +
            ∑ j ∈ Finset.Ico (m + 1) N, rankENat (ZMod p) (relHomology K L p j) := by
          gcongr

/-- A sum over `j ≥ n` of a function vanishing from `N` on is a finite sum. -/
theorem tsum_Ici_eq_sum_Ico {f : ℕ → ℕ∞} (n N : ℕ) (hf : ∀ j, N ≤ j → f j = 0) :
    ∑' j : Set.Ici n, f j = ∑ j ∈ Finset.Ico n N, f j := by
  rw [tsum_subtype, tsum_eq_sum (s := Finset.Ico n N)]
  · exact Finset.sum_congr rfl fun j hj => Set.indicator_of_mem (Finset.mem_Ico.mp hj).1 f
  · intro j hj
    by_cases hjn : j ∈ Set.Ici n
    · rw [Set.indicator_of_mem hjn]
      refine hf j ?_
      rw [Finset.mem_Ico, not_and, not_lt] at hj
      exact hj hjn
    · exact Set.indicator_of_notMem hjn f

/-- **Theorem III.4.1** (Bredon, p. 126): for a finite-dimensional complex and `ρ = τ^i`,
`1 ≤ i ≤ p − 1`, `rk H^ρ_n(K, L) + ∑_{j ≥ n} rk H_j(K^G, L^G) ≤ ∑_{j ≥ n} rk H_j(K, L)`, with
ranks in `ℕ∞`. -/
theorem floyd_rank_inequality (hS : SmithHypotheses K p g) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    rankENat (ZMod p) (smithHomology K L p g i n) +
        ∑' j : Set.Ici n, rankENat (ZMod p) (fixedHomology K L p G j) ≤
      ∑' j : Set.Ici n, rankENat (ZMod p) (relHomology K L p j) := by
  obtain ⟨N, hN⟩ := hK
  rw [tsum_Ici_eq_sum_Ico (f := fun j => rankENat (ZMod p) (fixedHomology K L p G j)) n N
      fun j hj => by
      have := subsingleton_relHomology (K := fixedComplex G K) (L := preFixedComplex G L)
        (ZMod p) (card_le_of_mem_fixedComplex hN) hj
      exact rankENat_eq_zero,
    tsum_Ici_eq_sum_Ico (f := fun j => rankENat (ZMod p) (relHomology K L p j)) n N
      fun j hj => by
      have := subsingleton_relHomology (L := L) (ZMod p) hN hj
      exact rankENat_eq_zero]
  exact rank_smithHomology_add_sum_le hS N hN n i hi hip

/-- The rank of `H^ρ_n` is bounded by the total rank of `H(K, L)` above `n`. -/
theorem rank_smithHomology_le (hS : SmithHypotheses K p g) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    rankENat (ZMod p) (smithHomology K L p g i n) ≤
      ∑' j : Set.Ici n, rankENat (ZMod p) (relHomology K L p j) :=
  le_trans le_self_add (floyd_rank_inequality hS hK hi hip n)

/-- The Euler characteristic of `τ^j C(K, L)` is `(p − j) χ(σ C(K, L))` (Bredon, p. 128, from the
sequences (3.8)). -/
theorem homologyEulerChar_smith_tau_pow (hS : SmithHypotheses K p g) (N : ℕ)
    (hN : ∀ s ∈ K, s.card ≤ N)
    (hfd : ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ j, FiniteDimensional (ZMod p) (smithHomology K L p g i j))
    (d : ℕ) : ∀ j, 1 ≤ j → j + d = p - 1 →
      homologyEulerChar (smithChainComplex K L p g j) =
        ((d : ℤ) + 1) * homologyEulerChar (smithChainComplex K L p g (p - 1)) := by
  induction d with
  | zero =>
    intro j _ hj
    simp only [add_zero] at hj
    subst hj
    simp
  | succ d ih =>
    intro j hj hjd
    have hSE := smithTauShortComplex_shortExact (L := L) hS hj (by omega)
    have h := homologyEulerChar_shortExact hSE N
      (hfd (p - 1) (by have := (Fact.out : p.Prime).two_le; omega) le_rfl)
      (hfd j hj (by omega)) (hfd (j + 1) (by omega) (by omega))
      (fun k hk => subsingleton_smithHomology g _ hN hk)
      (fun k hk => subsingleton_smithHomology g _ hN hk)
      (fun k hk => subsingleton_smithHomology g _ hN hk)
    change homologyEulerChar (smithChainComplex K L p g j) =
      homologyEulerChar (smithChainComplex K L p g (p - 1)) +
        homologyEulerChar (smithChainComplex K L p g (j + 1)) at h
    rw [h, ih (j + 1) (by omega) (by omega)]
    push_cast; ring

/-- **Finiteness from finite total rank** (Bredon, pp. 127–128): if the faces of `K` have at most
`N` vertices and `rk H(K, L; 𝔽_p) < ∞`, then `H(K, L)`, the Smith groups `H^ρ(K, L)` for
`ρ = τ^i`, `1 ≤ i ≤ p − 1`, and `H(K^G, L^G)` are finite-dimensional in every degree, and the
total rank of `H(K^G, L^G)` is finite. -/
theorem finiteDimensional_of_sum_rankENat_lt_top (hS : SmithHypotheses K p g) {N : ℕ}
    (hN : ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p) (relHomology K L p j) < ⊤) :
    (∀ j, FiniteDimensional (ZMod p) (relHomology K L p j)) ∧
      (∀ i, 1 ≤ i → i ≤ p - 1 → ∀ j,
        FiniteDimensional (ZMod p) (smithHomology K L p g i j)) ∧
      (∀ j, FiniteDimensional (ZMod p) (fixedHomology K L p G j)) ∧
      ∑ j ∈ Finset.range N, rankENat (ZMod p) (fixedHomology K L p G j) < ⊤ := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hNF := card_le_of_mem_fixedComplex (G := G) hN
  have vK : ∀ j, N ≤ j → Subsingleton (relHomology K L p j) := fun j hj =>
    subsingleton_relHomology (L := L) (ZMod p) hN hj
  have vF : ∀ j, N ≤ j → Subsingleton (fixedHomology K L p G j) := fun j hj =>
    subsingleton_relHomology (K := fixedComplex G K) (L := preFixedComplex G L) (ZMod p) hNF hj
  have hB : ∑' j, rankENat (ZMod p) (relHomology K L p j) =
      ∑ j ∈ Finset.range N, rankENat (ZMod p) (relHomology K L p j) :=
    tsum_eq_sum fun j hj => by
      have := vK j (by simpa using hj)
      exact rankENat_eq_zero
  have hIco : ∀ m, ∑ j ∈ Finset.Ico m N, rankENat (ZMod p) (relHomology K L p j) ≤
      ∑' j, rankENat (ZMod p) (relHomology K L p j) := fun m => by
    rw [hB]
    exact Finset.sum_le_sum_of_subset (fun j hj => by
      rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; exact hj.2)
  have hrkS : ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ j, rankENat (ZMod p) (smithHomology K L p g i j) < ⊤ :=
    fun i hi hip j => lt_of_le_of_lt (le_trans le_self_add
      ((rank_smithHomology_add_sum_le hS N hN j i hi hip).trans (hIco j))) hfin
  have hsumF : ∑ j ∈ Finset.range N, rankENat (ZMod p) (fixedHomology K L p G j) < ⊤ := by
    have h0 := rank_smithHomology_add_sum_le (L := L) hS N hN 0 1 le_rfl (by omega)
    rw [← Finset.range_eq_Ico] at h0
    exact lt_of_le_of_lt (le_trans le_add_self h0) (hB ▸ hfin)
  refine ⟨fun j => ?_, fun i hi hip j => finiteDimensional_of_rankENat_lt_top (hrkS i hi hip j),
    fun j => ?_, hsumF⟩
  · refine finiteDimensional_of_rankENat_lt_top ?_
    by_cases hj : j < N
    · exact lt_of_le_of_lt (Finset.single_le_sum
        (f := fun j => rankENat (ZMod p) (relHomology K L p j)) (fun _ _ => by simp)
        (Finset.mem_range.mpr hj)) (hB ▸ hfin)
    · have := vK j (not_lt.mp hj); rw [rankENat_eq_zero]; simp
  · refine finiteDimensional_of_rankENat_lt_top ?_
    by_cases hj : j < N
    · exact lt_of_le_of_lt (Finset.single_le_sum
        (f := fun j => rankENat (ZMod p) (fixedHomology K L p G j)) (fun _ _ => by simp)
        (Finset.mem_range.mpr hj)) hsumF
    · have := vF j (not_lt.mp hj); rw [rankENat_eq_zero]; simp

/-- **`χ(K, L) = p χ(σ) + χ(K^G, L^G)`** (Bredon, p. 129, from the Smith sequence for `σ` and the
sequences (3.8)), for a finite-dimensional complex with `rk H(K, L; 𝔽_p) < ∞`; the homology of
`(K^G, L^G)` is then finite-dimensional. -/
theorem homologyEulerChar_eq_mul_add (hS : SmithHypotheses K p g)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p) (relHomology K L p j) < ⊤) :
    (∀ j, FiniteDimensional (ZMod p) (fixedHomology K L p G j)) ∧
      homologyEulerChar (relChainComplex K L (ZMod p)) =
        (p : ℤ) * homologyEulerChar (smithChainComplex K L p g (p - 1)) +
          homologyEulerChar
            (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)) := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨N, hN⟩ := hK
  have hNF := card_le_of_mem_fixedComplex (G := G) hN
  have vK : ∀ j, N ≤ j → Subsingleton (relHomology K L p j) := fun j hj =>
    subsingleton_relHomology (L := L) (ZMod p) hN hj
  have vF : ∀ j, N ≤ j → Subsingleton (fixedHomology K L p G j) := fun j hj =>
    subsingleton_relHomology (K := fixedComplex G K) (L := preFixedComplex G L) (ZMod p) hNF hj
  have vS : ∀ i j, N ≤ j → Subsingleton (smithHomology K L p g i j) := fun i j hj =>
    subsingleton_smithHomology (L := L) g i hN hj
  obtain ⟨hfdK, hfdS, hfdF, -⟩ := finiteDimensional_of_sum_rankENat_lt_top (L := L) hS hN hfin
  refine ⟨hfdF, ?_⟩
  have hSmith := smithShortComplex_shortExact (L := L) hS (i := p - 1) (by omega) le_rfl
  have hfd1 : ∀ j, FiniteDimensional (ZMod p) (smithHomology K L p g (p - (p - 1)) j) := by
    rw [show p - (p - 1) = 1 by omega]; exact hfdS 1 le_rfl (by omega)
  have h2 := homologyEulerChar_shortExact hSmith N
    (fun j => (homologyProdEquiv _ _ j).symm.finiteDimensional) hfdK
    (hfdS (p - 1) (by omega) le_rfl)
    (fun j hj => by
      have := vS (p - (p - 1)) j hj; have := vF j hj
      exact (homologyProdEquiv _ _ j).toEquiv.subsingleton)
    vK (fun j hj => vS (p - 1) j hj)
  change homologyEulerChar (relChainComplex K L (ZMod p)) =
    homologyEulerChar (prodChainComplex (smithChainComplex K L p g (p - (p - 1)))
      (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p))) +
      homologyEulerChar (smithChainComplex K L p g (p - 1)) at h2
  rw [homologyEulerChar_prod _ _ N (vS (p - (p - 1))) vF hfd1 hfdF,
    show p - (p - 1) = 1 by omega] at h2
  have h3 := homologyEulerChar_smith_tau_pow (L := L) hS N hN hfdS (p - 2) 1 le_rfl (by omega)
  rw [h2, h3]
  have : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by push_cast [Nat.cast_sub hp2]; ring
  rw [this]
  ring

end RankInequality

section Euler

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime]
  {g : G}

/-- **Theorem III.4.3** (Bredon, p. 127): for a finite-dimensional regular `G`-complex `K` with an
invariant subcomplex `L ⊆ K` and `rk H(K, L; 𝔽_p) < ∞`, the groups `H(K^G, L^G; 𝔽_p)` and
`H(K*, L*; 𝔽_p)` have finite rank, and
`χ(K, L) + (p − 1) χ(K^G, L^G) = p χ(K*, L*)`. -/
theorem floyd_euler (hS : SmithHypotheses K p g) (hLK : L ≤ K.toPreAbstractSimplicialComplex)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p) (relHomology K L p j) < ⊤) :
    ∑' j, rankENat (ZMod p) (fixedHomology K L p G j) < ⊤ ∧
      ∑' j, rankENat (ZMod p)
        ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology j) < ⊤ ∧
      homologyEulerChar (relChainComplex K L (ZMod p)) +
          ((p : ℤ) - 1) *
            homologyEulerChar (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)) =
        (p : ℤ) *
          homologyEulerChar (relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)) := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨N, hN⟩ := hK
  have hNF := card_le_of_mem_fixedComplex (G := G) hN
  have hNQ := card_le_of_mem_quotient (G := G) hN
  -- vanishing above `N`
  have vF : ∀ j, N ≤ j → Subsingleton (fixedHomology K L p G j) := fun j hj =>
    subsingleton_relHomology (K := fixedComplex G K) (L := preFixedComplex G L) (ZMod p) hNF hj
  have vQ : ∀ j, N ≤ j →
      Subsingleton ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology j) :=
    fun j hj => subsingleton_relHomology (ZMod p) hNQ hj
  have vQ' : ∀ j, N ≤ j → Subsingleton ((relChainComplex (K.quotient G)
      (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)).homology j) :=
    fun j hj => subsingleton_relHomology (ZMod p) hNQ hj
  -- finiteness of the Smith groups and of `H(K^G, L^G)`
  obtain ⟨-, hfdS, hfdF, hsumF⟩ := finiteDimensional_of_sum_rankENat_lt_top (L := L) hS hN hfin
  have hrkF : ∀ j, rankENat (ZMod p) (fixedHomology K L p G j) < ⊤ := fun j => by
    have := hfdF j
    rw [rankENat_eq_finrank]; exact ENat.natCast_lt_top _
  -- (3.4): `H(K*, K^G ∪ L*) ≅ H^σ`
  have hσiso : ∀ j, (relChainComplex (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L))
      (ZMod p)).homology j ≃ₗ[ZMod p] smithHomology K L p g (p - 1) j := fun j =>
    (smithHomologySigmaIso hLK hS j).symm.toLinearEquiv
  have hfdQ' : ∀ j, FiniteDimensional (ZMod p) ((relChainComplex (K.quotient G)
      (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)).homology j) := fun j => by
    have := hfdS (p - 1) (by omega) le_rfl j
    exact (hσiso j).symm.finiteDimensional
  -- the triple `(K*, K^G ∪ L*, L*)`
  have hT := quotientTripleShortComplex_shortExact (K := K) (L := L) (G := G) hLK (ZMod p)
  have hrkQ : ∀ j, rankENat (ZMod p)
      ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology j) < ⊤ := fun j => by
    have h := rankENat_le_of_exact (shortExact_exact_homologyMap₂ hT j)
    have h1 : rankENat (ZMod p) ((relChainComplex (K.quotient G)
        (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)).homology j) < ⊤ := by
      rw [rankENat_eq_finrank]; exact ENat.natCast_lt_top _
    exact lt_of_le_of_lt h (ENat.add_lt_top.mpr ⟨hrkF j, h1⟩)
  have hfdQ : ∀ j, FiniteDimensional (ZMod p)
      ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology j) := fun j =>
    finiteDimensional_of_rankENat_lt_top (hrkQ j)
  refine ⟨?_, ?_, ?_⟩
  · rw [tsum_eq_sum (s := Finset.range N) fun j hj => by
      have := vF j (by simpa using hj); exact rankENat_eq_zero]
    exact hsumF
  · rw [tsum_eq_sum (s := Finset.range N) fun j hj => by
      have := vQ j (by simpa using hj); exact rankENat_eq_zero]
    exact ENat.sum_lt_top.mpr fun j _ => hrkQ j
  -- the Euler characteristics
  have h1 := homologyEulerChar_shortExact hT N hfdF hfdQ hfdQ' vF vQ vQ'
  have hσ : homologyEulerChar (smithChainComplex K L p g (p - 1)) =
      homologyEulerChar (relChainComplex (K.quotient G)
        (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)) :=
    finsum_congr fun j => by rw [(hσiso j).finrank_eq]
  have h2 := (homologyEulerChar_eq_mul_add (L := L) hS ⟨N, hN⟩ hfin).2
  change homologyEulerChar (relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)) =
    homologyEulerChar (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)) +
      homologyEulerChar (relChainComplex (K.quotient G)
        (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)) at h1
  rw [h2, h1, ← hσ]
  ring

/-- **Theorem III.4.3**, the congruence (Bredon, p. 128): `χ(K^G, L^G) ≡ χ(K, L) (mod p)`. -/
theorem floyd_euler_modEq (hS : SmithHypotheses K p g)
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p) (relHomology K L p j) < ⊤) :
    homologyEulerChar (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)) ≡
      homologyEulerChar (relChainComplex K L (ZMod p)) [ZMOD p] := by
  have h := (floyd_euler hS hLK hK hfin).2.2
  refine Int.modEq_iff_dvd.mpr ⟨homologyEulerChar (relChainComplex (K.quotient G)
    (preQuotient G L) (ZMod p)) - homologyEulerChar (relChainComplex (fixedComplex G K)
      (preFixedComplex G L) (ZMod p)), ?_⟩
  linear_combination h

/-- **Theorem III.4.1**, last statement (Bredon, p. 127): by (3.4),
`rk H_j(K*, L* ∪ K^G) ≤ ∑_{i ≥ n} rk H_i(K, L)` for `j ≥ n`. -/
theorem rank_quotientSupHomology_le (hS : SmithHypotheses K p g)
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n j : ℕ}
    (hnj : n ≤ j) :
    rankENat (ZMod p) ((relChainComplex (K.quotient G)
      (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)).homology j) ≤
      ∑' i : Set.Ici n, rankENat (ZMod p) (relHomology K L p i) := by
  have hp2 := (Fact.out : p.Prime).two_le
  rw [rankENat_congr (smithHomologySigmaIso hLK hS j).toLinearEquiv.symm]
  refine (rank_smithHomology_le hS hK (by omega) le_rfl j).trans ?_
  obtain ⟨N, hN⟩ := hK
  have hv : ∀ i, N ≤ i → rankENat (ZMod p) (relHomology K L p i) = 0 := fun i hi => by
    have := subsingleton_relHomology (L := L) (ZMod p) hN hi
    exact rankENat_eq_zero
  rw [tsum_Ici_eq_sum_Ico (f := fun i => rankENat (ZMod p) (relHomology K L p i)) j N hv,
    tsum_Ici_eq_sum_Ico (f := fun i => rankENat (ZMod p) (relHomology K L p i)) n N hv]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hnj)

end Euler

section FaceCount

/-- **Counting points of a set with an action of a group of prime order**: every orbit has `1` or
`p` points, so `|X| + (p − 1) |X^G| = p |X/G|`. -/
theorem card_add_mul_card_fixedPoints {G X : Type*} [Group G] [MulAction G X] [Finite X] {p : ℕ}
    [Fact p.Prime] (hG : Nat.card G = p) :
    (Nat.card X : ℤ) + ((p : ℤ) - 1) * Nat.card (MulAction.fixedPoints G X) =
      (p : ℤ) * Nat.card (MulAction.orbitRel.Quotient G X) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  let F : MulAction.orbitRel.Quotient G X → Prop := fun ω => ω.out ∈ MulAction.fixedPoints G X
  -- the size of an orbit
  have horb : ∀ x : X, Nat.card (MulAction.orbit G x) =
      if x ∈ MulAction.fixedPoints G X then 1 else p := fun x => by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
    split_ifs with hx
    · have : MulAction.stabilizer G x = ⊤ := eq_top_iff.mpr fun h _ => hx h
      rw [this, Subgroup.index_top]
    · rw [stabilizer_eq_bot_of_notMem hG hx, Subgroup.index_bot, hG]
  have hcard : (Nat.card X : ℤ) = ∑ ω : MulAction.orbitRel.Quotient G X,
      (if F ω then 1 else (p : ℤ)) := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [horb]; split_ifs <;> simp
  -- the fixed points are the one-point orbits
  have hout : ∀ x : MulAction.fixedPoints G X,
      (Quotient.mk (MulAction.orbitRel G X) x.1).out = x.1 := fun x => by
    obtain ⟨h, hh⟩ := Quotient.mk_out (s := MulAction.orbitRel G X) x.1
    rw [← hh]
    exact x.2 h
  have hfixe : MulAction.fixedPoints G X ≃ {ω : MulAction.orbitRel.Quotient G X // F ω} :=
    { toFun := fun x => ⟨Quotient.mk _ x.1, by
        change (Quotient.mk (MulAction.orbitRel G X) x.1).out ∈ _
        rw [hout]; exact x.2⟩
      invFun := fun ω => ⟨ω.1.out, ω.2⟩
      left_inv := fun x => Subtype.ext (hout x)
      right_inv := fun ω => Subtype.ext (Quotient.out_eq ω.1) }
  have hfix : (Nat.card (MulAction.fixedPoints G X) : ℤ) =
      ∑ ω : MulAction.orbitRel.Quotient G X, (if F ω then 1 else 0) := by
    rw [Nat.card_congr hfixe, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast; rfl
  rw [hcard, hfix, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> push_cast <;> ring

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {n : ℕ}
  (hLK : L ≤ K.toPreAbstractSimplicialComplex)

include hLK in
/-- The cells of `(K*, L*)` are the orbits of cells of `(K, L)` (Bredon, p. 117). -/
theorem nonempty_quotient_relCell_equiv :
    Nonempty (MulAction.orbitRel.Quotient G (RelCell K L n) ≃
      RelCell (K.quotient G) (preQuotient G L) n) := by
  have hsmul : ∀ (c : RelCell K L n) (h : G), quotientRelCell (G := G) hLK (h • c) =
      quotientRelCell hLK c := fun c h => by
    refine RelCell.ext (RealizationCell.ext ?_)
    rw [quotientRelCell_val, quotientRelCell_val, RelCell.smul_cell_val, Finset.map_eq_image,
      Finset.image_image]
    exact Finset.image_congr fun v _ => Quotient.sound ⟨h, rfl⟩
  let f : MulAction.orbitRel.Quotient G (RelCell K L n) →
      RelCell (K.quotient G) (preQuotient G L) n :=
    Quotient.lift (quotientRelCell (G := G) hLK) fun c c' ⟨h, hh⟩ => by
      rw [← hh]; exact hsmul c' h
  refine ⟨Equiv.ofBijective f ⟨fun ω ω' hωω' => ?_, fun d => ?_⟩⟩
  · induction ω using Quotient.inductionOn with | h c => ?_
    induction ω' using Quotient.inductionOn with | h c' => ?_
    have hv := congrArg (fun d : RelCell (K.quotient G) _ n => d.cell.1.1) hωω'
    simp only [f, Quotient.lift_mk, quotientRelCell_val] at hv
    obtain ⟨k, hk⟩ := (IsRegularAction.conditionB (K := K) (G := G) ⊤).exists_smul_eq_of_image_eq
      c'.cell.1.2 c.cell.1.2 hv.symm
    refine Quotient.sound ⟨k, RelCell.ext (RealizationCell.ext ?_)⟩
    rw [RelCell.smul_cell_val, Finset.map_eq_image, ← hk]
    rfl
  · obtain ⟨σ, hσ, hσd⟩ := mem_quotient_iff_image.mp d.cell.1.2
    have hinj := (IsRegularAction.conditionA' (K := K) (G := G)).injOn_mk hσ
    have hcard : σ.card = n + 1 := by
      rw [← Finset.card_image_of_injOn hinj, hσd]; exact d.cell.2
    have hσL : σ ∉ L := fun h => d.notMem (by
      rw [← hσd]; exact quotientProjSimplicialMap_mapsTo (K := K) h)
    refine ⟨⟦⟨⟨⟨σ, hσ⟩, hcard⟩, hσL⟩⟧, RelCell.ext (RealizationCell.ext ?_)⟩
    simp only [f, Quotient.lift_mk, quotientRelCell_val]
    exact hσd

omit [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] in
/-- The cells of `(K, L)` fixed by `G` are the cells of `(K^G, L^G)`. -/
theorem nonempty_fixedPoints_relCell_equiv :
    Nonempty (MulAction.fixedPoints G (RelCell K L n) ≃
      RelCell (fixedComplex G K) (preFixedComplex G L) n) := by
  rw [← range_fixedCellMap (L := L) (n := n) IsRegularAction.conditionA']
  exact ⟨(Equiv.ofInjective _ fixedCellMap_injective).symm⟩

include hLK in
/-- **The face count** (Bredon, p. 127, for finite complexes): if `G` has prime order `p`,
`#C_n(K, L) + (p − 1) #C_n(K^G, L^G) = p #C_n(K*, L*)` for the numbers of `n`-simplices. -/
theorem card_relCell_add_mul [Finite ι] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) :
    (Nat.card (RelCell K L n) : ℤ) +
        ((p : ℤ) - 1) * Nat.card (RelCell (fixedComplex G K) (preFixedComplex G L) n) =
      (p : ℤ) * Nat.card (RelCell (K.quotient G) (preQuotient G L) n) := by
  have : Finite (RelCell K L n) :=
    Finite.of_injective (fun c : RelCell K L n => c.cell.1.1) fun c d h =>
      RelCell.ext (RealizationCell.ext h)
  obtain ⟨e₁⟩ := nonempty_quotient_relCell_equiv (G := G) (n := n) hLK
  obtain ⟨e₂⟩ := nonempty_fixedPoints_relCell_equiv (K := K) (L := L) (G := G) (n := n)
  rw [← Nat.card_congr e₁, ← Nat.card_congr e₂]
  exact card_add_mul_card_fixedPoints hG

omit [LinearOrder ι] [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] in
/-- **Euler–Poincaré** for the chains of a finite complex: the homological Euler characteristic
of `C(K, L; k)` is the alternating count of its simplices. -/
theorem homologyEulerChar_relChainComplex_eq [LinearOrder ι] {k : Type} [Field k]
    (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (hfinite : ∀ n, Finite (RelCell K L n)) (N : ℕ) (hN : ∀ s ∈ K, s.card ≤ N) :
    homologyEulerChar (relChainComplex K L k) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * Nat.card (RelCell K L n) := by
  rw [homologyEulerChar_eq_sum _ (N + 1) fun j hj =>
    subsingleton_relHomology (L := L) k hN (by omega)]
  have hfin : ∀ i ≤ N, Module.Finite k ((relChainComplex K L k).X i) := fun i _ => by
    have := hfinite i
    let _ := Fintype.ofFinite (RelCell K L i)
    change Module.Finite k (RelCell K L i →₀ k)
    infer_instance
  have hd : (relChainComplex K L k).d (N + 1) N = 0 := by
    have := subsingleton_relChain (L := L) k hN (n := N + 1) (by omega)
    rw [relChainComplex_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x : RelChain K L k (N + 1)) => ?_
    rw [Subsingleton.elim x 0]
    simp
  rw [← ChainComplex.sum_range_finrank_X_eq_sum_range_finrank_homology _ hfin hd]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := hfinite n
  let _ := Fintype.ofFinite (RelCell K L n)
  change _ = (-1 : ℤ) ^ n * ((Nat.card (RelCell K L n) : ℕ) : ℤ)
  rw [Nat.card_eq_fintype_card, ← Module.finrank_finsupp_self (R := k)]
  rfl

/-- A finite complex has finitely many cells. -/
theorem finite_relCell {κ : Type*} [Finite κ] (K' : AbstractSimplicialComplex κ)
    (L' : PreAbstractSimplicialComplex κ) (m : ℕ) : Finite (RelCell K' L' m) :=
  Finite.of_injective (fun c : RelCell K' L' m => c.cell.1.1) fun _ _ h =>
    RelCell.ext (RealizationCell.ext h)

include hLK in
/-- **Theorem III.4.3 for finite complexes, by counting simplices** (Bredon, p. 127): for a finite
regular `G`-complex, `G` of prime order `p`, `χ(K, L) + (p − 1) χ(K^G, L^G) = p χ(K*, L*)` for
homology with coefficients in any field. Independent of the Smith sequences: the simplices of
`K` not fixed by `G` fall into orbits of `p`, those of `K*` are the orbits
(`Smith.card_relCell_add_mul`), and Euler–Poincaré turns simplex counts into ranks. -/
theorem floyd_euler_of_finite [Finite ι] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p)
    (k : Type) [Field k] :
    homologyEulerChar (relChainComplex K L k) +
        ((p : ℤ) - 1) * homologyEulerChar
          (relChainComplex (fixedComplex G K) (preFixedComplex G L) k) =
      (p : ℤ) * homologyEulerChar (relChainComplex (K.quotient G) (preQuotient G L) k) := by
  let _ := Fintype.ofFinite ι
  have hN : ∀ s ∈ K, s.card ≤ Fintype.card ι := fun s _ => Finset.card_le_univ s
  rw [homologyEulerChar_relChainComplex_eq K L (finite_relCell K L) _ hN,
    homologyEulerChar_relChainComplex_eq _ _ (finite_relCell _ _) _
      (card_le_of_mem_fixedComplex hN),
    homologyEulerChar_relChainComplex_eq _ _ (finite_relCell _ _) _
      (card_le_of_mem_quotient hN),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := card_relCell_add_mul (n := n) hLK hG
  linear_combination (-1 : ℤ) ^ n * h

end FaceCount

end TopComb.Smith
