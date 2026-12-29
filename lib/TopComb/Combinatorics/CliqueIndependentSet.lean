module

public import Mathlib.Data.Nat.Log
public import TopComb.Combinatorics.AlonSaksSeymour

/-!
# The communication problem of a clique and an independent set

Let `Γ` be a finite graph. One player has a clique `C` and the other an independent set `I` of `Γ`,
and they want to compute `|C ∩ I|`, which is `0` or `1`. The nondeterministic communication
complexity `N⁰` of this problem is `⌈log₂ C⁰⌉`, where `C⁰` is the least number of rectangles without
an entry `1` that cover the entries `0` of the matrix `|C ∩ I|`.

* `TopComb.BicliquePartition.cliqueIndepCoverNumber Γ`: the number `C⁰`;
* `TopComb.BicliquePartition.cliqueIndepComplexity Γ`: the number `N⁰`;
* `TopComb.BicliquePartition.IsBicliquePartition.exists_chromaticNumber_le`: if the edges of a graph
  `G` are partitioned into complete bipartite graphs with indices in `ι`, then there is a graph `Γ`
  with vertex set `ι` and `χ(G) ≤ C⁰(Γ)`, by N. Alon and I. Haviv;
* `TopComb.BicliquePartition.exists_logb_le_cliqueIndepComplexity`: there are arbitrarily large
  graphs `Γ` with `N⁰ ≥ (6 / 5) log₂ |V(Γ)| - O(1)`, by H. Huang and B. Sudakov;
* `TopComb.BicliquePartition.exists_bicliqueCoverNumber_two_le`: for every `Γ` there is a graph `H`
  with `bp_2(H) ≤ |V(Γ)|` and `χ(H) ≥ C⁰(Γ)`.

## References

* H. Huang, B. Sudakov, *A counterexample to the Alon–Saks–Seymour conjecture and related problems*,
  Combinatorica 32 (2012), 205–219, arXiv:1002.4687.
-/

@[expose] public section

namespace TopComb.BicliquePartition

open Finset

variable {V W ι κ : Type*}

/-! ### Rectangles -/

/-- The rectangles `𝒜 i × ℬ i` contain only pairs of a clique `C` and an independent set `I` with
`C ∩ I = ∅`, and they cover all these pairs. Other members of `𝒜 i` and `ℬ i` are irrelevant. -/
structure IsCliqueIndepCovering (Γ : SimpleGraph W) (𝒜 ℬ : κ → Set (Set W)) : Prop where
  /-- The rectangles have no entry `1`. -/
  disjoint : ∀ i, ∀ C ∈ 𝒜 i, ∀ I ∈ ℬ i, Γ.IsClique C → Γ.IsIndepSet I → Disjoint C I
  /-- The rectangles cover the entries `0`. -/
  covers : ∀ C I, Γ.IsClique C → Γ.IsIndepSet I → Disjoint C I → ∃ i, C ∈ 𝒜 i ∧ I ∈ ℬ i

/-- **The number `C⁰`** of the problem of a clique and an independent set in a finite graph: the
least number of rectangles without an entry `1` that cover the entries `0`. -/
noncomputable def cliqueIndepCoverNumber (Γ : SimpleGraph W) : ℕ :=
  sInf {k | ∃ 𝒜 ℬ : Fin k → Set (Set W), IsCliqueIndepCovering Γ 𝒜 ℬ}

/-- **The nondeterministic communication complexity** `N⁰ = ⌈log₂ C⁰⌉` of the problem of a clique
and an independent set in a finite graph. -/
noncomputable def cliqueIndepComplexity (Γ : SimpleGraph W) : ℕ :=
  Nat.clog 2 (cliqueIndepCoverNumber Γ)

/-- A clique and an independent set have at most one vertex in common. -/
theorem subsingleton_inter {Γ : SimpleGraph W} {C I : Set W} (hC : Γ.IsClique C)
    (hI : Γ.IsIndepSet I) : (C ∩ I).Subsingleton := fun _ hx _ hy => by
  by_contra hne
  exact hI hx.2 hy.2 hne (hC hx.1 hy.1 hne)

/-- The covering number is attained. -/
theorem exists_isCliqueIndepCovering [Finite W] (Γ : SimpleGraph W) :
    ∃ 𝒜 ℬ : Fin (cliqueIndepCoverNumber Γ) → Set (Set W), IsCliqueIndepCovering Γ 𝒜 ℬ := by
  have := Fintype.ofFinite {p : Set W × Set W // Disjoint p.1 p.2}
  let e := Fintype.equivFin {p : Set W × Set W // Disjoint p.1 p.2}
  refine Nat.sInf_mem (s := {k | ∃ 𝒜 ℬ : Fin k → Set (Set W), IsCliqueIndepCovering Γ 𝒜 ℬ})
    ⟨_, fun i => {(e.symm i).1.1}, fun i => {(e.symm i).1.2}, fun i C hC I hI _ _ => ?_,
      fun C I _ _ h => ⟨e ⟨(C, I), h⟩, by simp⟩⟩
  rw [Set.mem_singleton_iff.1 hC, Set.mem_singleton_iff.1 hI]
  exact (e.symm i).2

theorem IsCliqueIndepCovering.cliqueIndepCoverNumber_le {Γ : SimpleGraph W} {k : ℕ}
    {𝒜 ℬ : Fin k → Set (Set W)} (h : IsCliqueIndepCovering Γ 𝒜 ℬ) :
    cliqueIndepCoverNumber Γ ≤ k :=
  Nat.sInf_le ⟨𝒜, ℬ, h⟩

/-! ### From partitions to graphs -/

/-- **The theorem of N. Alon and I. Haviv** (H. Huang and B. Sudakov, arXiv:1002.4687, Section 4).
If the edges of `G` are partitioned into complete bipartite graphs with indices in `ι`, then there
is a graph `Γ` with vertex set `ι` such that the chromatic number of `G` is at most `C⁰(Γ)`. -/
theorem IsBicliquePartition.exists_colorable [Finite ι] {G : SimpleGraph V} {A B : ι → Set V}
    (h : IsBicliquePartition G A B) :
    ∃ Γ : SimpleGraph ι, G.Colorable (cliqueIndepCoverNumber Γ) := by
  -- two indices are adjacent if the second parts have a common vertex
  let Γ : SimpleGraph ι :=
    { Adj := fun i j => i ≠ j ∧ (B i ∩ B j).Nonempty
      symm := ⟨fun i j h => ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  refine ⟨Γ, ?_⟩
  obtain ⟨𝒜, ℬ, hcov⟩ := exists_isCliqueIndepCovering Γ
  have hC : ∀ v, Γ.IsClique {i | v ∈ B i} := fun v i hi j hj hij => ⟨hij, v, hi, hj⟩
  have hI : ∀ v, Γ.IsIndepSet {i | v ∈ A i} := by
    rintro v i hi j hj hij ⟨-, w, hwi, hwj⟩
    exact hij (h.unique v w i j (.inl ⟨hi, hwi⟩) (.inl ⟨hj, hwj⟩))
  have h1 : ∀ v, ∃ k, {i | v ∈ B i} ∈ 𝒜 k ∧ {i | v ∈ A i} ∈ ℬ k := fun v =>
    hcov.covers _ _ (hC v) (hI v)
      (Set.disjoint_left.2 fun i hi hi' => Set.disjoint_left.1 (h.disjoint i) hi' hi)
  choose c hc using h1
  refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv hcuv => ?_⟩
  obtain ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := (h.adj_iff u v).1 huv
  · exact Set.disjoint_left.1 (hcov.disjoint (c u) _ (hcuv ▸ (hc v).1) _ (hc u).2 (hC v) (hI u))
      hv hu
  · exact Set.disjoint_left.1 (hcov.disjoint (c u) _ (hc u).1 _ (hcuv ▸ (hc v).2) (hC u) (hI v))
      hu hv

/-- The theorem of N. Alon and I. Haviv for the chromatic number: `χ(G) ≤ C⁰(Γ)` and hence
`log₂ χ(G) ≤ N⁰(Γ)`. -/
theorem IsBicliquePartition.exists_chromaticNumber_le [Finite ι] {G : SimpleGraph V}
    {A B : ι → Set V} (h : IsBicliquePartition G A B) :
    ∃ Γ : SimpleGraph ι, G.chromaticNumber ≤ cliqueIndepCoverNumber Γ ∧
      G.chromaticNumber.toNat ≤ 2 ^ cliqueIndepComplexity Γ := by
  obtain ⟨Γ, hΓ⟩ := h.exists_colorable
  refine ⟨Γ, hΓ.chromaticNumber_le, ?_⟩
  exact (ENat.toNat_le_of_le_natCast hΓ.chromaticNumber_le).trans
    (Nat.le_pow_clog one_lt_two _)

/-- **Theorem 4.1 of H. Huang and B. Sudakov**, *A counterexample to the Alon–Saks–Seymour
conjecture and related problems*, arXiv:1002.4687: there is a constant `K` such that for infinitely
many numbers `m` there is a graph `Γ` with `m` vertices such that the nondeterministic communication
complexity `N⁰` of the problem of a clique and an independent set in `Γ` is at least
`(6 / 5) log₂ m - K`. The numbers `m` are `30 n^5` for `n ≥ 1`. -/
theorem exists_logb_le_cliqueIndepComplexity :
    ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ Γ : SimpleGraph (Fin (30 * n ^ 5)),
      6 / 5 * Real.logb 2 (30 * n ^ 5 : ℕ) - K ≤ cliqueIndepComplexity Γ := by
  refine ⟨6 / 5 * Real.logb 2 30 + Real.logb 2 3, fun n hn => ?_⟩
  obtain ⟨A, B, h⟩ := exists_isBicliquePartition_comparisonGraph n
  obtain ⟨Γ, -, hΓ⟩ := h.exists_chromaticNumber_le
  refine ⟨Γ, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ 6 ≤ 3 * 2 ^ cliqueIndepComplexity Γ := by
    exact_mod_cast (pow_le_chromaticNumber_comparisonGraph hn).trans (Nat.mul_le_mul_left 3 hΓ)
  have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two] at h2
  push_cast at h2 ⊢
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
  push_cast
  linarith

/-! ### From graphs to coverings -/

/-- The graph on the pairs of a clique `C` and an independent set `I` of `Γ` with `C ∩ I = ∅`. The
pairs `(C, I)` and `(C', I')` are adjacent if `C ∩ I'` or `C' ∩ I` is not empty. -/
def disjointPairGraph (Γ : SimpleGraph W) :
    SimpleGraph {p : Set W × Set W // Γ.IsClique p.1 ∧ Γ.IsIndepSet p.2 ∧ Disjoint p.1 p.2} where
  Adj p q := (p.1.1 ∩ q.1.2).Nonempty ∨ (q.1.1 ∩ p.1.2).Nonempty
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by
    have h1 := Set.disjoint_iff_inter_eq_empty.1 p.2.2.2
    simp [h1] at h⟩

/-- The sets of the pairs with `v ∈ C` and with `v ∈ I` form a `2`-biclique covering. -/
theorem isBicliqueCovering_disjointPairGraph [Finite W] (Γ : SimpleGraph W) :
    IsBicliqueCovering 2 (disjointPairGraph Γ) (fun v => {p | v ∈ p.1.1}) fun v =>
      {p | v ∈ p.1.2} where
  disjoint v := Set.disjoint_left.2 fun p hp hp' => Set.disjoint_left.1 p.2.2.2 hp hp'
  adj_iff p q := by
    constructor
    · rintro (⟨v, h1, h2⟩ | ⟨v, h1, h2⟩)
      exacts [⟨v, .inl ⟨h1, h2⟩⟩, ⟨v, .inr ⟨h2, h1⟩⟩]
    · rintro ⟨v, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      exacts [.inl ⟨v, h1, h2⟩, .inr ⟨v, h2, h1⟩]
  ncard_le p q := by
    have h1 := (Set.ncard_le_one (Set.toFinite _)).2 (subsingleton_inter p.2.1 q.2.2.1)
    have h2 := (Set.ncard_le_one (Set.toFinite _)).2 (subsingleton_inter q.2.1 p.2.2.1)
    refine (Set.ncard_le_ncard (t := (p.1.1 ∩ q.1.2) ∪ (q.1.1 ∩ p.1.2)) ?_
      (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add h1 h2))
    rintro v (⟨h1, h2⟩ | ⟨h1, h2⟩)
    exacts [.inl ⟨h1, h2⟩, .inr ⟨h2, h1⟩]

/-- **Claim 4.2 of H. Huang and B. Sudakov**, arXiv:1002.4687, with the covering number `C⁰`. For
every finite graph `Γ` there is a finite graph `H` with `bp_2(H) ≤ |V(Γ)|` and `χ(H) ≥ C⁰(Γ)`. For
`N⁰ = ⌈log₂ C⁰⌉` this implies `2 χ(H) > 2^{N⁰}`. -/
theorem exists_bicliqueCoverNumber_two_le [Fintype W] (Γ : SimpleGraph W) :
    bicliqueCoverNumber 2 (disjointPairGraph Γ) ≤ Fintype.card W ∧
      (cliqueIndepCoverNumber Γ : ℕ∞) ≤ (disjointPairGraph Γ).chromaticNumber ∧
      2 ^ cliqueIndepComplexity Γ < 2 * (disjointPairGraph Γ).chromaticNumber.toNat := by
  have := Fintype.ofFinite {p : Set W × Set W // Γ.IsClique p.1 ∧ Γ.IsIndepSet p.2 ∧
    Disjoint p.1 p.2}
  have hcol : ∀ k, (disjointPairGraph Γ).Colorable k → cliqueIndepCoverNumber Γ ≤ k := by
    rintro k ⟨c⟩
    refine IsCliqueIndepCovering.cliqueIndepCoverNumber_le (Γ := Γ)
      (𝒜 := fun i => {C | ∃ p, c p = i ∧ p.1.1 = C}) (ℬ := fun i => {I | ∃ p, c p = i ∧ p.1.2 = I})
      ⟨?_, fun C I hC hI h => ⟨c ⟨(C, I), hC, hI, h⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩⟩
    rintro i C ⟨p, hp, rfl⟩ I ⟨q, hq, rfl⟩ - -
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun h => c.valid (show (disjointPairGraph Γ).Adj p q from .inl h) (hp.trans hq.symm)
  have hfin : (disjointPairGraph Γ).chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, SimpleGraph.colorable_of_fintype _⟩
  have h1 := hcol _ (SimpleGraph.chromaticNumber_le_iff_colorable.1 (ENat.natCast_toNat hfin).ge)
  have h2 : 1 ≤ cliqueIndepCoverNumber Γ := by
    obtain ⟨𝒜, ℬ, h⟩ := exists_isCliqueIndepCovering Γ
    obtain ⟨i, -⟩ := h.covers ∅ ∅ (by simp) (by simp [SimpleGraph.IsIndepSet]) (by simp)
    exact i.pos
  refine ⟨(isBicliqueCovering_disjointPairGraph Γ).bicliqueCoverNumber_le, ?_, ?_⟩
  · rw [← ENat.natCast_toNat hfin]
    exact_mod_cast h1
  · refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 h1)
    rcases h2.eq_or_lt with h3 | h3
    · rw [cliqueIndepComplexity, ← h3]
      simp
    · have h4 := Nat.pow_pred_clog_lt_self (b := 2) h3
      have h5 := Nat.clog_pos one_lt_two h3
      rw [cliqueIndepComplexity, ← Nat.succ_pred_eq_of_pos h5, pow_succ]
      omega

end TopComb.BicliquePartition
