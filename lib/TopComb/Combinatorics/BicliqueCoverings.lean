module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import TopComb.Combinatorics.BicliquePartitionColoring

/-!
# Coverings of a graph by complete bipartite graphs

A `t`-biclique covering of a graph `G` is a collection of complete bipartite graphs that cover every
edge of `G` at least once and at most `t` times. The least size of such a covering is `bp_t(G)`. For
`t = 1` this is the least number `bp(G)` of complete bipartite graphs that partition the edges.

* `TopComb.BicliquePartition.IsBicliqueCovering`, `TopComb.BicliquePartition.bicliqueCoverNumber`:
  coverings and the number `bp_t(G)`;
* `TopComb.BicliquePartition.bicliquePartitionNumber`: the number `bp(G)`;
* `TopComb.BicliquePartition.card_le_of_isBicliqueCovering`: if the complete graph with `k` vertices
  has a `t`-biclique covering of size `d`, then `k ≤ 1 + ∑_{s = 1}^t 2^{s - 1} C(d, s)`, by H. Huang
  and B. Sudakov;
* `TopComb.BicliquePartition.eventually_mul_le_bicliqueCoverNumber_pow`: hence `bp_t(K_k)` is at
  least of the order `(t! / 2^{t - 1})^{1 / t} k^{1 / t}`;
* `TopComb.BicliquePartition.card_le_bicliquePartitionNumber_add_one`: the theorem of R. Graham and
  H. Pollak, `bp(K_k) ≥ k - 1`.

## Implementation notes

For a set `S` of indices the edges in all the complete bipartite graphs with indices in `S` are
described by the pairs of a subset `P` of `S` and its complement: the vertex `u` is in the first
part for the indices in `P` and in the second part for the others, and for `v` it is the other way
round.
By inclusion and exclusion `(∑ x_u)² - ∑ x_u²` is a combination of the products of the sums of `x`
over these vertex sets. A vector for which one sum of each pair and `∑ x_u` vanish is zero.

## References

* H. Huang, B. Sudakov, *A counterexample to the Alon–Saks–Seymour conjecture and related problems*,
  Combinatorica 32 (2012), 205–219, arXiv:1002.4687.
-/

@[expose] public section

namespace TopComb.BicliquePartition

open Finset

variable {V W ι κ : Type*}

/-! ### Definitions -/

/-- The complete bipartite graphs with parts `A i` and `B i` form a **`t`-biclique covering** of
`G`: they cover every edge of `G` at least once and at most `t` times. -/
structure IsBicliqueCovering (t : ℕ) (G : SimpleGraph V) (A B : ι → Set V) : Prop where
  /-- The two parts of each bipartite graph are disjoint. -/
  disjoint : ∀ i, Disjoint (A i) (B i)
  /-- The edges of `G` are the edges of the bipartite graphs. -/
  adj_iff : ∀ u v, G.Adj u v ↔ ∃ i, BicliqueAdj (A i) (B i) u v
  /-- Every edge belongs to at most `t` of the bipartite graphs. -/
  ncard_le : ∀ u v, {i | BicliqueAdj (A i) (B i) u v}.ncard ≤ t

/-- **The `t`-biclique covering number** `bp_t(G)` of a finite graph. -/
noncomputable def bicliqueCoverNumber (t : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ A B : Fin k → Set V, IsBicliqueCovering t G A B}

/-- **The biclique partition number** `bp(G)` of a finite graph. -/
noncomputable def bicliquePartitionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | HasBicliquePartition G k}

theorem isBicliqueCovering_one_iff [Finite ι] {G : SimpleGraph V} {A B : ι → Set V} :
    IsBicliqueCovering 1 G A B ↔ IsBicliquePartition G A B :=
  ⟨fun h => ⟨h.disjoint, h.adj_iff, fun u v _ _ hi hj =>
      (Set.ncard_le_one (Set.toFinite _)).1 (h.ncard_le u v) _ hi _ hj⟩,
    fun h => ⟨h.disjoint, h.adj_iff, fun u v =>
      (Set.ncard_le_one (Set.toFinite _)).2 fun _ hi _ hj => h.unique u v _ _ hi hj⟩⟩

theorem bicliqueCoverNumber_one (G : SimpleGraph V) :
    bicliqueCoverNumber 1 G = bicliquePartitionNumber G := by
  simp only [bicliqueCoverNumber, bicliquePartitionNumber, HasBicliquePartition,
    isBicliqueCovering_one_iff]

theorem IsBicliqueCovering.mono {s t : ℕ} (hst : s ≤ t) {G : SimpleGraph V} {A B : ι → Set V}
    (h : IsBicliqueCovering s G A B) : IsBicliqueCovering t G A B :=
  ⟨h.disjoint, h.adj_iff, fun u v => (h.ncard_le u v).trans hst⟩

/-- A covering with another set of indices. -/
theorem IsBicliqueCovering.reindex {t : ℕ} {G : SimpleGraph V} {A B : ι → Set V}
    (h : IsBicliqueCovering t G A B) (e : κ ≃ ι) : IsBicliqueCovering t G (A ∘ e) (B ∘ e) where
  disjoint i := h.disjoint (e i)
  adj_iff u v := (h.adj_iff u v).trans
    ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩, fun ⟨j, hj⟩ => ⟨e j, hj⟩⟩
  ncard_le u v := by
    refine le_trans (le_of_eq ?_) (h.ncard_le u v)
    rw [← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext i
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · exact fun hi => ⟨e.symm i, by simpa using hi, by simp⟩

theorem IsBicliqueCovering.bicliqueCoverNumber_le [Fintype ι] {t : ℕ} {G : SimpleGraph V}
    {A B : ι → Set V} (h : IsBicliqueCovering t G A B) :
    bicliqueCoverNumber t G ≤ Fintype.card ι :=
  Nat.sInf_le ⟨_, _, h.reindex (Fintype.equivFin ι).symm⟩

theorem IsBicliquePartition.bicliquePartitionNumber_le [Fintype ι] {G : SimpleGraph V}
    {A B : ι → Set V} (h : IsBicliquePartition G A B) :
    bicliquePartitionNumber G ≤ Fintype.card ι :=
  Nat.sInf_le (h.hasBicliquePartition le_rfl)

/-- The stars at the vertices, one after the other, partition the edges of a graph. -/
theorem isBicliquePartition_star [LinearOrder V] (G : SimpleGraph V) :
    IsBicliquePartition G (fun w => {w}) (fun w => {v | w < v ∧ G.Adj w v}) where
  disjoint w := Set.disjoint_singleton_left.2 fun h => lt_irrefl _ h.1
  adj_iff u v := by
    constructor
    · intro h
      rcases lt_or_gt_of_ne h.ne with huv | huv
      · exact ⟨u, .inl ⟨rfl, huv, h⟩⟩
      · exact ⟨v, .inr ⟨⟨huv, h.symm⟩, rfl⟩⟩
    · rintro ⟨w, ⟨rfl, -, h⟩ | ⟨⟨-, h⟩, rfl⟩⟩
      exacts [h, h.symm]
  unique u v i j hi hj := by
    rcases hi with ⟨rfl, h1, -⟩ | ⟨⟨h1, -⟩, rfl⟩ <;> rcases hj with ⟨h2, h3, -⟩ | ⟨⟨h3, -⟩, h2⟩
    · exact h2
    · rw [Set.mem_singleton_iff] at h2
      subst h2
      exact absurd h1 h3.asymm
    · rw [Set.mem_singleton_iff] at h2
      subst h2
      exact absurd h1 h3.asymm
    · exact h2

theorem hasBicliquePartition_bicliquePartitionNumber [Finite V] (G : SimpleGraph V) :
    HasBicliquePartition G (bicliquePartitionNumber G) := by
  have := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  exact Nat.sInf_mem (s := {k | HasBicliquePartition G k})
    ⟨_, (isBicliquePartition_star G).hasBicliquePartition le_rfl⟩

/-- The covering number is attained for `t ≥ 1`. -/
theorem exists_isBicliqueCovering [Finite V] {t : ℕ} (ht : 1 ≤ t) (G : SimpleGraph V) :
    ∃ A B : Fin (bicliqueCoverNumber t G) → Set V, IsBicliqueCovering t G A B := by
  obtain ⟨A, B, h⟩ := hasBicliquePartition_bicliquePartitionNumber G
  exact Nat.sInf_mem (s := {k | ∃ A B : Fin k → Set V, IsBicliqueCovering t G A B})
    ⟨_, A, B, (isBicliqueCovering_one_iff.2 h).mono ht⟩

/-! ### Coverings of complete graphs -/

section Complete

/-- One set of each pair of complementary subsets of a nonempty set. -/
private theorem exists_half (S : Finset ι) [DecidableEq ι] (hS : S.Nonempty) :
    ∃ H : Finset (Finset ι), #H = 2 ^ (#S - 1) ∧ ∀ P ⊆ S, P ∈ H ∨ S \ P ∈ H := by
  obtain ⟨a, ha⟩ := hS
  refine ⟨(S.erase a).powerset, by rw [card_powerset, card_erase_of_mem ha], fun P hP => ?_⟩
  simp only [mem_powerset]
  by_cases h : a ∈ P
  · refine Or.inr fun x hx => mem_erase.2 ⟨?_, (mem_sdiff.1 hx).1⟩
    rintro rfl
    exact (mem_sdiff.1 hx).2 h
  · exact Or.inl fun x hx => mem_erase.2 ⟨fun hxa => h (hxa ▸ hx), hP hx⟩

/-- The vertices that are in the first part for the indices in `P` and in the second part for the
other indices in `S`. -/
private def cell (A B : ι → Set V) (S P : Finset ι) : Set V :=
  {u | ∀ j ∈ S, (j ∈ P → u ∈ A j) ∧ (j ∉ P → u ∈ B j)}

private theorem mem_cell_iff [DecidableEq ι] {A B : ι → Set V} (hd : ∀ i, Disjoint (A i) (B i))
    {S P P₀ : Finset ι} (hP : P ⊆ S) {u v : V} (hP₀ : ∀ j, j ∈ P₀ ↔ j ∈ S ∧ u ∈ A j) :
    (u ∈ cell A B S P ∧ v ∈ cell A B S (S \ P)) ↔
      (∀ j ∈ S, BicliqueAdj (A j) (B j) u v) ∧ P = P₀ := by
  constructor
  · rintro ⟨hu, hv⟩
    refine ⟨fun j hj => ?_, Finset.ext fun j => ?_⟩
    · by_cases h : j ∈ P
      · exact .inl ⟨(hu j hj).1 h, (hv j hj).2 fun h' => (mem_sdiff.1 h').2 h⟩
      · exact .inr ⟨(hu j hj).2 h, (hv j hj).1 (mem_sdiff.2 ⟨hj, h⟩)⟩
    · rw [hP₀]
      refine ⟨fun h => ⟨hP h, (hu j (hP h)).1 h⟩, fun ⟨hj, h⟩ => ?_⟩
      by_contra hcon
      exact Set.disjoint_left.1 (hd j) h ((hu j hj).2 hcon)
  · rintro ⟨h, rfl⟩
    refine ⟨fun j hj => ⟨fun h' => ((hP₀ j).1 h').2, fun h' => ?_⟩, fun j hj =>
      ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · rcases h j hj with h1 | h1
      · exact absurd ((hP₀ j).2 ⟨hj, h1.1⟩) h'
      · exact h1.1
    · rcases h j hj with h1 | h1
      · exact absurd ((hP₀ j).2 ⟨hj, h1.1⟩) (mem_sdiff.1 h').2
      · exact h1.2
    · have h2 : j ∈ P := by
        by_contra hcon
        exact h' (mem_sdiff.2 ⟨hj, hcon⟩)
      rcases h j hj with h1 | h1
      · exact h1.2
      · exact absurd h1.1 (Set.disjoint_left.1 (hd j) ((hP₀ j).1 h2).2)

/-- **Proposition 3.1 of H. Huang and B. Sudakov**, *A counterexample to the Alon–Saks–Seymour
conjecture and related problems*, arXiv:1002.4687: if the complete graph with `k` vertices has a
`t`-biclique covering of size `d`, then `k ≤ 1 + ∑_{s = 1}^t 2^{s - 1} C(d, s)`. -/
theorem card_le_of_isBicliqueCovering [Fintype V] [Fintype ι] {t : ℕ} {A B : ι → Set V}
    (h : IsBicliqueCovering t (⊤ : SimpleGraph V) A B) :
    Fintype.card V ≤ 1 + ∑ s ∈ Icc 1 t, 2 ^ (s - 1) * (Fintype.card ι).choose s := by
  classical
  have hhalf : ∀ S : Finset ι, ∃ H : Finset (Finset ι), S.Nonempty →
      #H = 2 ^ (#S - 1) ∧ ∀ P ⊆ S, P ∈ H ∨ S \ P ∈ H := by
    intro S
    by_cases hS : S.Nonempty
    · obtain ⟨H, hH⟩ := exists_half S hS
      exact ⟨H, fun _ => hH⟩
    · exact ⟨∅, fun h => absurd h hS⟩
  choose H hH using hhalf
  let 𝒮 : Finset (Finset ι) := {S | #S ∈ Icc 1 t}
  have h𝒮 : ∀ S, S ∈ 𝒮 ↔ S.Nonempty ∧ #S ≤ t := fun S => by
    simp only [𝒮, mem_filter, mem_univ, true_and, mem_Icc, ← card_pos]
    rfl
  let T : Finset (Σ _ : Finset ι, Finset ι) := 𝒮.sigma H
  -- the number of the sums
  have hT : #T = ∑ s ∈ Icc 1 t, 2 ^ (s - 1) * (Fintype.card ι).choose s := by
    rw [card_sigma, sum_congr rfl fun S hS => (hH S ((h𝒮 S).1 hS).1).1,
      ← sum_fiberwise_of_maps_to (s := 𝒮) (t := Icc 1 t) (g := card)
        fun S hS => (mem_filter.1 hS).2]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2], sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [← card_univ, ← card_powersetCard]
    congr 1
    ext S
    simp only [𝒮, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hs, h⟩⟩
  let f (x : V → ℝ) (S P : Finset ι) : ℝ := ∑ u, if u ∈ cell A B S P then x u else 0
  let L : (V → ℝ) →ₗ[ℝ] (Option T → ℝ) :=
    { toFun := fun x o => o.elim (∑ u, x u) fun p => f x p.1.1 p.1.2
      map_add' := fun x y => by
        funext o
        cases o with
        | none => simp [sum_add_distrib]
        | some p =>
          simp only [Option.elim_some, Pi.add_apply, f, ← sum_add_distrib]
          exact sum_congr rfl fun u _ => by split_ifs <;> simp
      map_smul' := fun a x => by
        funext o
        cases o with
        | none => simp [mul_sum]
        | some p =>
          simp only [Option.elim_some, Pi.smul_apply, f, smul_eq_mul, mul_sum, RingHom.id_apply]
          exact sum_congr rfl fun u _ => by split_ifs <;> simp }
  -- inclusion and exclusion
  have key : ∀ u v : V, ∑ S ∈ 𝒮, (-1 : ℝ) ^ (#S + 1) * ∑ P ∈ S.powerset,
      (if u ∈ cell A B S P ∧ v ∈ cell A B S (S \ P) then (1 : ℝ) else 0) =
        if u = v then 0 else 1 := by
    intro u v
    let J : Finset ι := {j | BicliqueAdj (A j) (B j) u v}
    have hJt : #J ≤ t := by
      have h1 := h.ncard_le u v
      rwa [show {i | BicliqueAdj (A i) (B i) u v} = (J : Set ι) by ext; simp [J],
        Set.ncard_coe_finset] at h1
    have h1 : ∀ S : Finset ι, ∑ P ∈ S.powerset,
        (if u ∈ cell A B S P ∧ v ∈ cell A B S (S \ P) then (1 : ℝ) else 0) =
          if S ⊆ J then 1 else 0 := by
      intro S
      rw [sum_congr rfl fun P hP => if_congr (mem_cell_iff h.disjoint (mem_powerset.1 hP)
        (P₀ := {j ∈ S | u ∈ A j}) fun j => mem_filter) rfl rfl]
      by_cases hS : S ⊆ J
      · have h2 : ∀ j ∈ S, BicliqueAdj (A j) (B j) u v := fun j hj => (mem_filter.1 (hS hj)).2
        rw [sum_congr rfl fun P _ => if_congr (and_iff_right h2) rfl rfl, sum_ite_eq',
          ite_eq_left (mem_powerset.2 (filter_subset _ _)), ite_eq_left hS]
      · have h2 : ¬ ∀ j ∈ S, BicliqueAdj (A j) (B j) u v := fun h2 =>
          hS fun j hj => mem_filter.2 ⟨mem_univ _, h2 j hj⟩
        simp only [h2, false_and, ite_false, sum_const_zero, hS]
    simp only [h1, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    have h2 : {S ∈ 𝒮 | S ⊆ J} = J.powerset.erase ∅ := by
      ext S
      rw [mem_filter, h𝒮, mem_erase, mem_powerset, nonempty_iff_ne_empty]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (card_le_card h.2).trans hJt⟩, h.2⟩⟩
    have h3 : ∑ S ∈ J.powerset, (-1 : ℝ) ^ #S = if J = ∅ then 1 else 0 := by
      exact_mod_cast sum_powerset_neg_one_pow_card (x := J)
    rw [← add_sum_erase _ _ (empty_mem_powerset J), card_empty, pow_zero] at h3
    rw [h2, sum_congr rfl fun S _ => pow_succ (-1 : ℝ) #S, ← sum_mul]
    have h4 : J = ∅ ↔ u = v := by
      have h5 := h.adj_iff u v
      rw [SimpleGraph.top_adj] at h5
      rw [← not_iff_not, ← Ne, ← Ne, h5, ← nonempty_iff_ne_empty]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, (mem_filter.1 hj).2⟩, fun ⟨j, hj⟩ =>
        ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩⟩
    simp only [h4] at h3
    split_ifs at h3 ⊢ <;> linarith
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : ∑ u, x u = 0 := congrFun hx none
    have h1 : ∀ S ∈ 𝒮, ∀ P ∈ H S, f x S P = 0 := fun S hS P hP =>
      congrFun hx (some ⟨⟨S, P⟩, mem_sigma.2 ⟨hS, hP⟩⟩)
    have h2 : ∑ u, ∑ v, x u * x v * (if u = v then 0 else 1) = 0 := by
      simp only [← key, mul_sum]
      calc _ = ∑ S ∈ 𝒮, ∑ P ∈ S.powerset, (-1 : ℝ) ^ (#S + 1) * (f x S P * f x S (S \ P)) := by
            simp only [f, sum_mul_sum]
            simp only [mul_sum]
            rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
            refine sum_congr rfl fun S _ => ?_
            rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
            refine sum_congr rfl fun P _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
            by_cases huv : u ∈ cell A B S P ∧ v ∈ cell A B S (S \ P)
            · rw [ite_eq_left huv, ite_eq_left huv.1, ite_eq_left huv.2]
              ring
            · rw [ite_eq_right huv]
              rcases not_and_or.1 huv with h3 | h3 <;> simp [h3]
        _ = 0 := by
            refine sum_eq_zero fun S hS => sum_eq_zero fun P hP => ?_
            rcases (hH S ((h𝒮 S).1 hS).1).2 P (mem_powerset.1 hP) with h3 | h3 <;>
              simp [h1 S hS _ h3]
    have h3 : ∑ u, ∑ v, x u * x v * (if u = v then 0 else 1) =
        (∑ u, x u) * (∑ v, x v) - ∑ u, x u ^ 2 := by
      rw [sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [eq_sub_iff_add_eq]
      have h4 : x u ^ 2 = ∑ v, if u = v then x u ^ 2 else 0 := by simp
      rw [h4, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      split_ifs with huv
      · subst huv
        ring
      · ring
    rw [h2, h0, zero_mul, zero_sub, eq_comm, neg_eq_zero,
      sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg _] at h3
    exact funext fun u => pow_eq_zero_iff two_ne_zero |>.1 (h3 u (mem_univ u))
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_option,
    Fintype.card_coe, hT, add_comm] at h1
  exact h1

/-- Proposition 3.1 of H. Huang and B. Sudakov, arXiv:1002.4687, for the number `bp_t(K_k)`. -/
theorem card_le_bicliqueCoverNumber [Fintype V] {t : ℕ} (ht : 1 ≤ t) :
    Fintype.card V ≤ 1 + ∑ s ∈ Icc 1 t,
      2 ^ (s - 1) * (bicliqueCoverNumber t (⊤ : SimpleGraph V)).choose s := by
  obtain ⟨A, B, h⟩ := exists_isBicliqueCovering ht (⊤ : SimpleGraph V)
  simpa using card_le_of_isBicliqueCovering h

/-- **The theorem of R. Graham and H. Pollak**: the edges of the complete graph with `k` vertices
cannot be partitioned into fewer than `k - 1` complete bipartite graphs. -/
theorem card_le_bicliquePartitionNumber_add_one [Fintype V] :
    Fintype.card V ≤ bicliquePartitionNumber (⊤ : SimpleGraph V) + 1 := by
  have h := card_le_bicliqueCoverNumber (V := V) le_rfl
  rw [bicliqueCoverNumber_one] at h
  simpa [add_comm] using h

/-- **The order of the lower bound for `bp_t(K_k)`** (H. Huang and B. Sudakov, arXiv:1002.4687,
Section 3): for every `c < t! / 2^{t - 1}` and all large `k` we have `c k ≤ bp_t(K_k)^t`. -/
theorem eventually_mul_le_bicliqueCoverNumber_pow {t : ℕ} (ht : 1 ≤ t) {c : ℝ}
    (hc : c < t.factorial / 2 ^ (t - 1)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      c * k ≤ (bicliqueCoverNumber t (⊤ : SimpleGraph (Fin k)) : ℝ) ^ t := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact Filter.Eventually.of_forall fun k =>
      (mul_nonpos_of_nonpos_of_nonneg hc0 (Nat.cast_nonneg k)).trans (by positivity)
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast t.factorial_pos
  let Q (d : ℕ) : ℕ := 1 + ∑ s ∈ Icc 1 t, 2 ^ (s - 1) * d.choose s
  have hQ : Monotone Q := fun d e hde => Nat.add_le_add_left
    (sum_le_sum fun s _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose s hde)) 1
  -- the leading term
  have hQ' : ∀ d : ℕ, 1 ≤ d →
      (Q d : ℝ) ≤ 2 ^ (t - 1) / t.factorial * d ^ t + 2 ^ (t - 1) * d ^ (t - 1) := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : (Q d : ℝ) = 1 + ∑ s ∈ Ico 1 t, (2 : ℝ) ^ (s - 1) * d.choose s +
        2 ^ (t - 1) * d.choose t := by
      simp only [Q, ← Ico_add_one_right_eq_Icc, sum_Ico_succ_top ht]
      push_cast
      ring
    have h2 : ∑ s ∈ Ico 1 t, (2 : ℝ) ^ (s - 1) * d.choose s ≤
        ∑ s ∈ Ico 1 t, (2 : ℝ) ^ (s - 1) * d ^ (t - 1) := by
      refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (d.choose s : ℝ) ≤ d ^ s := by exact_mod_cast Nat.choose_le_pow d s
        _ ≤ d ^ (t - 1) := pow_le_pow_right₀ hd1 (by have := mem_Ico.1 hs; omega)
    have h3 : ∑ s ∈ Ico 1 t, (2 : ℝ) ^ (s - 1) = 2 ^ (t - 1) - 1 := by
      obtain ⟨e, rfl⟩ : ∃ e, t = e + 1 := ⟨t - 1, by omega⟩
      rw [sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      have := geom_sum_mul (2 : ℝ) e
      linarith
    rw [← sum_mul, h3] at h2
    have h4 : (d.choose t : ℝ) ≤ d ^ t / t.factorial := Nat.choose_le_pow_div t d
    have h5 : (1 : ℝ) ≤ d ^ (t - 1) := one_le_pow₀ hd1
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 ^ (t - 1))
    rw [h1, div_mul_eq_mul_div, ← mul_div_assoc] at *
    linarith
  set τ : ℝ := t.factorial / 2 ^ (t - 1) with hτ
  have hτ0 : 0 < τ := by positivity
  have hδ : 0 < 1 - c / τ := sub_pos.2 ((div_lt_one hτ0).2 hc)
  obtain ⟨D, hD⟩ := exists_nat_ge (c * 2 ^ (t - 1) / (1 - c / τ))
  filter_upwards [Filter.eventually_gt_atTop (Q (max D 1))] with k hk
  set d := bicliqueCoverNumber t (⊤ : SimpleGraph (Fin k))
  have h1 : k ≤ Q d := by simpa using card_le_bicliqueCoverNumber (V := Fin k) ht
  have h2 : max D 1 ≤ d := by
    by_contra hcon
    exact absurd (h1.trans (hQ (not_le.1 hcon).le)) (not_le.2 hk)
  have hd : 1 ≤ d := (le_max_right _ _).trans h2
  have h3 : (k : ℝ) ≤ Q d := by exact_mod_cast h1
  have h4 := h3.trans (hQ' d hd)
  have h5 : c * 2 ^ (t - 1) ≤ d * (1 - c / τ) := by
    rw [← div_le_iff₀ hδ]
    exact hD.trans (by exact_mod_cast (le_max_left _ _).trans h2)
  have h6 : (0 : ℝ) ≤ d ^ (t - 1) := by positivity
  have h7 : (d : ℝ) ^ t = d ^ (t - 1) * d := by rw [← pow_succ, Nat.sub_add_cancel ht]
  calc c * k ≤ c * (2 ^ (t - 1) / t.factorial * d ^ t + 2 ^ (t - 1) * d ^ (t - 1)) :=
        mul_le_mul_of_nonneg_left h4 hc0.le
    _ = c / τ * d ^ t + c * 2 ^ (t - 1) * d ^ (t - 1) := by
        rw [hτ]
        field_simp
    _ ≤ c / τ * d ^ t + d * (1 - c / τ) * d ^ (t - 1) :=
        add_le_add_right (mul_le_mul_of_nonneg_right h5 h6) _
    _ = d ^ t := by
        rw [h7]
        ring

end Complete

end TopComb.BicliquePartition
