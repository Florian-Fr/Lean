module

public import ColorfulWords.Chunks
public import ColorfulWords.Propositions
public import ColorfulWords.Tverberg
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A graph that is not weakly `d`-Tverberg (arXiv:2205.04776)

Theorems 1 and 14 of F. Frick, R. A. Jeffs, *Colorful Words and $d$-Tverberg Complexes*.

* `graphComplex G`: a graph as a simplicial complex, its vertices and edges.
* `graphG d n`: the bipartite graph `G_d` on `A ⊔ B`, where `A = Fin n` and `B` contains
  `2 ^ K(n) + 1` copies of a vertex with neighborhood `σ` for each `σ ⊆ A`, with
  `K(n) = n (n - 1) (d + 2)² + 1` (`KG d n`).
* `theorem_14`: if `n ≥ 2` and `binom(K(n), (d + 2)²) < 2 ^ n`, then `G_d` is not
  `d'`-colorfully representable for `d' ≤ d`; `exists_two_le_choose_lt` gives such an `n`.
* `theorem_1`: for every `d` there is a graph that is neither weakly `d'`-Tverberg nor
  `d'`-Tverberg for any `1 ≤ d' ≤ d`.

The proof of `theorem_14` decomposes a representing word into chunks (`exists_decomp`), bounds
the number of chunks (Claim 1, `length_le_of_altCount_le`), and compares the insertion patterns
`prof` of the letters of `B`: equal patterns give equal neighborhoods (`transfer_body`), and two
letters with the same large pattern alternate `d + 2` times (`alt_sublist_body`).
-/

open scoped List

namespace ColorfulWords

/-! ### Graphs as simplicial complexes -/

section GraphComplex

variable {β : Type*}

/-- A graph as a simplicial complex: the sets of at most two pairwise adjacent vertices. -/
def graphComplex (G : SimpleGraph β) : Set (Finset β) :=
  {s | s.card ≤ 2 ∧ G.IsClique (s : Set β)}

theorem pair_mem_graphComplex [DecidableEq β] {G : SimpleGraph β} {x y : β} (hxy : x ≠ y) :
    {x, y} ∈ graphComplex G ↔ G.Adj x y := by
  simp only [graphComplex, Set.mem_ofPred_eq, Finset.card_pair hxy, le_refl, true_and,
    Finset.coe_pair, SimpleGraph.isClique_pair]
  exact ⟨fun h => h hxy, fun h _ => h⟩

end GraphComplex

/-! ### The graph `G_d` -/

/-- `K(n) = n (n - 1) (d + 2)² + 1`. -/
def KG (d n : ℕ) : ℕ := n * (n - 1) * (d + 2) ^ 2 + 1

/-- The vertex set `A ⊔ B` of `G_d`: `A = Fin n`, and `B` consists of the pairs `(σ, j)` with
`σ ⊆ A` and `j < 2 ^ K(n) + 1`. -/
abbrev GVert (d n : ℕ) : Type := Fin n ⊕ (Finset (Fin n) × Fin (2 ^ KG d n + 1))

/-- The bipartite graph `G_d`: the vertex `(σ, j)` of `B` is adjacent to the vertices of
`σ ⊆ A`. -/
def graphG (d n : ℕ) : SimpleGraph (GVert d n) where
  Adj u v := ∃ a b, a ∈ b.1 ∧
    ((u = Sum.inl a ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl a))
  symm := ⟨fun _ _ ⟨a, b, h, h'⟩ => ⟨a, b, h, h'.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun u ⟨a, b, _, h'⟩ => by
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> simp at h2⟩

section GraphG

variable {d n : ℕ}

theorem graphG_adj_inl_inr {a : Fin n} {b : Finset (Fin n) × Fin (2 ^ KG d n + 1)} :
    (graphG d n).Adj (Sum.inl a) (Sum.inr b) ↔ a ∈ b.1 := by
  simp only [graphG, Sum.inl.injEq, reduceCtorEq, and_false, or_false, Sum.inr.injEq]
  constructor
  · rintro ⟨a', b', h, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨a, b, h, rfl, rfl⟩

theorem not_graphG_adj_inl_inl {a a' : Fin n} : ¬ (graphG d n).Adj (Sum.inl a) (Sum.inl a') := by
  simp [graphG]

theorem not_graphG_adj_inr_inr {b b' : Finset (Fin n) × Fin (2 ^ KG d n + 1)} :
    ¬ (graphG d n).Adj (Sum.inr b) (Sum.inr b') := by
  simp [graphG]

end GraphG

/-! ### Binomial coefficients -/

/-- `∑_{j < m} binom(K, j) ≤ binom(K, m)` for `3 m ≤ K + 1`. -/
theorem sum_choose_lt_le {K : ℕ} : ∀ {m : ℕ}, 3 * m ≤ K + 1 →
    ∑ j ∈ Finset.range m, K.choose j ≤ K.choose m
  | 0, _ => by simp
  | m + 1, h => by
    rw [Finset.sum_range_succ]
    have ih := sum_choose_lt_le (K := K) (m := m) (by omega)
    have h1 := Nat.choose_succ_right_eq K m
    have h2 : 2 * (m + 1) ≤ K - m := by omega
    have h3 : 2 * K.choose m * (m + 1) ≤ K.choose (m + 1) * (m + 1) := by
      rw [h1]
      calc 2 * K.choose m * (m + 1) = K.choose m * (2 * (m + 1)) := by ring
        _ ≤ K.choose m * (K - m) := Nat.mul_le_mul_left _ h2
    have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos m)
    omega

/-- The number of subsets of `U` with fewer than `m` elements. -/
theorem card_filter_card_lt_le {γ : Type*} [DecidableEq γ] (U : Finset γ) {m : ℕ}
    (h : 3 * m ≤ U.card + 1) :
    (U.powerset.filter fun s => s.card < m).card ≤ U.card.choose m := by
  calc (U.powerset.filter fun s => s.card < m).card
      ≤ ((Finset.range m).biUnion fun j => U.powersetCard j).card := by
        refine Finset.card_le_card fun s hs => ?_
        simp only [Finset.mem_filter, Finset.mem_powerset] at hs
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨s.card, hs.2, hs.1, rfl⟩
    _ ≤ ∑ j ∈ Finset.range m, (U.powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range m, U.card.choose j := by simp [Finset.card_powersetCard]
    _ ≤ U.card.choose m := sum_choose_lt_le h

theorem four_le_choose {m : ℕ} (hm : 2 ≤ m) : 4 ≤ (2 * m + 1).choose m := by
  calc 4 ≤ (m + 2).choose 2 := by
        rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
        rw [show m + 2 - 1 = m + 1 by omega]
        nlinarith
    _ = (m + 2).choose m := Nat.choose_symm_add.symm
    _ ≤ (2 * m + 1).choose m := Nat.choose_le_choose m (by omega)

/-- There is an `n ≥ 2` with `binom(K(n), (d + 2)²) < 2 ^ n`. -/
theorem exists_two_le_choose_lt (d : ℕ) :
    ∃ n, 2 ≤ n ∧ (KG d n).choose ((d + 2) ^ 2) < 2 ^ n := by
  set m := (d + 2) ^ 2 with hm
  set q := m * (m + 2) with hq
  set s := 2 * q + 1 with hs
  refine ⟨2 ^ s, ?_, ?_⟩
  · have := Nat.one_lt_two_pow (n := s) (by omega)
    omega
  set N := 2 ^ s with hN
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hNN : N * N = 2 ^ (2 * s) := by rw [hN, ← pow_add, two_mul]
  have hK : KG d N ≤ 2 ^ (2 * s) * 2 ^ m := by
    have h1 : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : 1 ≤ N * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h3 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h4 : N * (N - 1) * m + 1 ≤ N * N * (m + 1) := by nlinarith
    have h5 : N * N * (m + 1) ≤ N * N * 2 ^ m := Nat.mul_le_mul_left _ h3
    rw [KG, ← hm, ← hNN]
    omega
  have hexp : (2 * s + m) * m < 2 ^ s := by
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hs1 : 1 ≤ s := by omega
    have h1 : (2 * s + m) * m ≤ q * s := by
      have : m * m * 1 ≤ m * m * s := Nat.mul_le_mul_left _ hs1
      calc (2 * s + m) * m = 2 * s * m + m * m * 1 := by ring
        _ ≤ 2 * s * m + m * m * s := by omega
        _ = q * s := by rw [hq]; ring
    have h2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
    have h3 : 2 ^ s = 2 * (2 ^ q * 2 ^ q) := by rw [hs, pow_succ, ← pow_add, two_mul]; ring
    have h4 : q * s < 2 ^ s := by
      rw [h3, hs]
      nlinarith
    omega
  calc (KG d N).choose m ≤ KG d N ^ m := Nat.choose_le_pow _ _
    _ ≤ (2 ^ (2 * s) * 2 ^ m) ^ m := Nat.pow_le_pow_left hK m
    _ = 2 ^ ((2 * s + m) * m) := by rw [← pow_add, ← pow_mul]
    _ < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) hexp

/-! ### Theorem 14 -/

attribute [local instance high] instBEqOfDecidableEq

/-- No word `d`-colorfully represents `G_d` when `n ≥ 2` and `binom(K(n), (d + 2)²) < 2 ^ n`. -/
theorem not_represents_graphG {d n : ℕ} (hn : 2 ≤ n)
    (hK : (KG d n).choose ((d + 2) ^ 2) < 2 ^ n) (W : List (GVert d n)) :
    ¬ Represents d (graphComplex (graphG d n)) W := by
  intro hW
  -- faces with two vertices
  have key : ∀ x y : GVert d n, x ≠ y →
      ((graphG d n).Adj x y ↔ HasColorful d {x, y} W) := fun x y hxy => by
    rw [← pair_mem_graphComplex hxy]
    exact hW _ (Finset.insert_nonempty _ _)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨M, a, F, E, rfl, hch, hEA, hFA⟩ := exists_decomp W
  set M₀ := n * (n - 1) * (d + 2) with hM₀
  have hm1 : 1 ≤ n * (n - 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  -- Claim 1: at most `M₀` chunks
  have hM : M ≤ M₀ := by
    have hD : ∀ x y : Fin n, x ≠ y → altCount x y ((List.range M).map a) ≤ d + 1 := by
      intro x y hxy
      by_contra hlt
      have h1 : alt x y (d + 2) <+ (List.range M).map a :=
        (alt_sublist_iff hxy _ _).2 (by omega)
      have h2 : alt (Sum.inl x : GVert d n) (Sum.inl y) (d + 2) <+ body a F E M := by
        have h1' := h1.map (Sum.inl : Fin n → GVert d n)
        rw [List.map_map, map_alt] at h1'
        exact h1'.trans (map_range_sublist_body a F E M)
      have hxy' : (Sum.inl x : GVert d n) ≠ Sum.inl y := fun h => hxy (Sum.inl_injective h)
      exact not_graphG_adj_inl_inl ((key _ _ hxy').2
        ((hasColorful_pair_iff_alt hxy' d _).2 (Or.inl h2)))
    have := length_le_of_altCount_le (isChain_map_range hch) hD
    simp only [List.length_map, List.length_range, Fintype.card_fin] at this
    have e : n * n - n = n * (n - 1) := by rw [Nat.mul_sub_one]
    rw [e] at this
    have e2 : M₀ = n * (n - 1) * (d + 1) + n * (n - 1) := by rw [hM₀]; ring
    omega
  -- the patterns live in a set with `K(n)` elements
  set U₀ : Finset (ℕ ⊕ ℕ × ℕ) :=
    (Finset.range (M₀ + 1)).disjSum (Finset.range M₀ ×ˢ Finset.range (d + 1)) with hU₀
  have hU₀card : U₀.card = KG d n := by
    rw [hU₀, Finset.card_disjSum, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_range, KG, hM₀]
    ring
  set P := fun b => prof F E d b M with hP
  have hPU : ∀ b, P b ⊆ U₀ := fun b => prof_subset b hM
  -- equal patterns: the same boundary words and the same capped counts
  have hPE : ∀ b b', P b = P b' → ∀ g ≤ M, Sum.inr b ∈ E g → Sum.inr b' ∈ E g := by
    intro b b' h g hg hb
    have := (mem_prof_inl (F := F) (d := d)).2 ⟨hg, hb⟩
    rw [show prof F E d b M = P b from rfl, h] at this
    exact (mem_prof_inl.1 this).2
  have hPF : ∀ b b', P b = P b' → ∀ i < M, ∀ t,
      t < min (d + 1) (cnt F b i) → t < min (d + 1) (cnt F b' i) := by
    intro b b' h i hi t ht
    have := (mem_prof_inr (E := E) (d := d)).2 ⟨hi, ht⟩
    rw [show prof F E d b M = P b from rfl, h] at this
    exact (mem_prof_inr.1 this).2
  -- equal patterns give equal neighborhoods
  have hnbr : ∀ b b', P b = P b' → ∀ c : Fin n,
      HasColorful d {Sum.inl c, Sum.inr b} (body a F E M) →
        HasColorful d {Sum.inl c, Sum.inr b'} (body a F E M) := by
    intro b b' h c hc
    have hEb := hPE b b' h
    have hFb : ∀ i < M, min (d + 1) (cnt F b i) ≤ cnt F b' i := by
      intro i hi
      by_contra hlt
      have := hPF b b' h i hi (cnt F b' i) (by omega)
      omega
    have hcb : (Sum.inl c : GVert d n) ≠ Sum.inr b := Sum.inl_ne_inr
    have hcb' : (Sum.inl c : GVert d n) ≠ Sum.inr b' := Sum.inl_ne_inr
    rw [hasColorful_pair_iff_alt hcb' d]
    rcases (hasColorful_pair_iff_alt hcb d _).1 hc with h1 | h1
    · have := transfer_body (L := d + 1) hEA hFA M hEb hFb _ h1 (isChain_alt hcb _)
        (fun z hz => mem_alt hz) ((count_alt_le hcb _ _).trans (by omega))
      rw [map_alt, relabel_inl, relabel_self] at this
      exact Or.inl this
    · have := transfer_body (L := d + 1) hEA hFA M hEb hFb _ h1 (isChain_alt hcb.symm _)
        (fun z hz => (mem_alt hz).symm) ((count_alt_le hcb.symm _ _).trans (by omega))
      rw [map_alt, relabel_inl, relabel_self] at this
      exact Or.inr this
  have hnbr' : ∀ b : Finset (Fin n) × Fin (2 ^ KG d n + 1), ∀ c : Fin n,
      HasColorful d {Sum.inl c, Sum.inr b} (body a F E M) ↔ c ∈ b.1 := fun b c => by
    rw [← key _ _ Sum.inl_ne_inr, graphG_adj_inl_inr]
  -- two letters with the same large pattern alternate `d + 2` times
  have hbig : ∀ b b', b ≠ b' → P b = P b' → (d + 1) * (d + 1) < (P b).card → False := by
    intro b b' hne h hcard
    have hnb : d + 2 ≤ nb F E b M := by
      have h1 := card_prof_le (F := F) (E := E) d b M
      have h2 : (d + 1) * (d + 1) < (d + 1) * nb F E b M := lt_of_lt_of_le hcard h1
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hE : ∀ g ≤ M, (Sum.inr b ∈ E g ↔ Sum.inr b' ∈ E g) := fun g hg =>
      ⟨hPE b b' h g hg, hPE b' b h.symm g hg⟩
    have hF : ∀ i < M, (0 < cnt F b i ↔ 0 < cnt F b' i) := by
      intro i hi
      constructor
      · intro h0
        have := hPF b b' h i hi 0 (by omega)
        omega
      · intro h0
        have := hPF b' b h.symm i hi 0 (by omega)
        omega
    have h1 := (alt_sublist_body (a := a) M hE hF (d + 2) hnb).1
    have hbb : (Sum.inr b : GVert d n) ≠ Sum.inr b' := fun e => hne (Sum.inr_injective e)
    exact not_graphG_adj_inr_inr ((key _ _ hbb).2
      ((hasColorful_pair_iff_alt hbb d _).2 (Or.inl h1)))
  -- Claim 3: some `σ` has only large patterns
  have hn3 : 3 ≤ n := by
    by_contra h3
    have e : n = 2 := by omega
    subst e
    have h4 := four_le_choose (m := (d + 2) ^ 2) (by nlinarith)
    have e2 : KG d 2 = 2 * (d + 2) ^ 2 + 1 := by simp [KG]
    rw [e2] at hK
    omega
  have hσ : ∃ σ : Finset (Fin n), ∀ j, (d + 1) * (d + 1) < (P (σ, j)).card := by
    by_contra hcon
    push Not at hcon
    choose f hf using hcon
    set S := U₀.powerset.filter fun s => s.card < (d + 2) ^ 2
    have hmaps : Set.MapsTo (fun σ => P (σ, f σ)) (Finset.univ : Finset (Finset (Fin n))) S := by
      intro σ _
      simp only [S, Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq]
      exact ⟨hPU _, lt_of_le_of_lt (hf σ) (by nlinarith)⟩
    have hinj : Set.InjOn (fun σ => P (σ, f σ)) (Finset.univ : Finset (Finset (Fin n))) := by
      intro σ _ τ _ h
      ext c
      rw [← hnbr' (σ, f σ) c, ← hnbr' (τ, f τ) c]
      exact ⟨hnbr _ _ h c, hnbr _ _ h.symm c⟩
    have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
    have h2 : S.card ≤ (KG d n).choose ((d + 2) ^ 2) := by
      rw [← hU₀card]
      refine card_filter_card_lt_le U₀ ?_
      rw [hU₀card, KG]
      have : 3 ≤ n * (n - 1) := by
        have : 2 ≤ n - 1 := by omega
        nlinarith
      nlinarith
    omega
  -- Claim 4: two copies of `σ` with the same pattern
  obtain ⟨σ, hσ⟩ := hσ
  have hmaps : Set.MapsTo (fun j => P (σ, j)) (Finset.univ : Finset (Fin (2 ^ KG d n + 1)))
      U₀.powerset := fun j _ => Finset.mem_powerset.2 (hPU _)
  have hlt : U₀.powerset.card < (Finset.univ : Finset (Fin (2 ^ KG d n + 1))).card := by
    rw [Finset.card_powerset, hU₀card, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, _, j', _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  exact hbig (σ, j) (σ, j') (fun e => hne (Prod.ext_iff.1 e).2) heq (hσ j)

/-- **Theorem 14** of arXiv:2205.04776: if `n ≥ 2` and `binom(K(n), (d + 2)²) < 2 ^ n`, then the
graph `G_d` is not `d'`-colorfully representable for `d' ≤ d`. -/
theorem theorem_14 {d n : ℕ} (hn : 2 ≤ n) (hK : (KG d n).choose ((d + 2) ^ 2) < 2 ^ n)
    {d' : ℕ} (hd' : d' ≤ d) : ¬ ColorfullyRepresentable d' (graphComplex (graphG d n)) := by
  intro h
  obtain ⟨W, hW⟩ := h.mono hd'
  exact not_represents_graphG hn hK W hW

/-- **Theorem 1** of arXiv:2205.04776: for every `d` there is a graph that is neither weakly
`d'`-Tverberg nor `d'`-Tverberg for any `1 ≤ d' ≤ d`. -/
theorem theorem_1 (d : ℕ) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (G : SimpleGraph β),
      ∀ d', 1 ≤ d' → d' ≤ d →
        ¬ IsWeaklyTverberg d' (graphComplex G) ∧ ¬ IsTverberg d' (graphComplex G) := by
  obtain ⟨n, hn, hK⟩ := exists_two_le_choose_lt d
  refine ⟨GVert d n, inferInstance, inferInstance, graphG d n, fun d' hd' hdd => ?_⟩
  have hw : ¬ IsWeaklyTverberg d' (graphComplex (graphG d n)) := fun h =>
    theorem_14 hn hK hdd (theorem_4_forward hd' h)
  exact ⟨hw, fun h => hw h.isWeaklyTverberg⟩

/-! ### Remark 6: general `d`-word-representable graphs -/

section WordRepresentable

variable {β : Type*} [DecidableEq β]

/-- Oliveros–Torres (Remark 6 of arXiv:2205.04776): the word `W` represents the graph `G` in the
sense of general `d`-word-representability: two distinct vertices `u, v` are adjacent if and only
if `W` contains an alternating subword of length `d + 2` on `u` and `v`. -/
def WordRepresents (d : ℕ) (G : SimpleGraph β) (W : List β) : Prop :=
  ∀ u v, u ≠ v → (G.Adj u v ↔ alt u v (d + 2) <+ W ∨ alt v u (d + 2) <+ W)

/-- **Remark 6 of arXiv:2205.04776** (Oliveros–Torres): `G` is general `d`-word-representable,
that is, some word whose letters are the vertices of `G` represents it (`WordRepresents`). -/
def IsWordRepresentable (d : ℕ) (G : SimpleGraph β) : Prop :=
  ∃ W : List β, (∀ v, v ∈ W) ∧ WordRepresents d G W

/-- A one-letter alphabet spans a `d`-colorful subword of `W` if and only if the letter occurs in
`W`. -/
theorem hasColorful_singleton_iff {d : ℕ} {v : β} {W : List β} :
    HasColorful d {v} W ↔ v ∈ W := by
  constructor
  · rintro ⟨V, hV, hc⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∈ V := by
      refine List.exists_mem_of_length_pos ?_
      rw [hc.2.1]
      omega
    have hxv := Finset.mem_singleton.mp (hc.mem hx)
    exact hxv ▸ hV.subset hx
  · intro hv
    exact ⟨[v], List.singleton_sublist.mpr hv, by simp, by simp, fun k _ => by simp [block]⟩

/-- If `W` `d`-colorfully represents `Δ`, the vertices of `Δ` are the letters of `W`. -/
theorem singleton_mem_iff_of_represents {d : ℕ} {Δ : Set (Finset β)} {W : List β}
    (hΔ : Represents d Δ W) (v : β) : {v} ∈ Δ ↔ v ∈ W := by
  rw [hΔ {v} (Finset.singleton_nonempty v), hasColorful_singleton_iff]

/-- If `W` `d`-colorfully represents `Δ`, `W` represents `G` in the sense of general
`d`-word-representability if and only if the edges of `G` are the two-element faces of `Δ`. -/
theorem wordRepresents_iff_of_represents {d : ℕ} {Δ : Set (Finset β)} {W : List β}
    (hΔ : Represents d Δ W) (G : SimpleGraph β) :
    WordRepresents d G W ↔ ∀ u v, u ≠ v → (G.Adj u v ↔ {u, v} ∈ Δ) := by
  unfold WordRepresents
  refine forall₂_congr fun u v => imp_congr_right fun huv => ?_
  rw [hΔ {u, v} (Finset.insert_nonempty _ _), hasColorful_pair_iff_alt huv]

/-- **Remark 6 of arXiv:2205.04776**: the general `d`-word-representable graphs are exactly the
1-skeleta of the `d`-colorfully representable complexes: `G` is general `d`-word-representable if
and only if some `d`-colorfully representable `Δ` has every vertex of `G` as a vertex and the
edges of `G` as its two-element faces. -/
theorem remark_6 (d : ℕ) (G : SimpleGraph β) :
    IsWordRepresentable d G ↔ ∃ Δ : Set (Finset β), ColorfullyRepresentable d Δ ∧
      (∀ v, {v} ∈ Δ) ∧ ∀ u v, u ≠ v → ({u, v} ∈ Δ ↔ G.Adj u v) := by
  constructor
  · rintro ⟨W, hW, hG⟩
    have hΔ : Represents d {σ | HasColorful d σ W} W := fun _ _ => Iff.rfl
    exact ⟨_, ⟨W, hΔ⟩, fun v => (singleton_mem_iff_of_represents hΔ v).2 (hW v),
      fun u v huv => (((wordRepresents_iff_of_represents hΔ G).1 hG) u v huv).symm⟩
  · rintro ⟨Δ, ⟨W, hΔ⟩, hv, hG⟩
    exact ⟨W, fun v => (singleton_mem_iff_of_represents hΔ v).1 (hv v),
      (wordRepresents_iff_of_represents hΔ G).2 fun u v huv => (hG u v huv).symm⟩

/-- **Remark 6 of arXiv:2205.04776, last sentence**: for a triangle-free graph `G` the two
notions coincide: `G` is general `d`-word-representable if and only if `G`, as a simplicial
complex, is `d`-colorfully representable. -/
theorem remark_6_cliqueFree {d : ℕ} {G : SimpleGraph β} (hG : G.CliqueFree 3) :
    IsWordRepresentable d G ↔ ColorfullyRepresentable d (graphComplex G) := by
  constructor
  · rintro ⟨W, hW, hrep⟩
    have hΔ : Represents d {σ | HasColorful d σ W} W := fun _ _ => Iff.rfl
    have hpair := (wordRepresents_iff_of_represents hΔ G).1 hrep
    refine ⟨W, fun σ hσ => ⟨fun hmem => ?_, fun hc => ?_⟩⟩
    · have h12 : σ.card = 1 ∨ σ.card = 2 := by
        have := hσ.card_pos
        have := hmem.1
        omega
      rcases h12 with h | h
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
        exact hasColorful_singleton_iff.2 (hW v)
      · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h
        exact (hpair u v huv).1 ((pair_mem_graphComplex huv).1 hmem)
    · have hadj : ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → G.Adj x y := fun x hx y hy hxy =>
        (hpair x y hxy).2 (hc.of_subset (by simp [Finset.insert_subset_iff, hx, hy])
          (Finset.insert_nonempty _ _))
      refine ⟨?_, fun x hx y hy hxy => hadj x hx y hy hxy⟩
      by_contra hlt
      obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ :=
        Finset.two_lt_card.mp (show 2 < σ.card by omega)
      exact hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.2
        ⟨hadj a ha b hb hab, hadj a ha c hc' hac, hadj b hb c hc' hbc⟩)
  · rintro ⟨W, hΔ⟩
    refine ⟨W, fun v => (singleton_mem_iff_of_represents hΔ v).1 ⟨by simp, by simp⟩,
      (wordRepresents_iff_of_represents hΔ G).2 fun u v huv => (pair_mem_graphComplex huv).symm⟩

end WordRepresentable

end ColorfulWords
