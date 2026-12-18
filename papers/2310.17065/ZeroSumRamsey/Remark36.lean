module

public import TopComb.Kneser.Box
public import TopComb.Por.Ramsey
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic

/-!
# Remark 3.6: zero-sum Ramsey numbers of graphs

For a graph `G` with `k` edges, `H_n` is the `k`-uniform hypergraph whose vertices are the edges of
`K_n` and whose hyperedges are the edge sets of the copies of `G` in `K_n` (`copyHypergraph`).
The Ramsey number `R(G, r)` is the least `n` such that every `r`-coloring of the edges of `K_n`
has a monochromatic copy of `G` (`ramseyNumber`), that is, such that `H_n` is not properly
`r`-colorable (`mem_ramseySet_iff`); the zero-sum Ramsey number `R(G, ℤ/k)` is the least `n` such
that every `ℤ/k`-coloring of `H_n` has a zero-sum hyperedge (`zeroSumRamseyNumber`).

* `exists_not_zeroSum_of_colorable_two`, `exists_zeroSum_of_not_colorable`: for a `k`-uniform
  hypergraph, a proper `2`-coloring is a `ℤ/k`-coloring without zero-sum hyperedge, and if there
  is no proper `k`-coloring then every `ℤ/k`-coloring has a zero-sum hyperedge.
* `ramseySet_nonempty`: the Ramsey numbers exist (the finite Ramsey theorem, `TopComb.ramsey_fin`).
* `remark_3_6`: `R(G, 2) ≤ R(G, ℤ/k) ≤ R(G, k)` for every graph `G` with `k ≥ 1` edges.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

section Hypergraph

variable {V : Type}

/-- A proper `2`-coloring of a `k`-uniform hypergraph, read as a `ℤ/k`-coloring with values `0` and
`1`, has no zero-sum hyperedge: a hyperedge with `j` vertices of color `1` has `0 < j < k`. -/
theorem exists_not_zeroSum_of_colorable_two {k : ℕ} {H : Set (Finset V)}
    (hH : ∀ e ∈ H, e.card = k) (h2 : HypergraphColorable H 2) :
    ∃ c : V → ZMod k, ∀ e ∈ H, ∑ v ∈ e, c v ≠ 0 := by
  obtain ⟨col, hcol⟩ := h2
  refine ⟨fun v => ((col v : ℕ) : ZMod k), fun e he hz => ?_⟩
  have hval : ∀ v, ((col v : ℕ)) = if col v = 1 then 1 else 0 := by
    intro v
    rcases Fin.exists_fin_two.mp ⟨col v, rfl⟩ with h | h <;> simp [h]
  have hsum : ∑ v ∈ e, ((col v : ℕ) : ZMod k) =
      ((e.filter (fun v => col v = 1)).card : ZMod k) := by
    rw [← Nat.cast_sum, Finset.card_filter]
    exact congrArg _ (Finset.sum_congr rfl fun v _ => hval v)
  rw [hsum, ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨u, hu, w, hw, hne⟩ := hcol e he
  have h1 : ∃ v ∈ e, col v = 1 := by
    rcases Fin.exists_fin_two.mp ⟨col u, rfl⟩ with h | h
    · refine ⟨w, hw, ?_⟩
      rcases Fin.exists_fin_two.mp ⟨col w, rfl⟩ with h' | h'
      · exact absurd (h.trans h'.symm) hne
      · exact h'
    · exact ⟨u, hu, h⟩
  have h0 : ∃ v ∈ e, col v ≠ 1 := by
    by_cases hu1 : col u = 1
    · exact ⟨w, hw, fun h => hne (hu1.trans h.symm)⟩
    · exact ⟨u, hu, hu1⟩
  obtain ⟨v1, hv1, hc1⟩ := h1
  obtain ⟨v0, hv0, hc0⟩ := h0
  have hpos : 0 < (e.filter (fun v => col v = 1)).card :=
    Finset.card_pos.mpr ⟨v1, Finset.mem_filter.mpr ⟨hv1, hc1⟩⟩
  have hlt : (e.filter (fun v => col v = 1)).card < k := by
    rw [← hH e he]
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => hc0
      (Finset.mem_filter.mp (hsub hv0)).2⟩
  exact (Nat.pos_iff_ne_zero.mp hpos) (Nat.eq_zero_of_dvd_of_lt hz hlt)

/-- If a `k`-uniform hypergraph, `k ≥ 1`, has no proper `k`-coloring, then every `ℤ/k`-coloring
has a zero-sum hyperedge: a `ℤ/k`-coloring is a `k`-coloring, and a monochromatic hyperedge of
color `a` has sum `k a = 0`. -/
theorem exists_zeroSum_of_not_colorable {k : ℕ} [NeZero k] {H : Set (Finset V)}
    (hH : ∀ e ∈ H, e.card = k) (hk : ¬ HypergraphColorable H k) (c : V → ZMod k) :
    ∃ e ∈ H, ∑ v ∈ e, c v = 0 := by
  by_contra hno
  push Not at hno
  apply hk
  refine ⟨fun v => ⟨(c v).val, ZMod.val_lt (c v)⟩, fun e he => ?_⟩
  by_contra hmono
  push Not at hmono
  have hne : e.Nonempty := by
    rw [← Finset.card_pos, hH e he]
    exact Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨u, hu⟩ := hne
  have hconst : ∀ v ∈ e, c v = c u := fun v hv =>
    ZMod.val_injective k (congrArg Fin.val (hmono v hv u hu))
  apply hno e he
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hH e he, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul]

end Hypergraph

section Graph

variable {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- The edges of `K_n`: the unordered pairs of distinct elements of `Fin n`. -/
abbrev KEdge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- The hypergraph `H_n` of Remark 3.6: its vertices are the edges of `K_n`, and its hyperedges
are the edge sets of the copies of `G` in `K_n`, the images of `E(G)` under injective maps
`V(G) → [n]`. -/
def copyHypergraph (n : ℕ) : Set (Finset (KEdge n)) :=
  {E | ∃ φ : W → Fin n, Function.Injective φ ∧
    ∀ x : KEdge n, x ∈ E ↔ ∃ e ∈ G.edgeSet, Sym2.map φ e = x.val}

/-- The vertex sets of the hyperedges of `H_n`, as sets of unordered pairs. -/
theorem map_val_eq_of_mem_copyHypergraph {n : ℕ} {E : Finset (KEdge n)} {φ : W → Fin n}
    (hφ : Function.Injective φ)
    (hE : ∀ x : KEdge n, x ∈ E ↔ ∃ e ∈ G.edgeSet, Sym2.map φ e = x.val) :
    E.map (Function.Embedding.subtype _) = G.edgeFinset.image (Sym2.map φ) := by
  ext y
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_image,
    SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hE x).mp hx
  · rintro ⟨e, he, rfl⟩
    have hnd : ¬ (Sym2.map φ e).IsDiag := by
      rw [Sym2.isDiag_map hφ]
      exact G.not_isDiag_of_mem_edgeSet he
    exact ⟨⟨Sym2.map φ e, hnd⟩, (hE _).mpr ⟨e, he, rfl⟩, rfl⟩

/-- `H_n` is `k`-uniform, `k = |E(G)|`. -/
theorem card_of_mem_copyHypergraph {n : ℕ} {E : Finset (KEdge n)} (hE : E ∈ copyHypergraph G n) :
    E.card = G.edgeFinset.card := by
  obtain ⟨φ, hφ, hE⟩ := hE
  rw [← Finset.card_map (Function.Embedding.subtype _),
    map_val_eq_of_mem_copyHypergraph G hφ hE,
    Finset.card_image_of_injective _ (Sym2.map.injective hφ)]

/-- The `n` for which every `r`-coloring of the edges of `K_n` has a monochromatic copy of `G`. -/
def ramseySet (r : ℕ) : Set ℕ :=
  {n | ∀ col : KEdge n → Fin r, ∃ E ∈ copyHypergraph G n, ∀ x ∈ E, ∀ y ∈ E, col x = col y}

/-- The Ramsey number `R(G, r)`: the least `n` such that every `r`-coloring of the edges of
`K_n` has a monochromatic copy of `G`. -/
def ramseyNumber (r : ℕ) : ℕ := sInf (ramseySet G r)

/-- The `n` for which every `ℤ/k`-coloring of `H_n`, `k = |E(G)|`, has a zero-sum hyperedge. -/
def zeroSumRamseySet : Set ℕ :=
  {n | ∀ c : KEdge n → ZMod G.edgeFinset.card, ∃ E ∈ copyHypergraph G n, ∑ x ∈ E, c x = 0}

/-- The zero-sum Ramsey number `R(G, ℤ/k)`, `k = |E(G)|`: the least `n` such that every
`ℤ/k`-coloring of `H_n` has a zero-sum hyperedge. -/
def zeroSumRamseyNumber : ℕ := sInf (zeroSumRamseySet G)

omit [Fintype W] [DecidableRel G.Adj] in
/-- Every `r`-coloring of the edges of `K_n` has a monochromatic copy of `G` if and only if `H_n`
has no proper `r`-coloring; for `r = 2`, `R(G, 2)` is the least `n` with `χ(H_n) ≥ 3`, and
`R(G, k)` is the least `n` with `χ(H_n) > k`. -/
theorem mem_ramseySet_iff {r n : ℕ} :
    n ∈ ramseySet G r ↔ ¬ HypergraphColorable (copyHypergraph G n) r := by
  constructor
  · rintro h ⟨col, hcol⟩
    obtain ⟨E, hE, hmono⟩ := h col
    obtain ⟨x, hx, y, hy, hne⟩ := hcol E hE
    exact hne (hmono x hx y hy)
  · intro h col
    by_contra hno
    push Not at hno
    exact h ⟨col, fun E hE => by simpa using hno E hE⟩

/-- The Ramsey numbers exist (the finite Ramsey theorem for pairs, `TopComb.ramsey_fin`): for
every `r` some `K_n` has a monochromatic copy of `G` in every `r`-coloring of its edges. -/
theorem ramseySet_nonempty (r : ℕ) : (ramseySet G r).Nonempty := by
  classical
  obtain ⟨N, hN⟩ := ramsey_fin 2 (Option (Fin r)) (Fintype.card W)
  refine ⟨N, fun col => ?_⟩
  -- colour the pairs `a < b` of `Fin N` by the colour of the edge `ab`
  have hnd : ∀ s : Fin 2 ↪o Fin N, ¬ (s(s 0, s 1) : Sym2 (Fin N)).IsDiag := fun s => by
    rw [Sym2.mk_isDiag_iff]
    exact s.injective.ne (by decide)
  obtain ⟨e, c, hc⟩ := hN N le_rfl fun s => some (col ⟨s(s 0, s 1), hnd s⟩)
  let φ : W → Fin N := fun w => e (Fintype.equivFin W w)
  have hφ : Function.Injective φ := e.injective.comp (Fintype.equivFin W).injective
  -- every edge of the copy has the colour `c`
  have hcol : ∀ x : KEdge N, (∃ a ∈ G.edgeSet, Sym2.map φ a = x.val) → some (col x) = c := by
    rintro ⟨x, hx⟩ ⟨a, ha, rfl⟩
    induction a using Sym2.ind with
    | h u v =>
      have huv : Fintype.equivFin W u ≠ Fintype.equivFin W v :=
        (Fintype.equivFin W).injective.ne (G.ne_of_adj ha)
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · let s : Fin 2 ↪o Fin (Fintype.card W) :=
          OrderEmbedding.ofStrictMono ![Fintype.equivFin W u, Fintype.equivFin W v]
            (Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; simpa using hlt)
        have := hc s
        simpa [s, φ] using this
      · let s : Fin 2 ↪o Fin (Fintype.card W) :=
          OrderEmbedding.ofStrictMono ![Fintype.equivFin W v, Fintype.equivFin W u]
            (Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; simpa using hlt)
        have := hc s
        simpa [s, φ, Sym2.eq_swap] using this
  refine ⟨univ.filter fun x : KEdge N => ∃ a ∈ G.edgeSet, Sym2.map φ a = x.val,
    ⟨φ, hφ, fun x => by simp⟩, fun x hx y hy => ?_⟩
  have h1 := hcol x (Finset.mem_filter.mp hx).2
  have h2 := hcol y (Finset.mem_filter.mp hy).2
  exact Option.some_injective _ (h1.trans h2.symm)

/-- `R(G, 2) ≤ R(G, ℤ/k)`: a proper `2`-coloring of `H_n` is a `ℤ/k`-coloring without zero-sum
hyperedge (`exists_not_zeroSum_of_colorable_two`). -/
theorem zeroSumRamseySet_subset_ramseySet_two : zeroSumRamseySet G ⊆ ramseySet G 2 := by
  intro n hn
  rw [mem_ramseySet_iff]
  intro h2
  obtain ⟨c, hc⟩ := exists_not_zeroSum_of_colorable_two
    (fun E hE => card_of_mem_copyHypergraph G hE) h2
  obtain ⟨E, hE, hz⟩ := hn c
  exact hc E hE hz

/-- `R(G, ℤ/k) ≤ R(G, k)` for `k = |E(G)| ≥ 1`: if `H_n` has no proper `k`-coloring, every
`ℤ/k`-coloring of `H_n` has a zero-sum hyperedge (`exists_zeroSum_of_not_colorable`). -/
theorem ramseySet_subset_zeroSumRamseySet (hk : 1 ≤ G.edgeFinset.card) :
    ramseySet G G.edgeFinset.card ⊆ zeroSumRamseySet G := by
  have : NeZero G.edgeFinset.card := ⟨by omega⟩
  intro n hn c
  exact exists_zeroSum_of_not_colorable (fun E hE => card_of_mem_copyHypergraph G hE)
    ((mem_ramseySet_iff G).mp hn) c

/-- **Remark 3.6.** Let `G` be a graph with `k ≥ 1` edges. Then `R(G, 2) ≤ R(G, ℤ/k) ≤ R(G, k)`;
all three numbers exist by the finite Ramsey theorem (`ramseySet_nonempty`). -/
theorem remark_3_6 (hk : 1 ≤ G.edgeFinset.card) :
    ramseyNumber G 2 ≤ zeroSumRamseyNumber G ∧
      zeroSumRamseyNumber G ≤ ramseyNumber G G.edgeFinset.card := by
  have hsub := ramseySet_subset_zeroSumRamseySet G hk
  have hne := ramseySet_nonempty G G.edgeFinset.card
  exact ⟨csInf_le_csInf (OrderBot.bddBelow _) (hne.mono hsub)
      (zeroSumRamseySet_subset_ramseySet_two G),
    csInf_le_csInf (OrderBot.bddBelow _) hne hsub⟩

end Graph

end ZeroSumRamsey
