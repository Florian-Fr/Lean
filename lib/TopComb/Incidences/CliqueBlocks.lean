module

public import TopComb.Incidences.ArcDrawings

@[expose] public section

/-!
# Graphs with many edges and few crossings

* `TopComb.Incidences.cliqueBlocks n s`: the graph on `0, …, n - 1` that consists of disjoint
  complete graphs on blocks of `s ≥ 1` consecutive numbers (the last block may be smaller).
* `TopComb.Incidences.graphCrossingNumber_cliqueBlocks_le`: its crossing number is at most
  `2 n s³`, since edges in different blocks do not cross in a drawing with the vertices on a line.
* `TopComb.Incidences.exists_graphCrossingNumber_le`: **the crossing lemma is asymptotically
  tight**: for `5 n ≤ m ≤ C(n, 2)` there is a graph with `n` vertices, `m` edges and crossing number
  at most `171 m³ / n²`.

The graph with `m` edges is a subgraph of disjoint complete graphs with about `4 m / n` vertices.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Exercise 4.3.1.
-/

noncomputable section

open Set

namespace TopComb.Incidences

/-- **Disjoint complete graphs on blocks of `s` consecutive numbers**, `s ≥ 1`. -/
def cliqueBlocks (n s : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i : ℕ) / s = j / s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The number of edges of the disjoint complete graphs, from the `n / s` blocks with `s`
elements. -/
theorem div_mul_le_two_mul_ncard_cliqueBlocks (n s : ℕ) :
    n / s * (s * s - s) ≤ 2 * (cliqueBlocks n s).edgeSet.ncard := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hlt {b : Fin (n / s)} {x : Fin s} : (b : ℕ) * s + x < n := by
    have h1 := Nat.mul_le_mul_right s (Nat.succ_le_of_lt b.2)
    have h2 := Nat.div_mul_le_self n s
    have h3 := x.2
    rw [Nat.succ_mul] at h1
    omega
  have hdiv {b : Fin (n / s)} {x : Fin s} : ((b : ℕ) * s + x) / s = b := by
    rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt x.2, Nat.add_zero]
  have hmod {b : Fin (n / s)} {x : Fin s} : ((b : ℕ) * s + x) % s = x := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2]
  let φ : Fin (n / s) × {p : Fin s × Fin s // p ∈ (Finset.univ : Finset (Fin s)).offDiag} →
      (cliqueBlocks n s).Dart := fun p =>
    ⟨(⟨p.1 * s + p.2.1.1, hlt⟩, ⟨p.1 * s + p.2.1.2, hlt⟩), by
      refine ⟨fun h => (Finset.mem_offDiag.1 p.2.2).2.2 (Fin.ext ?_), ?_⟩
      · have h := congrArg (fun i : Fin n => (i : ℕ) % s) h
        simpa only [hmod] using h
      · change (_ * s + _) / s = (_ * s + _) / s
        rw [hdiv, hdiv]⟩
  have hφ : Function.Injective φ := by
    rintro ⟨b, ⟨x, y⟩, h⟩ ⟨b', ⟨x', y'⟩, h'⟩ he
    have h1 : (b : ℕ) * s + x = b' * s + x' :=
      congrArg (fun d : (cliqueBlocks n s).Dart => (d.fst : ℕ)) he
    have h2 : (b : ℕ) * s + y = b' * s + y' :=
      congrArg (fun d : (cliqueBlocks n s).Dart => (d.snd : ℕ)) he
    have h3 : b = b' := Fin.ext (by rw [← hdiv (b := b) (x := x), h1, hdiv])
    have h4 : x = x' := Fin.ext (by rw [← hmod (b := b) (x := x), h1, hmod])
    have h5 : y = y' := Fin.ext (by rw [← hmod (b := b) (x := y), h2, hmod])
    subst h3 h4 h5
    rfl
  have h1 := Fintype.card_le_of_injective φ hφ
  rw [SimpleGraph.dart_card_eq_twice_card_edges, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h1
  rwa [← SimpleGraph.coe_edgeFinset, ncard_coe_finset]

/-- **The crossing number of disjoint complete graphs** with `s` vertices is at most `2 n s³`. -/
theorem graphCrossingNumber_cliqueBlocks_le (n : ℕ) {s : ℕ} (hs : 0 < s) :
    graphCrossingNumber (cliqueBlocks n s) ≤ 2 * (n * s ^ 3 : ℕ) := by
  classical
  let G := cliqueBlocks n s
  -- two edges in the same block, given by a vertex and the residues of the other three vertices
  let T : Finset (Sym2 (Sym2 ℕ)) := (Finset.range n ×ˢ Finset.range s ×ˢ Finset.range s ×ˢ
    Finset.range s).image fun q => s(s(q.1, q.1 / s * s + q.2.1),
      s(q.1 / s * s + q.2.2.1, q.1 / s * s + q.2.2.2))
  have hT : T.card ≤ n * s ^ 3 := by
    refine Finset.card_image_le.trans_eq ?_
    simp only [Finset.card_product, Finset.card_range]
    ring
  let ψ : Sym2 G.edgeSet → Sym2 (Sym2 ℕ) := Sym2.map fun e => e.1.map Fin.val
  have hψ : Function.Injective ψ := Sym2.map.injective fun e e' h =>
    Subtype.ext (Sym2.map.injective Fin.val_injective h)
  let P : Finset (Sym2 G.edgeSet) := Finset.univ.filter fun z => ψ z ∈ T
  have hP : P.card ≤ n * s ^ 3 :=
    (Finset.card_le_card_of_injOn ψ (fun z hz => (Finset.mem_filter.1 hz).2) hψ.injOn).trans hT
  refine (crossingNumber_le_two_mul_card (fun e : G.edgeSet => G.not_isDiag_of_mem_edgeSet e.2)
    (fun i => ((i : ℕ) : ℝ)) (Nat.cast_injective.comp Fin.val_injective)
    (fun e => {x | ∀ i ∈ e.1, ⌊x⌋₊ / s = (i : ℕ) / s}) (fun e a b he x hx => ?_) P
    fun e e' _ h => ?_).trans ?_
  · -- the points between two numbers of a block
    have hab : (a : ℕ) / s = b / s := by
      have : G.Adj a b := by rw [← SimpleGraph.mem_edgeSet, ← he]; exact e.2
      exact this.2
    have key {a b : ℕ} {x : ℝ} (hab : a / s = b / s) (hx : x ∈ openSegment ℝ (a : ℝ) b)
        (hle : a ≤ b) : ⌊x⌋₊ / s = a / s := by
      have h1 := segment_subset_Icc (𝕜 := ℝ) (Nat.cast_le.2 hle : (a : ℝ) ≤ b)
        (openSegment_subset_segment ℝ _ _ hx)
      refine le_antisymm ?_ (Nat.div_le_div_right (Nat.le_floor h1.1))
      rw [hab]
      exact Nat.div_le_div_right (Nat.floor_le_of_le h1.2)
    have hxa : ⌊x⌋₊ / s = (a : ℕ) / s := by
      rcases le_total (a : ℕ) b with h | h
      · exact key hab hx h
      · rw [hab]
        exact key hab.symm (by rwa [openSegment_symm]) h
    intro i hi
    rw [he] at hi
    rcases Sym2.mem_iff.1 hi with rfl | rfl
    · exact hxa
    · exact hxa.trans hab
  · obtain ⟨x, hx, hx'⟩ := h
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨e, he⟩ := e
    obtain ⟨e', he'⟩ := e'
    induction e using Sym2.ind with | _ i j => ?_
    induction e' using Sym2.ind with | _ k l => ?_
    have hi : ⌊x⌋₊ / s = (i : ℕ) / s := hx i (Sym2.mem_mk_left _ _)
    have hj : ⌊x⌋₊ / s = (j : ℕ) / s := hx j (Sym2.mem_mk_right _ _)
    have hk : ⌊x⌋₊ / s = (k : ℕ) / s := hx' k (Sym2.mem_mk_left _ _)
    have hl : ⌊x⌋₊ / s = (l : ℕ) / s := hx' l (Sym2.mem_mk_right _ _)
    refine Finset.mem_image.2 ⟨((i : ℕ), (j : ℕ) % s, (k : ℕ) % s, (l : ℕ) % s), ?_, ?_⟩
    · simp [Nat.mod_lt _ hs]
    · have h1 : (i : ℕ) / s * s + (j : ℕ) % s = j := by rw [← hi, hj, Nat.div_add_mod']
      have h2 : (i : ℕ) / s * s + (k : ℕ) % s = k := by rw [← hi, hk, Nat.div_add_mod']
      have h3 : (i : ℕ) / s * s + (l : ℕ) % s = l := by rw [← hi, hl, Nat.div_add_mod']
      simp only [h1, h2, h3]
      rfl
  · exact mul_le_mul_right (by exact_mod_cast hP) _

/-- **The crossing lemma is asymptotically tight.** For `5 n ≤ m ≤ C(n, 2)` there is a graph with
`n` vertices, `m` edges and crossing number at most `171 m³ / n²`. -/
theorem exists_graphCrossingNumber_le {n m : ℕ} (h5 : 5 * n ≤ m) (hm : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      (n : ℕ∞) ^ 2 * graphCrossingNumber G ≤ 171 * m ^ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : m = 0 := by simpa using hm
    exact ⟨⊥, by simp, by simp⟩
  set s := min n (4 * m / n + 2) with hs
  have hs0 : 0 < s := lt_min hn (Nat.succ_pos _)
  have hsn : s ≤ n := min_le_left _ _
  have hs2 : n * s ≤ 4 * m + 2 * n := by
    have h1 : n * s ≤ n * (4 * m / n + 2) := Nat.mul_le_mul_left n (min_le_right _ _)
    have h2 := Nat.mul_div_le (4 * m) n
    rw [Nat.mul_add] at h1
    omega
  -- the number of edges
  have hedges : m ≤ (cliqueBlocks n s).edgeSet.ncard := by
    have h1 := div_mul_le_two_mul_ncard_cliqueBlocks n s
    rcases le_or_gt n (4 * m / n + 2) with h | h
    · rw [min_eq_left h] at hs
      rw [hs, Nat.div_self hn, one_mul] at h1
      rw [hs]
      have h2 : n.choose 2 * 2 = n * n - n := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd,
          Nat.mul_sub_one]
      omega
    · rw [min_eq_right h.le] at hs
      have h2 : n ≤ 2 * (n / s * s) := by
        have h3 := Nat.div_add_mod' n s
        have h4 := Nat.mod_lt n hs0
        have h5 : 1 * s ≤ n / s * s := Nat.mul_le_mul_right s (Nat.div_pos hsn hs0)
        omega
      have h3 : 4 * m ≤ n * (s - 1) := by
        rw [hs]
        exact (Nat.lt_mul_div_succ (4 * m) hn).le
      have h4 : n * (s - 1) ≤ 2 * (n / s * s) * (s - 1) := Nat.mul_le_mul_right _ h2
      have h5 : 2 * (n / s * s) * (s - 1) = 2 * (n / s * (s * s - s)) := by
        rw [← Nat.mul_sub_one]
        ring
      omega
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hedges
  have hle : SimpleGraph.fromEdgeSet S ≤ cliqueBlocks n s := fun a b hab =>
    hS ((SimpleGraph.fromEdgeSet_adj _).1 hab).1
  refine ⟨SimpleGraph.fromEdgeSet S, ?_, ?_⟩
  · rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.2, hSc]
    exact disjoint_left.2 fun z hz hd => SimpleGraph.not_isDiag_of_mem_edgeSet _ (hS hz) hd
  · refine (mul_le_mul_right ((graphCrossingNumber_mono hle).trans
      (graphCrossingNumber_cliqueBlocks_le n hs0)) _).trans ?_
    have h1 : 5 * (n * s) ≤ 22 * m := by omega
    have h2 := Nat.pow_le_pow_left h1 3
    have h3 : n ^ 2 * (2 * (n * s ^ 3)) ≤ 171 * m ^ 3 := by
      have h4 : (5 * (n * s)) ^ 3 = 125 * (n * s) ^ 3 := by ring
      have h5 : (22 * m) ^ 3 = 10648 * m ^ 3 := by ring
      have h6 : n ^ 2 * (2 * (n * s ^ 3)) = 2 * (n * s) ^ 3 := by ring
      omega
    exact_mod_cast h3

end TopComb.Incidences
