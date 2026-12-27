module

public import TopComb.BoundedIndependence.DualLabels

/-!
# The dodecahedral graph

The dodecahedral graph is the generalized Petersen graph with vertices `aᵢ`, `bᵢ` and edges
`aᵢ aᵢ₊₁`, `aᵢ bᵢ`, `bᵢ bᵢ₊₂`, where the indices are taken modulo `10`. It is `3`-regular. This file
determines its maximum independent sets and proves a lower bound for the Leray number of `I₈(G)`.

* `TopComb.BoundedIndependence.dodecahedralGraph`: the graph on `Fin 10 ⊕ Fin 10`;
* `TopComb.BoundedIndependence.isIndepSet_dodecahedralGraph_iff_exists`: **there are exactly five
  independent sets with `8` elements**; `TopComb.BoundedIndependence.indepNum_dodecahedralGraph`:
  the independence number is `8`;
* `TopComb.BoundedIndependence.not_hZero_boundedIndepComplex_dodecahedralGraph`:
  `H̃₁₅(I₈(G)) ≠ 0` over every field;
* `TopComb.BoundedIndependence.le_lerayNumber_dodecahedralGraph`,
  `TopComb.BoundedIndependence.le_collapsibilityNumber_dodecahedralGraph`: **`L(I₈(G)) ≥ 16` and
  `C(I₈(G)) ≥ 16`**. The number `⌈(Δ + 1) / 2⌉ (n - 1)` is `14` for `Δ = 3` and `n = 8`, so it is
  not an upper bound for the collapsibility number of `Iₙ(G)` for all graphs with maximum degree at
  most `Δ`.

## Proof

Every vertex is in three of the twelve pentagons, and an independent set has at most two vertices in
a pentagon. So an independent set has at most `8` elements, and if it has `8` elements, then it has
two vertices in every pentagon. Then the two vertices in one pentagon determine all other vertices,
which gives five sets `J₀, …, J₄`.

For the homology the vertices are labelled by `0`, `1`, `2` if `J₀`, `J₁`, `J₂` is the first of
these three sets that contains the vertex, and by `3` if the vertex is in none of them. The vertices
with label `3` are in `J₃ ∩ J₄`. So every set `Jₖ` contains all vertices with some label, and
`TopComb.BoundedIndependence.not_acyc_boundedIndepComplex_of_labels` applies with four labels and
twenty vertices.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Section 7.2.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray TopComb.SetChain

namespace TopComb.BoundedIndependence

/-! ### The graph -/

/-- The **dodecahedral graph** as a generalized Petersen graph: the vertices are `aᵢ = inl i` and
`bᵢ = inr i` for `i` modulo `10`, and the edges are `aᵢ aᵢ₊₁`, `aᵢ bᵢ` and `bᵢ bᵢ₊₂`. -/
def dodecahedralGraph : SimpleGraph (Fin 10 ⊕ Fin 10) where
  Adj
    | .inl i, .inl j => j = i + 1 ∨ i = j + 1
    | .inr i, .inr j => j = i + 2 ∨ i = j + 2
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
  symm := ⟨by rintro (i | i) (j | j) h <;> exact h.symm⟩
  loopless := ⟨by rintro (i | i) h <;> revert i <;> decide⟩

instance : DecidableRel dodecahedralGraph.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1))
  | .inr i, .inr j => inferInstanceAs (Decidable (j = i + 2 ∨ i = j + 2))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = j))

/-- The dodecahedral graph is `3`-regular. -/
theorem isRegularOfDegree_dodecahedralGraph : dodecahedralGraph.IsRegularOfDegree 3 := by
  intro v
  revert v
  decide +kernel

/-- The five maximum independent sets of the dodecahedral graph: the set with the number `i`
consists of `aᵢ, aᵢ₊₂, aᵢ₊₅, aᵢ₊₇, bᵢ₋₂, bᵢ₋₁, bᵢ₊₃, bᵢ₊₄`. -/
def dodecahedralIndepSet (k : Fin 5) : Finset (Fin 10 ⊕ Fin 10) :=
  let i : Fin 10 := k.castLE (by decide)
  {.inl i, .inl (i + 2), .inl (i + 5), .inl (i + 7), .inr (i - 2), .inr (i - 1), .inr (i + 3),
    .inr (i + 4)}

theorem isIndepSet_dodecahedralIndepSet (k : Fin 5) :
    dodecahedralGraph.IsIndepSet (dodecahedralIndepSet k : Set (Fin 10 ⊕ Fin 10)) := by
  have h : ∀ k, ∀ x ∈ dodecahedralIndepSet k, ∀ y ∈ dodecahedralIndepSet k,
      ¬ dodecahedralGraph.Adj x y := by decide +kernel
  exact fun x hx y hy _ => h k x hx y hy

theorem card_dodecahedralIndepSet (k : Fin 5) : #(dodecahedralIndepSet k) = 8 := by
  revert k
  decide +kernel

/-! ### The independent sets with eight elements -/

/-- The two elements `b₀`, `b₄` of the pentagon `b₀ b₂ b₄ b₆ b₈` determine an independent set with
two elements in every pentagon. Here `x` and `y` are the indicator functions of the set on the
vertices `aᵢ` and `bᵢ`. -/
theorem eq_of_pentagons {x y : Fin 10 → ℕ} (h1 : ∀ i, x i + y i ≤ 1)
    (h2 : ∀ i, x i + x (i + 1) ≤ 1) (h3 : ∀ i, y i + y (i + 2) ≤ 1)
    (hp : ∀ i, x i + x (i + 1) + x (i + 2) + y i + y (i + 2) = 2) (h0 : y 0 = 1) (h4 : y 4 = 1) :
    (∀ i, x i = if i ∈ ({1, 3, 6, 8} : Finset (Fin 10)) then 1 else 0) ∧
      ∀ i, y i = if i ∈ ({0, 4, 5, 9} : Finset (Fin 10)) then 1 else 0 := by
  have x0 : x 0 = 0 := by have := h1 0; omega
  have x4 : x 4 = 0 := by have := h1 4; omega
  have y2 : y 2 = 0 := by have : y 0 + y 2 ≤ 1 := h3 0; omega
  have y6 : y 6 = 0 := by have : y 4 + y 6 ≤ 1 := h3 4; omega
  have y8 : y 8 = 0 := by have : y 8 + y 0 ≤ 1 := h3 8; omega
  have p0 : x 0 + x 1 + x 2 + y 0 + y 2 = 2 := hp 0
  have p2 : x 2 + x 3 + x 4 + y 2 + y 4 = 2 := hp 2
  have p4 : x 4 + x 5 + x 6 + y 4 + y 6 = 2 := hp 4
  have p6 : x 6 + x 7 + x 8 + y 6 + y 8 = 2 := hp 6
  have p8 : x 8 + x 9 + x 0 + y 8 + y 0 = 2 := hp 8
  have q1 : x 1 + x 2 ≤ 1 := h2 1
  have q2 : x 2 + x 3 ≤ 1 := h2 2
  have q5 : x 5 + x 6 ≤ 1 := h2 5
  have q6 : x 6 + x 7 ≤ 1 := h2 6
  have q7 : x 7 + x 8 ≤ 1 := h2 7
  have q8 : x 8 + x 9 ≤ 1 := h2 8
  have p1 : x 1 + x 2 + x 3 + y 1 + y 3 = 2 := hp 1
  have p3 : x 3 + x 4 + x 5 + y 3 + y 5 = 2 := hp 3
  have p5 : x 5 + x 6 + x 7 + y 5 + y 7 = 2 := hp 5
  have p7 : x 7 + x 8 + x 9 + y 7 + y 9 = 2 := hp 7
  have p9 : x 9 + x 0 + x 1 + y 9 + y 1 = 2 := hp 9
  have r1 := h1 1
  have r3 := h1 3
  have r6 := h1 6
  have r8 := h1 8
  have s3 : y 3 + y 5 ≤ 1 := h3 3
  have s5 : y 5 + y 7 ≤ 1 := h3 5
  have s7 : y 7 + y 9 ≤ 1 := h3 7
  have s9 : y 9 + y 1 ≤ 1 := h3 9
  have x2 : x 2 = 0 := by omega
  have x1 : x 1 = 1 := by omega
  have x3 : x 3 = 1 := by omega
  have y1 : y 1 = 0 := by omega
  have y3 : y 3 = 0 := by omega
  have x7 : x 7 = 0 := by omega
  have x6 : x 6 = 1 := by omega
  have x5 : x 5 = 0 := by omega
  have x8 : x 8 = 1 := by omega
  have x9 : x 9 = 0 := by omega
  have y5 : y 5 = 1 := by omega
  have y7 : y 7 = 0 := by omega
  have y9 : y 9 = 1 := by omega
  constructor <;> intro i <;> fin_cases i <;> assumption

/-- An independent set with at least `8` elements is one of the five sets, for the indicator
functions `x`, `y` of the set on the vertices `aᵢ` and `bᵢ`. -/
theorem exists_eq_of_indicator {x y : Fin 10 → ℕ} (h1 : ∀ i, x i + y i ≤ 1)
    (h2 : ∀ i, x i + x (i + 1) ≤ 1) (h3 : ∀ i, y i + y (i + 2) ≤ 1)
    (hsum : 8 ≤ ∑ i, x i + ∑ i, y i) :
    ∃ k : Fin 5, (∀ i, x i = if .inl i ∈ dodecahedralIndepSet k then 1 else 0) ∧
      ∀ i, y i = if .inr i ∈ dodecahedralIndepSet k then 1 else 0 := by
  -- the twelve pentagons contain at most two elements
  have p1 : ∀ i, x i + x (i + 1) + x (i + 2) + y i + y (i + 2) ≤ 2 := fun i => by
    have := h2 i
    have h4 := h2 (i + 1)
    have := h1 i
    have := h1 (i + 2)
    have := h3 i
    rw [show i + 1 + 1 = i + 2 by rw [add_assoc]; rfl] at h4
    omega
  have hodd : y 1 + y 3 + y 5 + y 7 + y 9 ≤ 2 := by
    have a1 : y 1 + y 3 ≤ 1 := h3 1
    have a2 : y 3 + y 5 ≤ 1 := h3 3
    have a3 : y 5 + y 7 ≤ 1 := h3 5
    have a4 : y 7 + y 9 ≤ 1 := h3 7
    have a5 : y 9 + y 1 ≤ 1 := h3 9
    omega
  have b1 : y 0 + y 2 ≤ 1 := h3 0
  have b2 : y 2 + y 4 ≤ 1 := h3 2
  have b3 : y 4 + y 6 ≤ 1 := h3 4
  have b4 : y 6 + y 8 ≤ 1 := h3 6
  have b5 : y 8 + y 0 ≤ 1 := h3 8
  have sum10 : ∀ f : Fin 10 → ℕ,
      ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
    rfl
  -- all of them contain exactly two elements
  have htot : ∑ i, (x i + x (i + 1) + x (i + 2) + y i + y (i + 2)) =
      3 * ∑ i, x i + 2 * ∑ i, y i := by
    have c1 : ∀ (f : Fin 10 → ℕ) (c : Fin 10), ∑ i, f (i + c) = ∑ i, f i :=
      fun f c => Equiv.sum_comp (Equiv.addRight c) f
    simp only [sum_add_distrib, c1 x, c1 y]
    ring
  have hyy := sum10 y
  have hle : ∑ i, (x i + x (i + 1) + x (i + 2) + y i + y (i + 2)) ≤ ∑ _i : Fin 10, 2 :=
    sum_le_sum fun i _ => p1 i
  have h20 : ∑ _i : Fin 10, 2 = 20 := by simp
  have hev : y 0 + y 2 + y 4 + y 6 + y 8 = 2 := by omega
  have hp : ∀ i, x i + x (i + 1) + x (i + 2) + y i + y (i + 2) = 2 := fun i =>
    (sum_eq_sum_iff_of_le fun i _ => p1 i).1 (by omega) i (mem_univ i)
  -- the rotations of the case `b₀`, `b₄`
  have key : ∀ (c : Fin 10) (k : Fin 5), y (0 + c) = 1 → y (4 + c) = 1 →
      (∀ i, i - c ∈ ({1, 3, 6, 8} : Finset (Fin 10)) ↔ .inl i ∈ dodecahedralIndepSet k) →
      (∀ i, i - c ∈ ({0, 4, 5, 9} : Finset (Fin 10)) ↔ .inr i ∈ dodecahedralIndepSet k) →
      ∃ k : Fin 5, (∀ i, x i = if .inl i ∈ dodecahedralIndepSet k then 1 else 0) ∧
        ∀ i, y i = if .inr i ∈ dodecahedralIndepSet k then 1 else 0 := by
    intro c k hc hc' hx hy
    have h := eq_of_pentagons (x := fun i => x (i + c)) (y := fun i => y (i + c))
      (fun i => h1 _) (fun i => by simpa only [add_right_comm] using h2 (i + c))
      (fun i => by simpa only [add_right_comm] using h3 (i + c))
      (fun i => by simpa only [add_right_comm] using hp (i + c)) hc hc'
    refine ⟨k, fun i => ?_, fun i => ?_⟩
    · have h4 := h.1 (i - c)
      simp only [sub_add_cancel, hx] at h4
      exact h4
    · have h4 := h.2 (i - c)
      simp only [sub_add_cancel, hy] at h4
      exact h4
  have hcases : (y 0 = 1 ∧ y 4 = 1) ∨ (y 2 = 1 ∧ y 6 = 1) ∨ (y 4 = 1 ∧ y 8 = 1) ∨
      (y 6 = 1 ∧ y 0 = 1) ∨ (y 8 = 1 ∧ y 2 = 1) := by omega
  rcases hcases with h | h | h | h | h
  · exact key 0 1 h.1 h.2 (by decide +kernel) (by decide +kernel)
  · exact key 2 3 h.1 h.2 (by decide +kernel) (by decide +kernel)
  · exact key 4 0 h.1 h.2 (by decide +kernel) (by decide +kernel)
  · exact key 6 2 h.1 h.2 (by decide +kernel) (by decide +kernel)
  · exact key 8 4 h.1 h.2 (by decide +kernel) (by decide +kernel)

/-- An independent set of the dodecahedral graph with at least `8` elements is one of the five sets
`dodecahedralIndepSet k`. -/
theorem exists_eq_dodecahedralIndepSet {J : Finset (Fin 10 ⊕ Fin 10)}
    (hJ : dodecahedralGraph.IsIndepSet (J : Set (Fin 10 ⊕ Fin 10))) (hJ8 : 8 ≤ #J) :
    ∃ k, J = dodecahedralIndepSet k := by
  have hadj : ∀ u v, dodecahedralGraph.Adj u v →
      (if u ∈ J then 1 else 0) + (if v ∈ J then 1 else 0) ≤ 1 := fun u v huv => by
    split_ifs with h1 h2 <;> try omega
    exact absurd huv (hJ h1 h2 huv.ne)
  obtain ⟨k, hx, hy⟩ := exists_eq_of_indicator (x := fun i => if .inl i ∈ J then 1 else 0)
    (y := fun i => if .inr i ∈ J then 1 else 0)
    (fun i => hadj (.inl i) (.inr i) (Eq.refl i))
    (fun i => hadj (.inl i) (.inl (i + 1)) (Or.inl rfl))
    (fun i => hadj (.inr i) (.inr (i + 2)) (Or.inl rfl)) (by
      rw [← Fintype.sum_sum_type fun v => if v ∈ J then 1 else 0]
      simpa using hJ8)
  have hiff : ∀ p q : Prop, ∀ [Decidable p] [Decidable q],
      (if p then 1 else 0 : ℕ) = (if q then 1 else 0) → (p ↔ q) := fun p q _ _ h => by
    by_cases hp : p <;> by_cases hq : q <;> simp_all
  exact ⟨k, ext fun v => by
    cases v with
    | inl i => exact hiff _ _ (hx i)
    | inr i => exact hiff _ _ (hy i)⟩

/-- **The maximum independent sets of the dodecahedral graph** (Section 7.2 of arXiv:1912.12605).
There are exactly five independent sets with `8` elements. (The graph also has independent sets with
fewer elements that are maximal with respect to inclusion.) -/
theorem isIndepSet_dodecahedralGraph_iff_exists {J : Finset (Fin 10 ⊕ Fin 10)} :
    dodecahedralGraph.IsIndepSet (J : Set (Fin 10 ⊕ Fin 10)) ∧ #J = 8 ↔
      ∃ k, J = dodecahedralIndepSet k := by
  refine ⟨fun h => exists_eq_dodecahedralIndepSet h.1 h.2.ge, ?_⟩
  rintro ⟨k, rfl⟩
  exact ⟨isIndepSet_dodecahedralIndepSet k, card_dodecahedralIndepSet k⟩

/-- The independence number of the dodecahedral graph is `8`. -/
theorem indepNum_dodecahedralGraph : dodecahedralGraph.indepNum = 8 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨J, hJ⟩ := dodecahedralGraph.exists_isNIndepSet_indepNum
    by_contra! hlt
    obtain ⟨k, hk⟩ := exists_eq_dodecahedralIndepSet hJ.isIndepSet (by rw [hJ.card_eq]; omega)
    have := card_dodecahedralIndepSet k
    rw [← hk, hJ.card_eq] at this
    omega
  · rw [← card_dodecahedralIndepSet 0]
    exact (isIndepSet_dodecahedralIndepSet 0).card_le_indepNum

/-! ### The Leray number -/

section Leray

/-- The label of a vertex: the first of the sets with the numbers `0`, `1`, `2` that contains it,
and `3` if it is in none of them. -/
def dodecahedralLabel (v : Fin 10 ⊕ Fin 10) : Fin 4 :=
  if v ∈ dodecahedralIndepSet 0 then 0 else if v ∈ dodecahedralIndepSet 1 then 1 else
    if v ∈ dodecahedralIndepSet 2 then 2 else 3

variable (K : Type*) [Field K] (o : LinearOrder (Fin 10 ⊕ Fin 10))

/-- **The homology of `I₈(G)` for the dodecahedral graph** `G` in degree `15` is not zero over any
field, for every linear order of the vertices (Proposition 7.2 of arXiv:1912.12605). -/
theorem not_hZero_boundedIndepComplex_dodecahedralGraph :
    ¬ HZero K (boundedIndepComplex dodecahedralGraph 8) 15 := by
  have h1 : ∀ k : Fin 5, ∃ i, ∀ x, dodecahedralLabel x = i → x ∈ dodecahedralIndepSet k := by
    decide +kernel
  have h2 : ∀ i, dodecahedralLabel (![.inl 0, .inl 3, .inr 1, .inr 2] i) = i := by decide +kernel
  have h3 : ∀ i, ∃ k : Fin 5, ∀ j : Fin 4,
      (![.inl 0, .inl 3, .inr 1, .inr 2] : Fin 4 → Fin 10 ⊕ Fin 10) j ∈ dodecahedralIndepSet k →
        j = i := by decide +kernel
  refine not_acyc_boundedIndepComplex_of_labels K (ℓ := dodecahedralLabel) (fun J hJ hJ8 => ?_) h2
    (fun i => ?_) (by simp)
  · obtain ⟨k, rfl⟩ := exists_eq_dodecahedralIndepSet hJ hJ8.ge
    exact h1 k
  · obtain ⟨k, hk⟩ := h3 i
    exact ⟨_, isIndepSet_dodecahedralIndepSet k, card_dodecahedralIndepSet k, hk⟩

/-- **The Leray number for the dodecahedral graph** (Proposition 7.2 of arXiv:1912.12605):
`L(I₈(G)) ≥ 16` over every field, for every linear order of the vertices. -/
theorem le_lerayNumber_dodecahedralGraph :
    16 ≤ lerayNumber K (boundedIndepComplex dodecahedralGraph 8) := by
  refine le_lerayNumber_of_not_acyc (n := 16) (W := univ) ?_
  rw [show induced (boundedIndepComplex dodecahedralGraph 8) univ =
    boundedIndepComplex dodecahedralGraph 8 from Set.ext fun s => and_iff_left (subset_univ s)]
  exact not_hZero_boundedIndepComplex_dodecahedralGraph K o

end Leray

/-- **The collapsibility number for the dodecahedral graph** (Section 7.2 of arXiv:1912.12605):
`C(I₈(G)) ≥ 16`. The graph is `3`-regular and `⌈(3 + 1) / 2⌉ (8 - 1) = 14`, so
`⌈(Δ + 1) / 2⌉ (n - 1)` is not an upper bound for `C(Iₙ(G))` for all graphs with maximum degree at
most `Δ` (see Conjecture 1.4 of arXiv:1912.12605). -/
theorem le_collapsibilityNumber_dodecahedralGraph :
    16 ≤ collapsibilityNumber (boundedIndepComplex dodecahedralGraph 8) := by
  have o : LinearOrder (Fin 10 ⊕ Fin 10) := by classical exact linearOrderOfSTO WellOrderingRel
  exact (le_lerayNumber_dodecahedralGraph ℚ o).trans
    (lerayNumber_le_collapsibilityNumber ℚ (isLowerSet_boundedIndepComplex _ 8))

/-- The bound `C(Iₙ(G)) ≤ ⌈(Δ + 1) / 2⌉ (n - 1)` does not hold for all finite graphs with maximum
degree at most `Δ`: this is Conjecture 1.4 of arXiv:1912.12605, for which Section 7.2 of the paper
gives the dodecahedral graph as a counterexample with `Δ = 3` and `n = 8`. -/
theorem not_forall_isCollapsible_boundedIndepComplex :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ n : ℕ),
      (∀ v, G.degree v ≤ Δ) → 1 ≤ n →
        IsCollapsible ((Δ + 2) / 2 * (n - 1)) (boundedIndepComplex G n) := by
  intro h
  have h1 := h _ dodecahedralGraph 3 8 (fun v => (isRegularOfDegree_dodecahedralGraph v).le)
    (by omega)
  have h2 := le_collapsibilityNumber_dodecahedralGraph.trans h1.collapsibilityNumber_le
  norm_num at h2

end TopComb.BoundedIndependence
