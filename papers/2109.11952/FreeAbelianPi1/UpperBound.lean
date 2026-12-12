module

public import FreeAbelianPi1.Collapse
public import FreeAbelianPi1.Factorization
public import FreeAbelianPi1.WFundamentalGroup
import Mathlib.Tactic.Linarith

/-!
# The upper bound (Theorem 2.8, Theorem 1.1(a))

Collapsing pairwise compatible spurs one at a time (Lemmas 2.5 and 2.6) preserves the fundamental
group, and each collapse of a spur `S` lowers the number of vertices by `|S| − 1`
(`exists_collapse_list`). Applied to `W_m` and a family of pairwise compatible spurs that
partitions the vertices `w_{i,j,k}` this leaves `m² + m + 1 + (number of spurs) − 2·C(m, 2)`
vertices (`exists_collapse_of_spurs`).

* Theorem 2.8: with the `2(2n − 1)` spurs of Lemma 2.7 for a given orthogonal pair of
  1-factorizations, `8n − 1` vertices for `ℤ^{2n}` and `8n − 3` vertices for `ℤ^{2n−1}`.
* Theorem 1.1(a): without 1-factorizations, the colourings `(i, j) ↦ i + j` and
  `(i, j) ↦ (j − i, ⌊i / (j − i)⌋ mod 2)` of the pairs `i < j` are proper and orthogonal
  (`sumColoring`, `diffColoring`), and give `6n + 1` vertices for `ℤⁿ`.

## Main results

* `FreeAbelianPi1.theorem_2_8_even`, `FreeAbelianPi1.theorem_2_8_odd`: Theorem 2.8.
* `FreeAbelianPi1.theorem_1_1_a`: Theorem 1.1(a), with `6n + 1` vertices.
-/

@[expose] public section

namespace FreeAbelianPi1

open TopComb (LtPair)
open WVertex AbstractSimplicialComplex

/-! ### Iterated collapse -/

/-- Collapsing a list of pairwise compatible spurs one at a time. -/
theorem exists_collapse_list : ∀ {V : Type} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (u : V) (L : List (Finset V)),
    (∀ S ∈ L, IsSpur X u S) → L.Pairwise (Compatible X) →
    ∃ (V' : Type) (_ : Fintype V') (Y : AbstractSimplicialComplex V') (u' : V'),
      Fintype.card V' + (L.map Finset.card).sum = Fintype.card V + L.length ∧
      Nonempty (FundamentalGroup (Realization X) (vertex X u) ≃*
        FundamentalGroup (Realization Y) (vertex Y u'))
  | V, _, _, X, b, [], _, _ => ⟨V, inferInstance, X, b, by simp, ⟨MulEquiv.refl _⟩⟩
  | V, _, _, X, b, S :: T, hs, hp => by
    rw [List.pairwise_cons] at hp
    obtain ⟨hST, hT⟩ := hp
    have hS : IsSpur X b S := hs S List.mem_cons_self
    have hsT : ∀ S' ∈ T, IsSpur X b S' := fun S' h => hs S' (List.mem_cons_of_mem _ h)
    have hs' : ∀ S' ∈ T.map (Finset.image (collapseMap S)),
        IsSpur (collapse S X) (collapseMap S b) S' := by
      intro S' h
      obtain ⟨S'', h'', rfl⟩ := List.mem_map.mp h
      exact lemma_2_6_a hS (hsT S'' h'') (hST S'' h'')
    have hp' : (T.map (Finset.image (collapseMap S))).Pairwise (Compatible (collapse S X)) := by
      rw [List.pairwise_map]
      exact hT.imp_of_mem fun ha hb hab =>
        (lemma_2_6_b hS (hsT _ ha) (hsT _ hb) (hST _ ha) (hST _ hb) hab).2.2
    obtain ⟨V', i, Y, u', hcard, ⟨e⟩⟩ :=
      exists_collapse_list (collapse S X) (collapseMap S b) _ hs' hp'
    refine ⟨V', i, Y, u', ?_, ⟨(lemma_2_5 hS).some.trans e⟩⟩
    have hmap : (T.map (Finset.image (collapseMap S))).map Finset.card = T.map Finset.card := by
      rw [List.map_map]
      refine List.map_congr_left fun S' h => ?_
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      have hdis := (hST S' h).1
      exact collapseMap_injOn_compl (Finset.disjoint_left.mp hdis.symm ha)
        (Finset.disjoint_left.mp hdis.symm hb) hab
    rw [hmap, List.length_map, card_collapseVertex] at hcard
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega
termination_by _ _ _ _ _ L => L.length
decreasing_by simp

/-! ### Collapsing spurs of `W_m` -/

theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

/-- Collapsing a family of pairwise compatible spurs of `W_m` that partitions the vertices
`w_{i,j,k}`. -/
theorem exists_collapse_of_spurs {m K : ℕ} (S : Fin 2 × Fin K → Finset (WVertex m))
    (hs : ∀ x, IsSpur (W m) u (S x)) (hc : ∀ x y, x ≠ y → Compatible (W m) (S x) (S y))
    (hw : ∀ x, ∀ z ∈ S x, ∃ p k, z = w p k) (hcov : ∀ p k, ∃ x, w p k ∈ S x) :
    ∃ (V' : Type) (_ : Fintype V') (Y : AbstractSimplicialComplex V') (u' : V'),
      Fintype.card V' + m * (m - 1) = m ^ 2 + m + 1 + 2 * K ∧
      Nonempty (FundamentalGroup (Realization Y) (vertex Y u') ≃* Multiplicative (Fin m → ℤ)) := by
  classical
  let L := (Finset.univ : Finset (Fin 2 × Fin K)).toList.map S
  have hL : ∀ S' ∈ L, IsSpur (W m) u S' := by
    intro S' h
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
    exact hs x
  have hLp : L.Pairwise (Compatible (W m)) := by
    rw [List.pairwise_map]
    exact (Finset.nodup_toList _).imp fun h => hc _ _ h
  obtain ⟨V', i, Y, u', hcard, ⟨e⟩⟩ := exists_collapse_list (W m) u L hL hLp
  refine ⟨V', i, Y, u', ?_, ⟨e.symm.trans (lemma_2_2 m).some⟩⟩
  -- the spurs partition the `2·C(m, 2)` vertices `w_{i,j,k}`
  have hsum : (L.map Finset.card).sum = 2 * m.choose 2 := by
    rw [List.map_map, Finset.sum_map_toList]
    simp only [Function.comp_def]
    have hdisj :
        ((Finset.univ : Finset (Fin 2 × Fin K)) : Set (Fin 2 × Fin K)).PairwiseDisjoint S :=
      fun x _ y _ hxy => (hc x y hxy).1
    rw [← Finset.card_biUnion hdisj]
    have hbi : Finset.univ.biUnion S =
        (Finset.univ : Finset (LtPair m × Fin 2)).image fun pk => w pk.1 pk.2 := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨p, k, rfl⟩ := hw x z hx
        exact ⟨(p, k), rfl⟩
      · rintro ⟨⟨p, k⟩, rfl⟩
        exact hcov p k
    rw [hbi, Finset.card_image_of_injective _ (fun a b h => by
      simp only [WVertex.w.injEq] at h
      exact Prod.ext h.1 h.2), Finset.card_univ, Fintype.card_prod, TopComb.card_ltPair,
      Fintype.card_fin, mul_comm]
  have hlen : L.length = 2 * K := by
    simp [L, Finset.length_toList]
  rw [hsum, hlen, card_wVertex, two_mul_choose_two] at hcard
  exact hcard

/-! ### Theorem 2.8 -/

/-- **Theorem 2.8 of arXiv:2109.11952** (even case). Given an orthogonal pair of
1-factorizations of `K_{2n}`, there is a simplicial complex on `8n − 1` vertices with
`π₁ ≅ ℤ^{2n}`. -/
theorem theorem_2_8_even {n : ℕ} (hn : 1 ≤ n) (h : OrthogonalPair n) :
    ∃ (V : Type) (_ : Fintype V) (X : AbstractSimplicialComplex V) (v₀ : V),
      Fintype.card V = 8 * n - 1 ∧
      Nonempty (FundamentalGroup (Realization X) (vertex X v₀) ≃*
        Multiplicative (Fin (2 * n) → ℤ)) := by
  obtain ⟨S, -, hs, hc, hw, hcov⟩ := lemma_2_7_even h
  obtain ⟨V, i, X, v₀, hcard, he⟩ := exists_collapse_of_spurs S hs hc hw hcov
  refine ⟨V, i, X, v₀, ?_, he⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e2 : 8 * (k + 1) - 1 = 8 * k + 7 := by omega
  rw [e1] at hcard
  rw [e2]
  nlinarith [hcard]

/-- **Theorem 2.8 of arXiv:2109.11952** (odd case). Given an orthogonal pair of
1-factorizations of `K_{2n}`, there is a simplicial complex on `8n − 3` vertices with
`π₁ ≅ ℤ^{2n−1}`. -/
theorem theorem_2_8_odd {n : ℕ} (hn : 1 ≤ n) (h : OrthogonalPair n) :
    ∃ (V : Type) (_ : Fintype V) (X : AbstractSimplicialComplex V) (v₀ : V),
      Fintype.card V = 8 * n - 3 ∧
      Nonempty (FundamentalGroup (Realization X) (vertex X v₀) ≃*
        Multiplicative (Fin (2 * n - 1) → ℤ)) := by
  obtain ⟨S, -, hs, hc, hw, hcov⟩ := lemma_2_7_odd h
  obtain ⟨V, i, X, v₀, hcard, he⟩ := exists_collapse_of_spurs S hs hc hw hcov
  refine ⟨V, i, X, v₀, ?_, he⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e2 : 8 * (k + 1) - 3 = 8 * k + 5 := by omega
  have e3 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [e1, e3] at hcard
  rw [e2]
  nlinarith [hcard]

/-! ### Theorem 1.1(a) -/

/-- The colouring `(i, j) ↦ i + j` of the pairs `i < j` of `[n]`. -/
def sumColoring (n : ℕ) (p : LtPair n) : Fin (2 * n) :=
  ⟨p.1.1 + p.1.2, by have := p.1.1.2; have := p.1.2.2; omega⟩

/-- The colouring `(i, j) ↦ (d, ⌊i / d⌋ mod 2)`, `d = j − i`, of the pairs `i < j` of `[n]`,
encoded as `2d + ⌊i / d⌋ mod 2`. -/
def diffColoring (n : ℕ) (p : LtPair n) : Fin (2 * n) :=
  ⟨2 * (p.1.2.1 - p.1.1.1) + p.1.1.1 / (p.1.2.1 - p.1.1.1) % 2, by
    have := p.1.2.2
    have := Nat.mod_lt (p.1.1.1 / (p.1.2.1 - p.1.1.1)) (by omega : 2 > 0)
    omega⟩

theorem ltPair_ext {n : ℕ} {p q : LtPair n} (h1 : p.1.1.1 = q.1.1.1) (h2 : p.1.2.1 = q.1.2.1) :
    p = q :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

theorem isMatchingColoring_sumColoring (n : ℕ) : IsMatchingColoring (sumColoring n) := by
  rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩ ⟨⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩, hij'⟩ hne h
  simp only [sumColoring, Fin.mk.injEq] at h
  have hij : i < j := hij
  have hij' : i' < j' := hij'
  have hne' : ¬ (i = i' ∧ j = j') := fun ⟨h1, h2⟩ => hne (ltPair_ext h1 h2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ne_eq, Fin.mk.injEq] <;> omega

theorem diffColoring_eq {n : ℕ} {p q : LtPair n} (h : diffColoring n p = diffColoring n q) :
    p.1.2.1 - p.1.1.1 = q.1.2.1 - q.1.1.1 ∧
      p.1.1.1 / (p.1.2.1 - p.1.1.1) % 2 = q.1.1.1 / (q.1.2.1 - q.1.1.1) % 2 := by
  simp only [diffColoring, Fin.mk.injEq] at h
  have := Nat.mod_lt (p.1.1.1 / (p.1.2.1 - p.1.1.1)) (by omega : 2 > 0)
  have := Nat.mod_lt (q.1.1.1 / (q.1.2.1 - q.1.1.1)) (by omega : 2 > 0)
  omega

theorem isMatchingColoring_diffColoring (n : ℕ) : IsMatchingColoring (diffColoring n) := by
  intro p q hne h
  obtain ⟨hd, hb⟩ := diffColoring_eq h
  obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩ := p
  obtain ⟨⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩, hij'⟩ := q
  have hij : i < j := hij
  have hij' : i' < j' := hij'
  simp only at hd hb
  have hne' : ¬ (i = i' ∧ j = j') := fun ⟨h1, h2⟩ => hne (ltPair_ext h1 h2)
  -- two edges of equal difference `d` sharing a vertex are `(a, a + d)` and `(a + d, a + 2d)`
  have key : ∀ a b d : ℕ, 0 < d → b = a + d → b / d % 2 ≠ a / d % 2 := by
    intro a b d hd hb
    rw [hb, Nat.add_div_right a hd]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ne_eq, Fin.mk.injEq] <;> intro e
  · exact hne' ⟨e, by omega⟩
  · rw [hd] at hb
    exact key i' i (j' - i') (by omega) (by omega) hb
  · rw [hd] at hb
    exact key i i' (j' - i') (by omega) (by omega) hb.symm
  · exact hne' ⟨by omega, e⟩

theorem isOrthogonal_sum_diff (n : ℕ) : IsOrthogonal (sumColoring n) (diffColoring n) := by
  intro p q h1 h2
  obtain ⟨hd, -⟩ := diffColoring_eq h2
  simp only [sumColoring, Fin.mk.injEq] at h1
  have := p.2
  have := q.2
  exact ltPair_ext (by simp only [Fin.lt_def] at *; omega) (by simp only [Fin.lt_def] at *; omega)

/-- **Theorem 1.1(a) of arXiv:2109.11952.** For every `n` there is a simplicial complex on
`6n + 1` vertices with `π₁ ≅ ℤⁿ`. -/
theorem theorem_1_1_a (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (X : AbstractSimplicialComplex V) (v₀ : V),
      Fintype.card V = 6 * n + 1 ∧
      Nonempty (FundamentalGroup (Realization X) (vertex X v₀) ≃*
        Multiplicative (Fin n → ℤ)) := by
  have hc : ∀ k, IsMatchingColoring (![sumColoring n, diffColoring n] k) := by
    intro k
    fin_cases k
    · exact isMatchingColoring_sumColoring n
    · exact isMatchingColoring_diffColoring n
  obtain ⟨hs, hcomp, hw, hcov⟩ := spurs_of_orthogonal hc (isOrthogonal_sum_diff n)
  obtain ⟨V, i, X, v₀, hcard, he⟩ := exists_collapse_of_spurs _ hs hcomp hw hcov
  refine ⟨V, i, X, v₀, ?_, he⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hcard
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcard
  nlinarith

end FreeAbelianPi1
