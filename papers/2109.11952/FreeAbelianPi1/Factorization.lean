module

public import FreeAbelianPi1.WComplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Orthogonal 1-factorizations and spurs in `W_n` (Lemma 2.7)

A 1-factorization of the complete graph `K_{2n}` is encoded as an edge colouring
`c : LtPair (2n) → Fin (2n − 1)` in which edges of equal colour share no vertex
(`IsMatchingColoring`); its colour classes are the perfect matchings. Two colourings are
orthogonal if no two distinct edges have equal colours in both (`IsOrthogonal`), and
`OrthogonalPair n` asserts that an orthogonal pair of 1-factorizations of `K_{2n}` exists. By a
theorem of Mullin and Wallis this holds for `n ≠ 2, 3`; that theorem is not formalized, and the
results below take the pair as a hypothesis.

For colourings `c 0`, `c 1` of the pairs of `[m]`, the spur of a colour `x = (k, col)` is
`S_x = {w_{i,j,k} : c k (i, j) = col}` (`factorSpur`).

## Main results

* `FreeAbelianPi1.isSpur_factorSpur`, `FreeAbelianPi1.compatible_factorSpur`: for matching
  colourings the `S_x` are spurs in `(W_m, u)`, pairwise compatible if the colourings are
  orthogonal.
* `FreeAbelianPi1.lemma_2_7_even`, `FreeAbelianPi1.lemma_2_7_odd`: Lemma 2.7 for `W_{2n}` and
  `W_{2n−1}`, for a given orthogonal pair.
-/

@[expose] public section

namespace FreeAbelianPi1

open TopComb (LtPair)
open WVertex

variable {m K : ℕ}

/-- An edge colouring of the complete graph on `Fin m` in which edges of equal colour share no
vertex. With `m = 2n` and `2n − 1` colours its colour classes are perfect matchings, so it is a
1-factorization. -/
def IsMatchingColoring (c : LtPair m → Fin K) : Prop :=
  ∀ p q, p ≠ q → c p = c q → PairDisjoint p q

/-- No two distinct edges have equal colours under both colourings. -/
def IsOrthogonal (c₁ c₂ : LtPair m → Fin K) : Prop :=
  ∀ p q, c₁ p = c₁ q → c₂ p = c₂ q → p = q

/-- An orthogonal pair of 1-factorizations of the complete graph `K_{2n}` exists. -/
def OrthogonalPair (n : ℕ) : Prop :=
  ∃ c₁ c₂ : LtPair (2 * n) → Fin (2 * n - 1),
    IsMatchingColoring c₁ ∧ IsMatchingColoring c₂ ∧ IsOrthogonal c₁ c₂

/-- The spur `S_{(k, col)} = {w_{i,j,k} : c k (i, j) = col}`. -/
def factorSpur (c : Fin 2 → LtPair m → Fin K) (x : Fin 2 × Fin K) : Finset (WVertex m) :=
  (Finset.univ.filter fun p => c x.1 p = x.2).image fun p => w p x.1

theorem mem_factorSpur {c : Fin 2 → LtPair m → Fin K} {x : Fin 2 × Fin K} {y : WVertex m} :
    y ∈ factorSpur c x ↔ ∃ p, c x.1 p = x.2 ∧ w p x.1 = y := by
  simp [factorSpur]

theorem w_mem_factorSpur (c : Fin 2 → LtPair m → Fin K) (p : LtPair m) (k : Fin 2) :
    w p k ∈ factorSpur c (k, c k p) :=
  mem_factorSpur.mpr ⟨p, rfl, rfl⟩

/-- For a matching colouring, each `S_x` is a spur in `(W_m, u)`. -/
theorem isSpur_factorSpur {c : Fin 2 → LtPair m → Fin K} (hc : ∀ k, IsMatchingColoring (c k))
    (x : Fin 2 × Fin K) : IsSpur (W m) u (factorSpur c x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨p, -, hp⟩ := mem_factorSpur.mp h
    cases hp
  · intro y hy
    obtain ⟨p, -, rfl⟩ := mem_factorSpur.mp hy
    exact adj_u_w p x.1
  · intro y hy y' hy' hadj
    obtain ⟨p, -, rfl⟩ := mem_factorSpur.mp hy
    obtain ⟨q, -, rfl⟩ := mem_factorSpur.mp hy'
    obtain rfl := eq_of_adj_w_w hadj
    exact hadj.1 rfl
  · intro y hy y' hy' hne z hz hz'
    obtain ⟨p, hp, rfl⟩ := mem_factorSpur.mp hy
    obtain ⟨q, hq, rfl⟩ := mem_factorSpur.mp hy'
    have hpq : p ≠ q := fun e => hne (e ▸ rfl)
    exact eq_u_of_adj_w_of_adj_w (hc x.1 p q hpq (hp.trans hq.symm)) hz hz'

/-- For orthogonal matching colourings, distinct `S_x`, `S_y` are compatible spurs. -/
theorem compatible_factorSpur {c : Fin 2 → LtPair m → Fin K} (ho : IsOrthogonal (c 0) (c 1))
    {x y : Fin 2 × Fin K} (hxy : x ≠ y) : Compatible (W m) (factorSpur c x) (factorSpur c y) := by
  obtain ⟨k₁, d₁⟩ := x
  obtain ⟨k₂, d₂⟩ := y
  refine ⟨Finset.disjoint_left.mpr fun z hz hz' => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_factorSpur.mp hz
    obtain ⟨q, hq, hqp⟩ := mem_factorSpur.mp hz'
    simp only [WVertex.w.injEq] at hqp
    obtain ⟨rfl, hk⟩ := hqp
    simp only at hk hp hq
    subst hk
    exact hxy (by rw [← hp, ← hq])
  · intro z₁ hz₁ z₁' hz₁' z₂ hz₂ z₂' hz₂' a b
    obtain ⟨p₁, hp₁, rfl⟩ := mem_factorSpur.mp hz₁
    obtain ⟨q₁, hq₁, rfl⟩ := mem_factorSpur.mp hz₁'
    obtain ⟨p₂, hp₂, rfl⟩ := mem_factorSpur.mp hz₂
    obtain ⟨q₂, hq₂, rfl⟩ := mem_factorSpur.mp hz₂'
    obtain rfl := eq_of_adj_w_w a
    obtain rfl := eq_of_adj_w_w b
    simp only at hp₁ hq₁ hp₂ hq₂ a
    -- the two edges join `w_{p,k₁}` to `w_{p,k₂}` with `k₁ ≠ k₂`
    have hk : k₁ ≠ k₂ := fun e => a.1 (by rw [e])
    have hc : ∀ k, c k p₁ = c k p₂ := by
      intro k
      fin_cases k <;> fin_cases k₁ <;> fin_cases k₂ <;> simp_all
    have e := ho p₁ p₂ (hc 0) (hc 1)
    exact ⟨e ▸ rfl, e ▸ rfl⟩

/-- Lemma 2.7 for matching colourings of the pairs of `[m]`: the `S_x` are pairwise compatible
spurs in `(W_m, u)` partitioning the vertices `w_{i,j,k}`. -/
theorem spurs_of_orthogonal {c : Fin 2 → LtPair m → Fin K} (hc : ∀ k, IsMatchingColoring (c k))
    (ho : IsOrthogonal (c 0) (c 1)) :
    (∀ x, IsSpur (W m) u (factorSpur c x)) ∧
      (∀ x y, x ≠ y → Compatible (W m) (factorSpur c x) (factorSpur c y)) ∧
      (∀ x, ∀ z ∈ factorSpur c x, ∃ p k, z = w p k) ∧
      ∀ p k, ∃ x, w p k ∈ factorSpur c x :=
  ⟨isSpur_factorSpur hc, fun _ _ => compatible_factorSpur ho,
    fun x z hz => by obtain ⟨p, -, rfl⟩ := mem_factorSpur.mp hz; exact ⟨p, x.1, rfl⟩,
    fun p k => ⟨_, w_mem_factorSpur c p k⟩⟩

/-- A colour class of a matching colouring of the pairs of `[2n]` has at most `n` edges. -/
theorem IsMatchingColoring.card_filter_le {n : ℕ} {c : LtPair (2 * n) → Fin K}
    (hc : IsMatchingColoring c) (col : Fin K) :
    (Finset.univ.filter fun p => c p = col).card ≤ n := by
  set M := Finset.univ.filter fun p => c p = col
  have h := Finset.card_le_card_of_injOn (s := M ×ˢ (Finset.univ : Finset (Fin 2)))
    (t := (Finset.univ : Finset (Fin (2 * n))))
    (fun q => if q.2 = 0 then q.1.1.1 else q.1.1.2) (fun _ _ => Finset.mem_coe.mpr
      (Finset.mem_univ _)) ?_
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
    omega
  · rintro ⟨p, k⟩ hp ⟨q, k'⟩ hq h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, M, Finset.mem_filter] at hp hq
    have hp' : p.1.1 ≠ p.1.2 := p.2.ne
    by_cases hpq : p = q
    · subst hpq
      fin_cases k <;> fin_cases k' <;> simp_all [eq_comm]
    · obtain ⟨h1, h2, h3, h4⟩ := hc p q hpq (hp.1.2.trans hq.1.2.symm)
      fin_cases k <;> fin_cases k' <;> simp_all

/-- Every colour class of a 1-factorization of `K_{2n}` (a matching colouring with `2n − 1`
colours) has exactly `n` edges: it is a perfect matching. -/
theorem IsMatchingColoring.card_filter_eq {n : ℕ} {c : LtPair (2 * n) → Fin (2 * n - 1)}
    (hc : IsMatchingColoring c) (col : Fin (2 * n - 1)) :
    (Finset.univ.filter fun p => c p = col).card = n := by
  refine le_antisymm (hc.card_filter_le col) (not_lt.mp fun h => ?_)
  have hn : 1 ≤ n := by have := col.2; omega
  have hsum := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ col)] at hsum
  have hle := Finset.sum_le_card_nsmul (Finset.univ.erase col)
    (fun b => (Finset.univ.filter fun a => c a = b).card) n
    (fun b _ => hc.card_filter_le b)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hle
  rw [Finset.card_univ, TopComb.card_ltPair, Nat.choose_two_right] at hsum
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : 2 * (k + 1) * (2 * (k + 1) - 1) / 2 = (k + 1) * (2 * k + 1) := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  rw [e] at hsum
  rw [show 2 * (k + 1) - 1 - 1 = 2 * k by omega] at hle
  nlinarith

theorem IsMatchingColoring.filter_nonempty {n : ℕ} {c : LtPair (2 * n) → Fin (2 * n - 1)}
    (hc : IsMatchingColoring c) (col : Fin (2 * n - 1)) :
    (Finset.univ.filter fun p => c p = col).Nonempty := by
  rw [← Finset.card_pos, hc.card_filter_eq col]
  have := col.2
  omega

/-- **Lemma 2.7 of arXiv:2109.11952** (for `W_{2n}`). An orthogonal pair of 1-factorizations of
`K_{2n}` gives `2(2n − 1) = 4n − 2` nonempty pairwise compatible spurs in `(W_{2n}, u)` that
partition the vertices `w_{i,j,k}`. -/
theorem lemma_2_7_even {n : ℕ} (h : OrthogonalPair n) :
    ∃ S : Fin 2 × Fin (2 * n - 1) → Finset (WVertex (2 * n)),
      (∀ x, (S x).Nonempty) ∧ (∀ x, IsSpur (W (2 * n)) u (S x)) ∧
      (∀ x y, x ≠ y → Compatible (W (2 * n)) (S x) (S y)) ∧
      (∀ x, ∀ z ∈ S x, ∃ p k, z = w p k) ∧
      ∀ p k, ∃ x, w p k ∈ S x := by
  obtain ⟨c₁, c₂, h₁, h₂, ho⟩ := h
  have hc : ∀ k, IsMatchingColoring (![c₁, c₂] k) := by
    intro k
    fin_cases k
    · exact h₁
    · exact h₂
  refine ⟨factorSpur ![c₁, c₂], fun x => ?_, spurs_of_orthogonal hc ho⟩
  obtain ⟨p, hp⟩ := (hc x.1).filter_nonempty x.2
  exact ⟨w p x.1, mem_factorSpur.mpr ⟨p, (Finset.mem_filter.mp hp).2, rfl⟩⟩

/-- The pairs of `[2n − 1]` as pairs of `[2n]`. -/
def castLtPair (n : ℕ) (p : LtPair (2 * n - 1)) : LtPair (2 * n) :=
  ⟨(Fin.castLE (by omega) p.1.1, Fin.castLE (by omega) p.1.2), p.2⟩

theorem castLtPair_injective (n : ℕ) : Function.Injective (castLtPair n) := by
  intro p q h
  simp only [castLtPair, Subtype.mk.injEq, Prod.mk.injEq, Fin.castLE_inj] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

theorem IsMatchingColoring.comp_castLtPair {n : ℕ} {c : LtPair (2 * n) → Fin K}
    (hc : IsMatchingColoring c) : IsMatchingColoring (c ∘ castLtPair n) := by
  intro p q hpq hc'
  obtain ⟨h1, h2, h3, h4⟩ := hc _ _ (fun e => hpq (castLtPair_injective n e)) hc'
  simp only [castLtPair, ne_eq, Fin.castLE_inj] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- For `n ≥ 2`, every colour class of a 1-factorization of `K_{2n}` contains an edge of
`K_{2n−1}`. -/
theorem IsMatchingColoring.exists_castLtPair {n : ℕ} {c : LtPair (2 * n) → Fin (2 * n - 1)}
    (hc : IsMatchingColoring c) (hn : 2 ≤ n) (col : Fin (2 * n - 1)) :
    ∃ p, c (castLtPair n p) = col := by
  have key : ∀ r : LtPair (2 * n), c r = col → r.1.2.val < 2 * n - 1 →
      ∃ p, c (castLtPair n p) = col := by
    intro r hr hlt
    refine ⟨⟨(⟨r.1.1.val, by have := r.2; simp only [Fin.lt_def] at this; omega⟩,
      ⟨r.1.2.val, hlt⟩), r.2⟩, ?_⟩
    rw [← hr]
    exact congrArg c (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
  have hcard := hc.card_filter_eq col
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega :
    1 < (Finset.univ.filter fun p => c p = col).card)
  rw [Finset.mem_filter] at hp hq
  by_cases h : p.1.2.val < 2 * n - 1
  · exact key p hp.2 h
  by_cases h' : q.1.2.val < 2 * n - 1
  · exact key q hq.2 h'
  have := p.1.2.2
  have := q.1.2.2
  exact absurd (Fin.ext (by omega)) (hc p q hpq (hp.2.trans hq.2.symm)).2.2.2

/-- **Lemma 2.7 of arXiv:2109.11952** (for `W_{2n−1}`). An orthogonal pair of 1-factorizations of
`K_{2n}` gives `4n − 2` pairwise compatible spurs in `(W_{2n−1}, u)` that partition the vertices
`w_{i,j,k}`: those of `W_{2n}` with the vertices `w_{i,2n,k}` deleted. They are nonempty if
`n ≥ 2`; for `n = 1` the complex `W_1` has no vertex `w_{i,j,k}`. -/
theorem lemma_2_7_odd {n : ℕ} (h : OrthogonalPair n) :
    ∃ S : Fin 2 × Fin (2 * n - 1) → Finset (WVertex (2 * n - 1)),
      (2 ≤ n → ∀ x, (S x).Nonempty) ∧ (∀ x, IsSpur (W (2 * n - 1)) u (S x)) ∧
      (∀ x y, x ≠ y → Compatible (W (2 * n - 1)) (S x) (S y)) ∧
      (∀ x, ∀ z ∈ S x, ∃ p k, z = w p k) ∧
      ∀ p k, ∃ x, w p k ∈ S x := by
  obtain ⟨c₁, c₂, h₁, h₂, ho⟩ := h
  have hc : ∀ k, IsMatchingColoring (![c₁, c₂] k) := by
    intro k
    fin_cases k
    · exact h₁
    · exact h₂
  refine ⟨factorSpur ![c₁ ∘ castLtPair n, c₂ ∘ castLtPair n], fun hn x => ?_,
    spurs_of_orthogonal (fun k => ?_) ?_⟩
  · obtain ⟨p, hp⟩ := (hc x.1).exists_castLtPair hn x.2
    refine ⟨w p x.1, mem_factorSpur.mpr ⟨p, ?_, rfl⟩⟩
    rcases x with ⟨k, col⟩
    fin_cases k <;> exact hp
  · fin_cases k
    · exact h₁.comp_castLtPair
    · exact h₂.comp_castLtPair
  · intro p q e₁ e₂
    exact castLtPair_injective n (ho _ _ e₁ e₂)

end FreeAbelianPi1
