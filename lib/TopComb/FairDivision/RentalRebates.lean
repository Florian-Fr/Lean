module

public import TopComb.FairDivision.RentalHarmony

/-!
# Rental harmony with rebates, and approximate chore division

Further statements of F. E. Su, *Rental harmony: Sperner's lemma in fair division*, Amer. Math.
Monthly 106 (1999), 930–942. There are `d + 1` tenants and `d + 1` rooms.

* `rental_harmony_with_rebates` (Section 7): negative rents. Every tenant pays the amount `C` into a
  pool from which the rent `R < (d + 1) C` is paid, and what is left is paid back as rebates that
  depend on the room. If nobody chooses a room without a rebate, then for some rebates the tenants
  choose different rooms. No condition on free rooms is needed. The price of a room, the
  contribution minus the rebate, can be negative.
* `rental_harmony_of_prefers_free` (Section 8): rental harmony if nobody chooses a room that costs
  at least `1 / d` of the rent while there is a free room.
* `envy_free_chores_approx` (Section 8): approximate chore division for preferences that need not be
  closed.

The first statement is the theorem on cake cutting for the rebates, the others are special cases of
`rental_harmony_of_not_most_expensive` and `rental_harmony_approx`.
-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace TopComb.FairDivision

variable {d : ℕ}

/-- **Rental harmony with rebates** (F. E. Su, *Rental harmony* (1999), Section 7). The rent is `R`,
every tenant contributes `C`, where `R < (d + 1) C`, and tenant `i` accepts the room `j` at the
prices `p ∈ A i j`. Prices are at most `C` and may be negative; `C - p j` is the rebate for the room
`j`. Suppose that at all prices `p j ≤ C` with sum `R` every tenant accepts some room, that nobody
accepts a room at the price `C`, that is, without a rebate, and that the sets `A i j` are closed.
Then there are such prices at which the tenants accept different rooms. -/
theorem rental_harmony_with_rebates {R C : ℝ} (hRC : R < (d + 1) * C)
    (A : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hclosed : ∀ i j, IsClosed (A i j))
    (hgood : ∀ i p, (∀ j, p j ≤ C) → ∑ j, p j = R → ∃ j, p ∈ A i j)
    (hrebate : ∀ i j, ∀ p ∈ A i j, (∀ k, p k ≤ C) → ∑ k, p k = R → p j < C) :
    ∃ p : Fin (d + 1) → ℝ, (∀ j, p j ≤ C) ∧ ∑ j, p j = R ∧
      ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, p ∈ A i (τ i) := by
  set s : ℝ := (d + 1) * C - R with hs
  have hs0 : 0 < s := sub_pos.2 hRC
  -- the prices for the rebates `s • x`
  set P : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun x j => C - s * x j with hP
  have hPc : Continuous P := by rw [hP]; fun_prop
  have hP1 {x} (hx : x ∈ simplex (Fin (d + 1))) (j) : P x j ≤ C :=
    sub_le_self _ (mul_nonneg hs0.le (hx.1 j))
  have hP2 {x} (hx : x ∈ simplex (Fin (d + 1))) : ∑ j, P x j = R := by
    simp only [hP, Finset.sum_sub_distrib, ← Finset.mul_sum, hx.2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
    push_cast
    ring
  obtain ⟨x, hx, τ, hτ⟩ := colorful_kkm (fun i j => P ⁻¹' A i j) fun i => (isKKMCover_iff _).2
    ⟨fun j => (hclosed i j).preimage hPc, fun x hx => by
      obtain ⟨j, hj⟩ := hgood i (P x) (hP1 hx) (hP2 hx)
      have := hrebate i j _ hj (hP1 hx) (hP2 hx)
      exact ⟨j, hj, pos_of_mul_pos_right (by simpa [hP] using this) hs0.le⟩⟩
  exact ⟨P x, hP1 hx, hP2 hx, τ, hτ⟩

/-- **Rental harmony** (F. E. Su, *Rental harmony* (1999), Section 8) for tenants who prefer a free
room to a room that costs at least `1 / d` of the rent, where `d + 1` is the number of the rooms:
such tenants never choose a most expensive room if there is a free room. -/
theorem rental_harmony_of_prefers_free
    (A : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hclosed : ∀ i j, IsClosed (A i j))
    (hgood : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), ∃ j, p ∈ A i j)
    (hfree : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), (∃ k, p k = 0) → ∀ j, p ∈ A i j → d * p j < 1) :
    ∃ p ∈ simplex (Fin (d + 1)), ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, p ∈ A i (τ i) := by
  refine rental_harmony_of_not_most_expensive A hclosed hgood fun i p hp ⟨k, hk⟩ j hj => ?_
  by_contra! hle
  have h1 : ∑ l ∈ Finset.univ.erase k, p l = 1 := by
    rw [← hp.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk, zero_add]
  have h2 := Finset.sum_le_card_nsmul (Finset.univ.erase k) p (p j) fun l _ => hle l
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, nsmul_eq_mul] at h2
  exact absurd (hfree i p hp ⟨k, hk⟩ j hj) (not_lt.2 h2)

/-- **Approximate envy-free chore division** (F. E. Su, *Rental harmony* (1999), Section 8). The
sets `A i j` need not be closed; everybody prefers some piece at every division, and only empty
pieces if there is one. For `ε > 0` there are divisions `y i`, one for each person `i`, at mutual
distance less than `ε`, and a permutation `τ` such that `i` prefers the piece `τ i` at `y i`. -/
theorem envy_free_chores_approx (A : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hall : ∀ i, ∀ x ∈ simplex (Fin (d + 1)), ∃ j, x ∈ A i j)
    (hempty : ∀ i, ∀ x ∈ simplex (Fin (d + 1)), (∃ k, x k = 0) → ∀ j, x ∈ A i j → x j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : Fin (d + 1) → Fin (d + 1) → ℝ) (τ : Equiv.Perm (Fin (d + 1))),
      (∀ i, y i ∈ simplex (Fin (d + 1))) ∧ (∀ i k, dist (y i) (y k) < ε) ∧
        ∀ i, y i ∈ A i (τ i) :=
  rental_harmony_approx A hall (fun i x hx hz j hj => by
    obtain ⟨k, hk⟩ := exists_pos_coordinate hx
    exact ⟨k, by rwa [hempty i x hx hz j hj]⟩) hε

end TopComb.FairDivision
