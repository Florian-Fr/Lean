module

public import ZeroSumRamsey.LinearBox

/-!
# Ordered products on a prescribed set of positions

Olson's theorem on finite groups (1976), in the form of Theorem 1.2 of arXiv:2310.17065,
allows a choice of ordering. Label the positions by an arbitrary type and allow any
finite set of eligible positions of size at least `2n − 1`.
-/

@[expose] public section

namespace ZeroSumRamsey

/-- Choose distinct positions in `S` whose values multiply to one in the indicated order.
Different positions may have equal values. -/
theorem ordered_product_on {ι G : Type*} [Group G] [Fintype G] {n : ℕ}
    (hn : Fintype.card G = n) (S : Finset ι) (hS : 2 * n - 1 ≤ S.card) (a : ι → G) :
    ∃ σ : Fin n ↪ ι, (∀ i, σ i ∈ S) ∧ (List.ofFn (a ∘ σ)).prod = 1 := by
  subst n
  obtain ⟨e⟩ : Nonempty (Fin (2 * Fintype.card G - 1) ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS)
  obtain ⟨τ, hτ⟩ := theorem_1_2 (fun i => a (e i))
  let σ : Fin (Fintype.card G) ↪ ι :=
    (τ.trans e).trans ⟨Subtype.val, Subtype.val_injective⟩
  exact ⟨σ, fun i => (e (τ i)).property, hτ⟩

end ZeroSumRamsey
