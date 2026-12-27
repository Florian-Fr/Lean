module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-!
# The fractional Helly property

A family `𝓕` of subsets of `X` has the *fractional Helly property* with parameters `k`, `α` and `β`
if the following holds for all `n ≥ k` members of `𝓕`, which may be repeated: if at least
`α C(n, k)` of the subfamilies of `k` members have a common point, then some point lies in at least
`β n` of the members. This is the property `FH(k, α, β)` of N. Alon, G. Kalai, J. Matoušek and
R. Meshulam.

* `TopComb.Piercing.HasFractionalHelly`: the property.
* `TopComb.Piercing.HasFractionalHelly.exists_mul_card_le_ncard`: the property for families that are
  indexed by an arbitrary finite type.

## References

* N. Alon, G. Kalai, J. Matoušek, R. Meshulam, *Transversal numbers for hypergraphs arising in
  geometry*, Adv. in Appl. Math. 29 (2002), 79–101.
* A. F. Holmsen, D.-G. Lee, *Radon numbers and the fractional Helly theorem*, arXiv:1903.01068.
-/

@[expose] public section

open Finset

namespace TopComb.Piercing

variable {X : Type*} {𝓕 𝓖 : Set (Set X)} {k : ℕ} {α α' β β' : ℝ}

/-- **The fractional Helly property** `FH(k, α, β)` of a family `𝓕` of sets: whenever at least
`α C(n, k)` of the subfamilies of `k` members of a family of `n ≥ k` sets of `𝓕` have a common
point, some point lies in at least `β n` of these `n` sets. The sets may be repeated. -/
def HasFractionalHelly (𝓕 : Set (Set X)) (k : ℕ) (α β : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ (U : Fin n → Set X), (∀ i, U i ∈ 𝓕) → k ≤ n →
    α * n.choose k ≤ {s : Finset (Fin n) | #s = k ∧ (⋂ i ∈ s, U i).Nonempty}.ncard →
    ∃ x, β * n ≤ {i | x ∈ U i}.ncard

/-- The fractional Helly property for a family indexed by a finite type. -/
theorem HasFractionalHelly.exists_mul_card_le_ncard (h : HasFractionalHelly 𝓕 k α β) {ι : Type*}
    [Fintype ι] {U : ι → Set X} (hU : ∀ i, U i ∈ 𝓕) (hk : k ≤ Fintype.card ι)
    (hα : α * (Fintype.card ι).choose k ≤
      {s : Finset ι | #s = k ∧ (⋂ i ∈ s, U i).Nonempty}.ncard) :
    ∃ x, β * Fintype.card ι ≤ {i | x ∈ U i}.ncard := by
  let e := Fintype.equivFin ι
  obtain ⟨x, hx⟩ := h (U ∘ e.symm) (fun i => hU _) hk (hα.trans (Nat.cast_le.2 (by
    refine Set.ncard_le_ncard_of_injOn (fun s => s.map e.toEmbedding) ?_
      (map_injective _).injOn (Set.toFinite _)
    rintro s ⟨hs, x, hx⟩
    refine ⟨by rw [card_map, hs], x, ?_⟩
    simpa using fun i hi => Set.mem_iInter₂.1 hx (e.symm i) hi)))
  refine ⟨x, hx.trans (Nat.cast_le.2 ?_)⟩
  refine Set.ncard_le_ncard_of_injOn e.symm (fun i hi => hi) e.symm.injective.injOn
    (Set.toFinite _)

/-- The fractional Helly property passes to subfamilies, to larger `α` and to smaller `β`. -/
theorem HasFractionalHelly.mono (h : HasFractionalHelly 𝓕 k α β) (h𝓕 : 𝓖 ⊆ 𝓕) (hα : α ≤ α')
    (hβ : β' ≤ β) : HasFractionalHelly 𝓖 k α' β' := fun n U hU hk hn => by
  obtain ⟨x, hx⟩ := h U (fun i => h𝓕 (hU i)) hk
    ((mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)).trans hn)
  exact ⟨x, (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _)).trans hx⟩

end TopComb.Piercing
