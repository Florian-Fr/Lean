module

public import TopComb.FairDivision.EnvyFreeUpToOne
public import TopComb.Necklace.NumberOfCuts
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Splittings of necklaces with valued beads

Definition 1.1 of arXiv:2612.09956. The beads of an open necklace are `0, …, n - 1`, the color of
the bead `m` is `b m`, and its value is `v m ≥ 0`. A splitting among the thieves `i : ι` is a map
`p : Fin n → ι` that assigns to each bead the thief who receives it; the bundle of the thief `i`
is `bundle p i`.

* `IsFair b p`: all bundles contain the same number of beads of each color.
* `TopComb.FairDivision.IsEF1 v (bundle p)`: the splitting is envy-free up to one bead.
* `TopComb.Necklace.numCuts p`: the number of cuts.
* `exists_isFair_isEF1`: fair splittings that are envy-free up to one bead exist, without a bound
  for the number of cuts.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision TopComb.Necklace

namespace ValuedNecklaces

variable {n t : ℕ} {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The bundle** of the thief `i` (Definition 1.1 of arXiv:2612.09956). -/
def bundle (p : Fin n → ι) (i : ι) : Finset (Fin n) := {m | p m = i}

@[simp] theorem mem_bundle {p : Fin n → ι} {i : ι} {m : Fin n} : m ∈ bundle p i ↔ p m = i := by
  simp [bundle]

/-- **Fair splittings** (Definition 1.1 of arXiv:2612.09956): every bundle contains the same number
of beads of each color. -/
def IsFair (b : Fin n → κ) (p : Fin n → ι) : Prop :=
  ∀ c i j, #{m ∈ bundle p i | b m = c} = #{m ∈ bundle p j | b m = c}

/-- In a fair splitting among `t` thieves, every thief gets the `t`-th part of the beads of each
color. -/
theorem IsFair.card_mul [Fintype ι] {b : Fin n → κ} {p : Fin n → ι} (h : IsFair b p) (c : κ)
    (i : ι) : Fintype.card ι * #{m ∈ bundle p i | b m = c} = #{m | b m = c} := by
  have h1 : #{m | b m = c} = ∑ j, #{m ∈ bundle p j | b m = c} := by
    rw [card_eq_sum_card_fiberwise (f := p) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    refine sum_congr rfl fun j _ => congrArg card ?_
    ext m
    simp [and_comm]
  rw [h1, sum_congr rfl fun j _ => h c j i, sum_const, card_univ, smul_eq_mul]

/-- **Fair splittings that are envy-free up to one bead** exist for every number of thieves (Section
1.2 of arXiv:2612.09956), without a bound for the number of cuts. -/
theorem exists_isFair_isEF1 (ht : 0 < t) (b : Fin n → κ) (hb : ∀ c, t ∣ #{m | b m = c})
    (v : Fin n → ℝ) (hv : 0 ≤ v) : ∃ p : Fin n → Fin t, IsFair b p ∧ IsEF1 v (bundle p) := by
  obtain ⟨p, hp, hEF⟩ := exists_isEF1_of_dvd hv ht b hb
  exact ⟨p, fun c i j => by simpa only [bundle, filter_filter] using hp c i j, hEF⟩

/-- The number of elements of `Fin n` with a property of their values. -/
theorem card_filter_fin (P : ℕ → Prop) [DecidablePred P] :
    #{m : Fin n | P m} = #{m ∈ range n | P m} := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨m.2, hm⟩
  · rintro ⟨hm, h⟩; exact ⟨⟨m, hm⟩, h, rfl⟩

end ValuedNecklaces
