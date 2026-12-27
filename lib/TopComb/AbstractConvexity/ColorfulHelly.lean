module

public import TopComb.AbstractConvexity.Helly

/-!
# A colorful Helly theorem for convexity spaces

Let `F_1, …, F_m` be finite families of convex sets in a convexity space with Radon number at most
`r`, such that every choice of one set from each family has a common point. If `m` is large enough
with respect to `r`, then the members of one of the families have a common point.

* `TopComb.AbstractConvexity.colorfulHellyNumber`: the number
  `m(r) = (r - 1) ^ (r ^ ⌈log₂ (r - 1)⌉)` of families.
* `TopComb.AbstractConvexity.exists_iInter_nonempty_of_radonNumber_le`: **the colorful Helly
  theorem** (A. F. Holmsen, D.-G. Lee).
* `TopComb.AbstractConvexity.HellyBound.exists_iInter_nonempty`: the theorem with `k ^ n` families
  if the Helly number is at most `k` and any `n` points can be divided into `k` parts whose hulls
  have a common point.

## The proof

If the theorem does not hold, choose `k` sets with empty intersection from each family. Label the
families by the maps `π : Fin n → Fin k`. For each `t : Fin n` choose from the family of `π` the set
with number `π t`, and let `x t` be a common point of these sets. The points `x t` can be divided by
some `π` into `k` parts whose hulls have a common point `z`. The points of the part `c` lie in the
set with number `c` of the family of `π`. So `z` lies in all `k` sets.

## References

* A. F. Holmsen, D.-G. Lee, *Radon numbers and the fractional Helly theorem*, arXiv:1903.01068.
-/

@[expose] public section

open Finset

namespace TopComb.AbstractConvexity

variable {X κ : Type*} {C : Convex.ClosureSpace X}

/-- **A colorful Helly theorem.** Let the Helly number of a convexity space be at most `k`, and let
any `n` points be divisible into `k` parts whose hulls have a common point. Let `U i`, `i ∈ κ`, be
at least `k ^ n` finite families of convex sets such that every choice of one set from each family
has a common point. Then the members of one of the families have a common point. -/
theorem HellyBound.exists_iInter_nonempty [Nonempty X] [Fintype κ] {k n : ℕ}
    (hh : HellyBound C k) (hn : PartitionBound C k n) (hκ : k ^ n ≤ Fintype.card κ) {ι : κ → Type*}
    [∀ i, Finite (ι i)] {U : ∀ i, ι i → Set X} (hU : ∀ i j, U i j ∈ C.sets)
    (H : ∀ f : ∀ i, ι i, (⋂ i, U i (f i)).Nonempty) : ∃ i, (⋂ j, U i j).Nonempty := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- every finite family of convex sets has a common point; there is at least one family
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have h0 := hh {∅} (fun A hA => by simpa [mem_singleton.1 hA] using C.empty_mem)
      fun G _ hG => ⟨x₀, by simp [card_eq_zero.1 (Nat.le_zero.1 hG)]⟩
    simp at h0
  by_contra! hne
  have : NeZero k := ⟨hk.ne'⟩
  choose g hg using fun i => hh.exists_iInter_eq_empty (hU i) (hne i)
  -- each division of the `n` points belongs to a family
  obtain ⟨e⟩ : Nonempty ((Fin n → Fin k) ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hκ)
  have he : Function.Surjective (Function.invFun e) := Function.invFun_surjective e.injective
  choose x hx using fun t : Fin n => H fun i => g i (Function.invFun e i t)
  obtain ⟨π, z, hz⟩ := hn x
  obtain ⟨i, rfl⟩ := he π
  have hzi : z ∈ ⋂ c, U i (g i c) := Set.mem_iInter.2 fun c =>
    image_hull_subset C (hU i _) (fun t ht => by
      have h1 := Set.mem_iInter.1 (hx t) i
      rwa [show Function.invFun e i t = c from ht] at h1) (Set.mem_iInter.1 hz c)
  rw [hg i] at hzi
  exact hzi

/-- The number `m(r) = (r - 1) ^ (r ^ ⌈log₂ (r - 1)⌉)` of families in the colorful Helly theorem and
in the fractional Helly theorem for convexity spaces with Radon number at most `r`. -/
def colorfulHellyNumber (r : ℕ) : ℕ :=
  (r - 1) ^ r ^ Nat.clog 2 (r - 1)

theorem sub_one_le_colorfulHellyNumber (r : ℕ) : r - 1 ≤ colorfulHellyNumber r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact Nat.le_self_pow (pow_pos hr _).ne' _

theorem colorfulHellyNumber_pos {r : ℕ} (hr : 2 ≤ r) : 0 < colorfulHellyNumber r :=
  pow_pos (by omega) _

/-- **The colorful Helly theorem for convexity spaces** (Lemma 2.3 of arXiv:1903.01068, A. F.
Holmsen, D.-G. Lee). Let `U i`, `i ∈ κ`, be at least `colorfulHellyNumber r` finite families of
convex sets in a nonempty convexity space with Radon number at most `r`, such that every choice of
one set from each family has a common point. Then the members of one of the families have a common
point. -/
theorem exists_iInter_nonempty_of_radonNumber_le [Nonempty X] [Fintype κ] {r : ℕ}
    (hr : C.radonNumber 2 ≤ r) (hκ : colorfulHellyNumber r ≤ Fintype.card κ) {ι : κ → Type*}
    [∀ i, Finite (ι i)] {U : ∀ i, ι i → Set X} (hU : ∀ i j, U i j ∈ C.sets)
    (H : ∀ f : ∀ i, ι i, (⋂ i, U i (f i)).Nonempty) : ∃ i, (⋂ j, U i j).Nonempty := by
  have hr2 : 2 ≤ r := by exact_mod_cast (C.two_le_radonNumber le_rfl).trans hr
  exact (hellyBound_of_radonNumber_le hr).exists_iInter_nonempty
    (partitionBound_pow_clog hr (by omega)) hκ hU H

/-- The colorful Helly theorem for finite sets of convex sets: if every choice of one member from
each `F i` has a common point, then the members of one of the `F i` have a common point (Lemma 2.3
of arXiv:1903.01068). -/
theorem exists_sInter_nonempty_of_radonNumber_le [Nonempty X] [Fintype κ] {r : ℕ}
    (hr : C.radonNumber 2 ≤ r) (hκ : colorfulHellyNumber r ≤ Fintype.card κ)
    {F : κ → Finset (Set X)} (hF : ∀ i, ∀ A ∈ F i, A ∈ C.sets)
    (H : ∀ S : κ → Set X, (∀ i, S i ∈ F i) → (⋂ i, S i).Nonempty) :
    ∃ i, (⋂₀ (F i : Set (Set X))).Nonempty := by
  obtain ⟨i, hi⟩ := exists_iInter_nonempty_of_radonNumber_le hr hκ (ι := fun i => F i)
    (U := fun i A => A) (fun i A => hF i A A.2) fun f => H _ fun i => (f i).2
  exact ⟨i, by rwa [Set.sInter_eq_iInter]⟩

end TopComb.AbstractConvexity
