module

public import TopComb.AbstractConvexity.ColorfulHelly
public import TopComb.Combinatorics.CompleteMissingTuples
public import TopComb.Piercing.FractionalHellyProperty

/-!
# The fractional Helly theorem for convexity spaces

Let `U i`, `i ∈ ι`, be a finite family of `n` convex sets in a convexity space with Radon number at
most `r`. There is a number `m`, depending only on `r`, such that the following holds for every
`α > 0`: if at least `α C(n, m)` of the subfamilies with `m` members have a common point, then some
point lies in at least `β n` members of the family, where `β > 0` depends only on `α` and `r`.

* `TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le`: **the fractional Helly theorem for
  convexity spaces** (A. F. Holmsen, D.-G. Lee), with `m = colorfulHellyNumber r`.
* `TopComb.AbstractConvexity.exists_hasFractionalHelly_of_radonNumber_le`: the theorem in terms of
  the property `TopComb.Piercing.HasFractionalHelly`, for all `m ≥ colorfulHellyNumber r`.
* `TopComb.AbstractConvexity.exists_hasFractionalHelly_of_hellyBound`: the theorem for spaces with
  Helly number at most `k` in which any `n` points can be divided into `k` parts whose hulls have a
  common point, with `m ≥ k ^ n`.

## The proof

Let the Helly number be at most `k`. The `k`-subfamilies with a common point are the edges of a
`k`-uniform hypergraph on `ι`, and the `m`-subfamilies with a common point are cliques. A complete
`m`-tuple of missing edges would consist of `m` families of `k` sets, each without a common point,
such that every choice of one set from each family has a common point. This contradicts the colorful
Helly theorem. By `TopComb.exists_isUniformClique_card_ge` there is a clique with at least `β n`
members. These sets have a common point, because the Helly number is at most `k`.

## References

* A. F. Holmsen, D.-G. Lee, *Radon numbers and the fractional Helly theorem*, arXiv:1903.01068.
-/

@[expose] public section

open Finset TopComb.Piercing

namespace TopComb.AbstractConvexity

/-- **The fractional Helly theorem for convexity spaces**, in terms of the Helly number and a
partition number: if the Helly number is at most `k`, any `n` points can be divided into `k` parts
whose hulls have a common point, and `m ≥ k ^ n`, then the convex sets have the fractional Helly
property `FH(m, α, β)`, where `β > 0` depends only on `α > 0`, `k` and `m`. -/
theorem exists_hasFractionalHelly_of_hellyBound (k m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {X : Type*} {C : Convex.ClosureSpace X} {n : ℕ}, HellyBound C k →
      PartitionBound C k n → k ^ n ≤ m → HasFractionalHelly C.sets m α β := by
  classical
  obtain ⟨β, hβ, h⟩ := exists_isUniformClique_card_ge k m hα
  refine ⟨β, hβ, fun {X C n} hh hn hm N U hU hmN hAc => ?_⟩
  let A : Finset (Finset (Fin N)) := {s | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}
  have hA : ∀ s ∈ A, #s = m ∧ (⋂ i ∈ s, U i).Nonempty := fun s hs => (mem_filter.1 hs).2
  have hA' : {s : Finset (Fin N) | #s = m ∧ (⋂ i ∈ s, U i).Nonempty} = (A : Set _) := by
    ext s
    simp [A]
  rw [hA', Set.ncard_coe_finset] at hAc
  -- it is enough to find many sets with a common point
  suffices H : ∃ x, ∃ K : Finset (Fin N), (∀ i ∈ K, x ∈ U i) ∧ β * N ≤ #K by
    obtain ⟨x, K, hK, hKc⟩ := H
    refine ⟨x, hKc.trans (Nat.cast_le.2 ?_)⟩
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun i hi => hK i hi) (Set.toFinite _)
  -- one subfamily with `m` members and a common point
  have h1 : (0 : ℝ) < #A :=
    lt_of_lt_of_le (mul_pos hα (by exact_mod_cast Nat.choose_pos hmN)) hAc
  obtain ⟨s, hs⟩ := card_pos.1 (by exact_mod_cast h1)
  obtain ⟨hsm, x₀, hx₀⟩ := hA s hs
  have : Nonempty X := ⟨x₀⟩
  have hkm : k ≤ m := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le m
    · exact (Nat.le_self_pow (hn.pos hk).ne' k).trans hm
  let E : Set (Finset (Fin N)) := {e | (⋂ i ∈ e, U i).Nonempty}
  have hcl : ∀ t : Finset (Fin N), (⋂ i ∈ t, U i).Nonempty →
      IsUniformClique E k (t : Set (Fin N)) := fun t ht e he _ =>
    ht.mono (Set.biInter_subset_biInter_left (coe_subset.1 he))
  have hE : ¬ ∃ τ : Fin m → Finset (Fin N), IsCompleteMissingTuple E k τ := by
    rintro ⟨τ, hτ⟩
    obtain ⟨i, x, hx⟩ := hh.exists_iInter_nonempty hn (κ := Fin m) (by simpa using hm)
      (ι := fun i => τ i) (U := fun i j => U j) (fun i j => hU j) fun f => by
        have h2 := hτ.isUniformClique (fun i => f i) fun i => (f i).2
        have h3 := hh.biInter_nonempty_of_card_eq (U := U) (s := univ.image fun i => (f i : Fin N))
          ?_ (fun i _ => hU i) fun t ht htk => h2 t (fun v hv => by simpa using ht hv) htk
        · simpa [Set.iInter_subtype] using h3
        · rw [card_image_of_injective]
          · simpa using hkm
          · intro i j hij
            by_contra hne
            have h4 : (f i : Fin N) = f j := hij
            exact disjoint_left.1 (hτ.disjoint i j hne) (f i).2 (h4 ▸ (f j).2)
    exact hτ.notMem i ⟨x, by simpa using hx⟩
  obtain ⟨K, hK, hKc⟩ := h E (by simpa using hmN) hE A
    (fun t ht => ⟨(hA t ht).1, hcl t (hA t ht).2⟩) (by simpa using hAc)
  rw [Fintype.card_fin] at hKc
  rcases le_or_gt k #K with hkK | hkK
  · obtain ⟨x, hx⟩ := hh.biInter_nonempty_of_card_eq hkK (fun i _ => hU i) fun t ht htk =>
      hK t (coe_subset.2 ht) htk
    exact ⟨x, K, by simpa using hx, hKc⟩
  · refine ⟨x₀, s, by simpa using hx₀, hKc.trans ?_⟩
    rw [hsm]
    exact_mod_cast hkK.le.trans hkm

/-- **The fractional Helly theorem for convexity spaces**, in terms of the fractional Helly property
`FH(m, α, β)`: for `m ≥ colorfulHellyNumber r` and `α > 0` there is `β > 0` such that the convex
sets of every convexity space with Radon number at most `r` have the property `FH(m, α, β)`
(Theorem 1.1 of arXiv:1903.01068, A. F. Holmsen, D.-G. Lee). -/
theorem exists_hasFractionalHelly_of_radonNumber_le {r m : ℕ} (hm : colorfulHellyNumber r ≤ m)
    {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {X : Type*} {C : Convex.ClosureSpace X}, C.radonNumber 2 ≤ r →
      HasFractionalHelly C.sets m α β := by
  obtain ⟨β, hβ, h⟩ := exists_hasFractionalHelly_of_hellyBound (r - 1) m hα
  refine ⟨β, hβ, fun {X C} hr N U hU hmN hAc => ?_⟩
  have h1 : (0 : ℝ) < {s : Finset (Fin N) | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}.ncard :=
    lt_of_lt_of_le (mul_pos hα (by exact_mod_cast Nat.choose_pos hmN)) hAc
  obtain ⟨s, -, x₀, -⟩ := Set.nonempty_of_ncard_ne_zero (Nat.cast_pos.1 h1).ne'
  have : Nonempty X := ⟨x₀⟩
  have hr2 : 2 ≤ r := by exact_mod_cast (C.two_le_radonNumber le_rfl).trans hr
  exact h (hellyBound_of_radonNumber_le hr) (partitionBound_pow_clog hr (by omega)) hm U hU hmN hAc

/-- **The fractional Helly theorem for convexity spaces** (Theorem 1.1 of arXiv:1903.01068, A. F.
Holmsen, D.-G. Lee). Let `m = colorfulHellyNumber r`, which depends only on `r`. For every `α > 0`
there is `β > 0`, depending only on `α` and `r`, with the following property. Let `U i`, `i ∈ ι`, be
a family of `n ≥ m` convex sets in a convexity space with Radon number at most `r`. If at least
`α C(n, m)` of the subfamilies with `m` members have a common point, then some point lies in at
least `β n` members of the family. -/
theorem fractionalHelly_of_radonNumber_le (r : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {X ι : Type*} [Fintype ι] {C : Convex.ClosureSpace X} {U : ι → Set X},
      C.radonNumber 2 ≤ r → (∀ i, U i ∈ C.sets) → colorfulHellyNumber r ≤ Fintype.card ι →
      α * (Fintype.card ι).choose (colorfulHellyNumber r) ≤
        {s : Finset ι | #s = colorfulHellyNumber r ∧ (⋂ i ∈ s, U i).Nonempty}.ncard →
      ∃ x, β * Fintype.card ι ≤ {i | x ∈ U i}.ncard := by
  obtain ⟨β, hβ, h⟩ := exists_hasFractionalHelly_of_radonNumber_le (le_refl _) hα
  exact ⟨β, hβ, fun hr hU hι hc => (h hr).exists_mul_card_le_ncard hU hι hc⟩

end TopComb.AbstractConvexity
