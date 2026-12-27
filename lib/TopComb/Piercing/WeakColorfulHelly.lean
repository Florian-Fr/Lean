module

public import Mathlib.Data.ENat.Lattice
public import TopComb.Piercing.FractionalHellyProperty
import Mathlib.Combinatorics.SetFamily.LYM
import TopComb.Combinatorics.CompleteMissingTuplesCounting
import TopComb.Combinatorics.DenseBoxes

/-!
# The fractional Helly number and weak colorful Helly theorems

The *fractional Helly number* of a family `𝓕` of sets is the least `k` such that for every `α > 0`
there is `β > 0` with the fractional Helly property `FH(k, α, β)`. This module contains a criterion
that lowers `k`. The family `𝓕` has the *weak colorful Helly property* with parameters `k`, `m` and
`p` if the following holds for any `k` families of `p` members of `𝓕`: if every choice of one member
from each family has a common point, then one of the families contains `m` members with a common
point.

* `TopComb.Piercing.fractionalHellyNumber`, `TopComb.Piercing.fractionalHellyNumber_le_iff`.
* `TopComb.Piercing.HasFractionalHelly.mono_left`: `FH(k, α, β)` implies `FH(l, α, β)` for `l ≥ k`.
* `TopComb.Piercing.HasWeakColorfulHelly`: the weak colorful Helly property.
* `TopComb.Piercing.exists_hasFractionalHelly_of_weakColorfulHelly`: if `𝓕` has the fractional Helly
  property for `m`-tuples and the weak colorful Helly property with parameters `k`, `m` and `p`,
  then `𝓕` has the fractional Helly property for `k`-tuples.

For the last statement consider the `k`-tuples of members with a common point. If their proportion
is positive, then by `TopComb.exists_card_injective_boxArrays_ge` a positive proportion of all
`k × p` arrays of members satisfies the hypothesis of the weak colorful Helly property. Each of
these arrays has a row that contains `m` members with a common point, and by the pigeonhole
principle a positive proportion of all `m`-tuples has a common point.

## References

* A. F. Holmsen, Z. Patáková, *The fractional Helly number for separable convexity spaces*,
  arXiv:2412.01445.
-/

@[expose] public section

open Finset

namespace TopComb.Piercing

variable {X : Type*} {𝓕 𝓖 : Set (Set X)} {k l m p : ℕ} {α β : ℝ}

/-! ### The fractional Helly number -/

/-- The property `FH(k, α, β)` implies `FH(k + 1, α, β)`: by the local LYM inequality the proportion
of the `k`-subfamilies with a common point is at least that of the `(k + 1)`-subfamilies. -/
theorem HasFractionalHelly.succ (h : HasFractionalHelly 𝓕 k α β) :
    HasFractionalHelly 𝓕 (k + 1) α β := by
  classical
  intro n U hU hk hn
  refine h U hU (by omega) ?_
  let S (j : ℕ) : Finset (Finset (Fin n)) := {s | #s = j ∧ (⋂ i ∈ s, U i).Nonempty}
  have hS (j : ℕ) : {s : Finset (Fin n) | #s = j ∧ (⋂ i ∈ s, U i).Nonempty}.ncard = #(S j) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    simp [S]
  rw [hS] at hn ⊢
  have h1 := local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := ℝ) (r := k + 1)
    (𝒜 := S (k + 1)) (by omega) fun s hs => (mem_filter.1 (mem_coe.1 hs)).2.1
  rw [Fintype.card_fin, Nat.add_sub_cancel] at h1
  have h2 : (shadow (S (k + 1))) ⊆ S k := by
    intro t ht
    obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.1 ht
    obtain ⟨-, hs1, hs2⟩ := mem_filter.1 hs
    refine mem_filter.2 ⟨mem_univ _, by rw [card_erase_of_mem ha, hs1, Nat.add_sub_cancel],
      hs2.mono (Set.biInter_subset_biInter_left fun i hi => mem_of_mem_erase hi)⟩
  have hc1 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have h3 : α ≤ #(shadow (S (k + 1))) / (n.choose k : ℝ) :=
    ((le_div_iff₀ hc1).2 hn).trans h1
  exact ((le_div_iff₀ hc).1 h3).trans (Nat.cast_le.2 (card_le_card h2))

/-- The property `FH(k, α, β)` implies `FH(l, α, β)` for all `l ≥ k`. -/
theorem HasFractionalHelly.mono_left (h : HasFractionalHelly 𝓕 k α β) (hkl : k ≤ l) :
    HasFractionalHelly 𝓕 l α β := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- The *fractional Helly number* of a family `𝓕` of sets: the least `k` such that for every `α > 0`
there is `β > 0` with the fractional Helly property `FH(k, α, β)`; it is `⊤` if there is no such
`k`. -/
noncomputable def fractionalHellyNumber (𝓕 : Set (Set X)) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∀ α : ℝ, 0 < α → ∃ β : ℝ, 0 < β ∧ HasFractionalHelly 𝓕 k α β), (k : ℕ∞)

/-- `fractionalHellyNumber 𝓕 ≤ k` means that `𝓕` has the fractional Helly property for `k`-tuples,
with some `β > 0` for each `α > 0`. -/
theorem fractionalHellyNumber_le_iff : fractionalHellyNumber 𝓕 ≤ k ↔
    ∀ α : ℝ, 0 < α → ∃ β : ℝ, 0 < β ∧ HasFractionalHelly 𝓕 k α β := by
  refine ⟨fun hk => ?_, fun h => iInf₂_le k h⟩
  by_contra hn
  have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ fractionalHellyNumber 𝓕 := le_iInf₂ fun l hl => by
    rw [Nat.cast_le]
    by_contra! hlt
    exact hn fun α hα => (hl α hα).imp fun β hβ => ⟨hβ.1, hβ.2.mono_left (by omega)⟩
  have h2 := h1.trans hk
  rw [Nat.cast_le] at h2
  omega

/-- The fractional Helly number is monotone in the family. -/
theorem fractionalHellyNumber_mono (h : 𝓖 ⊆ 𝓕) :
    fractionalHellyNumber 𝓖 ≤ fractionalHellyNumber 𝓕 :=
  le_iInf₂ fun _ hk => fractionalHellyNumber_le_iff.2 fun α hα =>
    (hk α hα).imp fun _ hβ => ⟨hβ.1, hβ.2.mono h le_rfl le_rfl⟩

/-! ### Weak colorful Helly theorems -/

/-- The *weak colorful Helly property* of a family `𝓕` of sets with parameters `k`, `m` and `p`: if
`U₁, …, U_k` are families of `p` members of `𝓕` such that every choice of one member from each
family has a common point, then one of the families contains `m` members with a common point. The
members of a family may be repeated. -/
def HasWeakColorfulHelly (𝓕 : Set (Set X)) (k m p : ℕ) : Prop :=
  ∀ U : Fin k → Fin p → Set X, (∀ i j, U i j ∈ 𝓕) →
    (∀ g : Fin k → Fin p, (⋂ i, U i (g i)).Nonempty) →
    ∃ i, ∃ s : Finset (Fin p), #s = m ∧ (⋂ j ∈ s, U i j).Nonempty

/-- **From weak colorful Helly theorems to fractional Helly theorems** (the argument in the proof of
Theorem 1 of arXiv:2412.01445). Let `k ≥ 1` and `α > 0`. There is `α' > 0`, and for every `β' > 0`
there is `β > 0`, such that every family of sets with the weak colorful Helly property with
parameters `k`, `m`, `p` and with the fractional Helly property `FH(m, α', β')` has the fractional
Helly property `FH(k, α, β)`. -/
theorem exists_hasFractionalHelly_of_weakColorfulHelly (hk : 0 < k) (m p : ℕ) (hα : 0 < α) :
    ∃ α' : ℝ, 0 < α' ∧ ∀ β' : ℝ, 0 < β' → ∃ β : ℝ, 0 < β ∧ ∀ {X : Type*} {𝓕 : Set (Set X)},
      HasWeakColorfulHelly 𝓕 k m p → HasFractionalHelly 𝓕 m α' β' →
      HasFractionalHelly 𝓕 k α β := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  obtain ⟨δ, hδ, n₀, hn₀⟩ := exists_card_injective_boxArrays_ge (Fin k) p
    (ε := α / (k ^ k * k.factorial)) (by positivity)
  let Q : ℕ := Fintype.card (Fin k × (Fin m ↪ Fin p))
  have hmm : (0 : ℝ) < (m : ℝ) ^ m := by exact_mod_cast Nat.pow_self_pos
  refine ⟨δ / ((Q + 1) * m ^ m), by positivity, fun β' hβ' =>
    ⟨min β' (1 / (n₀ + m + 1)), by positivity, fun {X 𝓕} hw hm n U hU hkn hn => ?_⟩⟩
  -- the subfamilies with a common point
  let S (j : ℕ) : Finset (Finset (Fin n)) := {s | #s = j ∧ (⋂ i ∈ s, U i).Nonempty}
  have hS (j : ℕ) : {s : Finset (Fin n) | #s = j ∧ (⋂ i ∈ s, U i).Nonempty}.ncard = #(S j) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    simp [S]
  rw [hS] at hn
  have hchoose : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  rcases lt_or_ge n (n₀ + m + 1) with hlt | hge
  · -- for few sets one subfamily with a common point is enough
    obtain ⟨s, hs⟩ := card_pos.1 (Nat.cast_pos.1 ((mul_pos hα hchoose).trans_le hn))
    obtain ⟨-, hsk, x, hx⟩ := mem_filter.1 hs
    obtain ⟨i, hi⟩ := card_pos.1 (hsk ▸ hk)
    refine ⟨x, ?_⟩
    have h1 : (1 : ℝ) ≤ {i | x ∈ U i}.ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ⟨i, Set.mem_iInter₂.1 hx i hi⟩
    refine le_trans ?_ h1
    calc min β' (1 / (n₀ + m + 1)) * (n : ℝ) ≤ 1 / (n₀ + m + 1) * (n₀ + m + 1) := by
          gcongr
          · exact min_le_right _ _
          · exact_mod_cast hlt.le
      _ = 1 := by field_simp
  -- the tuples with a common point
  let A : Finset (Fin k → Fin n) := {g | (⋂ i, U (g i)).Nonempty}
  have hA1 : #(S k) ≤ #A := by
    refine card_le_card_of_surjOn (fun g => univ.image g) fun s hs => ?_
    obtain ⟨-, hsk, x, hx⟩ := mem_filter.1 (mem_coe.1 hs)
    refine ⟨s.orderEmbOfFin hsk, mem_coe.2 (mem_filter.2 ⟨mem_univ _, x, ?_⟩), ?_⟩
    · exact Set.mem_iInter.2 fun i => Set.mem_iInter₂.1 hx _ (orderEmbOfFin_mem s hsk i)
    · exact image_orderEmbOfFin_univ s hsk
  have hA2 : α / (k ^ k * k.factorial) * (Fintype.card (Fin n) : ℝ) ^ Fintype.card (Fin k) ≤
      #A := by
    rw [Fintype.card_fin, Fintype.card_fin]
    calc α / (k ^ k * k.factorial) * (n : ℝ) ^ k = α * (((n : ℝ) / k) ^ k / k.factorial) := by
          rw [div_pow]
          field_simp
      _ ≤ α * n.choose k := by
          gcongr
          exact div_pow_div_factorial_le_choose hkn
      _ ≤ _ := hn.trans (Nat.cast_le.2 hA1)
  have hB := hn₀ (by rw [Fintype.card_fin]; omega) A hA2
  rw [Fintype.card_fin, Fintype.card_fin] at hB
  -- the injective tuples of `m` sets with a common point
  let W : Finset (Fin m → Fin n) := {w | Function.Injective w ∧ (⋂ a, U (w a)).Nonempty}
  let R (q : Fin k × (Fin m ↪ Fin p)) : Finset (Fin k → Fin p → Fin n) :=
    {v | (fun a => v q.1 (q.2 a)) ∈ W}
  have hR : ({v ∈ boxArrays A p | ∀ i, Function.Injective (v i)} : Finset _) ⊆ univ.biUnion R := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
    obtain ⟨i, s, hs, x, hx⟩ := hw (fun i j => U (v i j)) (fun i j => hU _) fun g =>
      (mem_filter.1 (mem_boxArrays.1 hv1 g)).2
    refine mem_biUnion.2 ⟨(i, (s.orderEmbOfFin hs).toEmbedding), mem_univ _, mem_filter.2
      ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_, x, Set.mem_iInter.2 fun a => ?_⟩⟩⟩
    · exact (hv2 i).comp (s.orderEmbOfFin hs).injective
    · exact Set.mem_iInter₂.1 hx _ (orderEmbOfFin_mem s hs a)
  have hR2 : ∀ q ∈ (univ : Finset (Fin k × (Fin m ↪ Fin p))),
      #(R q) * n ^ m ≤ #W * n ^ (k * p) := by
    rintro ⟨i, e⟩ -
    let e' : Fin m ↪ Fin k × Fin p := ⟨fun a => (i, e a), fun a b hab => e.injective
      (Prod.ext_iff.1 hab).2⟩
    have h1 : m ≤ k * p := by simpa using Fintype.card_le_of_embedding e'
    have h2 := card_filter_array_le e' W
    simp only [Fintype.card_fin] at h2
    calc #(R (i, e)) * n ^ m ≤ #W * n ^ (k * p - m) * n ^ m := Nat.mul_le_mul_right _ h2
      _ = #W * n ^ (k * p) := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h1]
  have hW1 : #({v ∈ boxArrays A p | ∀ i, Function.Injective (v i)} : Finset _) * n ^ m ≤
      Q * (#W * n ^ (k * p)) := by
    calc _ ≤ (∑ q, #(R q)) * n ^ m :=
          Nat.mul_le_mul_right _ ((card_le_card hR).trans card_biUnion_le)
      _ ≤ _ := by
          rw [sum_mul]
          exact (sum_le_sum hR2).trans_eq (by rw [sum_const, smul_eq_mul, card_univ])
  have hW2 : #W ≤ m ^ m * #(S m) := by
    refine card_le_mul_card_image_of_maps_to (f := fun w => univ.image w) (fun w hw => ?_) _
      fun s hs => ?_
    · obtain ⟨-, hw1, hw2⟩ := mem_filter.1 hw
      refine mem_filter.2 ⟨mem_univ _, by simp [card_image_of_injective _ hw1], ?_⟩
      simpa using hw2
    · obtain ⟨-, hs1, -⟩ := mem_filter.1 hs
      calc _ ≤ #(Fintype.piFinset fun _ : Fin m => s) := card_le_card fun w hw => by
            rw [Fintype.mem_piFinset]
            exact fun a => (mem_filter.1 hw).2 ▸ mem_image_of_mem w (mem_univ a)
        _ = m ^ m := by rw [Fintype.card_piFinset_const, hs1]
  have hn1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hW3 : δ * (n : ℝ) ^ m ≤ (Q + 1) * m ^ m * #(S m) := by
    have h1 : (#({v ∈ boxArrays A p | ∀ i, Function.Injective (v i)} : Finset _) : ℝ) * n ^ m ≤
      Q * (#W * n ^ (k * p)) := by exact_mod_cast hW1
    have h2 : (#W : ℝ) ≤ m ^ m * #(S m) := by exact_mod_cast hW2
    refine le_of_mul_le_mul_right ?_ (pow_pos hn1 (k * p))
    calc δ * (n : ℝ) ^ m * n ^ (k * p) = δ * (n : ℝ) ^ (k * p) * n ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)
      _ ≤ Q * (#W * n ^ (k * p)) := by convert h1
      _ ≤ (Q + 1) * (m ^ m * #(S m) * n ^ (k * p)) := by
          gcongr
          linarith
      _ = _ := by ring
  obtain ⟨x, hx⟩ := hm U hU (by omega) (by
    rw [hS, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc δ * (n.choose m : ℝ) ≤ δ * (n : ℝ) ^ m := by
          gcongr
          exact_mod_cast Nat.choose_le_pow n m
      _ ≤ _ := hW3
      _ = _ := by ring)
  exact ⟨x, le_trans (by gcongr; exact min_le_left _ _) hx⟩

end TopComb.Piercing
