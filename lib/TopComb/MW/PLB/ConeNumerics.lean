module

public import TopComb.MW.PLB.Statements

@[expose] public section

/-!
# The numerics of cone-building

`TopComb.MW.L4.wp8_numerics`: from the hypotheses of `ConeBuildStmt w` (`q ≥ 2` moving sheets of
dimensions `nᵢ ≤ s` in `I^s × I^c`, the level hypothesis, `w + 3 ≤ c`, and `∑ nᵢ + s = q(s+c) + w`),
the slices `Mᵢ` of dimension `mᵢ = nᵢ - c` satisfy:
* `c ≤ nᵢ` (the slices have the expected dimension);
* `2w + 3 ≤ mᵢ`: hence `2k + 3 ≤ mᵢ` and `k + (w + 1) < mᵢ` for `k ≤ w` (LML's range; a `k`-sphere
  misses a `(w + 1)`-dimensional obstacle in `Mᵢ`);
* `w + 1 + mⱼ < s`: a `(w + 1)`-disc in `Mᵢ` misses `Mᵢ ∩ Mⱼ` off `Z`;
* `c + w ≤ mᵢ`: LML's `d − n_r ≤ q′` for every `k ≤ w`;
* `∑ mᵢ = (q − 1)s + w`: `Z = ⋂ Mᵢ` has the expected dimension `w`.
-/

namespace TopComb.MW.L4

/-- **The numerics of cone-building.** -/
theorem wp8_numerics {q s c w : ℕ} {n : Fin q → ℕ} (hq : 2 ≤ q)
    (hW : ∀ i, n i + w + 3 ≤ s + c) (hc : w + 3 ≤ c) (hns : ∀ i, n i ≤ s)
    (hsum : ∑ i, n i + s = q * (s + c) + w) :
    (∀ i, c ≤ n i) ∧ (∀ i, 2 * w + 3 ≤ n i - c) ∧
    (∀ j, w + 1 + (n j - c) < s) ∧ (∀ i, c + w ≤ n i - c) ∧
    ∑ i, (n i - c) = (q - 1) * s + w := by
  classical
  -- the sum without one term
  have hsplit : ∀ i, n i + ∑ j ∈ Finset.univ.erase i, n j = ∑ j, n j := fun i =>
    Finset.add_sum_erase _ _ (Finset.mem_univ i)
  have hcard : ∀ i : Fin q, (Finset.univ.erase i).card = q - 1 := fun i => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hle1 : ∀ i, ∑ j ∈ Finset.univ.erase i, n j ≤ (q - 1) * s := fun i => by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase i) n s fun j _ => hns j
    rwa [hcard, smul_eq_mul] at this
  have hle2 : ∀ i, ∑ j ∈ Finset.univ.erase i, n j + (q - 1) * (w + 3) ≤ (q - 1) * (s + c) :=
    fun i => by
      have := Finset.sum_le_card_nsmul (Finset.univ.erase i) (fun j => n j + (w + 3)) (s + c)
        fun j _ => by have := hW j; omega
      rw [hcard, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul]
        at this
      exact this
  have hP1 : q * (s + c) = (q - 1) * (s + c) + (s + c) := by
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have hP2 : (q - 1) * (s + c) = (q - 1) * s + (q - 1) * c := by ring
  have hP3 : (q - 1) * (w + 3) ≥ w + 3 := by
    have : 1 ≤ q - 1 := by omega
    nlinarith
  have hP4 : (q - 1) * c ≥ c := by
    have : 1 ≤ q - 1 := by omega
    nlinarith
  have hci : ∀ i, c + w ≤ n i - c := fun i => by
    have h1 := hsplit i; have h2 := hle1 i
    omega
  refine ⟨fun i => by have := hci i; omega, fun i => ?_, fun j => by have := hW j; have := hci j; omega, hci, ?_⟩
  · have h1 := hsplit i; have h2 := hle2 i
    omega
  · have hcn : ∀ i, n i - c + c = n i := fun i => by have := hci i; omega
    have : ∑ i, (n i - c) + q * c = ∑ i, n i := by
      have h1 : ∑ i, (n i - c + c) = ∑ i, (n i - c) + q * c := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => hcn i
    have hP5 : q * c = (q - 1) * c + c := by
      obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    omega

end TopComb.MW.L4
