module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.EckhoffKalai.Characterization

/-!
# Chapter 8: The theorem of Eckhoff and Kalai

J. Matoušek, *Lectures on Discrete Geometry*, Section 8.1, p. 197.

The f-vectors of the nerves of finite families of convex sets in `ℝ^d` are characterized by the
conditions of Eckhoff. The `d`-collapsible and the `d`-Leray complexes have the same f-vectors.
-/

public section

open Finset TopComb.AlgebraicShifting TopComb.EckhoffKalai TopComb.Leray

namespace LecturesOnDiscreteGeometry

variable {d N : ℕ} {f : ℕ → ℕ} {h : ℕ → ℤ}

/-- The numbers of faces indexed by the number of elements, with one empty face. -/
private def shift (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => f k

private theorem eckhoffNumber_shift (hf : ∀ k, N ≤ k → f k = 0) (h1 : ∀ k < d, h k = f k)
    (h2 : ∀ k, d ≤ k →
      h k = ∑ j ∈ range N, (-1) ^ j * ((k + j - d).choose j : ℤ) * f (k + j)) (k : ℕ) :
    eckhoffNumber (N + 1) d (shift f) (k + 1) = h k := by
  rw [eckhoffNumber]
  split_ifs with hk
  · exact (h1 k hk).symm
  · rw [h2 k (by omega), sum_range_succ, show k + 1 + N = k + N + 1 by omega, shift,
      hf (k + N) (by omega), Nat.cast_zero, mul_zero, add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [show k + 1 + j = k + j + 1 by omega, shift, show k + 1 - d - 1 + j = k + j - d by omega]

private theorem isEckhoffVector_shift_iff (hd : 1 ≤ d) (hf : ∀ k, N ≤ k → f k = 0)
    (h1 : ∀ k < d, h k = f k) (h2 : ∀ k, d ≤ k →
      h k = ∑ j ∈ range N, (-1) ^ j * ((k + j - d).choose j : ℤ) * f (k + j)) :
    IsEckhoffVector (N + 1) d (shift f) ↔ (∀ k, 0 ≤ h k) ∧
      (∀ k, 1 ≤ k → k < d → (lowerShadowBound (k + 1) (h k).toNat : ℤ) ≤ h (k - 1)) ∧
        ∀ k, d ≤ k → (lowerShadowBound d (h k).toNat : ℤ) ≤ h (k - 1) - h k := by
  have hh := eckhoffNumber_shift hf h1 h2
  constructor
  · intro H
    refine ⟨fun k => ?_, fun k hk hkd => ?_, fun k hk => ?_⟩
    · rcases Nat.lt_or_ge k d with hk | hk
      · rw [h1 k hk]
        exact Int.natCast_nonneg _
      · exact hh k ▸ H.nonneg k hk
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [h1 _ hkd, Int.toNat_natCast, Nat.add_sub_cancel, h1 k (by omega)]
      exact_mod_cast H.lowerShadowBound_le (k + 1) hkd
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hd.trans hk)
      have := H.add_le (k + 1) hk
      rw [hh, hh] at this
      rw [Nat.add_sub_cancel]
      omega
  · rintro ⟨H0, H1, H2⟩
    refine ⟨rfl, fun k hk => ?_, fun k hk => hh k ▸ H0 k, fun k hk => ?_⟩
    · rcases k with _ | k
      · exact lowerShadowBound_one_le _
      · have := H1 (k + 1) (by omega) hk
        rw [h1 _ hk, Int.toNat_natCast, Nat.add_sub_cancel, h1 k (by omega)] at this
        exact_mod_cast this
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hd.trans hk)
      have := H2 (k + 1) hk
      rw [Nat.add_sub_cancel] at this
      rw [hh, hh]
      omega

/-- The empty subfamily is counted once. -/
private theorem forall_ncard_eq_shift_iff {n : ℕ} {P : Finset (Fin n) → Prop} (h0 : P ∅) :
    (∀ k, {I : Finset (Fin n) | #I = k ∧ P I}.ncard = shift f k) ↔
      ∀ k, {I : Finset (Fin n) | #I = k + 1 ∧ P I}.ncard = f k := by
  refine ⟨fun H k => H (k + 1), fun H k => ?_⟩
  rcases k with _ | k
  · exact Set.ncard_eq_one.2 ⟨∅, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨card_empty, h0⟩, fun I hI => card_eq_zero.1 hI.1⟩⟩
  · exact H k

/-- **The theorem of Eckhoff and Kalai** (p. 197). Let `d ≥ 1`, and let `f_0, f_1, …` be natural
numbers with `f_k = 0` for `k ≥ N`. Let `h_k = f_k` for `k < d` and
`h_k = ∑ j, (-1)^j C(k + j - d, j) f_{k + j}` for `k ≥ d`. For a number
`m = C(a_r, r) + C(a_{r-1}, r - 1) + ⋯ + C(a_i, i)` with `a_r > ⋯ > a_i ≥ i ≥ 1` let
`∂_r(m) = C(a_r, r - 1) + C(a_{r-1}, r - 2) + ⋯ + C(a_i, i - 1)`, and `∂_r(0) = 0`
(`lowerShadowBound r m`). The following are equivalent:

1. `h_k ≥ 0` for all `k`; `∂_{k+1}(h_k) ≤ h_{k-1}` for `1 ≤ k < d`; and
   `∂_d(h_k) ≤ h_{k-1} - h_k` for `k ≥ d`;
2. there are finitely many convex sets in `ℝ^d` whose nerve has `f_k` faces of dimension `k`, for
   all `k`;
3. the same with nonempty compact convex sets;
4. there is a nonempty finite `d`-collapsible complex with `f_k` faces of dimension `k`, for all
   `k`;
5. the same with a complex that is `d`-Leray over the field `K`. -/
theorem page_197_eckhoff_kalai (hd : 1 ≤ d) (K : Type*) [Field K] (hf : ∀ k, N ≤ k → f k = 0)
    (h1 : ∀ k < d, h k = f k) (h2 : ∀ k, d ≤ k →
      h k = ∑ j ∈ range N, (-1) ^ j * ((k + j - d).choose j : ℤ) * f (k + j)) :
    List.TFAE [
      (∀ k, 0 ≤ h k) ∧
        (∀ k, 1 ≤ k → k < d → (lowerShadowBound (k + 1) (h k).toNat : ℤ) ≤ h (k - 1)) ∧
          ∀ k, d ≤ k → (lowerShadowBound d (h k).toNat : ℤ) ≤ h (k - 1) - h k,
      ∃ (n : ℕ) (F : Fin n → Set (EuclideanSpace ℝ (Fin d))), (∀ i, Convex ℝ (F i)) ∧
        ∀ k, {I : Finset (Fin n) | #I = k + 1 ∧ (⋂ i ∈ I, F i).Nonempty}.ncard = f k,
      ∃ (n : ℕ) (F : Fin n → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, Convex ℝ (F i) ∧ IsCompact (F i) ∧ (F i).Nonempty) ∧
          ∀ k, {I : Finset (Fin n) | #I = k + 1 ∧ (⋂ i ∈ I, F i).Nonempty}.ncard = f k,
      ∃ (n : ℕ) (S : Set (Finset (Fin n))), IsLowerSet S ∧ S.Nonempty ∧ IsCollapsible d S ∧
        ∀ k, {I | #I = k + 1 ∧ I ∈ S}.ncard = f k,
      ∃ (n : ℕ) (S : Set (Finset (Fin n))), IsLowerSet S ∧ S.Nonempty ∧ IsLeray K d S ∧
        ∀ k, {I | #I = k + 1 ∧ I ∈ S}.ncard = f k] := by
  have hF : ∀ m, N + 1 ≤ m → shift f m = 0 := fun m hm => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hm)
    exact hf m (by omega)
  have key := isEckhoffVector_tfae (EuclideanSpace ℝ (Fin d)) K hF
  rw [finrank_euclideanSpace_fin, isEckhoffVector_shift_iff hd hf h1 h2] at key
  have hfaces : ∀ {n : ℕ} (S : Set (Finset (Fin n))) (m : ℕ),
      TopComb.SetChain.faces S m = {I | #I = m ∧ I ∈ S} := fun S m => by
    ext I
    exact and_comm
  have hemp : ∀ {n : ℕ} {S : Set (Finset (Fin n))}, IsLowerSet S → S.Nonempty → ∅ ∈ S :=
    fun hS ⟨I, hI⟩ => hS (empty_subset I) hI
  have hnerve : ∀ {n : ℕ} (F : Fin n → Set (EuclideanSpace ℝ (Fin d))),
      (⋂ i ∈ (∅ : Finset (Fin n)), F i).Nonempty := fun F => ⟨0, by simp⟩
  simp only [hfaces] at key
  tfae_have 1 ↔ 3 := (key.out 1 2).trans <| exists₂_congr fun n F => and_congr_right fun _ =>
    forall_ncard_eq_shift_iff (P := fun I => (⋂ i ∈ I, F i).Nonempty) (hnerve F)
  tfae_have 1 ↔ 2 := (key.out 1 3).trans <| exists₂_congr fun n F => and_congr_right fun _ =>
    forall_ncard_eq_shift_iff (P := fun I => (⋂ i ∈ I, F i).Nonempty) (hnerve F)
  tfae_have 1 ↔ 4 := (key.out 1 4).trans <| exists₂_congr fun n S => and_congr_right fun hS =>
    and_congr_right fun hne => and_congr_right fun _ =>
      forall_ncard_eq_shift_iff (P := (· ∈ S)) (hemp hS hne)
  tfae_have 1 ↔ 5 := (key.out 1 5).trans <| exists₂_congr fun n S => and_congr_right fun hS =>
    and_congr_right fun hne => and_congr_right fun _ =>
      forall_ncard_eq_shift_iff (P := (· ∈ S)) (hemp hS hne)
  tfae_finish

end LecturesOnDiscreteGeometry
