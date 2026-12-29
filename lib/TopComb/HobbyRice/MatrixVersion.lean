module

public import TopComb.HobbyRice.Theorem
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A Hobby–Rice theorem for matrices

A. Pinkus, *A simple proof of the Hobby–Rice theorem*, Proc. Amer. Math. Soc. 60 (1976), 82–84,
Theorem B.

Let `j₁ < ⋯ < jₙ` be `n` of the indices of a vector `z ∈ ℝᴹ`. The vector *alternates between*
`j₁, …, jₙ` if its entries at the other indices are `1` or `-1`, with one sign before `j₁`, the
opposite sign between `j₁` and `j₂`, and so on (`TopComb.HobbyRice.AlternatesBetween`). There is no
condition on the entries at `j₁, …, jₙ`.

* `TopComb.exists_alternatesBetween_mulVec_eq_zero`: every real `n × M` matrix `A` with `n < M` has
  a vector `z` in its kernel with maximum norm `1` that alternates between `n` indices.

The proof applies the Hobby–Rice theorem to the step functions on `[0, 1]` whose values are the
entries of the rows of `A`. The entry `z l` is the mean value of the sign function on the interval
number `l`. An interval may contain several changes of sign, and there may be fewer than `n` changes
in all; `TopComb.HobbyRice.exists_strictMono_of_counter` chooses the `n` indices.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace TopComb

namespace HobbyRice

/-- The vector `z` alternates between the indices `j 0 < ⋯ < j (n - 1)`: at an index `l` different
from all `j i` its entry is `σ (-1) ^ k`, where `k` is the number of the `j i` that are less than
`l`, and `σ` is a sign that does not depend on `l`. -/
def AlternatesBetween {n M : ℕ} (z : Fin M → ℝ) (j : Fin n → Fin M) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ l, (∀ i, j i ≠ l) → z l = σ * (-1) ^ #{i | j i < l}

/-- The definition in the words of A. Pinkus, *A simple proof of the Hobby–Rice theorem* (1976),
where the entries between two consecutive indices, before the first one and after the last one are
considered. The number `k` of the indices `j i` before `l` is determined by these conditions. -/
theorem alternatesBetween_iff {n M : ℕ} {z : Fin M → ℝ} {j : Fin n → Fin M} (hj : StrictMono j) :
    AlternatesBetween z j ↔ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ (l : Fin M) (k : ℕ),
      (∀ i : Fin n, i < k → j i < l) → (∀ i : Fin n, k ≤ i → l < j i) → k ≤ n →
        z l = σ * (-1) ^ k := by
  refine exists_congr fun σ => and_congr_right fun _ => ⟨fun h l k h1 h2 hk => ?_, fun h l hl => ?_⟩
  · have hset : (univ.filter fun i => j i < l) = univ.filter fun i : Fin n => (i : ℕ) < k := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hi => by_contra fun hk' => (h2 i (not_lt.1 hk')).not_gt hi, h1 i⟩
    rw [h l fun i hi => ?_, hset, Fin.card_filter_val_lt, min_eq_right hk]
    rcases lt_or_ge (i : ℕ) k with hik | hik
    · exact (h1 i hik).ne hi
    · exact (h2 i hik).ne' hi
  · have hiff (i : Fin n) : (i : ℕ) < #{i | j i < l} ↔ j i < l :=
      Fin.lt_card_filter_univ_iff_apply_of_imp _ fun a b hab hb => (hj.monotone hab).trans_lt hb
    refine h l _ (fun i hi => (hiff i).1 hi) (fun i hi => ?_) ((card_le_univ _).trans_eq (by simp))
    exact lt_of_le_of_ne (not_lt.1 fun h => (((hiff i).2 h).trans_le hi).ne rfl) (hl i).symm

/-- Let `p` be a monotone sequence of natural numbers with `p M ≤ p 0 + n` and `n < M`. There are
`n` indices `j 0 < ⋯ < j (n - 1)` less than `M` such that at every other index `l < M` the sequence
does not increase, `p (l + 1) = p l`, and the number of the `j i` before `l` is `p l - p 0`. -/
theorem exists_strictMono_of_counter {n M : ℕ} (hnM : n ≤ M) {p : ℕ → ℕ} (hp : Monotone p)
    (hpn : p M ≤ p 0 + n) :
    ∃ j : Fin n → Fin M, StrictMono j ∧ ∀ l : Fin M, (∀ i, j i ≠ l) →
      p (l + 1) = p l ∧ p 0 + #{i | j i < l} = p l := by
  classical
  let r : ℕ → ℕ := fun l => if l < M then p l - p 0 else n
  -- `N l` is the number of the chosen indices less than `l`.
  obtain ⟨N, hN0, hNs⟩ : ∃ N : ℕ → ℕ, N 0 = 0 ∧ ∀ l, N (l + 1) =
      if N l = r l ∧ r l = r (l + 1) ∧ l + 1 + n ≤ N l + M then N l else N l + 1 :=
    ⟨fun l => Nat.rec (motive := fun _ => ℕ) 0 (fun l m =>
      if m = r l ∧ r l = r (l + 1) ∧ l + 1 + n ≤ m + M then m else m + 1) l, rfl, fun _ => rfl⟩
  let stay : ℕ → Prop := fun l => N l = r l ∧ r l = r (l + 1) ∧ l + 1 + n ≤ N l + M
  have hr0 : r 0 = 0 ∨ M = 0 := by
    rcases Nat.eq_zero_or_pos M with h | h
    · exact Or.inr h
    · exact Or.inl (by simp [r, h])
  have hrmono (l) (hl : l < M) : r l ≤ r (l + 1) := by
    have h1 := hp (Nat.le_succ l)
    have h2 := hp hl.le
    simp only [r, hl, ↓reduceIte]
    split_ifs <;> simp only [Nat.succ_eq_add_one] at h1 <;> omega
  have hinv (l) (hl : l ≤ M) : l + n ≤ N l + M ∧ (l + n = N l + M ∨ N l ≤ r l) := by
    induction l with
    | zero => omega
    | succ l ih =>
      have h1 := ih (by omega)
      have h2 := hrmono l (by omega)
      rw [hNs]
      split_ifs with hs
      · obtain ⟨h3, h4, h5⟩ := hs
        omega
      · omega
  have hNM : N M = n := by
    have := hinv M le_rfl
    have hrM : r M = n := by simp [r]
    omega
  let T : Finset (Fin M) := univ.filter fun l => ¬stay l
  have hcount (l) (hl : l ≤ M) : #(T.filter fun t : Fin M => (t : ℕ) < l) = N l := by
    induction l with
    | zero => simp [hN0]
    | succ l ih =>
      have ih := ih (by omega)
      rw [hNs]
      split_ifs with hs
      · rw [← ih]
        congr 1
        ext t
        simp only [T, mem_filter, mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq]
        refine and_congr_right fun ht => or_iff_left ?_
        rintro h
        exact ht (h ▸ hs)
      · have : T.filter (fun t : Fin M => (t : ℕ) < l + 1) =
            insert ⟨l, by omega⟩ (T.filter fun t : Fin M => (t : ℕ) < l) := by
          ext t
          simp only [T, mem_filter, mem_univ, true_and, mem_insert, Nat.lt_succ_iff_lt_or_eq,
            Fin.ext_iff]
          constructor
          · rintro ⟨h1, h2 | h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl h2
          · rintro (h | ⟨h1, h2⟩)
            · exact ⟨h ▸ hs, Or.inr h⟩
            · exact ⟨h1, Or.inl h2⟩
        rw [this, card_insert_of_notMem (by simp), ih]
  have hT : #T = n := by
    rw [← hNM, ← hcount M le_rfl]
    congr 1
    ext t
    simp
  refine ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono, fun l hl => ?_⟩
  have hlT : l ∉ T := fun h => by
    have : l ∈ Set.range (T.orderEmbOfFin hT) := by rw [range_orderEmbOfFin]; exact h
    obtain ⟨i, hi⟩ := this
    exact hl i hi
  have hstay : stay l := by simpa [T] using hlT
  have hcard : #{i | T.orderEmbOfFin hT i < l} = N l := by
    rw [← hcount l l.2.le, ← card_map (T.orderEmbOfFin hT).toEmbedding]
    congr 1
    ext t
    simp only [mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding, Fin.lt_def]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, hi⟩
    · rintro ⟨h1, h2⟩
      have : t ∈ Set.range (T.orderEmbOfFin hT) := by rw [range_orderEmbOfFin]; exact h1
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, h2, rfl⟩
  obtain ⟨h1, h2, -⟩ := hstay
  have h3 := hp (Nat.zero_le l)
  have h4 := hp (Nat.le_succ (l : ℕ))
  have h5 := hp (show (l : ℕ) + 1 ≤ M from l.2)
  rw [hcard, h1]
  have hrl : r l = p l - p 0 := by simp [r]
  simp only [Nat.succ_eq_add_one] at h4
  constructor
  · rw [hrl] at h2
    simp only [r] at h2
    split_ifs at h2 with h6 <;> omega
  · omega

end HobbyRice

open HobbyRice

/-- **A Hobby–Rice theorem for matrices** (A. Pinkus, *A simple proof of the Hobby–Rice theorem*,
1976, Theorem B). Let `A` be a real `n × M` matrix with `n < M`. Then there is a vector `z` with
maximum norm `1` and `A z = 0` that alternates between `n` indices `j₁ < ⋯ < jₙ`. -/
theorem exists_alternatesBetween_mulVec_eq_zero {n M : ℕ} (hnM : n < M)
    (A : Matrix (Fin n) (Fin M) ℝ) :
    ∃ (z : Fin M → ℝ) (j : Fin n → Fin M), StrictMono j ∧ AlternatesBetween z j ∧ ‖z‖ = 1 ∧
      A.mulVec z = 0 := by
  classical
  have hM : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_le n).trans_lt hnM
  -- the interval number `l`
  let S : Fin M → Set ℝ := fun l => Set.Ioc ((l : ℕ) / M : ℝ) (((l : ℕ) + 1 : ℕ) / M)
  have hS (l) : MeasurableSet (S l) := measurableSet_Ioc
  have hS1 (l) : S l ⊆ Set.Ioc 0 1 := by
    refine Set.Ioc_subset_Ioc (by positivity) ?_
    rw [div_le_one hM]
    exact_mod_cast l.2
  have hvol (l) : volume.real (S l) = 1 / M := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal]
    · push_cast
      ring
    · push_cast
      rw [add_div, add_sub_cancel_left]
      positivity
  obtain ⟨g, hg, hgn, hz⟩ := hobby_rice_counter n (fun i x => ∑ l, (S l).indicator
    (fun _ => A i l) x) fun i => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact integrable_finsetSum _ fun l _ =>
        ((integrable_const (A i l)).indicator (hS l))
  have hmeas : Measurable fun x => (-1 : ℝ) ^ g x :=
    (measurable_of_countable (fun k : ℕ => (-1 : ℝ) ^ k)).comp hg.measurable
  have habs (x) : ‖(-1 : ℝ) ^ g x‖ ≤ 1 := by simp
  have hint (l) : IntegrableOn (fun x => (-1 : ℝ) ^ g x) (S l) :=
    Measure.integrableOn_of_bounded (M := 1) (by simp [S]) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall habs)
  let z : Fin M → ℝ := fun l => M * ∫ x in S l, (-1 : ℝ) ^ g x
  let p : ℕ → ℕ := fun l => g (l / M)
  have hp : Monotone p := fun a b hab => hg (by gcongr)
  obtain ⟨j, hj, hjp⟩ := exists_strictMono_of_counter hnM.le hp
    ((hgn _).trans (Nat.le_add_left n (p 0)))
  -- the entries at the other indices
  have hzp (l : Fin M) (h : p (l + 1) = p l) : z l = (-1) ^ p l := by
    have : ∫ x in S l, (-1 : ℝ) ^ g x = ∫ x in S l, (-1 : ℝ) ^ p l := by
      refine setIntegral_congr_fun (hS l) fun x hx => ?_
      have : g x = p l := le_antisymm (h ▸ hg hx.2) (hg hx.1.le)
      simp only [this]
    simp only [z, this]
    rw [setIntegral_const, hvol, smul_eq_mul, ← mul_assoc, mul_one_div_cancel hM.ne', one_mul]
  have halt (l) (hl : ∀ i, j i ≠ l) : z l = (-1) ^ p 0 * (-1) ^ #{i | j i < l} := by
    rw [hzp l (hjp l hl).1, ← pow_add, (hjp l hl).2]
  have hle (l) : |z l| ≤ 1 := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S l) (C := 1)
      (f := fun x => (-1 : ℝ) ^ g x) (by simp [S]) fun x _ => habs x
    rw [hvol, one_mul, Real.norm_eq_abs] at h1
    rw [abs_mul, abs_of_pos hM]
    calc _ ≤ (M : ℝ) * (1 / M) := by gcongr
      _ = 1 := mul_one_div_cancel hM.ne'
  refine ⟨z, j, hj, ⟨(-1) ^ p 0, neg_one_pow_eq_or ℝ _, halt⟩, ?_, ?_⟩
  · refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 hle) ?_
    obtain ⟨l, hl⟩ : ∃ l, ∀ i, j i ≠ l := by
      by_contra! hcon
      have := Fintype.card_le_of_surjective j hcon
      simp at this
      omega
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm z l)
    rw [halt l hl]
    simp
  · ext i
    have h := (hz i).2
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    have h1 (l) (x) : (S l).indicator (fun _ => A i l) x * (-1 : ℝ) ^ g x =
        (S l).indicator (fun x => A i l * (-1 : ℝ) ^ g x) x := by
      by_cases hx : x ∈ S l <;> simp [hx]
    simp only [Finset.sum_mul, h1] at h
    rw [integral_finsetSum _ fun l _ => ?_] at h
    · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, z]
      rw [← mul_zero (M : ℝ), ← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [setIntegral_indicator (hS l), Set.inter_eq_right.2 (hS1 l), integral_const_mul]
      ring
    · have h2 : IntegrableOn (fun x => A i l * (-1 : ℝ) ^ g x) (S l) := (hint l).const_mul _
      exact (h2.integrable_indicator (hS l)).integrableOn

end TopComb
