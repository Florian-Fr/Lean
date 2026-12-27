module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Line pseudometrics and cut pseudometrics

A function `φ : V → ℝ` gives the line pseudometric `|φ u - φ v|` on `V`. A subset `A` of `V` gives
the cut pseudometric, which is `1` for pairs that are separated by `A` and `0` for the other pairs.
On a finite set every line pseudometric is a combination with positive coefficients of the cut
pseudometrics of at most `|V| - 1` sets. So a linear inequality for all cut pseudometrics
holds for all line pseudometrics, and for their sums, the metrics of maps into `ℓ_1`.

## Main results

* `cutDist A u v`: the cut pseudometric of `A`.
* `exists_abs_sub_eq_sum_cutDist`: the decomposition of a line pseudometric into cuts.
* `sum_mul_abs_sub_nonneg`: a linear inequality for all cuts holds for all line pseudometrics.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.7 and Exercise 15.5.3.
-/

@[expose] public section

open Finset

namespace TopComb.MetricEmbeddings

variable {V : Type*}

open scoped Classical in
/-- **The cut pseudometric** of a set `A`: the distance of two points is `1` if exactly one of them
belongs to `A`, and `0` otherwise. -/
noncomputable def cutDist (A : Finset V) (u v : V) : ℝ := if (u ∈ A ↔ v ∈ A) then 0 else 1

theorem cutDist_eq_abs [DecidableEq V] (A : Finset V) (u v : V) :
    cutDist A u v = |(if u ∈ A then 1 else 0) - if v ∈ A then 1 else 0| := by
  unfold cutDist
  by_cases h : u ∈ A <;> by_cases h' : v ∈ A <;> simp [h, h']

theorem cutDist_of_mem_of_notMem {A : Finset V} {u v : V} (hu : u ∈ A) (hv : v ∉ A) :
    cutDist A u v = 1 := by simp [cutDist, hu, hv]

theorem cutDist_nonneg (A : Finset V) (u v : V) : 0 ≤ cutDist A u v := by
  unfold cutDist
  split_ifs <;> norm_num

theorem cutDist_comm (A : Finset V) (u v : V) : cutDist A u v = cutDist A v u := by
  classical
  rw [cutDist_eq_abs, cutDist_eq_abs, abs_sub_comm]

@[simp] theorem cutDist_self (A : Finset V) (u : V) : cutDist A u u = 0 := by simp [cutDist]

theorem cutDist_triangle (A : Finset V) (u v w : V) :
    cutDist A u w ≤ cutDist A u v + cutDist A v w := by
  classical
  simp only [cutDist_eq_abs]
  exact abs_sub_le _ _ _

variable [Fintype V]

/-- **Line pseudometrics and cuts.** For a function `φ` on a finite set `V` the pseudometric
`|φ u - φ v|` is a sum of cut pseudometrics with positive coefficients. The number of cuts is
smaller than the number of values of `φ`, and each set is neither empty nor all of `V`.
(J. Matoušek, *Lectures on Discrete Geometry*, Exercise 15.5.3.) -/
theorem exists_abs_sub_eq_sum_cutDist [Nonempty V] (φ : V → ℝ) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (A : Fin m → Finset V), m + 1 = #(univ.image φ) ∧ (∀ i, 0 < a i) ∧
      (∀ i, (A i).Nonempty ∧ A i ≠ univ) ∧ ∀ u v, |φ u - φ v| = ∑ i, a i * cutDist (A i) u v := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, #(univ.image φ) = n + 1 :=
    ⟨_, (Nat.succ_pred (card_pos.2 (univ_nonempty.image φ)).ne').symm⟩
  induction n generalizing φ with
  | zero =>
    obtain ⟨c, hc⟩ := card_eq_one.1 hn
    have h : ∀ u, φ u = c := fun u => by
      simpa [hc] using mem_image_of_mem φ (mem_univ u)
    exact ⟨0, Fin.elim0, Fin.elim0, by omega, fun i => i.elim0, fun i => i.elim0,
      fun u v => by simp [h]⟩
  | succ n ih =>
    -- the largest value `M` and the second largest value `M'`
    obtain ⟨M, hM, hmax⟩ := (univ.image φ).exists_max_image id (univ_nonempty.image φ)
    have hcard : #((univ.image φ).erase M) = n + 1 := by rw [card_erase_of_mem hM, hn]; rfl
    obtain ⟨M', hM', hmax'⟩ := ((univ.image φ).erase M).exists_max_image id
      (card_pos.1 (by omega))
    obtain ⟨hne, hM'2⟩ := mem_erase.1 hM'
    have hlt : M' < M := lt_of_le_of_ne (hmax M' hM'2) hne
    have hval : ∀ u, φ u = M ∨ φ u ≤ M' := fun u => by
      by_cases h : φ u = M
      · exact .inl h
      · exact .inr (hmax' _ (mem_erase.2 ⟨h, mem_image_of_mem φ (mem_univ u)⟩))
    let ψ : V → ℝ := fun u => min (φ u) M'
    have hψ1 : ∀ {u}, φ u = M → ψ u = M' := fun {u} h => min_eq_right (h ▸ hlt.le)
    have hψ2 : ∀ {u}, φ u ≤ M' → ψ u = φ u := fun {u} h => min_eq_left h
    have himage : univ.image ψ = (univ.image φ).erase M := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨u, rfl⟩
        rcases hval u with h | h
        · rw [hψ1 h]
          exact ⟨hne, by simpa using hM'2⟩
        · rw [hψ2 h]
          exact ⟨(h.trans_lt hlt).ne, u, rfl⟩
      · rintro ⟨hx, u, rfl⟩
        exact ⟨u, hψ2 ((hval u).resolve_left hx)⟩
    obtain ⟨m, a, A, hm, ha, hA, hsum⟩ := ih ψ (by rw [himage, hcard])
    refine ⟨m + 1, Fin.cons (M - M') a, Fin.cons (univ.filter fun u => φ u = M) A, ?_, ?_, ?_, ?_⟩
    · rw [himage, hcard] at hm
      rw [hn, hm]
    · exact Fin.cases (sub_pos.2 hlt) ha
    · refine Fin.cases ⟨?_, ?_⟩ hA
      · obtain ⟨u, -, hu⟩ := mem_image.1 hM
        exact ⟨u, by simpa using hu⟩
      · obtain ⟨u, -, hu⟩ := mem_image.1 hM'2
        intro h
        have h2 := filter_eq_self.1 (show univ.filter (fun u => φ u = M) = univ from h) u
          (mem_univ u)
        exact hne (hu ▸ h2)
    · intro u v
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum]
      have hne' : ∀ {w}, φ w ≤ M' → φ w ≠ M := fun h => (h.trans_lt hlt).ne
      rcases hval u with hu | hu <;> rcases hval v with hv | hv
      · simp [cutDist, hu, hv, hψ1]
      · simp only [cutDist, mem_filter, mem_univ, true_and, hu, hne' hv, hψ1 hu, hψ2 hv]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        simp
      · simp only [cutDist, mem_filter, mem_univ, true_and, hv, hne' hu, hψ1 hv, hψ2 hu]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        simp
      · simp [cutDist, hne' hu, hne' hv, hψ2 hu, hψ2 hv]

/-- **From cuts to the line.** Let `c` be a function on the pairs of points of `V`. If the sum of
`c u v τ(u, v)` is nonnegative for the cut pseudometrics `τ` of all sets that are neither empty nor
all of `V`, then the sum of `c u v |φ u - φ v|` is nonnegative for all functions `φ`. -/
theorem sum_mul_abs_sub_nonneg {c : V → V → ℝ}
    (h : ∀ A : Finset V, A.Nonempty → A ≠ univ → 0 ≤ ∑ u, ∑ v, c u v * cutDist A u v)
    (φ : V → ℝ) : 0 ≤ ∑ u, ∑ v, c u v * |φ u - φ v| := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨m, a, A, -, ha, hA, hsum⟩ := exists_abs_sub_eq_sum_cutDist φ
  have h1 : ∑ u, ∑ v, c u v * |φ u - φ v| = ∑ i, a i * ∑ u, ∑ v, c u v * cutDist (A i) u v := by
    calc _ = ∑ u, ∑ i, ∑ v, a i * (c u v * cutDist (A i) u v) := sum_congr rfl fun u _ => by
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [hsum, mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ u, ∑ v, a i * (c u v * cutDist (A i) u v) := sum_comm
      _ = _ := by simp only [mul_sum]
  rw [h1]
  exact sum_nonneg fun i _ => mul_nonneg (ha i).le (h _ (hA i).1 (hA i).2)

end TopComb.MetricEmbeddings
