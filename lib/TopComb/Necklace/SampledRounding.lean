module

public import TopComb.HobbyRice.Theorem
public import TopComb.Necklace.NumberOfCuts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Roundings of a Hobby–Rice partition of a necklace

A necklace with `n` beads is the interval `[0, 1]` in which the bead `i` is the interval from `i /
n` to `(i + 1) / n`. The Hobby–Rice theorem for `k` densities that are constant on the beads gives
a partition of the interval into two parts with at most `k` cuts. If `s i ∈ [-1, 1]` is the
difference of the shares of the two parts in the bead `i`, then the sums `∑ i, f j i * s i` are
zero.

`exists_shares`: every division of the beads that gives a bead to the first part if `s i = 1` and
to the second part if `s i = -1` has at most `k` cuts. To see this, one chooses in every bead a
point of the part that receives the bead; the number of cuts between the chosen points is at most
`k`.

## References

* N. Alon, Z. Grabarz, J. Grytczuk, M. Więcławska, *Fair splitting of necklaces with valued beads*,
  arXiv:2612.09956, Section 2.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace TopComb.Necklace

variable {n k : ℕ}

/-- The bead `i` of a necklace with `n` beads, as a part of the unit interval. -/
def beadInterval (n i : ℕ) : Set ℝ := Set.Ioc ((i : ℝ) / n) ((i + 1 : ℝ) / n)

theorem measurableSet_beadInterval (n i : ℕ) : MeasurableSet (beadInterval n i) :=
  measurableSet_Ioc

theorem beadInterval_subset {i : ℕ} (hi : i < n) : beadInterval n i ⊆ Set.Ioc 0 1 := fun x hx => by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  refine ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans ?_⟩
  rw [div_le_one hn]
  exact_mod_cast hi

theorem volume_real_beadInterval (hn : 0 < n) (i : ℕ) :
    volume.real (beadInterval n i) = 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (i : ℝ) / n ≤ (i + 1 : ℝ) / n := by gcongr; linarith
  rw [beadInterval, Real.volume_real_Ioc_of_le h]
  ring

/-- The points of a bead come before the points of a later bead. -/
theorem lt_of_mem_beadInterval {i j : ℕ} {x y : ℝ} (hij : i < j) (hx : x ∈ beadInterval n i)
    (hy : y ∈ beadInterval n j) : x < y := by
  refine hx.2.trans_lt (lt_of_le_of_lt ?_ hy.1)
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  gcongr

/-- Integrals over the unit interval of densities that are constant on the beads. -/
theorem integral_sum_indicator_beadInterval (a : Fin n → ℝ) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioc 0 1)) :
    ∫ x in (0 : ℝ)..1, (∑ i : Fin n, (beadInterval n i).indicator (fun _ => a i) x) * h x =
      ∑ i : Fin n, a i * ∫ x in beadInterval n i, h x := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hpt : ∀ x, (∑ i : Fin n, (beadInterval n i).indicator (fun _ => a i) x) * h x =
      ∑ i : Fin n, (beadInterval n i).indicator (fun x => a i * h x) x := fun x => by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ beadInterval n i <;> simp [hx]
  have hint : ∀ i : Fin n, IntegrableOn
      ((beadInterval n i).indicator (fun x => a i * h x)) (Set.Ioc 0 1) := fun i =>
    (hh.const_mul (a i)).indicator measurableSet_Ioc
  simp only [hpt]
  rw [integral_finsetSum _ fun i _ => hint i]
  refine sum_congr rfl fun i _ => ?_
  rw [setIntegral_indicator (measurableSet_beadInterval n i),
    Set.inter_eq_self_of_subset_right (beadInterval_subset i.2), integral_const_mul]

/-- **Shares of a Hobby–Rice partition.** For `k` functions `f j` on the beads `0, …, n - 1` there
are numbers `s i` between `-1` and `1` with `∑ i, f j i * s i = 0` for every `j`, such that every
division `β` of the beads into two parts with `β i = true` if `s i = 1` and `β i = false` if
`s i = -1` has at most `k` cuts. -/
theorem exists_shares (f : Fin k → Fin n → ℝ) :
    ∃ s : Fin n → ℝ, (∀ i, |s i| ≤ 1) ∧ (∀ j, ∑ i, f j i * s i = 0) ∧
      ∀ β : Fin n → Bool, (∀ i, s i = 1 → β i = true) → (∀ i, s i = -1 → β i = false) →
        numCuts β ≤ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 0, by simp, by simp, fun β _ _ => by simp [numCuts]⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hF : ∀ j, IntervalIntegrable
      (fun x => ∑ i : Fin n, (beadInterval n i).indicator (fun _ => f j i) x) volume 0 1 := by
    intro j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine integrable_finsetSum _ fun i _ => ?_
    exact (integrable_const (f j i)).indicator measurableSet_Ioc
  obtain ⟨g, hg, hgk, hzero⟩ := hobby_rice_counter k _ hF
  have hmeas : Measurable fun x => (-1 : ℝ) ^ g x :=
    (measurable_from_top (f := fun m : ℕ => (-1 : ℝ) ^ m)).comp hg.measurable
  have hone : ∀ x, |(-1 : ℝ) ^ g x| = 1 := fun x => by simp
  have hint : IntegrableOn (fun x => (-1 : ℝ) ^ g x) (Set.Ioc 0 1) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun x => (hone x).le)
  have hvol : ∀ i : Fin n, n * volume.real (beadInterval n i) = 1 := fun i => by
    rw [volume_real_beadInterval hn]; field_simp
  refine ⟨fun i => n * ∫ x in beadInterval n i, (-1 : ℝ) ^ g x, fun i => ?_, fun j => ?_,
    fun β h1 h2 => ?_⟩
  · have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := beadInterval n i)
      (f := fun x => (-1 : ℝ) ^ g x) (C := 1) measure_Ioc_lt_top fun x _ => (hone x).le
    rw [one_mul, Real.norm_eq_abs] at h
    rw [abs_mul, abs_of_pos hn']
    exact (mul_le_mul_of_nonneg_left h hn'.le).trans (hvol i).le
  · have h := (hzero j).2
    rw [integral_sum_indicator_beadInterval (f j) hint] at h
    calc ∑ i, f j i * (n * ∫ x in beadInterval n i, (-1 : ℝ) ^ g x)
        = n * ∑ i, f j i * ∫ x in beadInterval n i, (-1 : ℝ) ^ g x := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h, mul_zero]
  · -- a point of the part that receives the bead
    have hpoint : ∀ i : Fin n, ∃ x ∈ beadInterval n i, (Even (g x) ↔ β i = true) := by
      intro i
      by_contra hex
      have hno : ∀ x ∈ beadInterval n i, ¬ (Even (g x) ↔ β i = true) := fun x hx h =>
        hex ⟨x, hx, h⟩
      have hconst : ∀ c : ℝ, (∀ x ∈ beadInterval n i, (-1 : ℝ) ^ g x = c) →
          n * ∫ x in beadInterval n i, (-1 : ℝ) ^ g x = c := fun c hc => by
        rw [setIntegral_congr_fun (measurableSet_beadInterval n i) hc, setIntegral_const,
          smul_eq_mul, ← mul_assoc, hvol i, one_mul]
      cases hβ : β i with
      | true =>
        have := h2 i (hconst (-1) fun x hx => Odd.neg_one_pow (Nat.not_even_iff_odd.1 fun he =>
          hno x hx (by simp [he, hβ])))
        rw [hβ] at this
        exact Bool.noConfusion this
      | false =>
        have := h1 i (hconst 1 fun x hx => Even.neg_one_pow (by
          by_contra he
          exact hno x hx (by simp [he, hβ])))
        rw [hβ] at this
        exact Bool.noConfusion this
    choose x hx hxβ using hpoint
    refine numCuts_le_of_monotone (h := fun i => g (x i)) (fun i j hij => hg ?_)
      (fun i => hgk _) fun i j hij => ?_
    · rcases hij.lt_or_eq with h | rfl
      · exact (lt_of_mem_beadInterval h (hx i) (hx j)).le
      · exact le_rfl
    · have h1 := hxβ i
      have h2 := hxβ j
      rw [show g (x i) = g (x j) from hij] at h1
      exact Bool.eq_iff_iff.2 (h1.symm.trans h2)

end TopComb.Necklace
