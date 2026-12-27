module

public import Mathlib.Analysis.Convex.Segment
public import TopComb.LineTransversals.HyperplaneTransversals

/-!
# Disjoint segments without a common line

There is no theorem of Helly's type for line transversals of convex sets in the plane, not even for
disjoint segments: for every `n ≥ 3` there are `n` pairwise disjoint segments such that any `n - 1`
of them are met by a line, but no line meets all of them. Such examples were first found by
H. Hadwiger and H. Debrunner.

* `TopComb.LineTransversals.exists_disjoint_segments`: the segments.

Let `k = n - 2 ≥ 1` and `R = 3 ^ (k + 1)`. The example consists of a short vertical segment at the
origin, of the parts of the lines `y = i x + 3 ^ i`, `1 ≤ i ≤ k`, over the intervals
`|x| ≤ 3 ^ i`, and of the part of the line `x = R` with `R / 2 ≤ y ≤ (k + 1/2) R`. A line through
the origin of slope `s` meets the segment of slope `i` if and only if `|s - i| ≥ 1`. Hence the line
of slope `i` through the origin meets all other segments. The vertical line through the origin meets
all segments but the last one, and the line `y = x + 3` meets all segments but the first one. A line
that meets the first and the last segment has a slope in the interval `[3/8, k + 5/8]`, and it
misses the segment for which `i` is closest to the slope.

## References

* H. Hadwiger, H. Debrunner, V. Klee, *Combinatorial Geometry in the Plane*, Holt, Rinehart and
  Winston, 1964.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 10.6 and Exercise 5.1.9.
-/

public section

open Set

namespace TopComb.LineTransversals

/-- The points of a segment that is not vertical. -/
private theorem mem_segment_iff {a b u v : ℝ} (huv : u < v) {p : ℝ × ℝ} :
    p ∈ segment ℝ (u, a * u + b) (v, a * v + b) ↔ (u ≤ p.1 ∧ p.1 ≤ v) ∧ p.2 = a * p.1 + b := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      nlinarith
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      nlinarith
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.snd_add,
        Prod.smul_snd, Prod.snd_sub]
      ring
  · rintro ⟨⟨h0, h1⟩, h2⟩
    have h3 : 0 < v - u := sub_pos.2 huv
    refine ⟨(p.1 - u) / (v - u), ⟨div_nonneg (by linarith) h3.le,
      (div_le_one h3).2 (by linarith)⟩, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      rw [h2]
      field_simp
      ring

/-- The points of a vertical segment. -/
private theorem mem_segment_vertical_iff {c u v : ℝ} (huv : u < v) {p : ℝ × ℝ} :
    p ∈ segment ℝ (c, u) (c, v) ↔ p.1 = c ∧ u ≤ p.2 ∧ p.2 ≤ v := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.snd_add,
      Prod.smul_snd, Prod.snd_sub]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h2, h0, h1⟩
    have h3 : 0 < v - u := sub_pos.2 huv
    refine ⟨(p.2 - u) / (v - u), ⟨div_nonneg (by linarith) h3.le,
      (div_le_one h3).2 (by linarith)⟩, ?_⟩
    ext
    · simp [h2]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      ring

/-- The lengths grow faster than the slopes. -/
private theorem slope_mul_lt {i j : ℕ} (h : i < j) :
    ((j : ℝ) - i) * 3 ^ i < 3 ^ j - 3 ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h1 : (m : ℝ) + 2 < 3 ^ (m + 1) := by
    have h2 : m + 2 < 3 ^ (m + 1) := by
      induction m with
      | zero => norm_num
      | succ m ih =>
        have := ih (by omega)
        rw [pow_succ]
        omega
    exact_mod_cast h2
  have h3 : (0 : ℝ) < 3 ^ i := by positivity
  have h4 : (3 : ℝ) ^ (i + m + 1) = 3 ^ i * 3 ^ (m + 1) := by rw [← pow_add, add_assoc]
  rw [h4]
  push_cast
  nlinarith

/-- The first end points of the segments. -/
private noncomputable def left (k : ℕ) : Option (Option (Fin k)) → ℝ × ℝ
  | none => (0, -1)
  | some none => (3 ^ (k + 1), 3 ^ (k + 1) / 2)
  | some (some i) => (-3 ^ (i + 1 : ℕ), ((i + 1 : ℕ) : ℝ) * (-3 ^ (i + 1 : ℕ)) + 3 ^ (i + 1 : ℕ))

/-- The second end points of the segments. -/
private noncomputable def right (k : ℕ) : Option (Option (Fin k)) → ℝ × ℝ
  | none => (0, 1)
  | some none => (3 ^ (k + 1), (k + 1 / 2) * 3 ^ (k + 1))
  | some (some i) => (3 ^ (i + 1 : ℕ), ((i + 1 : ℕ) : ℝ) * 3 ^ (i + 1 : ℕ) + 3 ^ (i + 1 : ℕ))

variable {k : ℕ} {p : ℝ × ℝ}

private theorem mem_none : p ∈ segment ℝ (left k none) (right k none) ↔
    p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := mem_segment_vertical_iff (by norm_num)

private theorem mem_some_none (hk : 1 ≤ k) :
    p ∈ segment ℝ (left k (some none)) (right k (some none)) ↔
      p.1 = 3 ^ (k + 1) ∧ 3 ^ (k + 1) / 2 ≤ p.2 ∧ p.2 ≤ (k + 1 / 2) * 3 ^ (k + 1) := by
  refine mem_segment_vertical_iff ?_
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < 3 ^ (k + 1) := by positivity
  nlinarith

private theorem mem_some_some (i : Fin k) :
    p ∈ segment ℝ (left k (some (some i))) (right k (some (some i))) ↔
      (-3 ^ (i + 1 : ℕ) ≤ p.1 ∧ p.1 ≤ 3 ^ (i + 1 : ℕ)) ∧
        p.2 = ((i + 1 : ℕ) : ℝ) * p.1 + 3 ^ (i + 1 : ℕ) := by
  refine mem_segment_iff ?_
  have h2 : (0 : ℝ) < 3 ^ (i + 1 : ℕ) := by positivity
  linarith

private theorem ne_endpoints (hk : 1 ≤ k) (o : Option (Option (Fin k))) : left k o ≠ right k o := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases o with _ | _ | i
  · intro h
    have := congrArg Prod.snd h
    norm_num [left, right] at this
  · intro h
    have h2 := congrArg Prod.snd h
    simp only [left, right] at h2
    have h3 : (0 : ℝ) < 3 ^ (k + 1) := by positivity
    nlinarith
  · intro h
    have h2 := congrArg Prod.fst h
    simp only [left, right] at h2
    have h3 : (0 : ℝ) < 3 ^ (i + 1 : ℕ) := by positivity
    linarith

private theorem not_mem_two {i j : ℕ} (hij : i < j) (h1 : -3 ^ i ≤ p.1)
    (h2 : p.2 = i * p.1 + 3 ^ i) (h3 : p.2 = j * p.1 + 3 ^ j) : False := by
  have h4 := slope_mul_lt hij
  have h5 : (0 : ℝ) < (j : ℝ) - i := sub_pos.2 (by exact_mod_cast hij)
  nlinarith

private theorem pairwise_disjoint (hk : 1 ≤ k) :
    Pairwise fun o o' => Disjoint (segment ℝ (left k o) (right k o))
      (segment ℝ (left k o') (right k o')) := by
  have key1 : ∀ o : Option (Fin k), Disjoint (segment ℝ (left k none) (right k none))
      (segment ℝ (left k (some o)) (right k (some o))) := by
    rintro (_ | i) <;> rw [disjoint_left] <;> intro p hp hp'
    · rw [mem_none] at hp
      rw [mem_some_none hk, hp.1] at hp'
      exact absurd hp'.1 (by positivity : (0 : ℝ) < 3 ^ (k + 1)).ne
    · rw [mem_none] at hp
      rw [mem_some_some, hp.1] at hp'
      have h1 : (1 : ℝ) < 3 ^ (i + 1 : ℕ) := one_lt_pow₀ (by norm_num) (by omega)
      linarith [hp'.2, hp.2.2]
  have key2 : ∀ i : Fin k, Disjoint (segment ℝ (left k (some none)) (right k (some none)))
      (segment ℝ (left k (some (some i))) (right k (some (some i)))) := by
    intro i
    rw [disjoint_left]
    intro p hp hp'
    rw [mem_some_none hk] at hp
    rw [mem_some_some, hp.1] at hp'
    have h1 : (3 : ℝ) ^ (i + 1 : ℕ) < 3 ^ (k + 1) :=
      pow_lt_pow_right₀ (by norm_num) (by have := i.2; omega)
    linarith [hp'.1.2]
  rintro (_ | _ | i) (_ | _ | j) hne
  · exact absurd rfl hne
  · exact key1 _
  · exact key1 _
  · exact (key1 _).symm
  · exact absurd rfl hne
  · exact key2 _
  · exact (key1 _).symm
  · exact (key2 _).symm
  · rw [disjoint_left]
    intro p hp hp'
    rw [mem_some_some] at hp hp'
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact not_mem_two (by omega : (i + 1 : ℕ) < j + 1) hp.1.1 hp.2 hp'.2
    · exact hne (by rw [Fin.ext h])
    · exact not_mem_two (by omega : (j + 1 : ℕ) < i + 1) hp'.1.1 hp'.2 hp.2

/-- All segments but one are met by a line. -/
private theorem exists_line (hk : 1 ≤ k) (o : Option (Option (Fin k))) :
    ∃ ℓ, ∀ o' ≠ o, ℓ ∈ hyperplaneTransversals (segment ℝ (left k o') (right k o')) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (9 : ℝ) ≤ 3 ^ (k + 1) := by
    calc (9 : ℝ) = 3 ^ (1 + 1) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rcases o with _ | _ | i
  · -- the line `y = x + 3`
    refine ⟨graphLine 1 3, ?_⟩
    rintro (_ | _ | j) hne
    · exact absurd rfl hne
    · refine graphLine_mem_hyperplaneTransversals.2 ⟨(3 ^ (k + 1), 3 ^ (k + 1) + 3),
        (mem_some_none hk).2 ⟨rfl, ?_, ?_⟩, by simp⟩
      · simp only
        linarith
      · simp only
        nlinarith
    · rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
      · refine graphLine_mem_hyperplaneTransversals.2 ⟨(0, 3), (mem_some_some j).2 ?_, by simp⟩
        rw [h0]
        norm_num
      · have h1 : (0 : ℝ) < (j : ℕ) := by exact_mod_cast h0
        have h2 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast h0
        have h3 : (3 : ℝ) ≤ 3 ^ (j + 1 : ℕ) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : 1 ≤ (j + 1 : ℕ))
        have h4 : ((3 : ℝ) - 3 ^ (j + 1 : ℕ)) / (j : ℕ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
        refine graphLine_mem_hyperplaneTransversals.2
          ⟨((3 - 3 ^ (j + 1 : ℕ)) / (j : ℕ), (3 - 3 ^ (j + 1 : ℕ)) / (j : ℕ) + 3),
            (mem_some_some j).2 ⟨⟨?_, ?_⟩, ?_⟩, by simp⟩
        · simp only
          rw [le_div_iff₀ h1]
          nlinarith
        · simp only
          linarith
        · simp only
          push_cast
          field_simp
          ring
  · -- the vertical line
    refine ⟨verticalLine 0, ?_⟩
    rintro (_ | _ | j) hne
    · exact verticalLine_mem_hyperplaneTransversals.2 ⟨(0, 0), mem_none.2 (by norm_num), rfl⟩
    · exact absurd rfl hne
    · exact verticalLine_mem_hyperplaneTransversals.2
        ⟨(0, 3 ^ (j + 1 : ℕ)), (mem_some_some j).2 (by simp), rfl⟩
  · -- the line of slope `i + 1`
    refine ⟨graphLine ((i + 1 : ℕ) : ℝ) 0, ?_⟩
    have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    have hi2 : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast i.2
    rintro (_ | _ | j) hne
    · exact graphLine_mem_hyperplaneTransversals.2 ⟨(0, 0), mem_none.2 (by norm_num), by simp⟩
    · refine graphLine_mem_hyperplaneTransversals.2
        ⟨(3 ^ (k + 1), ((i + 1 : ℕ) : ℝ) * 3 ^ (k + 1)), (mem_some_none hk).2 ⟨rfl, ?_, ?_⟩,
          by simp⟩
      · simp only
        nlinarith
      · simp only
        nlinarith
    · have hij : (i : ℕ) ≠ j := fun h => hne (by rw [Fin.ext h])
      have h3 : (0 : ℝ) < 3 ^ (j + 1 : ℕ) := by positivity
      set s : ℝ := ((i + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) with hs
      have h5 : 1 ≤ |s| := by
        have h6 : (1 : ℤ) ≤ |((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)| :=
          Int.one_le_abs (by omega)
        rw [hs]
        exact_mod_cast h6
      have hs0 : s ≠ 0 := fun h => by
        rw [h, abs_zero] at h5
        linarith
      have h7 : |(3 : ℝ) ^ (j + 1 : ℕ) / s| ≤ 3 ^ (j + 1 : ℕ) := by
        rw [abs_div, abs_of_pos h3]
        exact div_le_self h3.le h5
      refine graphLine_mem_hyperplaneTransversals.2
        ⟨(3 ^ (j + 1 : ℕ) / s, ((i + 1 : ℕ) : ℝ) * (3 ^ (j + 1 : ℕ) / s)),
          (mem_some_some j).2 ⟨abs_le.1 h7, ?_⟩, by simp⟩
      simp only
      have h8 : ((i + 1 : ℕ) : ℝ) = s + ((j + 1 : ℕ) : ℝ) := by rw [hs]; ring
      rw [h8, add_mul, mul_div_cancel₀ _ hs0]
      ring

/-- No line meets all segments. -/
private theorem not_exists_line (hk : 1 ≤ k) (ℓ : AffineSubspace ℝ (ℝ × ℝ)) :
    ¬∀ o, ℓ ∈ hyperplaneTransversals (segment ℝ (left k o) (right k o)) := by
  intro h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (9 : ℝ) ≤ 3 ^ (k + 1) := by
    calc (9 : ℝ) = 3 ^ (1 + 1) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 := h none
  have h2 := h (some none)
  rcases exists_eq_graphLine_or_verticalLine
    ((mem_hyperplaneTransversals_plane (by simp)).1 h1).1 with ⟨a, b, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨p, hp, hpl⟩ := graphLine_mem_hyperplaneTransversals.1 h1
    obtain ⟨q, hq, hql⟩ := graphLine_mem_hyperplaneTransversals.1 h2
    rw [mem_none] at hp
    rw [mem_some_none hk] at hq
    have hb : p.2 = b := by rw [hpl, hp.1]; ring
    rw [hb] at hp
    rw [hql, hq.1] at hq
    obtain ⟨-, hb1, hb2⟩ := hp
    obtain ⟨-, hq1, hq2⟩ := hq
    -- the slope lies between `3/8` and `k + 5/8`
    have ha1 : 3 / 8 ≤ a := by
      by_contra! hlt
      nlinarith
    have ha2 : a ≤ k + 5 / 8 := by
      by_contra! hlt
      nlinarith
    -- the closest natural number
    obtain ⟨i, hi⟩ : ∃ i : Fin k, |a - ((i + 1 : ℕ) : ℝ)| ≤ 5 / 8 := by
      rcases le_or_gt a 1 with h3 | h3
      · refine ⟨⟨0, hk⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith
      rcases le_or_gt (k : ℝ) a with h4 | h4
      · refine ⟨⟨k - 1, by omega⟩, ?_⟩
        rw [show (k - 1 + 1 : ℕ) = k by omega, abs_le]
        constructor <;> linarith
      set m := round a with hm
      have h5 := abs_le.1 (abs_sub_round a)
      have h6 : (1 : ℤ) ≤ m := by
        have : (0 : ℝ) < (m : ℝ) := by linarith [h5.2]
        have : (0 : ℤ) < m := by exact_mod_cast this
        omega
      have h7 : m ≤ k := by
        have : (m : ℝ) < k + 1 := by linarith [h5.1]
        have : m < k + 1 := by exact_mod_cast this
        omega
      refine ⟨⟨(m - 1).toNat, by omega⟩, ?_⟩
      have h8 : ((((m - 1).toNat + 1 : ℕ) : ℤ) : ℝ) = (m : ℝ) := by
        congr 1
        push_cast
        omega
      have h9 : (((m - 1).toNat + 1 : ℕ) : ℝ) = (m : ℝ) := by rw [← h8]; push_cast; rfl
      rw [h9]
      exact (abs_sub_round a).trans (by norm_num)
    obtain ⟨u, hu, hul⟩ := graphLine_mem_hyperplaneTransversals.1 (h (some (some i)))
    rw [mem_some_some] at hu
    have h3 : (3 : ℝ) ≤ 3 ^ (i + 1 : ℕ) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : 1 ≤ (i + 1 : ℕ))
    have h4 : (a - ((i + 1 : ℕ) : ℝ)) * u.1 = 3 ^ (i + 1 : ℕ) - b := by
      linarith [hu.2]
    have h5 : |(a - ((i + 1 : ℕ) : ℝ)) * u.1| ≤ 5 / 8 * 3 ^ (i + 1 : ℕ) := by
      rw [abs_mul]
      exact mul_le_mul hi (abs_le.2 hu.1) (abs_nonneg _) (by norm_num)
    rw [h4] at h5
    have h6 := (abs_le.1 h5).2
    linarith
  · obtain ⟨p, hp, hpl⟩ := verticalLine_mem_hyperplaneTransversals.1 h1
    obtain ⟨q, hq, hql⟩ := verticalLine_mem_hyperplaneTransversals.1 h2
    rw [mem_none] at hp
    rw [mem_some_none hk] at hq
    have h3 := hq.1
    rw [hql, ← hpl, hp.1] at h3
    linarith

/-- The example in `ℝ × ℝ`. -/
private theorem exists_disjoint_segments_prod {n : ℕ} (hn : 3 ≤ n) : ∃ a b : Fin n → ℝ × ℝ,
    (∀ i, a i ≠ b i) ∧
      (Pairwise fun i j => Disjoint (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j))) ∧
        (∀ i, ∃ ℓ, ∀ j ≠ i, ℓ ∈ hyperplaneTransversals (segment ℝ (a j) (b j))) ∧
          ¬∃ ℓ, ∀ i, ℓ ∈ hyperplaneTransversals (segment ℝ (a i) (b i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have hk : 1 ≤ k := by omega
  let e : Fin (k + 2) ≃ Option (Option (Fin k)) := Fintype.equivOfCardEq (by simp)
  refine ⟨left k ∘ e, right k ∘ e, fun i => ne_endpoints hk _,
    fun i j hij => pairwise_disjoint hk (e.injective.ne hij), fun i => ?_, fun ⟨ℓ, hℓ⟩ => ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := exists_line hk (e i)
    exact ⟨ℓ, fun j hj => hℓ (e j) (e.injective.ne hj)⟩
  · exact not_exists_line hk ℓ fun o => by simpa using hℓ (e.symm o)

/-- **There is no theorem of Helly's type for line transversals** (H. Hadwiger, H. Debrunner): for
every `n ≥ 3` there are `n` pairwise disjoint segments in a real vector space of dimension two such
that for every one of them some line meets all other segments, but no line meets all of the
segments. -/
theorem exists_disjoint_segments {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hE : Module.finrank ℝ E = 2) {n : ℕ} (hn : 3 ≤ n) : ∃ a b : Fin n → E,
      (∀ i, a i ≠ b i) ∧
        (Pairwise fun i j => Disjoint (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j))) ∧
          (∀ i, ∃ ℓ, ∀ j ≠ i, ℓ ∈ hyperplaneTransversals (segment ℝ (a j) (b j))) ∧
            ¬∃ ℓ, ∀ i, ℓ ∈ hyperplaneTransversals (segment ℝ (a i) (b i)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let e : (ℝ × ℝ) ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ (by simp [hE])
  obtain ⟨a, b, h1, h2, h3, h4⟩ := exists_disjoint_segments_prod hn
  have hseg : ∀ i, segment ℝ (e (a i)) (e (b i)) = e '' segment ℝ (a i) (b i) := fun i =>
    (image_segment ℝ e.toLinearMap.toAffineMap (a i) (b i)).symm
  refine ⟨e ∘ a, e ∘ b, fun i h => h1 i (e.injective h), fun i j hij => ?_, fun i => ?_, ?_⟩
  · simp only [Function.comp_apply, hseg]
    exact (disjoint_image_iff e.injective).2 (h2 hij)
  · obtain ⟨ℓ, hℓ⟩ := h3 i
    refine ⟨ℓ.map e.toLinearMap.toAffineMap, fun j hj => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hseg]
    exact (map_mem_hyperplaneTransversals_iff e).2 (hℓ j hj)
  · rintro ⟨ℓ, hℓ⟩
    obtain ⟨ℓ', rfl⟩ := exists_map_eq e ℓ
    refine h4 ⟨ℓ', fun i => (map_mem_hyperplaneTransversals_iff e).1 ?_⟩
    rw [← hseg]
    exact hℓ i

end TopComb.LineTransversals
