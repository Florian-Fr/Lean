module

public import Mathlib.Tactic.FieldSimp
public import TopComb.GelfandTsetlin.Vertices

/-!
# Nonintegral vertices of Gelfand–Tsetlin polytopes

For every `k ≥ 1` the Gelfand–Tsetlin polytope for `n = 2 k + 1`, `lam = (k ^ k, k - 1, 0 ^ k)` and
`mu = ((k - 1) ^ (k + 1), 1 ^ k)` has a vertex with an entry `k - 1 / k`, a rational number with
denominator `k`. A further diagonal of zeros turns a vertex for `n` into a vertex for `n + 1` with
the same entries. Hence denominators `k` occur for all `n ≥ 2 k + 1`, and the vertices of all
Gelfand–Tsetlin polytopes for integers `lam i` and `mu i` are integral if and only if `n ≤ 4`.

## Main results

* `TopComb.GelfandTsetlin.exists_mem_extremePoints_den_eq`: **the vertices with denominator `k`.**
* `TopComb.GelfandTsetlin.exists_mem_extremePoints_den_eq_of_le`: the same for all `n ≥ 2 k + 1`.
* `TopComb.GelfandTsetlin.exists_nonintegral_vertex`: nonintegral vertices for all `n ≥ 5`.
* `TopComb.GelfandTsetlin.forall_vertices_integral_iff`: **the vertices are integral for all
  integral weights if and only if `n ≤ 4`.**

## References

* J. A. De Loera, T. B. McAllister, *Vertices of Gelfand-Tsetlin polytopes*,
  arXiv:math/0309329.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.GelfandTsetlin

variable {n : ℕ}

/-! ### Arrays as functions of two indices -/

/-- The entry of a triangular array for two indices, with the value zero outside of the array. -/
def entry (x : positions n → ℝ) (i j : ℕ) : ℝ :=
  if h : (i, j) ∈ positions n then x ⟨(i, j), h⟩ else 0

theorem entry_apply (x : positions n → ℝ) (p : positions n) : entry x p.1.1 p.1.2 = x p :=
  dite_eq_left p.2

/-- The row sums in terms of the entries. -/
theorem rowSum_eq_sum_entry (x : positions n → ℝ) {j : ℕ} (hj : j ≤ n) :
    rowSum x j = ∑ i ∈ Icc 1 j, entry x i j := by
  refine sum_bij (fun p _ => p.1.1) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun i hi => ?_)
    fun p hp => ?_
  · have h1 := mem_positions.1 p.2
    have h2 := (mem_filter.1 hp).2
    exact mem_Icc.2 (by omega)
  · exact Subtype.ext (Prod.ext h ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm))
  · have h1 := mem_Icc.1 hi
    exact ⟨⟨(i, j), mem_positions.2 ⟨h1.1, h1.2, hj⟩⟩, by simp, rfl⟩
  · rw [← (mem_filter.1 hp).2, entry_apply]

/-- A triangular array from a function of two indices. -/
def ofFun (n : ℕ) (f : ℕ → ℕ → ℝ) : positions n → ℝ := fun p => f p.1.1 p.1.2

theorem rowSum_ofFun (f : ℕ → ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    rowSum (ofFun n f) j = ∑ i ∈ Icc 1 j, f i j := by
  rw [rowSum_eq_sum_entry _ hj]
  refine sum_congr rfl fun i hi => ?_
  have h1 := mem_Icc.1 hi
  exact dite_eq_left (mem_positions.2 ⟨h1.1, h1.2, hj⟩)

/-- The conditions for membership in a Gelfand–Tsetlin polytope for a function of two indices. -/
theorem ofFun_mem_gtPolytope {lam mu : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
    (h0 : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ f i n)
    (h1 : ∀ i j, 1 ≤ i → i ≤ j → j < n → f i j ≤ f i (j + 1))
    (h2 : ∀ i j, 1 ≤ i → i ≤ j → j < n → f (i + 1) (j + 1) ≤ f i j)
    (h3 : ∀ i, 1 ≤ i → i ≤ n → f i n = lam i)
    (h4 : ∀ j, j ≤ n → ∑ i ∈ Icc 1 j, f i j = ∑ i ∈ Icc 1 j, mu i) :
    ofFun n f ∈ gtPolytope n lam mu := by
  refine mem_gtPolytope_iff.2 ⟨isGTPattern_of_top (fun p q h h' => ?_) (fun p q h h' => ?_)
    fun p hp => ?_, fun p hp => ?_, fun j hj => (rowSum_ofFun f hj).trans (h4 j hj)⟩
  · have hp := mem_positions.1 p.2
    have hq := mem_positions.1 q.2
    simp only [ofFun, h, h']
    exact h1 _ _ hp.1 hp.2.1 (by omega)
  · have hp := mem_positions.1 p.2
    have hq := mem_positions.1 q.2
    simp only [ofFun, h, h']
    exact h2 _ _ hp.1 hp.2.1 (by omega)
  · have h := mem_positions.1 p.2
    simp only [ofFun, hp]
    exact h0 _ h.1 (by omega)
  · have h := mem_positions.1 p.2
    simp only [ofFun, hp]
    exact h3 _ h.1 (by omega)

/-- A criterion for vertices in terms of functions of two indices. -/
theorem ofFun_mem_extremePoints {lam mu : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
    (hf : ofFun n f ∈ gtPolytope n lam mu)
    (h : ∀ w : ℕ → ℕ → ℝ,
      (∀ i j, 1 ≤ i → i ≤ j → j < n → f i j = f i (j + 1) → w i j = w i (j + 1)) →
      (∀ i j, 1 ≤ i → i ≤ j → j < n → f i j = f (i + 1) (j + 1) → w i j = w (i + 1) (j + 1)) →
      (∀ i, 1 ≤ i → i ≤ n → w i n = 0) → (∀ j ≤ n, ∑ i ∈ Icc 1 j, w i j = 0) →
      ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → w i j = 0) :
    ofFun n f ∈ (gtPolytope n lam mu).extremePoints ℝ := by
  refine (mem_extremePoints_iff_forall hf).2 fun v h1 h2 h3 => funext fun p => ?_
  have hent {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
      entry v i j = v ⟨(i, j), mem_positions.2 ⟨hi, hij, hj⟩⟩ :=
    dite_eq_left (mem_positions.2 ⟨hi, hij, hj⟩)
  have hp := mem_positions.1 p.2
  rw [← entry_apply v p, Pi.zero_apply]
  refine h (entry v) (fun i j hi hij hj hfe => ?_) (fun i j hi hij hj hfe => ?_)
    (fun i hi hin => ?_) (fun j hj => ?_) _ _ hp.1 hp.2.1 hp.2.2
  · rw [hent hi hij hj.le, hent hi (by omega) hj]
    exact h1 _ _ (Or.inl ⟨rfl, Or.inl rfl⟩) hfe
  · rw [hent hi hij hj.le, hent (by omega) (by omega) hj]
    exact h1 _ _ (Or.inl ⟨rfl, Or.inr rfl⟩) hfe
  · rw [hent hi hin le_rfl]
    exact h2 _ (Or.inr rfl)
  · rw [← rowSum_eq_sum_entry v hj]
    by_cases hj' : j ∈ Icc 2 (n - 1)
    · exact h3 j hj'
    · refine sum_eq_zero fun q hq => h2 q ?_
      have h4 := mem_positions.1 q.2
      have h5 := (mem_filter.1 hq).2
      rw [mem_Icc] at hj'
      omega

/-! ### The patterns with denominator `k` -/

/-- The weight `(k ^ k, k - 1, 0 ^ k)`. -/
def denLam (k : ℕ) (i : ℕ) : ℤ := if i ≤ k then k else if i = k + 1 then k - 1 else 0

/-- The weight `((k - 1) ^ (k + 1), 1 ^ k)`. -/
def denMu (k : ℕ) (i : ℕ) : ℤ := if i ≤ k + 1 then k - 1 else 1

/-- The entries of the pattern with denominator `k`. The `j`-th row consists of `j - k - 1` entries
`k`, further entries `k - 1 / k`, the entry `|j - (k + 1)| (k - 1) / k` with the index
`min j (k + 1)`, and zeros. -/
def denEntry (k i j : ℕ) : ℝ :=
  if i + k + 1 ≤ j then k
  else if i < min j (k + 1) then k - 1 / k
  else if i = min j (k + 1) then |(j : ℝ) - (k + 1)| * ((k - 1) / k) else 0

section DenEntry

variable {k i j : ℕ}

theorem denEntry_of_add_le (h : i + k + 1 ≤ j) : denEntry k i j = k := ite_eq_left h

theorem denEntry_of_lt (h : j < i + k + 1) (h1 : i < j) (h2 : i ≤ k) :
    denEntry k i j = k - 1 / k := by
  rw [denEntry, ite_eq_right (by omega), ite_eq_left (by omega)]

theorem denEntry_self (h : j ≤ k + 1) :
    denEntry k j j = (k + 1 - j) * ((k - 1) / k) := by
  rw [denEntry, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    abs_of_nonpos (by rw [sub_nonpos]; exact_mod_cast h), neg_sub]

theorem denEntry_succ (h : k + 1 ≤ j) (hj : j ≤ 2 * k + 1) :
    denEntry k (k + 1) j = (j - (k + 1)) * ((k - 1) / k) := by
  rw [denEntry, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    abs_of_nonneg (by rw [sub_nonneg]; exact_mod_cast h)]

theorem denEntry_of_lt_left (h : k + 1 < i) (hj : j ≤ 2 * k + 1) : denEntry k i j = 0 := by
  rw [denEntry, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The row sums of the pattern. -/
theorem sum_denEntry (hk : 1 ≤ k) (hj : j ≤ 2 * k + 1) :
    ∑ i ∈ Icc 1 j, denEntry k i j = ∑ i ∈ Icc 1 j, (denMu k i : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hmu (j : ℕ) : ∑ i ∈ Icc 1 j, (denMu k i : ℝ) =
      (min j (k + 1) : ℕ) * (k - 1) + (j - (k + 1) : ℕ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_Icc_succ_top (by omega), ih, denMu]
      by_cases h : j + 1 ≤ k + 1
      · rw [ite_eq_left h, min_eq_left h, min_eq_left (by omega), Nat.sub_eq_zero_of_le h,
          Nat.sub_eq_zero_of_le (by omega)]
        push_cast
        ring
      · rw [ite_eq_right h, min_eq_right (by omega), min_eq_right (by omega),
          show j + 1 - (k + 1) = (j - (k + 1)) + 1 by omega]
        push_cast
        ring
  rw [hmu, show Icc 1 j = Ioc 0 j from rfl]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have hconst (a b : ℕ) (c : ℝ) (h : ∀ i ∈ Ioc a b, denEntry k i j = c) :
      ∑ i ∈ Ioc a b, denEntry k i j = (b - a : ℕ) * c := by
    rw [sum_congr rfl h, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  rcases le_or_gt j (k + 1) with h | h
  · rw [← sum_Ioc_consecutive _ (Nat.zero_le (j - 1)) (Nat.sub_le j 1),
      hconst 0 (j - 1) (k - 1 / k) (fun i hi => ?_),
      hconst (j - 1) j ((k + 1 - j) * ((k - 1) / k)) (fun i hi => ?_), min_eq_left h,
      Nat.sub_eq_zero_of_le h, show j - (j - 1) = 1 by omega, Nat.sub_zero, Nat.cast_sub hj0]
    · push_cast
      field_simp
      ring
    · have := mem_Ioc.1 hi
      obtain rfl : i = j := by omega
      exact denEntry_self h
    · have := mem_Ioc.1 hi
      exact denEntry_of_lt (by omega) (by omega) (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, j = k + 1 + d := ⟨j - (k + 1), by omega⟩
    rw [← sum_Ioc_consecutive _ (Nat.zero_le (k + 1)) (show k + 1 ≤ k + 1 + d by omega),
      ← sum_Ioc_consecutive _ (Nat.zero_le k) (show k ≤ k + 1 by omega),
      ← sum_Ioc_consecutive _ (Nat.zero_le d) (show d ≤ k by omega),
      hconst 0 d k (fun i hi => ?_), hconst d k (k - 1 / k) (fun i hi => ?_),
      hconst k (k + 1) (d * ((k - 1) / k)) (fun i hi => ?_),
      hconst (k + 1) (k + 1 + d) 0 (fun i hi => ?_), min_eq_right (by omega),
      show k + 1 + d - (k + 1) = d by omega, show k + 1 - k = 1 by omega, Nat.sub_zero,
      Nat.cast_sub (show d ≤ k by omega)]
    · push_cast
      field_simp
      ring
    · have := mem_Ioc.1 hi
      exact denEntry_of_lt_left (by omega) hj
    · have := mem_Ioc.1 hi
      obtain rfl : i = k + 1 := by omega
      rw [denEntry_succ (by omega) hj]
      push_cast
      ring
    · have := mem_Ioc.1 hi
      exact denEntry_of_lt (by omega) (by omega) (by omega)
    · have := mem_Ioc.1 hi
      exact denEntry_of_add_le (by omega)

/-- The pattern belongs to the Gelfand–Tsetlin polytope. -/
theorem ofFun_denEntry_mem (hk : 1 ≤ k) : ofFun (2 * k + 1) (denEntry k) ∈
    gtPolytope (2 * k + 1) (fun i => denLam k i) fun i => denMu k i := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hs : 0 ≤ ((k : ℝ) - 1) / k := div_nonneg (by linarith) hk0.le
  have hc : (k : ℝ) - 1 / k = (k + 1) * ((k - 1) / k) := by
    field_simp
    ring
  have hck : (k : ℝ) - 1 / k ≤ k := by
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have htop (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ 2 * k + 1) :
      denEntry k i (2 * k + 1) = denLam k i := by
    unfold denLam
    rcases lt_trichotomy i (k + 1) with h | h | h
    · rw [denEntry_of_add_le (by omega), ite_eq_left (by omega), Int.cast_natCast]
    · subst h
      rw [denEntry_succ (by omega) le_rfl, ite_eq_right (by omega), ite_eq_left rfl]
      push_cast
      field_simp
      ring
    · rw [denEntry_of_lt_left h le_rfl, ite_eq_right (by omega), ite_eq_right (by omega),
        Int.cast_zero]
  refine ofFun_mem_gtPolytope (fun i hi hin => ?_) (fun i j hi hij hj => ?_)
    (fun i j hi hij hj => ?_) htop fun j hj => sum_denEntry hk hj
  · rw [htop i hi hin]
    unfold denLam
    split_ifs <;> push_cast <;> linarith
  · by_cases h1 : i + k + 1 ≤ j
    · rw [denEntry_of_add_le h1, denEntry_of_add_le (by omega)]
    rcases lt_trichotomy i (k + 1) with h2 | h2 | h2
    · by_cases h3 : i + k + 1 ≤ j + 1
      · rw [denEntry_of_add_le h3, denEntry_of_lt (by omega) (by omega) (by omega)]
        exact hck
      rw [denEntry_of_lt (j := j + 1) (by omega) (by omega) (by omega)]
      rcases hij.eq_or_lt with rfl | h4
      · rw [denEntry_self (by omega), hc]
        refine mul_le_mul_of_nonneg_right ?_ hs
        have : (0 : ℝ) ≤ i := by positivity
        linarith
      · rw [denEntry_of_lt (by omega) h4 (by omega)]
    · subst h2
      rw [denEntry_succ hij (by omega), denEntry_succ (by omega) (by omega)]
      refine mul_le_mul_of_nonneg_right ?_ hs
      push_cast
      linarith
    · rw [denEntry_of_lt_left h2 (by omega), denEntry_of_lt_left h2 (by omega)]
  · by_cases h1 : i + k + 1 ≤ j
    · rw [denEntry_of_add_le h1, denEntry_of_add_le (by omega)]
    rcases lt_trichotomy i (k + 1) with h2 | h2 | h2
    · rcases hij.eq_or_lt with rfl | h4
      · rw [denEntry_self (by omega), denEntry_self (by omega)]
        refine mul_le_mul_of_nonneg_right ?_ hs
        push_cast
        linarith
      rw [denEntry_of_lt (j := j) (by omega) h4 (by omega)]
      by_cases h5 : i = k
      · subst h5
        rw [denEntry_succ (by omega) (by omega), hc]
        refine mul_le_mul_of_nonneg_right ?_ hs
        have : (j : ℝ) + 1 ≤ 2 * i + 1 := by exact_mod_cast hj
        push_cast
        linarith
      · rw [denEntry_of_lt (by omega) (by omega) (by omega)]
    · subst h2
      rw [denEntry_succ hij (by omega), denEntry_of_lt_left (by omega) (by omega)]
      refine mul_nonneg ?_ hs
      rw [sub_nonneg]
      exact_mod_cast hij
    · rw [denEntry_of_lt_left h2 (by omega), denEntry_of_lt_left (by omega) (by omega)]

/-- The pattern is a vertex. -/
theorem ofFun_denEntry_mem_extremePoints (hk : 1 ≤ k) : ofFun (2 * k + 1) (denEntry k) ∈
    (gtPolytope (2 * k + 1) (fun i => denLam k i) fun i => denMu k i).extremePoints ℝ := by
  refine ofFun_mem_extremePoints (ofFun_denEntry_mem hk) fun w hl hr htop hsum => ?_
  -- an entry vanishes if the pattern is constant from the entry to the top row
  have hup (i a : ℕ) (hi : 1 ≤ i) (hia : i ≤ a) (c : ℝ)
      (h : ∀ j, a ≤ j → j ≤ 2 * k + 1 → denEntry k i j = c) (j : ℕ) (haj : a ≤ j)
      (hj : j ≤ 2 * k + 1) : w i j = 0 := by
    obtain ⟨d, hd⟩ : ∃ d, j + d = 2 * k + 1 := ⟨2 * k + 1 - j, by omega⟩
    induction d generalizing j with
    | zero => rw [show j = 2 * k + 1 by omega]; exact htop i hi (by omega)
    | succ d ih =>
      rw [hl i j hi (by omega) (by omega)
        ((h j haj hj).trans (h (j + 1) (by omega) (by omega)).symm)]
      exact ih (j + 1) (by omega) (by omega) (by omega)
  have hK (i j : ℕ) (hi : 1 ≤ i) (h : i + k + 1 ≤ j) (hj : j ≤ 2 * k + 1) : w i j = 0 :=
    hup i (i + k + 1) hi (by omega) k (fun j h _ => denEntry_of_add_le h) j h hj
  have hZ (i j : ℕ) (hi : k + 1 < i) (hij : i ≤ j) (hj : j ≤ 2 * k + 1) : w i j = 0 :=
    hup i i (by omega) le_rfl 0 (fun j _ h => denEntry_of_lt_left hi h) j hij hj
  have hdiag : w (k + 1) (k + 1) = 0 := by
    rw [hr (k + 1) (k + 1) (by omega) le_rfl (by omega) ?_]
    · exact hZ _ _ (by omega) le_rfl (by omega)
    · rw [denEntry_self le_rfl, denEntry_of_lt_left (by omega) (by omega)]
      push_cast
      ring
  -- the entries at the positions with the value `k - 1 / k` agree
  have hC (i j : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (hij : i + 1 ≤ j) (hj : j ≤ i + k) :
      w i j = w i (i + 1) := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      rw [← ih (by omega)]
      refine (hl i j hi (by omega) (by omega) ?_).symm
      rw [denEntry_of_lt (by omega) (by omega) hik, denEntry_of_lt (by omega) (by omega) hik]
  have hC1 (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) : w i (k + 1) = w 1 (k + 1) := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [← ih (by omega), hC i (k + 1) hi (by omega) (by omega) (by omega),
        ← hC i k hi (by omega) (by omega) (by omega)]
      refine (hr i k hi (by omega) (by omega) ?_).symm
      rw [denEntry_of_lt (by omega) (by omega) (by omega),
        denEntry_of_lt (by omega) (by omega) (by omega)]
  have hC2 : w 1 (k + 1) = 0 := by
    have h := hsum (k + 1) (by omega)
    rw [sum_Icc_succ_top (by omega), hdiag, add_zero, sum_congr rfl fun i hi =>
      hC1 i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2, sum_const, Nat.card_Icc, nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast (by omega : k + 1 - 1 ≠ 0))
  have hC3 (i j : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (hij : i < j) (hj : j ≤ 2 * k + 1) :
      w i j = 0 := by
    by_cases h : i + k + 1 ≤ j
    · exact hK i j hi h hj
    · rw [hC i j hi hik hij (by omega), ← hC i (k + 1) hi hik (by omega) (by omega),
        hC1 i hi hik, hC2]
  -- the remaining entry of each row vanishes since the row sum is zero
  intro i j hi hij hj
  by_cases h : i = min j (k + 1)
  · have h1 := hsum j hj
    rwa [sum_eq_single i (fun a ha hai => ?_) fun h => absurd (mem_Icc.2 ⟨hi, hij⟩) h] at h1
    have h2 := mem_Icc.1 ha
    by_cases h3 : a ≤ k
    · exact hC3 a j h2.1 h3 (by omega) hj
    · exact hZ a j (by omega) h2.2 hj
  · by_cases h3 : i ≤ k
    · exact hC3 i j hi h3 (by omega) hj
    · exact hZ i j (by omega) hij hj

end DenEntry

/-- For `k ≥ 1` the number `k - 1 / k` has denominator `k`. -/
theorem den_sub_one_div {k : ℕ} (hk : 1 ≤ k) : ((k : ℚ) - 1 / k).den = k := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h : (k : ℚ) - 1 / k = ((k * k - 1 : ℤ) : ℚ) / ((k : ℤ) : ℚ) := by
    push_cast
    field_simp
  have h1 := Rat.den_div_eq_of_coprime (a := k * k - 1) (b := k) (by omega) (by
    refine Int.isCoprime_iff_gcd_eq_one.1 ⟨-1, k, ?_⟩
    ring)
  rw [h]
  exact_mod_cast h1

/-- **Vertices with denominator `k`** (J. A. De Loera, T. B. McAllister, *Vertices of
Gelfand-Tsetlin polytopes*, arXiv:math/0309329, Theorem 1.7 and Proposition 2.4). For every `k ≥ 1`
the Gelfand–Tsetlin polytope for `n = 2 k + 1`, `lam = (k ^ k, k - 1, 0 ^ k)` and
`mu = ((k - 1) ^ (k + 1), 1 ^ k)` has a vertex with an entry of denominator `k`. -/
theorem exists_mem_extremePoints_den_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ x ∈ (gtPolytope (2 * k + 1) (fun i => if i ≤ k then k else if i = k + 1 then k - 1 else 0)
      fun i => if i ≤ k + 1 then k - 1 else 1).extremePoints ℝ,
      ∃ p, ∃ q : ℚ, x p = q ∧ q.den = k := by
  have h := ofFun_denEntry_mem_extremePoints hk
  simp only [denLam, denMu, Int.cast_ite, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    Int.cast_zero] at h
  refine ⟨_, h, ⟨(1, 2), mem_positions.2 (by simp only; omega)⟩, k - 1 / k, ?_, den_sub_one_div hk⟩
  change denEntry k 1 2 = _
  rw [denEntry_of_lt (by omega) (by omega) hk]
  push_cast
  rfl

/-! ### Larger arrays -/

/-- A diagonal of zeros turns a vertex for `n` into a vertex for `n + 1` with the same entries. -/
theorem exists_mem_extremePoints_succ {lam mu : ℕ → ℝ} {x : positions n → ℝ}
    (hx : x ∈ (gtPolytope n lam mu).extremePoints ℝ) :
    ∃ y ∈ (gtPolytope (n + 1) (fun i => if i ≤ n then lam i else 0)
      fun i => if i = 1 then 0 else mu (i - 1)).extremePoints ℝ, ∀ p, ∃ q, y q = x p := by
  have hent {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
      entry x i j = x ⟨(i, j), mem_positions.2 ⟨hi, hij, hj⟩⟩ :=
    dite_eq_left (mem_positions.2 ⟨hi, hij, hj⟩)
  let f (i j : ℕ) : ℝ := if i < j then entry x i (j - 1) else 0
  have hf1 {i j : ℕ} (h : i ≤ j) : f i (j + 1) = entry x i j := by
    simp only [f]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel]
  have hf0 (i : ℕ) : f i i = 0 := ite_eq_right (lt_irrefl i)
  have hnn {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) : 0 ≤ entry x i j := by
    rw [hent hi hij hj]
    exact hx.1.1.nonneg _
  have hmem : ofFun (n + 1) f ∈ gtPolytope (n + 1) (fun i => if i ≤ n then lam i else 0)
      fun i => if i = 1 then 0 else mu (i - 1) := by
    refine ofFun_mem_gtPolytope (fun i hi hin => ?_) (fun i j hi hij hj => ?_)
      (fun i j hi hij hj => ?_) (fun i hi hin => ?_) fun j hj => ?_
    · rcases hin.eq_or_lt with rfl | h
      · rw [hf0]
      · rw [hf1 (by omega)]
        exact hnn hi (by omega) le_rfl
    · rcases hij.eq_or_lt with rfl | h
      · rw [hf0, hf1 le_rfl]
        exact hnn hi le_rfl (by omega)
      · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        rw [hf1 (by omega), hf1 (by omega), hent hi (by omega) (by omega),
          hent hi (by omega) (by omega)]
        exact hx.1.1.le_left _ _ rfl rfl
    · rcases hij.eq_or_lt with rfl | h
      · rw [hf0, hf0]
      · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        rw [hf1 (by omega), hf1 (by omega), hent hi (by omega) (by omega),
          hent (by omega) (by omega) (by omega)]
        exact hx.1.1.right_le _ _ rfl rfl
    · rcases hin.eq_or_lt with rfl | h
      · rw [hf0, ite_eq_right (by omega)]
      · rw [hf1 (by omega), ite_eq_left (by omega), hent hi (by omega) le_rfl]
        exact hx.1.2.1 _ rfl
    · cases j with
      | zero => simp
      | succ j =>
        rw [sum_Icc_succ_top (by omega), hf0, add_zero, sum_congr rfl fun i hi =>
          hf1 (mem_Icc.1 hi).2, ← rowSum_eq_sum_entry x (by omega), rowSum_eq hx.1 (by omega)]
        have h (j : ℕ) : ∑ i ∈ Icc 1 (j + 1), (if i = 1 then (0 : ℝ) else mu (i - 1)) =
            ∑ i ∈ Icc 1 j, mu i := by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega),
              ite_eq_right (by omega), Nat.add_sub_cancel]
        exact (h j).symm
  refine ⟨_, ofFun_mem_extremePoints hmem fun w hl hr htop hsum => ?_, fun p => ?_⟩
  · -- the diagonal
    have hdiag (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n + 1) : w i i = 0 := by
      obtain ⟨d, hd⟩ : ∃ d, i + d = n + 1 := ⟨n + 1 - i, by omega⟩
      induction d generalizing i with
      | zero => rw [show i = n + 1 by omega]; exact htop _ (by omega) le_rfl
      | succ d ih =>
        rw [hr i i hi le_rfl (by omega) (by rw [hf0, hf0])]
        exact ih _ (by omega) (by omega) (by omega)
    have h0 := (mem_extremePoints_iff_forall hx.1).1 hx (ofFun n fun i j => w i (j + 1))
      (fun p q hpq he => ?_) (fun p hp => ?_) fun j hj => ?_
    · intro i j hi hij hj
      rcases hij.eq_or_lt with rfl | h
      · exact hdiag i hi hj
      · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        exact congrFun h0 ⟨(i, l), mem_positions.2 ⟨hi, by simp only; omega, by simp only; omega⟩⟩
    · have key (p q : positions n) (h : q.1.2 = p.1.2 + 1 ∧ (q.1.1 = p.1.1 ∨ q.1.1 = p.1.1 + 1))
          (he : x p = x q) : w p.1.1 (p.1.2 + 1) = w q.1.1 (q.1.2 + 1) := by
        have hp := mem_positions.1 p.2
        have hq := mem_positions.1 q.2
        rw [← entry_apply x p, ← entry_apply x q] at he
        rcases h.2 with h' | h'
        · rw [h.1, h'] at he ⊢
          exact hl _ _ hp.1 (by omega) (by omega) (by rw [hf1 hp.2.1, hf1 (by omega), he])
        · rw [h.1, h'] at he ⊢
          exact hr _ _ hp.1 (by omega) (by omega) (by rw [hf1 hp.2.1, hf1 (by omega), he])
      rcases hpq with h | h
      · exact key p q h he
      · exact (key q p h he.symm).symm
    · have h1 := mem_positions.1 p.2
      rcases hp with h | h
      · have h2 := hsum 2 (by omega)
        rw [sum_Icc_succ_top (by omega), hdiag 2 (by omega) (by omega), add_zero] at h2
        have h3 : p.1.1 = 1 := by omega
        simpa [ofFun, h, h3] using h2
      · simp only [ofFun, h]
        exact htop _ h1.1 (by omega)
    · have h1 := mem_Icc.1 hj
      have h2 := hsum (j + 1) (by omega)
      rw [sum_Icc_succ_top (by omega), hdiag _ (by omega) (by omega), add_zero] at h2
      rw [rowSum_ofFun _ (by omega), h2]
  · have hp := mem_positions.1 p.2
    refine ⟨⟨(p.1.1, p.1.2 + 1), mem_positions.2 ⟨hp.1, by simp only; omega,
      by simp only; omega⟩⟩, ?_⟩
    exact (hf1 hp.2.1).trans (entry_apply x p)

/-- **Vertices with denominator `k` for all `n ≥ 2 k + 1`** (J. A. De Loera, T. B. McAllister,
*Vertices of Gelfand-Tsetlin polytopes*, arXiv:math/0309329, Section 2). -/
theorem exists_mem_extremePoints_den_eq_of_le {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ∃ lam mu : ℕ → ℤ, ∃ x ∈ (gtPolytope n (fun i => lam i) fun i => mu i).extremePoints ℝ,
      ∃ p, ∃ q : ℚ, x p = q ∧ q.den = k := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨denLam k, denMu k, _, ofFun_denEntry_mem_extremePoints hk,
      ⟨(1, 2), mem_positions.2 (by simp only; omega)⟩, k - 1 / k, ?_, den_sub_one_div hk⟩
    change denEntry k 1 2 = _
    rw [denEntry_of_lt (by omega) (by omega) hk]
    push_cast
    rfl
  | succ n hn ih =>
    obtain ⟨lam, mu, x, hx, p, q, hq, hqk⟩ := ih
    obtain ⟨y, hy, h⟩ := exists_mem_extremePoints_succ hx
    obtain ⟨r, hr⟩ := h p
    refine ⟨fun i => if i ≤ n then lam i else 0, fun i => if i = 1 then 0 else mu (i - 1), y, ?_,
      r, q, hr.trans hq, hqk⟩
    simpa only [Int.cast_ite, Int.cast_zero] using hy

/-- **Nonintegral vertices for `n ≥ 5`** (J. A. De Loera, T. B. McAllister, *Vertices of
Gelfand-Tsetlin polytopes*, arXiv:math/0309329, Theorem 1.7). For every `n ≥ 5` some Gelfand–Tsetlin
polytope for integers `lam i` and `mu i` has a vertex with an entry that is not an integer. -/
theorem exists_nonintegral_vertex (hn : 5 ≤ n) :
    ∃ lam mu : ℕ → ℤ, ∃ x ∈ (gtPolytope n (fun i => lam i) fun i => mu i).extremePoints ℝ,
      ∃ p, ∀ m : ℤ, x p ≠ m := by
  obtain ⟨lam, mu, x, hx, p, q, hq, hqk⟩ :=
    exists_mem_extremePoints_den_eq_of_le (k := 2) (by norm_num) hn
  refine ⟨lam, mu, x, hx, p, fun m hm => ?_⟩
  rw [hq] at hm
  have h : q = m := by exact_mod_cast hm
  rw [h] at hqk
  simp at hqk

/-- **Integrality of the vertices** (J. A. De Loera, T. B. McAllister, *Vertices of Gelfand-Tsetlin
polytopes*, arXiv:math/0309329, Theorem 1.7). The vertices of the Gelfand–Tsetlin polytopes for all
integers `lam i` and `mu i` have integral entries if and only if `n ≤ 4`. -/
theorem forall_vertices_integral_iff :
    (∀ lam mu : ℕ → ℤ, ∀ x ∈ (gtPolytope n (fun i => lam i) fun i => mu i).extremePoints ℝ,
      ∀ p, ∃ m : ℤ, x p = m) ↔ n ≤ 4 := by
  refine ⟨fun h => ?_, fun hn lam mu x hx p => exists_intCast_eq_of_le_four hn hx p⟩
  by_contra hn
  obtain ⟨lam, mu, x, hx, p, hp⟩ := exists_nonintegral_vertex (n := n) (by omega)
  obtain ⟨m, hm⟩ := h lam mu x hx p
  exact hp m hm

end TopComb.GelfandTsetlin
