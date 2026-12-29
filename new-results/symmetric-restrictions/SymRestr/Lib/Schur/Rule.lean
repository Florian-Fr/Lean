module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import SymRestr.Lib.Schur.Alternants
public import SymRestr.Lib.Schur.Patterns

/-!
# Products of alternants with `∏_{i<j} (x_i + x_j)`

Let `s = ∏_{i<j} (x_i + x_j)`, which is the Schur polynomial of the staircase
`ρ = (r - 1, …, 1, 0)`. For a strictly decreasing exponent vector `v`,
`s · a_v = ∑_T a_{v + wt T}`,
where `T` runs over the semistandard tableaux of shape `ρ` with entries in `{1, …, r}` such that for
every `j` the vector `v + wt T'` is strictly decreasing, where `T'` is the part of `T` in the
columns after the first `j`. This is a case of the Littlewood–Richardson rule.

*Proof* (Stembridge). Let `S = ∑_T x^{wt T}` be the sum over all tableaux. It is symmetric by the
Bender–Knuth involutions, so `S · a_v` is the sum of the `a_{v + wt T}` over all `T`. For a tableau
`T` that violates the condition take the largest `j` and then the smallest `k` for which entry `k`
of `v + wt T'` is not larger than entry `k + 1`. The two entries are equal, and the Bender–Knuth
involution for `k` and `k + 1` in the first `j` columns exchanges the entries `k` and `k + 1` of
`v + wt T`. This changes the sign of the alternant, so the sum over these `T` is zero. For `v = ρ`
only the tableau with all entries of row `i` equal to `i` satisfies the condition, so
`S · a_ρ = a_{2ρ} = s · a_ρ` and `S = s`.

* `SymRestr.Schur.schurSum`, `SymRestr.Schur.rename_schurSum`: the polynomial `S` and its symmetry;
* `SymRestr.Schur.schurSum_mul_alternant`: the rule for `S`;
* `SymRestr.Schur.schurSum_eq`: `S = s`;
* `SymRestr.Schur.pairProd_mul_alternant`: the rule for `s`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Equiv

namespace SymRestr.Schur

variable {r : ℕ} {v : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

/-- The sum of the monomials `x^{wt T}` over the tableaux `T` of staircase shape. -/
def schurSum (r : ℕ) : MvPolynomial (Fin r) ℚ := ∑ g ∈ patterns r, mono r (weight r g)

theorem lt_of_reflect_all (h : IsPattern r g) (k i : ℕ) (hi : r < g (k + 1) i) : r < g k i := by
  have := h.le (k + 1) i
  omega

theorem rename_swap_schurSum {k : ℕ} (hk : k + 1 < r) :
    rename (swap (⟨k, by omega⟩ : Fin r) ⟨k + 1, hk⟩) (schurSum r) = schurSum r := by
  rw [schurSum, map_sum]
  refine sum_nbij' (reflect k r) (reflect k r) ?_ ?_ ?_ ?_ ?_ <;> intro g hg <;>
    rw [mem_patterns] at hg
  · exact mem_patterns.2 (isPattern_reflect hg hk (lt_of_reflect_all hg k))
  · exact mem_patterns.2 (isPattern_reflect hg hk (lt_of_reflect_all hg k))
  · exact reflect_reflect hg hk (lt_of_reflect_all hg k)
  · exact reflect_reflect hg hk (lt_of_reflect_all hg k)
  · have h := reflect_swap (v := 0) hg hk (lt_of_reflect_all hg k)
      (by rw [gap_of_le hg 0 k le_rfl]; rfl)
    simp only [Pi.zero_apply, zero_add] at h
    exact rename_swap_mono hk h.1 h.2 fun l h1 h2 => weight_reflect_of_ne h1 h2

/-- The sum over the tableaux is a symmetric polynomial. -/
theorem rename_schurSum (σ : Perm (Fin r)) : rename σ (schurSum r) = schurSum r := by
  rcases r with _ | n
  · rw [Subsingleton.elim σ 1]
    exact rename_id_apply _
  · have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      exact rename_swap_schurSum (k := i) (by omega)
    | one => exact rename_id_apply _
    | mul σ τ _ _ h1 h2 => rw [Perm.coe_mul, ← rename_rename, h2, h1]

/-! ### The rule -/

/-- For every `j`, the vector `v + wt T'` is strictly decreasing, where `T'` is the part of the
tableau in the columns after the first `j`. -/
def Good (r : ℕ) (v : ℕ → ℕ) (g : ℕ → ℕ → ℕ) : Prop := ∀ k j, k + 1 < r → 0 < gap r v g k j

theorem Good.isStrict (h : Good r v g) (hg : IsPattern r g) :
    IsStrict r (v + weight r g) := fun k hk => by
  have h1 := h k 0 hk
  have h2 := weight_cast hg (k := k) (by omega)
  have h3 := weight_cast hg (k := k + 1) hk
  rw [show k + 1 + 1 = k + 2 from rfl] at h3
  rw [gap] at h1
  simp only [Pi.add_apply]
  omega

/-- The pair of the largest `j` and then the smallest `k` that violate the condition. -/
structure IsFirst (r : ℕ) (v : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (p : ℕ × ℕ) : Prop where
  lt : p.1 + 1 < r
  le : gap r v g p.1 p.2 ≤ 0
  pos : ∀ k j, k + 1 < r → p.2 < j → 0 < gap r v g k j
  pos' : ∀ k < p.1, 0 < gap r v g k p.2

theorem exists_isFirst (hg : IsPattern r g) (hv : IsStrict r v) (h : ¬Good r v g) :
    ∃ p, IsFirst r v g p := by
  classical
  let P : ℕ → Prop := fun j => ∃ k, k + 1 < r ∧ gap r v g k j ≤ 0
  have hP : ∀ j, P j → j ≤ r := fun j ⟨k, hk, hj⟩ => by
    by_contra hc
    rw [gap_of_le hg v k (by omega)] at hj
    have := hv k hk
    omega
  obtain ⟨j, hj⟩ : ∃ j, P j := by
    simp only [Good, not_forall, not_lt] at h
    obtain ⟨k, j, hk, hj⟩ := h
    exact ⟨j, k, hk, hj⟩
  have hs := Nat.findGreatest_spec (hP j hj) hj
  refine ⟨(Nat.find hs, Nat.findGreatest P r), (Nat.find_spec hs).1, (Nat.find_spec hs).2,
    fun k j' hk hj' => ?_, fun k hk => ?_⟩
  · by_contra hc
    have h1 : P j' := ⟨k, hk, not_lt.1 hc⟩
    exact Nat.findGreatest_is_greatest hj' (hP j' h1) h1
  · have h1 := Nat.find_min hs hk
    have h2 := (Nat.find_spec hs).1
    by_contra hc
    exact h1 ⟨by dsimp only at hk; omega, not_lt.1 hc⟩

theorem IsFirst.unique {p q : ℕ × ℕ} (hp : IsFirst r v g p) (hq : IsFirst r v g q) : p = q := by
  obtain ⟨k, j⟩ := p
  obtain ⟨k', j'⟩ := q
  have h1 := hp.pos k' j' hq.lt
  have h2 := hq.pos k j hp.lt
  have h3 := hp.le
  have h4 := hq.le
  have h5 := hp.pos' k'
  have h6 := hq.pos' k
  dsimp only at *
  obtain rfl : j = j' := by
    by_contra hc
    rcases Nat.lt_or_gt_of_ne hc with hc | hc
    · have := h1 hc; omega
    · have := h2 hc; omega
  obtain rfl : k = k' := by
    by_contra hc
    rcases Nat.lt_or_gt_of_ne hc with hc | hc
    · have := h6 hc; omega
    · have := h5 hc; omega
  rfl

theorem IsFirst.gap_eq_zero {p : ℕ × ℕ} (hp : IsFirst r v g p) (hg : IsPattern r g) :
    gap r v g p.1 p.2 = 0 ∧ ∀ i, p.2 < g (p.1 + 1) i → p.2 < g p.1 i :=
  Schur.gap_eq_zero hg hp.lt (hp.pos p.1 (p.2 + 1) hp.lt (Nat.lt_succ_self _)) hp.le

theorem IsFirst.reflect {p : ℕ × ℕ} (hp : IsFirst r v g p) (hg : IsPattern r g) :
    IsFirst r v (reflect p.1 p.2 g) p := by
  have h := (hp.gap_eq_zero hg).2
  refine ⟨hp.lt, ?_, fun k j hk hj => ?_, fun k hk => ?_⟩
  · rw [gap_reflect hg hp.lt h v _ le_rfl]
    exact hp.le
  · rw [gap_reflect hg hp.lt h v _ hj.le]
    exact hp.pos k j hk hj
  · rw [gap_reflect hg hp.lt h v _ le_rfl]
    exact hp.pos' k hk

theorem sum_not_good (hv : IsStrict r v) [DecidablePred (Good r v)] :
    ∑ g ∈ patterns r with ¬Good r v g, alternant r (v + weight r g) = 0 := by
  have hf : ∀ g ∈ {g ∈ patterns r | ¬Good r v g}, ∃ p, IsFirst r v g p := fun g hg =>
    exists_isFirst (mem_patterns.1 (mem_filter.1 hg).1) hv (mem_filter.1 hg).2
  choose! p hp using hf
  have hm : ∀ g ∈ {g ∈ patterns r | ¬Good r v g},
      reflect (p g).1 (p g).2 g ∈ {g ∈ patterns r | ¬Good r v g} := fun g hg => by
    have h1 := mem_patterns.1 (mem_filter.1 hg).1
    have h2 := (hp g hg).reflect h1
    refine mem_filter.2 ⟨mem_patterns.2 (isPattern_reflect h1 (hp g hg).lt
      ((hp g hg).gap_eq_zero h1).2), fun h => ?_⟩
    exact (h _ _ h2.lt).not_ge h2.le
  have hs : ∀ g ∈ {g ∈ patterns r | ¬Good r v g}, alternant r (v + weight r g) +
      alternant r (v + weight r (reflect (p g).1 (p g).2 g)) = 0 := fun g hg => by
    have h1 := mem_patterns.1 (mem_filter.1 hg).1
    have h2 := (hp g hg).gap_eq_zero h1
    have h3 := reflect_swap h1 (hp g hg).lt h2.2 h2.1
    rw [alternant_swap (w := v + weight r (reflect (p g).1 (p g).2 g)) (v := v + weight r g)
      (hp g hg).lt h3.1 h3.2 fun l h4 h5 => congrArg (v l + ·) (weight_reflect_of_ne h4 h5),
      add_neg_cancel]
  refine sum_involution (fun g _ => reflect (p g).1 (p g).2 g) hs (fun g hg h0 he => h0 ?_) hm
    fun g hg => ?_
  · have h1 := hs g hg
    rw [he] at h1
    exact add_self_eq_zero.1 h1
  · have h1 := mem_patterns.1 (mem_filter.1 hg).1
    have h2 := (hp _ (hm g hg)).unique ((hp g hg).reflect h1)
    rw [h2]
    exact reflect_reflect h1 (hp g hg).lt ((hp g hg).gap_eq_zero h1).2

/-- **The rule for the sum over the tableaux.** For strictly decreasing `v`, the product `S · a_v`
is the sum of the `a_{v + wt T}` over the tableaux `T` that satisfy the condition `Good`. -/
theorem schurSum_mul_alternant (hv : IsStrict r v) [DecidablePred (Good r v)] :
    schurSum r * alternant r v =
      ∑ g ∈ patterns r with Good r v g, alternant r (v + weight r g) := by
  have h : schurSum r * alternant r v = ∑ g ∈ patterns r, alternant r (v + weight r g) := by
    rw [mul_alternant rename_schurSum]
    simp only [alternant, schurSum, sum_mul, map_sum, smul_sum]
    rw [sum_comm]
    simp only [mono_add, mul_comm]
  rw [h, ← sum_filter_add_sum_filter_not _ (Good r v), sum_not_good hv, add_zero]

/-! ### Tableaux whose columns are smallest or largest possible -/

/-- The tableau whose columns of height `h ≤ u` have the entries `r - h + 1, …, r`, and whose
columns of height `h > u` have the entries `1, …, h`. -/
def splitPattern (r u k i : ℕ) : ℕ :=
  if k ≤ r ∧ i < k then (u + k - i - r) + (r - 1 - max i u) else 0

theorem isPattern_split {u : ℕ} (hu : u < r) : IsPattern r (splitPattern r u) := by
  refine ⟨fun i => ?_, fun k i hk => ?_, fun k i hk => ?_, fun k i hk => ?_, fun k i hk => ?_⟩ <;>
    simp only [splitPattern] <;> split_ifs <;> omega

theorem colCount_split {u : ℕ} (hu : u < r) {k : ℕ} (hk : k ≤ r) (j : ℕ) :
    colCount r (splitPattern r u) k j =
      if r - 1 - u ≤ j then k - 1 - j else min k (r - 1 - j) := by
  have h (n : ℕ) (hn : ∀ i, (i < r ∧ j < splitPattern r u k i) ↔ i < n) :
      colCount r (splitPattern r u) k j = n := by
    rw [colCount, show {i ∈ range r | j < splitPattern r u k i} = range n by
      ext i
      simpa using hn i, card_range]
  refine h _ fun i => ?_
  simp only [splitPattern]
  split_ifs <;> omega

theorem weight_split {u : ℕ} (hu : u < r) {k : ℕ} (hk : k < r) :
    weight r (splitPattern r u) k = (u + k + 1 - r) + (r - 1 - max k u) := by
  have h : tailSum r (splitPattern r u) (k + 1) 0 = tailSum r (splitPattern r u) k 0 +
      ((u + k + 1 - r) + (r - 1 - max k u)) := by
    have h1 : ∑ i ∈ range r, (if i < u + k + 1 - r then 1 else 0) = u + k + 1 - r := by
      rw [← card_filter, show {i ∈ range r | i < u + k + 1 - r} = range (u + k + 1 - r) by
        ext i
        simp only [mem_filter, mem_range]
        omega, card_range]
    have h2 : ∑ i ∈ range r, (if k = i then r - 1 - max k u else 0) = r - 1 - max k u := by
      rw [sum_ite_eq, ite_eq_left (mem_range.2 hk)]
    refine Eq.trans ?_ (congrArg _ (congrArg₂ (· + ·) h1 h2))
    rw [tailSum, tailSum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [splitPattern]
    split_ifs <;> omega
  rw [weight, h, Nat.add_sub_cancel_left]

/-- The tableaux `splitPattern` satisfy the condition if the differences of `v` are at least `2`,
and for `u = 0` they always do. -/
theorem good_split {u : ℕ} (hu : u < r) (hv : IsStrict r v)
    (h : u = 0 ∨ ∀ k, k + 1 < r → v (k + 1) + 2 ≤ v k) : Good r v (splitPattern r u) := by
  intro k j hk
  have hg := isPattern_split hu
  have hv' := hv k hk
  have key : ∀ n, (v k : ℤ) - v (k + 1) - (if u ≠ 0 ∧ r - n ≤ k then 1 else 0) ≤
      gap r v (splitPattern r u) k (r - n) := by
    intro n
    induction n with
    | zero =>
      rw [gap_of_le hg v k (by omega)]
      split_ifs <;> omega
    | succ n ih =>
      rcases Nat.lt_or_ge n r with hn | hn
      · rw [gap_eq, colCount_split hu (by omega), colCount_split hu (by omega),
          colCount_split hu (by omega), show r - (n + 1) + 1 = r - n by omega]
        split_ifs at ih ⊢ <;> omega
      · rwa [show r - (n + 1) = r - n by omega]
  rcases Nat.lt_or_ge j r with hj | hj
  · have := key (r - j)
    rw [show r - (r - j) = j by omega] at this
    split_ifs at this with h'
    · have := h.resolve_left h'.1 k hk
      omega
    · omega
  · rw [gap_of_le hg v k hj]
    omega

/-! ### The product -/

/-- For `v = (r - 1, …, 1, 0)` only one tableau satisfies the condition. -/
theorem eq_split_of_good (hg : IsPattern r g) (h : Good r (staircase r) g) (hr : 0 < r) :
    g = splitPattern r 0 := by
  have hrow : ∀ i, i + 1 < r → g (i + 1) i = r - 1 - i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro hi
    have hle := hg.le_top (k := i + 1) (by omega) i
    refine le_antisymm hle ?_
    by_contra hc
    have hrows : ∀ l < i, ∀ k, i ≤ k → k ≤ r → g k l = r - 1 - l := by
      intro l hl k hk1 hk2
      refine le_antisymm (hg.le_top hk2 l) ?_
      rw [← ih l hl (by omega)]
      exact hg.mono (by omega) hk2 l
    -- the sums for `j = r - 2 - i`
    have hsum : ∀ k, i ≤ k → k ≤ r → tailSum r g k (r - 2 - i) =
        tailSum r g i (r - 2 - i) + (g k i - (r - 2 - i)) := by
      intro k hk1 hk2
      have h1 : ∑ l ∈ range r, (if i = l then g k i - (r - 2 - i) else 0) =
          g k i - (r - 2 - i) := by
        rw [sum_ite_eq, ite_eq_left (mem_range.2 (by omega))]
      rw [← h1, tailSum, tailSum, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      rcases lt_trichotomy l i with hl | rfl | hl
      · rw [hrows l hl k hk1 hk2, hrows l hl i le_rfl (by omega), ite_eq_right (by omega), add_zero]
      · rw [ite_eq_left rfl, hg.zero l l le_rfl]
        omega
      · have := hg.le_top hk2 l
        rw [ite_eq_right (by omega), hg.zero i l (by omega)]
        omega
    have hconc : ∀ n, i + 1 + n ≤ r → tailSum r g (i + 1 + n) (r - 2 - i) ≤
        tailSum r g i (r - 2 - i) ∧ (0 < n → tailSum r g (i + 1 + n) (r - 2 - i) ≤
          tailSum r g (i + n) (r - 2 - i)) := by
      intro n
      induction n with
      | zero =>
        intro _
        have := hsum (i + 1) (by omega) (by omega)
        exact ⟨by rw [add_zero]; omega, fun h => absurd h (lt_irrefl 0)⟩
      | succ n ihn =>
        intro hn
        have h1 := h (i + n) (r - 2 - i) (by omega)
        obtain ⟨h2, h3⟩ := ihn (by omega)
        have h4 : tailSum r g (i + n + 1) (r - 2 - i) ≤ tailSum r g (i + n) (r - 2 - i) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn0
          · exact h2
          · rw [show i + n + 1 = i + 1 + n by omega]
            exact h3 hn0
        rw [gap] at h1
        simp only [staircase] at h1
        rw [show i + 1 + n = i + n + 1 by omega] at h2
        rw [show i + 1 + (n + 1) = i + n + 2 by omega, show i + (n + 1) = i + n + 1 by omega]
        omega
    have h1 := (hconc (r - (i + 1)) (by omega)).1
    rw [show i + 1 + (r - (i + 1)) = r by omega, hsum r (by omega) le_rfl, hg.top] at h1
    omega
  ext k i
  simp only [splitPattern]
  split_ifs with hk
  · have h1 := hg.le_top hk.1 i
    rcases Nat.lt_or_ge (i + 1) r with hi | hi
    · have h2 : g (i + 1) i ≤ g k i := hg.mono hk.2 hk.1 i
      rw [hrow i hi] at h2
      omega
    · omega
  · rcases le_or_gt k r with hk' | hk'
    · exact hg.zero k i (by omega)
    · exact hg.out k i hk'

/-- The sum over the tableaux of staircase shape is `∏_{i<j} (x_i + x_j)`. -/
theorem schurSum_eq (r : ℕ) : schurSum r = pairProd r := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h1 : patterns 0 = {fun _ _ => 0} := by
      ext g
      rw [mem_patterns, mem_singleton]
      constructor
      · intro h
        ext k i
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact h.zero 0 i (Nat.zero_le _)
        · exact h.out k i hk
      · rintro rfl
        exact ⟨fun _ => by simp, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => le_rfl,
          fun _ _ _ => le_rfl⟩
    simp [schurSum, h1, mono, pairProd]
  · refine mul_right_cancel₀ alternant_staircase_ne_zero ?_
    rw [schurSum_mul_alternant (isStrict_staircase r), ← alternant_two_mul_staircase,
      show {g ∈ patterns r | Good r (staircase r) g} = {splitPattern r 0} by
        ext g
        rw [mem_filter, mem_patterns, mem_singleton]
        constructor
        · exact fun h => eq_split_of_good h.1 h.2 hr
        · rintro rfl
          exact ⟨isPattern_split hr, good_split hr (isStrict_staircase r) (Or.inl rfl)⟩,
      sum_singleton]
    refine alternant_congr fun i hi => ?_
    rw [Pi.add_apply, weight_split hr hi, staircase]
    omega

/-- **The rule for `s = ∏_{i<j} (x_i + x_j)`.** For strictly decreasing `v`, the product `s · a_v`
is the sum of the `a_{v + wt T}` over the tableaux `T` of staircase shape for which every vector
`v + wt T'` is strictly decreasing, where `T'` is the part of `T` in the columns after the first
`j`. -/
theorem pairProd_mul_alternant (hv : IsStrict r v) [DecidablePred (Good r v)] :
    pairProd r * alternant r v =
      ∑ g ∈ patterns r with Good r v g, alternant r (v + weight r g) := by
  rw [← schurSum_eq, schurSum_mul_alternant hv]

end SymRestr.Schur
