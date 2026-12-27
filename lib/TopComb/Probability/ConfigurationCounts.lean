module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import TopComb.Probability.SampleSizeMoments

/-!
# Counting configurations with few conflicts by random samples

A configuration `v` over a finite set `V` has a defining set `B v ⊆ V` and a disjoint conflict set
`L v ⊆ V`. It is active in a sample `S ⊆ V` if `S` contains `B v` and no element of `L v`. If a
sample of any size has few active configurations, then there are few configurations with at most `k`
conflicts. This is the method of Clarkson and Shor. For the vertices of an arrangement of
hyperplanes, `B v` consists of the hyperplanes through `v` and `L v` of the hyperplanes below `v`;
the active vertices are those of level zero in the arrangement of the sample.

## Main results

* `TopComb.FiniteSample.card_mul_le_bernoulliMean`: for a sample with probability `p`, the number of
  the configurations with at most `b` defining elements and at most `k` conflicts, multiplied by
  `p ^ b (1 - p) ^ k`, is at most the expected value of any bound for the active configurations.
* `TopComb.FiniteSample.card_le_of_forall_card_le_choose`: **the Clarkson–Shor bound**. If every
  sample `S` has at most `c C(|S|, m)` active configurations, `m ≤ b`, then there are at most
  `e c C(n, m) (k + 1) ^ (b - m)` configurations with at most `k` conflicts.
* `TopComb.FiniteSample.card_mul_choose_le`: the inequality for the samples of size `r`.
* `TopComb.FiniteSample.le_choose_div_choose`: the lower bound
  `C(n - d - k, r - d) / C(n, r) ≥ e⁻¹ (2 (k + 1)) ^ (-d)` for `r = ⌊n / (k + 1)⌋ ≥ 2 d`.

## References

* K. L. Clarkson, P. W. Shor, *Applications of random sampling in computational geometry, II*,
  Discrete Comput. Geom. 4 (1989), 387–421.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.3.
-/

@[expose] public section

open Finset

namespace TopComb.FiniteSample

variable {α κ : Type*} [DecidableEq α] {V : Finset α} {I : Finset κ} {B L : κ → Finset α}
  {b k m r : ℕ}

/-- **Configurations with few conflicts**, for samples with probability `p`. Every configuration
`v ∈ I` has at most `b` defining elements and at most `k` conflicts, and `F S` bounds the number of
the active configurations of `S`. Then `|I| p ^ b (1 - p) ^ k` is at most the expectation of
`F S`. -/
theorem card_mul_le_bernoulliMean (hBV : ∀ v ∈ I, B v ⊆ V) (hLV : ∀ v ∈ I, L v ⊆ V)
    (hBL : ∀ v ∈ I, Disjoint (B v) (L v)) (hb : ∀ v ∈ I, #(B v) ≤ b) (hk : ∀ v ∈ I, #(L v) ≤ k)
    {F : Finset α → ℝ} (hF : ∀ S ⊆ V, (#{v ∈ I | B v ⊆ S ∧ Disjoint (L v) S} : ℝ) ≤ F S)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    #I * (p ^ b * (1 - p) ^ k) ≤ bernoulliMean p V F := by
  have hp1' := sub_nonneg.2 hp1
  refine le_trans ?_ (bernoulliMean_mono hp hp1 hF)
  rw [bernoulliMean_card_filter, ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun v hv => ?_
  rw [bernoulliProb_subset_and_disjoint (hBV v hv) (hLV v hv) (hBL v hv)]
  exact mul_le_mul (pow_le_pow_of_le_one hp hp1 (hb v hv))
    (pow_le_pow_of_le_one hp1' (by linarith) (hk v hv)) (by positivity) (by positivity)

theorem exp_neg_one_le_one_sub_inv_pow (k : ℕ) :
    Real.exp (-1) ≤ (1 - 1 / ((k : ℝ) + 1)) ^ k := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have h1 : 1 - 1 / ((k : ℝ) + 1) = (1 + 1 / (k : ℝ))⁻¹ := by field_simp; ring
  rw [h1, inv_pow, Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / k) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

/-- **The Clarkson–Shor bound.** Every configuration `v ∈ I` has at most `b` defining elements and
at most `k` conflicts in the set `V` of `n` elements. If every `S ⊆ V` has at most `c C(|S|, m)`
active configurations, where `m ≤ b`, then `|I| ≤ e c C(n, m) (k + 1) ^ (b - m)`. -/
theorem card_le_of_forall_card_le_choose (hBV : ∀ v ∈ I, B v ⊆ V) (hLV : ∀ v ∈ I, L v ⊆ V)
    (hBL : ∀ v ∈ I, Disjoint (B v) (L v)) (hb : ∀ v ∈ I, #(B v) ≤ b) (hk : ∀ v ∈ I, #(L v) ≤ k)
    {c : ℝ} (hm : m ≤ b)
    (hF : ∀ S ⊆ V, (#{v ∈ I | B v ⊆ S ∧ Disjoint (L v) S} : ℝ) ≤ c * (#S).choose m) :
    (#I : ℝ) ≤ Real.exp 1 * c * (#V).choose m * (k + 1) ^ (b - m) := by
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  have h1 := card_mul_le_bernoulliMean hBV hLV hBL hb hk hF (p := 1 / ((k : ℝ) + 1))
    (by positivity) (by rw [div_le_one hk0]; linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [bernoulliMean_const_mul, bernoulliMean_card_choose] at h1
  have h2 := exp_neg_one_le_one_sub_inv_pow k
  have h3 : (#I : ℝ) * ((1 / ((k : ℝ) + 1)) ^ b * Real.exp (-1)) ≤
      c * ((1 / ((k : ℝ) + 1)) ^ m * (#V).choose m) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
      (by positivity)).trans h1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  have h4 : 0 < (1 / ((k : ℝ) + 1)) ^ m := by positivity
  have h5 : (#I : ℝ) * ((1 / ((k : ℝ) + 1)) ^ j * Real.exp (-1)) ≤ c * (#V).choose m := by
    refine le_of_mul_le_mul_left ?_ h4
    calc _ = (#I : ℝ) * ((1 / ((k : ℝ) + 1)) ^ (m + j) * Real.exp (-1)) := by rw [pow_add]; ring
      _ ≤ _ := h3
      _ = _ := by ring
  calc (#I : ℝ) = Real.exp 1 * ((k : ℝ) + 1) ^ j *
        (#I * ((1 / ((k : ℝ) + 1)) ^ j * Real.exp (-1))) := by
        rw [Real.exp_neg, one_div, inv_pow]
        field_simp
    _ ≤ Real.exp 1 * ((k : ℝ) + 1) ^ j * (c * (#V).choose m) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- **Configurations with few conflicts**, for samples of size `r`: if every configuration `v ∈ I`
has `b ≤ r` defining elements and at most `k` conflicts, and every set of `r` elements has at most
`M` active configurations, then `|I| C(n - b - k, r - b) ≤ M C(n, r)`. -/
theorem card_mul_choose_le (hBV : ∀ v ∈ I, B v ⊆ V) (hLV : ∀ v ∈ I, L v ⊆ V)
    (hBL : ∀ v ∈ I, Disjoint (B v) (L v)) (hb : ∀ v ∈ I, #(B v) = b) (hk : ∀ v ∈ I, #(L v) ≤ k)
    (hr : b ≤ r) {M : ℕ}
    (hM : ∀ S ⊆ V, #S = r → #{v ∈ I | B v ⊆ S ∧ Disjoint (L v) S} ≤ M) :
    #I * (#V - b - k).choose (r - b) ≤ M * (#V).choose r := by
  calc #I * (#V - b - k).choose (r - b)
      ≤ ∑ v ∈ I, #{S ∈ V.powersetCard r | B v ⊆ S ∧ Disjoint (L v) S} := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun v hv => ?_
        rw [card_filter_powersetCard_subset_and_disjoint (hBV v hv) (hLV v hv) (hBL v hv)
          ((hb v hv).le.trans hr), hb v hv]
        exact Nat.choose_le_choose _ (Nat.sub_le_sub_left (hk v hv) _)
    _ = ∑ S ∈ V.powersetCard r, #{v ∈ I | B v ⊆ S ∧ Disjoint (L v) S} := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ #(V.powersetCard r) * M := by
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun S hS =>
          hM S (mem_powersetCard.1 hS).1 (mem_powersetCard.1 hS).2
    _ = M * (#V).choose r := by rw [card_powersetCard, mul_comm]

/-! ### The probability that a configuration is active in a sample of fixed size -/

/-- `C(n - d, r - d) C(n, d) = C(n, r) C(r, d)` as a formula for a quotient. -/
private theorem choose_div_choose {n d : ℕ} (hdr : d ≤ r) (hrn : r ≤ n) :
    ((n - d).choose (r - d) : ℝ) / n.choose r = r.choose d / n.choose d := by
  have h1 : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hrn
  have h2 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (hdr.trans hrn)
  rw [div_eq_div_iff h1.ne' h2.ne']
  have h3 := Nat.choose_mul (n := n) hdr
  have h4 : ((n.choose r * r.choose d : ℕ) : ℝ) = (n.choose d * (n - d).choose (r - d) : ℕ) := by
    rw [h3]
  push_cast at h4
  linarith

/-- If `k` of `N` elements are forbidden and `N ≥ (q + 1) k + s - 1`, then a sample of size `s`
avoids them with probability at least `(1 - 1 / (q + 1)) ^ s`. -/
private theorem one_sub_pow_mul_choose_le {N q : ℕ} :
    ∀ s, (q + 1) * k + s ≤ N + 1 → (1 - 1 / ((q : ℝ) + 1)) ^ s * N.choose s ≤ (N - k).choose s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    intro hs
    have hN : (q + 1) * k + s ≤ N := by omega
    have h1 := ih (by omega)
    have hkN : k ≤ N := by nlinarith
    have hsN : s + k ≤ N := by nlinarith
    have h2 : ((N.choose (s + 1) * (s + 1) : ℕ) : ℝ) = (N.choose s * (N - s) : ℕ) := by
      rw [Nat.choose_succ_right_eq]
    have h3 : (((N - k).choose (s + 1) * (s + 1) : ℕ) : ℝ) =
        ((N - k).choose s * (N - k - s) : ℕ) := by
      rw [Nat.choose_succ_right_eq]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h2 h3
    rw [Nat.cast_sub hkN] at h3
    push_cast at h2 h3
    have hs0 : (0 : ℝ) < s + 1 := by positivity
    have hq0 : (0 : ℝ) < q + 1 := by positivity
    have hx : 0 ≤ 1 - 1 / ((q : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hq0]
      linarith [Nat.cast_nonneg (α := ℝ) q]
    have hNr : ((q : ℝ) + 1) * k + s ≤ N := by exact_mod_cast hN
    have h4 : (1 - 1 / ((q : ℝ) + 1)) * (N - s) ≤ N - k - s := by
      have h5 : (k : ℝ) ≤ 1 / ((q : ℝ) + 1) * (N - s) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hq0]
        linarith
      linarith
    refine le_of_mul_le_mul_right ?_ hs0
    rw [h3, mul_assoc, h2, pow_succ]
    have h6 : (0 : ℝ) ≤ N - s := by
      have : ((s + k : ℕ) : ℝ) ≤ N := by exact_mod_cast hsN
      push_cast at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (1 - 1 / ((q : ℝ) + 1)) ^ s * (1 - 1 / ((q : ℝ) + 1)) * (N.choose s * (N - s))
        = ((1 - 1 / ((q : ℝ) + 1)) ^ s * N.choose s) * ((1 - 1 / ((q : ℝ) + 1)) * (N - s)) := by
          ring
      _ ≤ (N - k).choose s * (N - k - s) := mul_le_mul h1 h4 (mul_nonneg hx h6) (by positivity)

/-- **The probability of a configuration with `d` defining elements and `k` conflicts** to be active
in a sample of `r = ⌊n / (k + 1)⌋` of the `n` elements is `C(n - d - k, r - d) / C(n, r)`. It is at
least `e⁻¹ (2 (k + 1)) ^ (-d)` if `d ≥ 1` and `r ≥ 2 d`
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 6.3.2). -/
theorem le_choose_div_choose {n d : ℕ} (hd : 0 < d) (hr : r = n / (k + 1)) (hdr : 2 * d ≤ r) :
    Real.exp (-1) * ((2 * ((k : ℝ) + 1)) ^ d)⁻¹ ≤
      ((n - d - k).choose (r - d) : ℝ) / n.choose r := by
  have hrn' : r * (k + 1) ≤ n := hr ▸ Nat.div_mul_le_self n (k + 1)
  have hrn : r ≤ n := (Nat.le_mul_of_pos_right r (Nat.succ_pos k)).trans hrn'
  have hn : n < (r + 1) * (k + 1) := by
    rw [hr]
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).1 (Nat.lt_succ_self _)
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hdn : 2 * d ≤ n := hdr.trans hrn
  -- the factor for the conflicts
  have h1 := one_sub_pow_mul_choose_le (k := k) (N := n - d) (q := q) (q + 1 - d) (by
    have h : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
    omega)
  have h2 : Real.exp (-1) ≤ (1 - 1 / ((q : ℝ) + 1)) ^ (q + 1 - d) := by
    refine (exp_neg_one_le_one_sub_inv_pow q).trans (pow_le_pow_of_le_one ?_ ?_ (by omega))
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) q]
    · rw [sub_le_self_iff]
      positivity
  -- the factor for the defining elements
  have h3 : n.choose d ≤ (2 * (k + 1)) ^ d * (q + 1).choose d := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos d)
    calc d.factorial * n.choose d = n.descFactorial d := (Nat.descFactorial_eq_factorial_mul_choose
          n d).symm
      _ ≤ n ^ d := Nat.descFactorial_le_pow n d
      _ ≤ (2 * (k + 1) * (q + 1 + 1 - d)) ^ d := by
          refine Nat.pow_le_pow_left (hn.le.trans ?_) d
          rw [mul_comm 2, mul_assoc, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ (2 * (k + 1)) ^ d * (q + 1).descFactorial d := by
          rw [mul_pow]
          exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial (q + 1) d)
      _ = _ := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          ring
  have h3' : (n.choose d : ℝ) ≤ (2 * ((k : ℝ) + 1)) ^ d * (q + 1).choose d := by exact_mod_cast h3
  have h4 : (0 : ℝ) < n.choose (q + 1) := by exact_mod_cast Nat.choose_pos hrn
  have h5 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (by omega)
  calc Real.exp (-1) * ((2 * ((k : ℝ) + 1)) ^ d)⁻¹
      ≤ Real.exp (-1) * ((q + 1).choose d / n.choose d) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [le_div_iff₀ h5, inv_mul_le_iff₀ (by positivity)]
        exact h3'
    _ = Real.exp (-1) * (n - d).choose (q + 1 - d) / n.choose (q + 1) := by
        rw [← choose_div_choose (by omega) hrn, mul_div_assoc]
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right (le_trans ?_ h1) h4.le
        exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)

end TopComb.FiniteSample
