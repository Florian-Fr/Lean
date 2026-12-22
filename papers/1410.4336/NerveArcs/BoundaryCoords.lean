module

public import NerveArcs.BoundaryFourier
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Global coordinates on the boundary of `N(n, k)`

For a point `x : Fin n → ℝ` of the full simplex we define continuous functions `theta`, `circC`,
`modeC`, `sgnR` and `mobC` by global formulas. On a point supported in an arc of length
`k < n/2` they are computed from a *lift* of `x` to a window `[i, i + k] ⊆ ℤ` (`liftAt`): with
`M` the mean and `p` the label masses of the lift,

* `circC x = e^{2πiM/n}` (`circC_eq`),
* `modeC x j = e^{2πijM/k} · p̂_j` (`modeC_eq`),
* `sgnR x = ∑ p_l (-1)^l` for even `k` and `n` (`sgnR_eq`),
* `mobC x = e^{πiM/n} · ∑ p_l (-1)^l` for even `k` and odd `n` (`mobC_eq`).

These are the coordinates of Remark 3.7 of arXiv:1410.4336.
-/

@[expose] public section

noncomputable section

open Finset Complex Real
open Fin.NatCast Fin.CommRing

namespace NerveArcs.BdMap

open BdLift BdFourier

variable {n k : ℕ} [NeZero n]

theorem n_pos : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

/-- Reduction `ℤ → Fin n`. -/
def wrap (n : ℕ) [NeZero n] (v : ℤ) : Fin n :=
  ⟨(v % n).toNat, by
    have := Int.emod_lt_of_pos v (n_pos (n := n))
    have := Int.emod_nonneg v (n_pos (n := n)).ne'
    omega⟩

theorem wrap_val (v : ℤ) : ((wrap n v).val : ℤ) = v % n := by
  simp only [wrap]
  exact Int.toNat_of_nonneg (Int.emod_nonneg v (n_pos (n := n)).ne')

theorem wrap_val_real (v : ℤ) : ((wrap n v).val : ℝ) = v - n * ((v / n : ℤ) : ℝ) := by
  have h := wrap_val (n := n) v
  have h2 := Int.emod_add_mul_ediv v n
  have : ((wrap n v).val : ℤ) = v - n * (v / n) := by omega
  exact_mod_cast this

theorem wrap_eq_iff {v w : ℤ} : wrap n v = wrap n w ↔ v % n = w % n := by
  rw [Fin.ext_iff, ← wrap_val, ← wrap_val]
  exact_mod_cast Iff.rfl

theorem wrap_add_mul (v b : ℤ) : wrap n (v + n * b) = wrap n v := by
  rw [wrap_eq_iff, Int.add_mul_emod_self_left]

theorem wrap_natCast_add (i : Fin n) (a : ℕ) : wrap n ((i.val : ℤ) + a) = i + (a : Fin n) := by
  apply Fin.ext
  have h := wrap_val (n := n) ((i.val : ℤ) + a)
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  have : (((i.val + a) % n : ℕ) : ℤ) = ((i.val : ℤ) + a) % n := by push_cast; rfl
  omega

theorem eq_of_wrap_eq (hkn : k < n) {i v w : ℤ} (hv : v ∈ win k i) (hw : w ∈ win k i)
    (h : wrap n v = wrap n w) : v = w := by
  rw [wrap_eq_iff] at h
  rw [mem_win] at hv hw
  obtain ⟨q, hq⟩ := (Int.ModEq.dvd (show v ≡ w [ZMOD n] from h) : (n : ℤ) ∣ w - v)
  have hkn' : (k : ℤ) < n := by exact_mod_cast hkn
  have hq1 : q ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hq2 : 0 ≤ q := by
    by_contra hc
    push Not at hc
    nlinarith
  have : q = 0 := le_antisymm hq1 hq2
  subst this
  omega

/-- The difference `w - u` read in `(-n/2, n/2]`. -/
def dlt (n : ℕ) (w u : Fin n) : ℤ :=
  if 2 * (((w.val : ℤ) - u.val) % n) ≤ n then ((w.val : ℤ) - u.val) % n
  else ((w.val : ℤ) - u.val) % n - n

theorem dlt_wrap (h2k : 2 * k < n) {v w : ℤ} (h1 : w - v ≤ k) (h2 : v - w ≤ k) :
    dlt n (wrap n w) (wrap n v) = w - v := by
  have hn := n_pos (n := n)
  have h2k' : 2 * (k : ℤ) < n := by exact_mod_cast h2k
  have hsub : (((wrap n w).val : ℤ) - (wrap n v).val) % n = (w - v) % n := by
    rw [wrap_val, wrap_val, ← Int.sub_emod]
  unfold dlt
  rw [hsub]
  rcases le_or_gt 0 (w - v) with h | h
  · rw [Int.emod_eq_of_lt h (by omega), ite_eq_left (by omega)]
  · have he : (w - v) % n = w - v + n := by
      rw [show (w - v) % n = (w - v + n * 1) % n by rw [Int.add_mul_emod_self_left], mul_one,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [he, ite_eq_right (by omega)]
    ring

/-- The lift of `x` to the window `[i, i + k]`. -/
def liftAt (k : ℕ) (x : Fin n → ℝ) (i : ℤ) : ℤ → ℝ := fun v =>
  if i ≤ v ∧ v ≤ i + k then x (wrap n v) else 0

/-- `x` is supported in the image of the window `[i, i + k]`. -/
def Supp (k : ℕ) (x : Fin n → ℝ) (i : ℤ) : Prop :=
  ∀ u, x u ≠ 0 → ∃ v ∈ win k i, wrap n v = u

theorem inWin_liftAt (x : Fin n → ℝ) (i : ℤ) : InWin k i (liftAt k x i) := by
  intro v hv
  simp only [liftAt] at hv
  split_ifs at hv with h
  · exact h
  · exact absurd rfl hv

theorem liftAt_of_mem {x : Fin n → ℝ} {i v : ℤ} (hv : v ∈ win k i) :
    liftAt k x i v = x (wrap n v) := by
  rw [liftAt, ite_eq_left (mem_win.1 hv)]

theorem liftAt_nonneg {x : Fin n → ℝ} (hx : ∀ u, 0 ≤ x u) (i v : ℤ) : 0 ≤ liftAt k x i v := by
  simp only [liftAt]
  split_ifs
  · exact hx _
  · exact le_rfl

/-- Sums over `Fin n` as sums over a window. -/
theorem sum_eq_sum_win {E : Type*} [AddCommGroup E] [Module ℝ E] (hkn : k < n)
    {x : Fin n → ℝ} {i : ℤ} (hs : Supp k x i) (G : Fin n → E) :
    ∑ u, x u • G u = ∑ v ∈ win k i, liftAt k x i v • G (wrap n v) := by
  classical
  have hinj : Set.InjOn (wrap n) (win k i : Set ℤ) := fun v hv w hw h =>
    eq_of_wrap_eq hkn hv hw h
  calc ∑ u, x u • G u = ∑ u ∈ (win k i).image (wrap n), x u • G u := by
        refine (sum_subset (subset_univ _) fun u _ hu => ?_).symm
        by_contra hne
        have hx : x u ≠ 0 := fun h => hne (by rw [h, zero_smul])
        obtain ⟨v, hv, rfl⟩ := hs u hx
        exact hu (mem_image_of_mem _ hv)
    _ = ∑ v ∈ win k i, x (wrap n v) • G (wrap n v) := sum_image hinj
    _ = _ := sum_congr rfl fun v hv => by rw [liftAt_of_mem hv]

theorem sum_liftAt (hkn : k < n) {x : Fin n → ℝ} {i : ℤ} (hs : Supp k x i)
    (hx1 : ∑ u, x u = 1) : ∑ v ∈ win k i, liftAt k x i v = 1 := by
  have := sum_eq_sum_win hkn hs (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at this
  rw [← this, hx1]

/-- The height of `x` relative to the vertex `u`. -/
def theta (x : Fin n → ℝ) (u : Fin n) : ℝ := ∑ w, x w * dlt n w u

/-- The circle coordinate `e^{2πiM/n}`. -/
def circC (x : Fin n → ℝ) : ℂ :=
  ∑ u, (x u : ℂ) * cexp (2 * π * I * ((u.val : ℝ) + theta x u) / n)

/-- The complex mode `e^{2πijM/k} p̂_j`. -/
def modeC (k : ℕ) (x : Fin n → ℝ) (j : ℕ) : ℂ :=
  ∑ u, (x u : ℂ) * cexp (2 * π * I * j * theta x u / k)

/-- The real mode for even `n`. -/
def sgnR (x : Fin n → ℝ) : ℝ := ∑ u, x u * (-1) ^ u.val

/-- The Möbius coordinate for odd `n`. -/
def mobC (x : Fin n → ℝ) : ℂ :=
  ∑ u, (x u : ℂ) * cexp (π * I * ((u.val : ℝ) + ((u.val : ℝ) + theta x u) / n))

omit [NeZero n] in
theorem continuous_theta (u : Fin n) : Continuous fun x : Fin n → ℝ => theta x u := by
  unfold theta; fun_prop

omit [NeZero n] in
theorem continuous_circC : Continuous (circC : (Fin n → ℝ) → ℂ) := by
  unfold circC
  refine continuous_finsetSum _ fun u _ => ?_
  have := continuous_theta (n := n) u
  fun_prop

omit [NeZero n] in
theorem continuous_modeC (j : ℕ) : Continuous fun x : Fin n → ℝ => modeC k x j := by
  unfold modeC
  refine continuous_finsetSum _ fun u _ => ?_
  have := continuous_theta (n := n) u
  fun_prop

omit [NeZero n] in
theorem continuous_sgnR : Continuous (sgnR : (Fin n → ℝ) → ℝ) := by
  unfold sgnR; fun_prop

omit [NeZero n] in
theorem continuous_mobC : Continuous (mobC : (Fin n → ℝ) → ℂ) := by
  unfold mobC
  refine continuous_finsetSum _ fun u _ => ?_
  have := continuous_theta (n := n) u
  fun_prop

section Lift

variable {x : Fin n → ℝ} {i : ℤ}

/-- On a lift, `theta` is the mean minus the position. -/
theorem theta_wrap (h2k : 2 * k < n) (hs : Supp k x i) (hx1 : ∑ u, x u = 1) {v : ℤ}
    (hv : v ∈ win k i) : theta x (wrap n v) = mean (win k i) (liftAt k x i) - v := by
  have hkn : k < n := by omega
  have := sum_eq_sum_win hkn hs (fun w => ((dlt n w (wrap n v) : ℤ) : ℝ))
  simp only [smul_eq_mul] at this
  rw [theta, this, mean]
  have hsum := sum_liftAt hkn hs hx1
  rw [show (v : ℝ) = ∑ w ∈ win k i, liftAt k x i w * v by rw [← sum_mul, hsum, one_mul],
    ← sum_sub_distrib]
  refine sum_congr rfl fun w hw => ?_
  rw [mem_win] at hv hw
  rw [dlt_wrap h2k (by omega) (by omega)]
  push_cast
  ring

theorem cexp_two_pi_int (a : ℂ) (m : ℤ) : cexp (a + m * (2 * π * I)) = cexp a := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem circC_eq (h2k : 2 * k < n) (hs : Supp k x i) (hx1 : ∑ u, x u = 1) :
    circC x = cexp (2 * π * I * mean (win k i) (liftAt k x i) / n) := by
  have hkn : k < n := by omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have := sum_eq_sum_win hkn hs
    (fun u => cexp (2 * π * I * ((u.val : ℝ) + theta x u) / n))
  simp only [Complex.real_smul] at this
  rw [circC, this]
  have hsum := sum_liftAt hkn hs hx1
  rw [show cexp (2 * π * I * mean (win k i) (liftAt k x i) / n) =
      ∑ v ∈ win k i, (liftAt k x i v : ℂ) * cexp (2 * π * I * mean (win k i) (liftAt k x i) / n)
      by rw [← sum_mul, ← ofReal_sum, hsum, ofReal_one, one_mul]]
  refine sum_congr rfl fun v hv => ?_
  rw [theta_wrap h2k hs hx1 hv, wrap_val_real]
  congr 1
  rw [← cexp_two_pi_int (2 * π * I * mean (win k i) (liftAt k x i) / n) (-(v / n))]
  congr 1
  push_cast
  field_simp
  ring

theorem chr_intCast [NeZero k] (j : ℕ) (v : ℤ) :
    chr k j (v : ZMod k) = cexp (-(2 * π * I * j * v / k)) := by
  rw [chr, show -((v : ZMod k) * (j : ZMod k)) = (((-(v * j)) : ℤ) : ZMod k) by push_cast; ring,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- A sum over a window grouped by residue classes. -/
theorem sum_win_eq_mode [NeZero k] (j : ℕ) :
    ∑ v ∈ win k i, (liftAt k x i v : ℂ) * cexp (-(2 * π * I * j * v / k)) =
      mode (lmass k (win k i) (liftAt k x i)) j := by
  rw [← Finset.sum_fiberwise (win k i) (fun v : ℤ => (v : ZMod k)), mode]
  refine sum_congr rfl fun l _ => ?_
  rw [lmass, ofReal_sum, sum_mul]
  refine sum_congr rfl fun v hv => ?_
  simp only [fib, mem_filter] at hv
  rw [← chr_intCast, hv.2]

theorem modeC_eq [NeZero k] (h2k : 2 * k < n) (hs : Supp k x i) (hx1 : ∑ u, x u = 1) (j : ℕ) :
    modeC k x j = cexp (2 * π * I * j * mean (win k i) (liftAt k x i) / k) *
      mode (lmass k (win k i) (liftAt k x i)) j := by
  have hkn : k < n := by omega
  have := sum_eq_sum_win hkn hs (fun u => cexp (2 * π * I * j * theta x u / k))
  simp only [Complex.real_smul] at this
  rw [modeC, this, ← sum_win_eq_mode, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [theta_wrap h2k hs hx1 hv, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem neg_one_pow_eq_of_even {a b : ℕ} (h : Even ((a : ℤ) - b)) :
    (-1 : ℝ) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := b)]
  obtain ⟨r, hr⟩ := h
  congr 1
  omega

theorem even_sub_of_dvd {m : ℕ} (hm : Even m) (v : ℤ) : Even (v - v % m) := by
  obtain ⟨h, rfl⟩ := hm
  have := Int.emod_add_mul_ediv v ((h + h : ℕ) : ℤ)
  refine ⟨h * (v / ((h + h : ℕ) : ℤ)), ?_⟩
  push_cast at this ⊢
  linarith

theorem zmod_val_cast [NeZero k] (v : ℤ) : (((v : ZMod k).val : ℕ) : ℤ) = v % k :=
  ZMod.val_intCast v

theorem sgnR_eq [NeZero k] (h2k : 2 * k < n) (hk : Even k) (hn : Even n) (hs : Supp k x i) :
    sgnR x = smode (lmass k (win k i) (liftAt k x i)) := by
  have hkn : k < n := by omega
  have := sum_eq_sum_win hkn hs (fun u => ((-1 : ℝ) ^ u.val))
  simp only [smul_eq_mul] at this
  rw [sgnR, this, smode, ← sum_fiber_mul (k := k) (win k i)]
  refine sum_congr rfl fun l _ => ?_
  rw [lmass, sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [fib, mem_filter] at hv
  rw [← hv.2]
  congr 1
  apply neg_one_pow_eq_of_even
  rw [wrap_val, zmod_val_cast]
  have h1 := even_sub_of_dvd hn v
  have h2 := even_sub_of_dvd hk v
  have : v % (n : ℤ) - v % (k : ℤ) = (v - v % k) - (v - v % n) := by ring
  rw [this]
  exact h2.sub h1

theorem cexp_pi_nat (r : ℕ) : cexp (π * I * r) = ((-1 : ℝ) ^ r : ℝ) := by
  rw [mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  push_cast
  ring

theorem cexp_pi_even {a b : ℤ} (h : Even (a - b)) : cexp (π * I * a) = cexp (π * I * b) := by
  obtain ⟨r, hr⟩ := h
  rw [show (a : ℂ) = b + r * 2 by rw [show a = b + r * 2 by omega]; push_cast; ring,
    show (π : ℂ) * I * (b + r * 2) = π * I * b + r * (2 * π * I) by ring, cexp_two_pi_int]

theorem mobC_eq [NeZero k] (h2k : 2 * k < n) (hk : Even k) (hn : Odd n) (hs : Supp k x i)
    (hx1 : ∑ u, x u = 1) :
    mobC x = cexp (π * I * mean (win k i) (liftAt k x i) / n) *
      (smode (lmass k (win k i) (liftAt k x i)) : ℂ) := by
  have hkn : k < n := by omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have := sum_eq_sum_win hkn hs
    (fun u => cexp (π * I * ((u.val : ℝ) + ((u.val : ℝ) + theta x u) / n)))
  simp only [Complex.real_smul] at this
  rw [mobC, this, smode, ofReal_sum, mul_sum,
    ← Finset.sum_fiberwise (win k i) (fun v : ℤ => (v : ZMod k))]
  refine sum_congr rfl fun l _ => ?_
  rw [lmass, ofReal_mul, ofReal_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  simp only [fib, mem_filter] at hv
  have hvw := hv.1
  rw [theta_wrap h2k hs hx1 hvw, wrap_val_real]
  obtain ⟨h, hh⟩ := hn
  set q := v / (n : ℤ)
  set M := mean (win k i) (liftAt k x i)
  have hexp : cexp (π * I * (((v : ℝ) - n * q : ℝ) + (((v : ℝ) - n * q : ℝ) +
      ((M - v : ℝ) : ℂ)) / n)) =
      cexp (π * I * v) * cexp (π * I * M / n) := by
    rw [← Complex.exp_add, ← cexp_two_pi_int _ (q * (h + 1))]
    congr 1
    have : ((n : ℕ) : ℂ) = 2 * h + 1 := by rw [hh]; push_cast; ring
    push_cast
    rw [this] at hn0 ⊢
    field_simp
    ring
  rw [hexp, ← hv.2]
  have hpar : Even (v - ((v : ZMod k).val : ℤ)) := by
    rw [zmod_val_cast]; exact even_sub_of_dvd hk v
  rw [cexp_pi_even hpar, Int.cast_natCast, cexp_pi_nat]
  push_cast
  ring

/-- Lifts to windows shifted by multiples of `n`. -/
theorem liftAt_shift (x : Fin n → ℝ) (i b v : ℤ) :
    liftAt k x (i + n * b) (v + n * b) = liftAt k x i v := by
  simp only [liftAt, wrap_add_mul]
  congr 1
  apply propext
  omega

theorem mean_shift (hkn : k < n) (hs : Supp k x i) (hx1 : ∑ u, x u = 1) (b : ℤ) :
    mean (win k (i + n * b)) (liftAt k x (i + n * b)) =
      mean (win k i) (liftAt k x i) + n * b := by
  have hmap : win k (i + n * b) = (win k i).map (addRightEmbedding (n * b)) := by
    ext v
    simp only [mem_map, mem_win, addRightEmbedding_apply]
    constructor
    · intro hv
      exact ⟨v - n * b, by omega, by ring⟩
    · rintro ⟨w, hw, rfl⟩
      omega
  rw [mean, hmap, sum_map]
  simp only [addRightEmbedding_apply, liftAt_shift]
  rw [mean, show ∑ v ∈ win k i, liftAt k x i v * ((v + n * b : ℤ) : ℝ) =
      ∑ v ∈ win k i, liftAt k x i v * v + (∑ v ∈ win k i, liftAt k x i v) * (n * b) by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    push_cast
    ring, sum_liftAt hkn hs hx1, one_mul]

theorem supp_shift {i : ℤ} (hs : Supp k x i) (b : ℤ) : Supp k x (i + n * b) := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := hs u hu
  refine ⟨v + n * b, ?_, wrap_add_mul v b⟩
  rw [mem_win] at hv ⊢
  omega

/-- The coordinates of `x` are recovered from a lift. -/
theorem eq_sum_liftAt (hkn : k < n) (hs : Supp k x i) (u : Fin n) :
    x u = ∑ v ∈ win k i, liftAt k x i v * (if wrap n v = u then 1 else 0) := by
  have := sum_eq_sum_win hkn hs (fun w => (if w = u then (1 : ℝ) else 0))
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
  rw [this]
  simp only [mul_ite, mul_one, mul_zero]

end Lift

end NerveArcs.BdMap
