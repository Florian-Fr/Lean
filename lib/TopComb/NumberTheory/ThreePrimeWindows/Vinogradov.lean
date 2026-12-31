module

public import TopComb.NumberTheory.ThreePrimeWindows.EPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Geometric sums and Vinogradov's lemma

* `distZ x = ‖x‖`, the distance to the nearest integer, and `minInv X x = min(X, 1/x)` (with
  the value `X` at `x = 0`);
* `norm_geom_le`: `|Σ_{i < k} e(-(s + iθ))| ≤ min(k, 1/(2‖θ‖))`;
* `sum_le_of_spacing`: if `|φ - b/r| ≤ 1/r²` with `(b, r) = 1`, the `r` points `t + iφ`
  (`0 ≤ i < r`) are spaced like the fractions `a/r`: at most three of them lie in any band
  `‖x‖ ∈ [n/(2r), (n+1)/(2r))` on one side of `0`, so `Σ_i f(i) ≤ 6 Y + 6 r (1 + log r)` for
  any `f` bounded by `Y` and by `1/(2‖t + iφ‖)` away from `0`;
* `vinogradov_sum_le` (**Vinogradov's lemma**): if `|θ - b/r| ≤ 1/r²` with `(b, r) = 1`, then
  `Σ_{e ≤ E} min(X/e, 1/(2‖eθ‖)) ≤ 24 (X/r + E + r)(1 + log(E + r))`.

## References

* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, AMS 2004, Lemma 13.7 (the sum
  `Σ min(X/n, 1/‖nθ‖)`).
* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017 (Type I sums on minor arcs).
-/

@[expose] public section

open Finset Real

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- The distance `‖x‖` from `x` to the nearest integer. -/
noncomputable def distZ (x : ℝ) : ℝ := |x - round x|

/-- `min(X, 1/x)`, with the value `X` at `x = 0`. -/
noncomputable def minInv (X x : ℝ) : ℝ := if x = 0 then X else min X (1 / x)

theorem distZ_nonneg (x : ℝ) : 0 ≤ distZ x := abs_nonneg _

theorem distZ_le_half (x : ℝ) : distZ x ≤ 1 / 2 := abs_sub_round x

theorem distZ_le_abs_sub (x : ℝ) (n : ℤ) : distZ x ≤ |x - n| := round_le x n

theorem distZ_le_add (x y : ℝ) : distZ x ≤ distZ y + |x - y| := by
  calc distZ x ≤ |x - round y| := distZ_le_abs_sub x (round y)
    _ = |(x - y) + (y - round y)| := by ring_nf
    _ ≤ |x - y| + |y - round y| := abs_add_le _ _
    _ = distZ y + |x - y| := by rw [distZ]; ring

theorem distZ_eq_zero_iff (x : ℝ) : distZ x = 0 ↔ ∃ n : ℤ, x = n := by
  constructor
  · intro h
    exact ⟨round x, by rw [distZ, abs_eq_zero, sub_eq_zero] at h; exact h⟩
  · rintro ⟨n, rfl⟩
    rw [distZ, round_intCast, sub_self, abs_zero]

theorem minInv_le_left {X x : ℝ} : minInv X x ≤ X := by
  unfold minInv; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem minInv_le_inv {X x : ℝ} (hx : 0 < x) : minInv X x ≤ 1 / x := by
  rw [minInv, ite_eq_right hx.ne']; exact min_le_right _ _

theorem minInv_nonneg {X x : ℝ} (hX : 0 ≤ X) (hx : 0 ≤ x) : 0 ≤ minInv X x := by
  unfold minInv; split_ifs
  · exact hX
  · exact le_min hX (by positivity)

theorem minInv_mono {X X' x : ℝ} (h : X ≤ X') : minInv X x ≤ minInv X' x := by
  unfold minInv; split_ifs
  · exact h
  · exact min_le_min_right _ h

/-- `|sin(π x)| ≥ 2 ‖x‖`. -/
theorem two_mul_distZ_le_abs_sin (x : ℝ) : 2 * distZ x ≤ |Real.sin (π * x)| := by
  set y := x - round x
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have hx : π * x = π * y + (round x : ℤ) * π := by simp only [y]; ring
  rw [hx, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have hs : Real.sin (π * |y|) ≤ |Real.sin (π * y)| := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg]; exact neg_le_abs _
  have h1 := Real.mul_le_sin (x := π * |y|) (by positivity) (by nlinarith [Real.pi_pos])
  have : 2 / π * (π * |y|) = 2 * |y| := by field_simp
  rw [distZ]
  linarith

/-- `|Σ_{i < k} e(-(s + iθ))| ≤ min(k, 1/(2‖θ‖))`. -/
theorem norm_geom_le (s θ : ℝ) (k : ℕ) :
    ‖∑ i ∈ range k, ePhase (-(s + i * θ))‖ ≤ minInv k (2 * distZ θ) := by
  have htri : ‖∑ i ∈ range k, ePhase (-(s + i * θ))‖ ≤ k := by
    refine (norm_sum_le _ _).trans ?_
    simp
  by_cases h0 : distZ θ = 0
  · rw [minInv, h0, mul_zero, ite_eq_left rfl]; exact htri
  have hpos : 0 < distZ θ := lt_of_le_of_ne (distZ_nonneg θ) (Ne.symm h0)
  rw [minInv, ite_eq_right (by positivity)]
  refine le_min htri ?_
  set z := ePhase (-θ)
  have hz1 : z ≠ 1 := by
    intro h
    rw [ePhase_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    exact h0 ((distZ_eq_zero_iff θ).2 ⟨-n, by push_cast; linarith⟩)
  have hsum : ∑ i ∈ range k, ePhase (-(s + i * θ)) = ePhase (-s) * ∑ i ∈ range k, z ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ePhase_mul_natCast, ← ePhase_add]
    congr 1; ring
  -- `|z - 1| = 2 |sin(π θ)| ≥ 4 ‖θ‖`
  have hz : 4 * distZ θ ≤ ‖z - 1‖ := by
    have e : z = Complex.exp (Complex.I * ((-(2 * π * θ) : ℝ) : ℂ)) := by
      simp only [z, ePhase]; congr 1; push_cast; ring
    rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_two, show -(2 * π * θ) / 2 = -(π * θ) by ring, Real.sin_neg, abs_neg]
    linarith [two_mul_distZ_le_abs_sin θ]
  have hz0 : 0 < ‖z - 1‖ := by linarith
  rw [hsum, norm_mul, norm_ePhase, one_mul, geom_sum_eq hz1, norm_div]
  have hzk : ‖z ^ k - 1‖ ≤ 2 := by
    calc ‖z ^ k - 1‖ ≤ ‖z ^ k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ePhase, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ hz0 (by positivity)]
  nlinarith

/-- `Σ_{n ≤ r} G(n) ≤ Y + r (1 + log r)` for `G(0) = Y`, `G(n) = r/n`. -/
theorem sum_range_band_le (r : ℕ) (Y : ℝ) :
    ∑ n ∈ range (r + 1), (if n = 0 then Y else (r : ℝ) / n) ≤ Y + r * (1 + Real.log r) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have h := harmonic_le_one_add_log r
  have hh : ∑ i ∈ range r, (r : ℝ) / ((i + 1 : ℕ) : ℝ) = r * (harmonic r : ℝ) := by
    simp only [harmonic]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]
  have h' : (harmonic r : ℝ) ≤ 1 + Real.log r := by exact_mod_cast h
  rw [hh]
  nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

/-- **Spacing.** If `|φ - b/r| ≤ 1/r²` with `(b, r) = 1`, and `f(i) ≤ Y` for `i < r`, with
`f(i) ≤ 1/(2‖t + iφ‖)` whenever `‖t + iφ‖ ≥ 1/(2r)`, then `Σ_{i<r} f(i) ≤ 6Y + 6r(1 + log r)`. -/
theorem sum_le_of_spacing {r : ℕ} (hr : 0 < r) {b : ℤ} (hb : IsCoprime b (r : ℤ)) {φ : ℝ}
    (hφ : |φ - b / r| ≤ 1 / (r : ℝ) ^ 2) (t : ℝ) (f : ℕ → ℝ) {Y : ℝ} (hY : 0 ≤ Y)
    (hf : ∀ i < r, f i ≤ Y)
    (hfar : ∀ i < r, 1 / (2 * r) ≤ distZ (t + i * φ) → f i ≤ 1 / (2 * distZ (t + i * φ))) :
    ∑ i ∈ range r, f i ≤ 6 * Y + 6 * r * (1 + Real.log r) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set y : ℕ → ℝ := fun i => t + i * φ - round (t + i * φ)
  have hy : ∀ i, |y i| = distZ (t + i * φ) := fun i => rfl
  set key : ℕ → ℕ × Bool := fun i => (⌊2 * r * |y i|⌋₊, decide (0 ≤ y i))
  set G : ℕ × Bool → ℝ := fun k => if k.1 = 0 then Y else (r : ℝ) / k.1
  have hG0 : ∀ k, 0 ≤ G k := fun k => by simp only [G]; split_ifs <;> positivity
  have hmaps : ∀ i ∈ range r, key i ∈ range (r + 1) ×ˢ (univ : Finset Bool) := by
    intro i _
    simp only [key, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    have h1 : 2 * r * |y i| ≤ r := by
      have := distZ_le_half (t + i * φ); rw [← hy] at this; nlinarith
    have := Nat.floor_le_floor h1
    rw [Nat.floor_natCast] at this
    omega
  have hfG : ∀ i ∈ range r, f i ≤ G (key i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    simp only [G, key]
    split_ifs with hn
    · exact hf i hi'
    · have hn1 : (1 : ℝ) ≤ ⌊2 * r * |y i|⌋₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      have hle : (⌊2 * r * |y i|⌋₊ : ℝ) ≤ 2 * r * |y i| := Nat.floor_le (by positivity)
      have hyi : 0 < |y i| := by nlinarith
      have hfar' := hfar i hi' (by
        rw [← hy, div_le_iff₀ (by positivity)]; nlinarith)
      rw [← hy] at hfar'
      refine hfar'.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  -- each fibre has at most three points
  have hfib : ∀ k, ((range r).filter (key · = k)).card ≤ 3 := by
    intro k
    rcases ((range r).filter (key · = k)).eq_empty_or_nonempty with he | ⟨i₀, hi₀⟩
    · rw [he]; simp
    set T₃ : Finset ℤ := ({-1, 0, 1} : Finset ℤ).image (· % (r : ℤ))
    have hT₃ : T₃.card ≤ 3 := Finset.card_image_le.trans (by decide)
    refine le_trans ?_ hT₃
    have hi₀' := Finset.mem_filter.1 hi₀
    apply Finset.card_le_card_of_injOn (fun i : ℕ => (((i : ℤ) - i₀) * b) % r)
    · intro i hi
      have hi' := Finset.mem_filter.1 hi
      have hik : key i = key i₀ := hi'.2.trans hi₀'.2.symm
      simp only [key, Prod.mk.injEq] at hik
      -- `|y i - y i₀| < 1/(2r)`
      have hclose : |y i - y i₀| < 1 / (2 * r) := by
        have f1 := (Nat.floor_eq_iff (by positivity : 0 ≤ 2 * r * |y i|)).1 hik.1
        have f2 := (Nat.floor_eq_iff (by positivity : 0 ≤ 2 * r * |y i₀|)).1 rfl
        have hs : (0 ≤ y i ↔ 0 ≤ y i₀) := by simpa using hik.2
        have habs : |y i - y i₀| = abs (|y i| - |y i₀|) := by
          rcases le_total 0 (y i₀) with h | h
          · have h' := hs.2 h
            rw [abs_of_nonneg h, abs_of_nonneg h']
          · rcases lt_or_eq_of_le h with h | h
            · have h' : y i < 0 := by
                by_contra hc; exact absurd (hs.1 (not_lt.1 hc)) (not_le.2 h)
              rw [abs_of_neg h, abs_of_neg h', ← abs_neg]; ring_nf
            · have h' := hs.2 h.symm.le
              rw [abs_of_nonneg h.symm.le, abs_of_nonneg h']
        rw [habs, abs_sub_lt_iff, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
        constructor <;> nlinarith
      set n' : ℤ := round (t + i * φ) - round (t + i₀ * φ)
      set K : ℤ := ((i : ℤ) - i₀) * b - n' * r
      have hK : |(K : ℝ)| < 3 / 2 := by
        have e : (K : ℝ) = r * (y i - y i₀) - r * ((i : ℝ) - i₀) * (φ - b / r) := by
          simp only [K, n', y]; push_cast; field_simp; ring
        have hd : |((i : ℝ) - i₀)| ≤ r := by
          have h1 : (i : ℝ) < r := by exact_mod_cast Finset.mem_range.1 hi'.1
          have h2 : (i₀ : ℝ) < r := by exact_mod_cast Finset.mem_range.1 hi₀'.1
          rw [abs_le]; constructor <;>
            linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i), (Nat.cast_nonneg i₀ : (0 : ℝ) ≤ i₀)]
        rw [e]
        calc |r * (y i - y i₀) - r * ((i : ℝ) - i₀) * (φ - b / r)|
            ≤ |r * (y i - y i₀)| + |r * ((i : ℝ) - i₀) * (φ - b / r)| := abs_sub _ _
          _ = r * |y i - y i₀| + r * |((i : ℝ) - i₀)| * |φ - b / r| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr']
          _ < r * (1 / (2 * r)) + r * r * (1 / (r : ℝ) ^ 2) := by
              have : r * |((i : ℝ) - i₀)| * |φ - b / r| ≤ r * r * (1 / (r : ℝ) ^ 2) := by
                gcongr
              have : r * |y i - y i₀| < r * (1 / (2 * r)) := mul_lt_mul_of_pos_left hclose hr'
              linarith
          _ = 3 / 2 := by field_simp; ring
      have hK' : K = -1 ∨ K = 0 ∨ K = 1 := by
        have : |K| ≤ 1 := by
          have : |K| < 2 := by
            have h' : ((|K| : ℤ) : ℝ) < 2 := by rw [Int.cast_abs]; linarith
            exact_mod_cast h'
          omega
        rw [abs_le] at this; omega
      have hmod : (((i : ℤ) - i₀) * b) % r = K % r := by
        have : ((i : ℤ) - i₀) * b = K + n' * r := by simp only [K]; ring
        rw [this, Int.add_mul_emod_self_right]
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, T₃]
      refine ⟨K, ?_, hmod.symm⟩
      rcases hK' with h | h | h <;> simp [h]
    · intro i hi i' hi' h
      simp only at h
      have hr0 : (r : ℤ) ∣ ((i' : ℤ) - i) * b := by
        have := Int.ModEq.dvd h
        have e : ((i' : ℤ) - i₀) * b - ((i : ℤ) - i₀) * b = ((i' : ℤ) - i) * b := by ring
        rwa [e] at this
      have hdvd : (r : ℤ) ∣ (i' : ℤ) - i := (IsCoprime.symm hb).dvd_of_dvd_mul_right hr0
      have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      have h2 := Finset.mem_range.1 (Finset.mem_filter.1 hi').1
      have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
      omega
  calc ∑ i ∈ range r, f i ≤ ∑ i ∈ range r, G (key i) := Finset.sum_le_sum hfG
    _ = ∑ k ∈ range (r + 1) ×ˢ (univ : Finset Bool),
          ∑ i ∈ (range r).filter (key · = k), G (key i) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ k ∈ range (r + 1) ×ˢ (univ : Finset Bool),
          ((range r).filter (key · = k)).card * G k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ range (r + 1) ×ˢ (univ : Finset Bool), 3 * G k := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib k) (hG0 k)
    _ = 6 * ∑ n ∈ range (r + 1), (if n = 0 then Y else (r : ℝ) / n) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [G, Fintype.univ_bool, Finset.mem_singleton, Finset.sum_insert,
          Finset.sum_singleton, Bool.true_eq_false, not_false_eq_true]
        ring
    _ ≤ 6 * (Y + r * (1 + Real.log r)) := by gcongr; exact sum_range_band_le r Y
    _ = 6 * Y + 6 * r * (1 + Real.log r) := by ring

/-- For `1 ≤ e < r/2`: `‖eθ‖ > 1/(2r)` when `|θ - b/r| ≤ 1/r²` and `(b, r) = 1`. -/
theorem distZ_mul_gt {θ : ℝ} {b : ℤ} {r : ℕ} (hr : 0 < r) (hb : IsCoprime b (r : ℤ))
    (hθ : |θ - b / r| ≤ 1 / (r : ℝ) ^ 2) {e : ℕ} (he : 1 ≤ e) (her : 2 * e < r) :
    1 / (2 * r) < distZ (e * θ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : 1 / (r : ℝ) ≤ distZ (e * b / r) := by
    rw [distZ]
    set n := round ((e : ℝ) * b / r)
    have hne : (e : ℤ) * b - n * r ≠ 0 := by
      intro h
      have hdvd : (r : ℤ) ∣ (e : ℤ) * b := ⟨n, by linarith⟩
      have := (IsCoprime.symm hb).dvd_of_dvd_mul_right hdvd
      have := Int.le_of_dvd (by omega) this
      omega
    have h1 : (1 : ℝ) ≤ |(((e : ℤ) * b - n * r : ℤ) : ℝ)| := by
      have : 1 ≤ |(e : ℤ) * b - n * r| := Int.one_le_abs hne
      rw [← Int.cast_abs]; exact_mod_cast this
    have e1 : (e : ℝ) * b / r - n = (((e : ℤ) * b - n * r : ℤ) : ℝ) / r := by
      push_cast; field_simp
    rw [e1, abs_div, abs_of_pos hr', div_le_div_iff_of_pos_right hr']
    exact h1
  have h2 : |(e : ℝ) * b / r - e * θ| ≤ e / (r : ℝ) ^ 2 := by
    rw [show (e : ℝ) * b / r - e * θ = -(e * (θ - b / r)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg e)]
    calc (e : ℝ) * |θ - b / r| ≤ e * (1 / (r : ℝ) ^ 2) := by gcongr
      _ = e / (r : ℝ) ^ 2 := by ring
  have h3 := distZ_le_add ((e : ℝ) * b / r) (e * θ)
  have her' : (2 * e : ℝ) < r := by exact_mod_cast her
  have h4 : (e : ℝ) / (r : ℝ) ^ 2 < 1 / (2 * r) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h5 : 1 / (r : ℝ) = 1 / (2 * r) + 1 / (2 * r) := by field_simp; ring
  linarith

/-- **Vinogradov's lemma.** If `|θ - b/r| ≤ 1/r²` with `(b, r) = 1`, then
`Σ_{1 ≤ e ≤ E} min(X/e, 1/(2‖eθ‖)) ≤ 24 (X/r + E + r)(1 + log(E + r))`. -/
theorem vinogradov_sum_le {θ : ℝ} {b : ℤ} {r : ℕ} (hr : 0 < r) (hb : IsCoprime b (r : ℤ))
    (hθ : |θ - b / r| ≤ 1 / (r : ℝ) ^ 2) {X : ℝ} (hX : 0 ≤ X) (E : ℕ) :
    ∑ e ∈ Icc 1 E, minInv (X / e) (2 * distZ (e * θ)) ≤
      24 * (X / r + E + r) * (1 + Real.log (E + r)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set F : ℕ → ℝ := fun e => minInv (X / e) (2 * distZ (e * θ))
  have hF0 : ∀ e, 0 ≤ F e := fun e =>
    minInv_nonneg (div_nonneg hX (Nat.cast_nonneg _)) (by have := distZ_nonneg (e * θ); positivity)
  set H := E / r
  have hHE : H * r ≤ E := Nat.div_mul_le_self E r
  have hEH : E ≤ (H + 1) * r := by
    have e := Nat.div_add_mod E r
    have hm := Nat.mod_lt E hr
    calc E = r * (E / r) + E % r := e.symm
      _ ≤ r * (E / r) + r := by omega
      _ = (H + 1) * r := by simp only [H]; ring
  -- extend to `H + 1` full blocks of length `r`
  have h1 : ∑ e ∈ Icc 1 E, F e ≤ ∑ e ∈ range ((H + 1) * r), F (e + 1) := by
    have : ∑ e ∈ range ((H + 1) * r), F (e + 1) = ∑ e ∈ Icc 1 ((H + 1) * r), F e := by
      rw [← Finset.sum_image (s := range ((H + 1) * r)) (g := (· + 1))
        (fun a _ b _ h => by simpa using h)]
      congr 1
      ext e
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨e - 1, by omega, by omega⟩
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hEH)
      fun e _ _ => hF0 e
  have h2 : ∀ m, ∑ e ∈ range (m * r), F (e + 1) =
      ∑ h ∈ range m, ∑ i ∈ range r, F (h * r + i + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  -- each block
  set Yb : ℕ → ℝ := fun h => if h = 0 then 2 * X / r + r else X / (h * r)
  have hblock : ∀ h, ∑ i ∈ range r, F (h * r + i + 1) ≤
      6 * Yb h + 6 * r * (1 + Real.log r) := by
    intro h
    have hpt : ∀ i : ℕ, ((h * r + i + 1 : ℕ) : ℝ) * θ = ((h * r + 1 : ℕ) : ℝ) * θ + i * θ := by
      intro i; push_cast; ring
    apply sum_le_of_spacing hr hb hθ (((h * r + 1 : ℕ) : ℝ) * θ) (fun i => F (h * r + i + 1))
    · simp only [Yb]; split_ifs <;> positivity
    · intro i hi
      simp only [Yb, F]
      have he0 : (0 : ℝ) < ((h * r + i + 1 : ℕ) : ℝ) := by positivity
      split_ifs with hh
      · subst hh
        simp only [zero_mul, zero_add]
        by_cases hbig : r ≤ 2 * (i + 1)
        · calc minInv (X / ((i + 1 : ℕ) : ℝ)) (2 * distZ (((i + 1 : ℕ) : ℝ) * θ))
              ≤ X / ((i + 1 : ℕ) : ℝ) := minInv_le_left
            _ ≤ 2 * X / r := by
                rw [div_le_div_iff₀ (by positivity) hr']
                have : (r : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hbig
                nlinarith
            _ ≤ 2 * X / r + r := by linarith
        · have hd := distZ_mul_gt hr hb hθ (e := i + 1) (by omega) (by omega)
          have hpos : 0 < 2 * distZ (((i + 1 : ℕ) : ℝ) * θ) := by
            have : (0 : ℝ) < 1 / (2 * r) := by positivity
            linarith
          calc minInv (X / ((i + 1 : ℕ) : ℝ)) (2 * distZ (((i + 1 : ℕ) : ℝ) * θ))
              ≤ 1 / (2 * distZ (((i + 1 : ℕ) : ℝ) * θ)) := minInv_le_inv hpos
            _ ≤ r := by
                rw [div_le_iff₀ hpos]
                rw [div_lt_iff₀ (by positivity)] at hd
                nlinarith
            _ ≤ 2 * X / r + r := by have : 0 ≤ 2 * X / r := by positivity
                                    linarith
      · have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hh
        calc minInv (X / ((h * r + i + 1 : ℕ) : ℝ)) (2 * distZ (((h * r + i + 1 : ℕ) : ℝ) * θ))
            ≤ X / ((h * r + i + 1 : ℕ) : ℝ) := minInv_le_left
          _ ≤ X / (h * r) := by
              apply div_le_div_of_nonneg_left hX (by positivity)
              push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · intro i _ hfar
      simp only [F]
      rw [hpt]
      have hpos : 0 < 2 * distZ (((h * r + 1 : ℕ) : ℝ) * θ + i * θ) := by
        have : (0 : ℝ) < 1 / (2 * r) := by positivity
        linarith
      exact minInv_le_inv hpos
  -- sum of the blocks
  have hL1 : Real.log r ≤ Real.log (E + r) :=
    Real.log_le_log hr' (by linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)])
  have hLpos : 0 ≤ Real.log (E + r) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)])
  have hYsum : ∑ h ∈ range (H + 1), Yb h ≤ 2 * X / r + r + X / r * (1 + Real.log (E + r)) := by
    rw [Finset.sum_range_succ']
    simp only [Yb, Nat.succ_ne_zero, ↓reduceIte]
    have hh : ∑ i ∈ range H, X / (((i + 1 : ℕ) : ℝ) * r) = X / r * (harmonic H : ℝ) := by
      simp only [harmonic]; push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hh]
    have hH := harmonic_le_one_add_log H
    have hH' : (harmonic H : ℝ) ≤ 1 + Real.log (E + r) := by
      have : (harmonic H : ℝ) ≤ 1 + Real.log H := by exact_mod_cast hH
      refine this.trans ?_
      rcases Nat.eq_zero_or_pos H with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
      · have : (H : ℝ) ≤ E + r := by
          have : (H : ℝ) ≤ E := by exact_mod_cast Nat.div_le_self E r
          linarith
        linarith [Real.log_le_log (by exact_mod_cast h0) this]
    have : 0 ≤ X / r := by positivity
    nlinarith
  have hHr : ((H + 1 : ℕ) : ℝ) * r ≤ E + r := by
    have : ((H * r : ℕ) : ℝ) ≤ E := by exact_mod_cast hHE
    push_cast at this ⊢; linarith
  calc ∑ e ∈ Icc 1 E, F e ≤ ∑ e ∈ range ((H + 1) * r), F (e + 1) := h1
    _ = ∑ h ∈ range (H + 1), ∑ i ∈ range r, F (h * r + i + 1) := h2 (H + 1)
    _ ≤ ∑ h ∈ range (H + 1), (6 * Yb h + 6 * r * (1 + Real.log r)) := Finset.sum_le_sum
        fun h _ => hblock h
    _ = 6 * ∑ h ∈ range (H + 1), Yb h + ((H + 1 : ℕ) : ℝ) * r * (6 * (1 + Real.log r)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]; ring
    _ ≤ 6 * (2 * X / r + r + X / r * (1 + Real.log (E + r))) +
          (E + r) * (6 * (1 + Real.log (E + r))) := by
        gcongr
    _ ≤ 24 * (X / r + E + r) * (1 + Real.log (E + r)) := by
        have : 0 ≤ X / r := by positivity
        have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
        have : 2 * X / r = 2 * (X / r) := by ring
        nlinarith

end TopComb.NumberTheory.ThreePrimeWindows
