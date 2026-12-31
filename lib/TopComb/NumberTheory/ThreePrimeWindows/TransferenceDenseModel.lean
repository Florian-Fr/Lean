module

public import TopComb.NumberTheory.ThreePrimeWindows.TransferenceBohr

/-!
# The dense model of the transference argument

Let `0 ≤ f ≤ ν` on `[1, M]`, embedded in `ZMod p` with `3 M < p` (`F = embedIcc p M f`), and let
`S ⊆ [0, L]` be a nonempty set. The Bohr average `g = bohrAvg S F` is the dense model of
Matomäki–Maynard–Shao, Lemma 4.3 (with `h = F - g`):

* `bohrAvg_le_one_add`: if `‖ν̂ - 1̂_{[1, M]}‖_∞ ≤ η M`, then `g ≤ 1 + η M / |S|` (MMS (1));
* `norm_rdft_sub_rdft_bohrAvg_le`: if the characters of `S` are `κ`-close to each other on the
  large spectrum `{γ : δ M ≤ |F̂(γ)|}` and `κ (1 + η) M ≤ δ M`, then `‖ĥ‖_∞ ≤ δ M` (MMS (2));
* `le_sum_bohrAvg`: progression sums are inherited: if `f` has sum at least `β m` along every
  progression of length `m ≥ η M` in `[1, M]` (`APAvgLower f M η β`), then `g` has sum at least
  `β (m - L)` along every progression of length `m ≥ η M + L` in `[1, M]` (MMS (3));
* `norm_rdft_bohrAvg_le`, `norm_rdft_sub_rdft_bohrAvg_le_norm`: `|ĝ|, |ĥ| ≤ |F̂|` pointwise, so the
  restriction bounds pass to `g` and `h` (MMS (4)).

The shift of a progression in `[1, M]` by `t ∈ [-L, L]` meets `[1, M]` in a progression of length
at least `m - |t|` (`le_sum_shift_add`, `le_sum_shift_sub`); no wrap-around occurs since only
nonnegative terms are dropped.

## References

* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017, Lemma 4.3 and its proof.
-/

@[expose] public section

open Finset ZMod

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- The progression condition `APAvgLower` of `Basic.lean` in the form used below: the sum along a
progression of length `m ≥ η M` with all terms in `[1, M]` is at least `c m`. -/
theorem le_sum_range_of_apAvgLower {f : ℕ → ℝ} {M : ℕ} {η c : ℝ} (hf : APAvgLower f M η c)
    {a d m : ℕ} (hd : 0 < d) (hm : η * M ≤ m) (hAP : ∀ k < m, 1 ≤ a + d * k ∧ a + d * k ≤ M) :
    c * m ≤ ∑ k ∈ range m, f (a + d * k) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  exact hf a d m (by simpa using (hAP 0 hm0).1) hd hm0 (hAP (m - 1) (by omega)).2 hm

/-- The terms of a progression with first term `a ≥ 1` and last term `a + d (m - 1) ≤ M` lie in
`[1, M]`. -/
theorem ap_mem_Icc_of_last_le {a d m M : ℕ} (ha : 1 ≤ a) (hlast : a + d * (m - 1) ≤ M) :
    ∀ k < m, 1 ≤ a + d * k ∧ a + d * k ≤ M := fun k hk =>
  ⟨by omega, (Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega)) a).trans hlast⟩

variable {p : ℕ} [NeZero p]

section Progressions

variable {M : ℕ} {f : ℕ → ℝ} {η β : ℝ} {a d m t : ℕ}

omit [NeZero p] in
/-- Shifting a progression to the right by `t` loses at most `t` terms. -/
theorem le_sum_shift_add (hM : M < p) (hβ : 0 ≤ β) (hF : ∀ x, 0 ≤ embedIcc p M f x)
    (hf : APAvgLower f M η β) (hd : 0 < d) (hAP : ∀ k < m, 1 ≤ a + d * k ∧ a + d * k ≤ M)
    (hηm : η * M ≤ (m : ℝ) - t) :
    β * ((m : ℝ) - t) ≤ ∑ k ∈ range m, embedIcc p M f ((a + d * k : ℕ) + t) := by
  rcases le_or_gt t m with htm | htm
  · have hAP' : ∀ k < m - t, 1 ≤ a + t + d * k ∧ a + t + d * k ≤ M := by
      intro k hk
      have h1 := (hAP k (by omega)).1
      have h2 := (hAP (m - 1) (by omega)).2
      have h3 : t ≤ d * t := Nat.le_mul_of_pos_left t hd
      have h4 : d * (k + t) ≤ d * (m - 1) := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_add] at h4
      constructor <;> omega
    calc β * ((m : ℝ) - t) = β * ((m - t : ℕ) : ℝ) := by rw [Nat.cast_sub htm]
      _ ≤ ∑ k ∈ range (m - t), f (a + t + d * k) :=
          le_sum_range_of_apAvgLower hf hd (by rw [Nat.cast_sub htm]; exact hηm) hAP'
      _ = ∑ k ∈ range (m - t), embedIcc p M f ((a + d * k : ℕ) + t) := by
          refine sum_congr rfl fun k hk => ?_
          rw [show ((a + d * k : ℕ) : ZMod p) + t = ((a + t + d * k : ℕ) : ZMod p) by
            push_cast; ring, embedIcc_natCast hM _ (mem_Icc.2 (hAP' k (mem_range.1 hk)))]
      _ ≤ ∑ k ∈ range m, embedIcc p M f ((a + d * k : ℕ) + t) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.sub_le _ _))
            fun _ _ _ => hF _
  · have : β * ((m : ℝ) - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.2 (by exact_mod_cast htm.le))
    exact this.trans (sum_nonneg fun _ _ => hF _)

omit [NeZero p] in
/-- Shifting a progression to the left by `t` loses at most `t` terms. -/
theorem le_sum_shift_sub (hM : M < p) (hβ : 0 ≤ β) (hF : ∀ x, 0 ≤ embedIcc p M f x)
    (hf : APAvgLower f M η β) (hd : 0 < d) (hAP : ∀ k < m, 1 ≤ a + d * k ∧ a + d * k ≤ M)
    (hηm : η * M ≤ (m : ℝ) - t) :
    β * ((m : ℝ) - t) ≤ ∑ k ∈ range m, embedIcc p M f ((a + d * k : ℕ) - t) := by
  rcases le_or_gt t m with htm | htm
  · have h3 : t ≤ d * t := Nat.le_mul_of_pos_left t hd
    have hAP' : ∀ i < m - t, 1 ≤ a + d * t - t + d * i ∧ a + d * t - t + d * i ≤ M := by
      intro i hi
      have h1 := hAP (t + i) (by omega)
      have h0 : 1 ≤ a := by simpa using (hAP 0 (by omega)).1
      rw [Nat.mul_add] at h1
      constructor <;> omega
    calc β * ((m : ℝ) - t) = β * ((m - t : ℕ) : ℝ) := by rw [Nat.cast_sub htm]
      _ ≤ ∑ i ∈ range (m - t), f (a + d * t - t + d * i) :=
          le_sum_range_of_apAvgLower hf hd (by rw [Nat.cast_sub htm]; exact hηm) hAP'
      _ = ∑ i ∈ range (m - t), embedIcc p M f ((a + d * (t + i) : ℕ) - t) := by
          refine sum_congr rfl fun i hi => ?_
          have e : a + d * (t + i) = a + d * t - t + d * i + t := by rw [Nat.mul_add]; omega
          rw [e, Nat.cast_add, add_sub_cancel_right,
            embedIcc_natCast hM _ (mem_Icc.2 (hAP' i (mem_range.1 hi)))]
      _ = ∑ k ∈ Ico t m, embedIcc p M f ((a + d * k : ℕ) - t) :=
          (sum_Ico_eq_sum_range (fun k => embedIcc p M f ((a + d * k : ℕ) - t)) t m).symm
      _ ≤ ∑ k ∈ range m, embedIcc p M f ((a + d * k : ℕ) - t) := by
          rw [range_eq_Ico]
          exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le _) le_rfl)
            fun _ _ _ => hF _
  · have : β * ((m : ℝ) - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.2 (by exact_mod_cast htm.le))
    exact this.trans (sum_nonneg fun _ _ => hF _)

omit [NeZero p] in
/-- **Inheritance of progression sums (MMS, Lemma 4.3 (3)).** If `S ⊆ [0, L]` and `f` has sum at
least `β m` along the progressions of length `m ≥ η M` in `[1, M]`, then `bohrAvg S (embedIcc f)`
has sum at least `β (m - L)` along the progressions of length `m ≥ η M + L` in `[1, M]`. -/
theorem le_sum_bohrAvg (hM : M < p) (hβ : 0 ≤ β) (hf0 : ∀ j ∈ Icc 1 M, 0 ≤ f j)
    (hf : APAvgLower f M η β) {S : Finset ℕ} (hS : S.Nonempty) {L : ℕ}
    (hSL : ∀ s ∈ S, s ≤ L) (hd : 0 < d) (hAP : ∀ k < m, 1 ≤ a + d * k ∧ a + d * k ≤ M)
    (hm : η * M + L ≤ m) :
    β * ((m : ℝ) - L) ≤ ∑ k ∈ range m, bohrAvg S (embedIcc p M f) ((a + d * k : ℕ)) := by
  have hF := embedIcc_nonneg (p := p) hf0
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have inner : ∀ s ∈ S, ∀ s' ∈ S, β * ((m : ℝ) - L) ≤
      ∑ k ∈ range m, embedIcc p M f ((a + d * k : ℕ) + s - s') := by
    intro s hs s' hs'
    have hsL := hSL s hs
    have hs'L := hSL s' hs'
    rcases le_total s' s with h | h
    · have hmono : β * ((m : ℝ) - L) ≤ β * ((m : ℝ) - (s - s' : ℕ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hβ
        have : ((s - s' : ℕ) : ℝ) ≤ L := by exact_mod_cast (Nat.sub_le _ _).trans hsL
        linarith
      refine hmono.trans ((le_sum_shift_add hM hβ hF hf hd hAP ?_).trans_eq ?_)
      · have : ((s - s' : ℕ) : ℝ) ≤ L := by exact_mod_cast (Nat.sub_le _ _).trans hsL
        linarith
      · refine sum_congr rfl fun k _ => ?_
        rw [Nat.cast_sub h, add_sub_assoc]
    · have hmono : β * ((m : ℝ) - L) ≤ β * ((m : ℝ) - (s' - s : ℕ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hβ
        have : ((s' - s : ℕ) : ℝ) ≤ L := by exact_mod_cast (Nat.sub_le _ _).trans hs'L
        linarith
      refine hmono.trans ((le_sum_shift_sub hM hβ hF hf hd hAP ?_).trans_eq ?_)
      · have : ((s' - s : ℕ) : ℝ) ≤ L := by exact_mod_cast (Nat.sub_le _ _).trans hs'L
        linarith
      · refine sum_congr rfl fun k _ => ?_
        rw [Nat.cast_sub h]
        congr 1; ring
  calc β * ((m : ℝ) - L) = ((#S : ℝ) ^ 2)⁻¹ * ∑ s ∈ S, ∑ s' ∈ S, β * ((m : ℝ) - L) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          ← mul_assoc (#S : ℝ) (#S : ℝ), ← sq, inv_mul_cancel_left₀ (pow_ne_zero 2 hS0.ne')]
    _ ≤ ((#S : ℝ) ^ 2)⁻¹ * ∑ s ∈ S, ∑ s' ∈ S,
          ∑ k ∈ range m, embedIcc p M f ((a + d * k : ℕ) + s - s') :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => sum_le_sum fun s' hs' =>
          inner s hs s' hs') (inv_nonneg.2 (sq_nonneg _))
    _ = ∑ k ∈ range m, bohrAvg S (embedIcc p M f) ((a + d * k : ℕ)) := by
        simp only [bohrAvg, ← Finset.mul_sum]
        congr 1
        symm
        rw [Finset.sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]

end Progressions

section Analytic

variable {M : ℕ} {f ν : ℕ → ℝ} {S : Finset ℕ} {η : ℝ}

/-- The total mass of a majorant `ν` with `‖ν̂ - 1̂_{[1, M]}‖_∞ ≤ η M` is at most `(1 + η) M`. -/
theorem sum_le_of_norm_sub_le
    (hν : ∀ γ : ZMod p,
      ‖∑ j ∈ Icc 1 M, ((ν j : ℂ) - 1) * stdAddChar (-((j : ZMod p) * γ))‖ ≤ η * M) :
    ∑ j ∈ Icc 1 M, ν j ≤ (1 + η) * M := by
  have h := hν 0
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one] at h
  have e : ((∑ j ∈ Icc 1 M, ν j - M : ℝ) : ℂ) = ∑ j ∈ Icc 1 M, ((ν j : ℂ) - 1) := by
    push_cast
    rw [Finset.sum_sub_distrib]
    simp
  rw [← e, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [le_abs_self (∑ j ∈ Icc 1 M, ν j - M)]

/-- `|F̂(γ)| ≤ ∑ f` for `f ≥ 0`. -/
theorem norm_rdft_embedIcc_le (hf : ∀ j ∈ Icc 1 M, 0 ≤ f j) (γ : ZMod p) :
    ‖rdft (embedIcc p M f) γ‖ ≤ ∑ j ∈ Icc 1 M, f j := by
  rw [rdft_embedIcc]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul, norm_stdAddChar_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hf j hj)]

/-- **The pointwise bound of the dense model (MMS, Lemma 4.3 (1)).** If `0 ≤ f ≤ ν` on `[1, M]`
and `‖ν̂ - 1̂_{[1, M]}‖_∞ ≤ η M`, then `bohrAvg S (embedIcc f) ≤ 1 + η M / |S|`. -/
theorem bohrAvg_le_one_add (hM : M < p) (hS : S.Nonempty) (hSp : ∀ s ∈ S, s < p)
    (hfν : ∀ j ∈ Icc 1 M, 0 ≤ f j ∧ f j ≤ ν j)
    (hν : ∀ γ : ZMod p,
      ‖∑ j ∈ Icc 1 M, ((ν j : ℂ) - 1) * stdAddChar (-((j : ZMod p) * γ))‖ ≤ η * M)
    (x : ZMod p) : bohrAvg S (embedIcc p M f) x ≤ 1 + η * M / #S := by
  let U := embedIcc p M (fun _ => (1 : ℝ))
  let E := embedIcc p M (fun j => ν j - 1)
  have hV : ∀ y, embedIcc p M ν y = U y + E y := by
    intro y
    simp only [U, E, embedIcc, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hU : ∀ y, U y ≤ 1 := fun y => by
    simpa using embedIcc_comp_le (G := fun _ => (1 : ℝ)) hM (fun _ => zero_le_one) y
  have hE : ∀ γ, ‖rdft E γ‖ ≤ η * M := fun γ => by
    simp only [E, rdft_embedIcc]
    push_cast
    exact hν γ
  calc bohrAvg S (embedIcc p M f) x ≤ bohrAvg S (fun y => U y + E y) x :=
        bohrAvg_mono S (fun y => (embedIcc_mono (fun j hj => (hfν j hj).2) y).trans (hV y).le) x
    _ = bohrAvg S U x + bohrAvg S E x := bohrAvg_add S U E x
    _ ≤ 1 + η * M / #S :=
        add_le_add (bohrAvg_le_one hS hU x) ((le_abs_self _).trans (abs_bohrAvg_le hS hSp hE x))

theorem norm_one_sub_bohrWeight_le_one (S : Finset ℕ) (γ : ZMod p) :
    ‖(1 : ℂ) - bohrWeight S γ‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [bohrWeight_nonneg S γ, bohrWeight_le_one S γ]

theorem rdft_sub_rdft_bohrAvg (F : ZMod p → ℝ) (γ : ZMod p) :
    rdft F γ - rdft (bohrAvg S F) γ = rdft F γ * (1 - bohrWeight S γ) := by
  rw [rdft_bohrAvg]; ring

/-- `|ĝ| ≤ |F̂|` for the dense model `g = bohrAvg S F`. -/
theorem norm_rdft_bohrAvg_le (F : ZMod p → ℝ) (γ : ZMod p) :
    ‖rdft (bohrAvg S F) γ‖ ≤ ‖rdft F γ‖ := by
  rw [rdft_bohrAvg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bohrWeight_nonneg S γ)]
  exact mul_le_of_le_one_right (norm_nonneg _) (bohrWeight_le_one S γ)

/-- `|ĥ| ≤ |F̂|` for `h = F - bohrAvg S F`. -/
theorem norm_rdft_sub_rdft_bohrAvg_le_norm (F : ZMod p → ℝ) (γ : ZMod p) :
    ‖rdft F γ - rdft (bohrAvg S F) γ‖ ≤ ‖rdft F γ‖ := by
  rw [rdft_sub_rdft_bohrAvg, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_one_sub_bohrWeight_le_one S γ)

/-- **Fourier uniformity of `h = F - g` (MMS, Lemma 4.3 (2)).** If the characters of `S` are
pairwise `κ`-close at every frequency of the large spectrum `{γ : δ M ≤ |F̂(γ)|}`, `∑ f ≤ (1 + η) M`
and `κ (1 + η) M ≤ δ M`, then `|F̂ - ĝ| ≤ δ M` everywhere. -/
theorem norm_rdft_sub_rdft_bohrAvg_le (hS : S.Nonempty) (hf : ∀ j ∈ Icc 1 M, 0 ≤ f j)
    (hfsum : ∑ j ∈ Icc 1 M, f j ≤ (1 + η) * M) {δ κ : ℝ}
    (hκ : ∀ γ : ZMod p, δ * M ≤ ‖rdft (embedIcc p M f) γ‖ → ∀ s ∈ S, ∀ s' ∈ S,
      ‖stdAddChar ((s : ZMod p) * γ) - stdAddChar ((s' : ZMod p) * γ)‖ ≤ κ)
    (hκδ : κ * ((1 + η) * M) ≤ δ * M) (γ : ZMod p) :
    ‖rdft (embedIcc p M f) γ - rdft (bohrAvg S (embedIcc p M f)) γ‖ ≤ δ * M := by
  rw [rdft_sub_rdft_bohrAvg, norm_mul]
  by_cases h : δ * M ≤ ‖rdft (embedIcc p M f) γ‖
  · have h1 := (norm_rdft_embedIcc_le hf γ).trans hfsum
    have h2 := norm_one_sub_bohrWeight_le hS (hκ γ h)
    calc ‖rdft (embedIcc p M f) γ‖ * ‖1 - (bohrWeight S γ : ℂ)‖ ≤ ((1 + η) * M) * κ :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ ≤ δ * M := by linarith
  · calc ‖rdft (embedIcc p M f) γ‖ * ‖1 - (bohrWeight S γ : ℂ)‖
        ≤ ‖rdft (embedIcc p M f) γ‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_one_sub_bohrWeight_le_one S γ) (norm_nonneg _)
      _ ≤ δ * M := by rw [mul_one]; exact (not_le.1 h).le

end Analytic

end TopComb.NumberTheory.ThreePrimeWindows
