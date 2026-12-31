module

public import TopComb.NumberTheory.ThreePrimeWindows.TransferenceFourier
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Bohr sets and Bohr averages in `ZMod p`

For a finite set `S` of natural numbers, `bohrAvg S F x = |S|⁻² ∑_{s, s' ∈ S} F(x + s - s')` is
the average of `F` over the differences of `S` (MMS write `g(n) = E_{b₁, b₂ ∈ B} f(n + b₁ - b₂)`).
Its Fourier coefficients are those of `F` times the weight
`bohrWeight S γ = |∑_{s ∈ S} e(sγ/p)|² / |S|² ∈ [0, 1]`:

* `rdft_bohrAvg`, `bohrWeight_nonneg`, `bohrWeight_le_one`;
* `norm_one_sub_bohrWeight_le`: `|1 - bohrWeight S γ| ≤ κ` if all `e(sγ/p)`, `s ∈ S`, lie within
  distance `κ` of each other;
* `sum_bohrWeight`: `∑_γ bohrWeight S γ = p / |S|` (Parseval), and the resulting bound
  `abs_bohrAvg_le`: `|bohrAvg S E x| ≤ θ / |S|` if all Fourier coefficients of `E` are at most `θ`
  (this is how MMS bound `g ≤ 1 + O(η)` through `ν̂`);
* `exists_bohrSet`: by pigeonhole over a grid of mesh `σ` in the unit square, for every set `T` of
  frequencies there are at least `n` elements `s ∈ [0, L]` whose characters `e(sγ/p)`, `γ ∈ T`,
  are pairwise within `2σ` of each other, as soon as `((⌊2/σ⌋ + 1)²)^|T| n ≤ L + 1`
  (the "standard covering argument" of MMS, after Shao, Lemma 3.2);
* `card_filter_mul_rpow_le`: the size of the large spectrum from a `q`-th moment bound.

## References

* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017, proof of Lemma 4.3.
* X. Shao, *A density version of the Vinogradov three primes theorem*, arXiv:1206.6139,
  Lemma 3.2.
-/

@[expose] public section

open Finset ZMod
open scoped ComplexConjugate

namespace TopComb.NumberTheory.ThreePrimeWindows

variable {p : ℕ} [NeZero p]


/-- The average `|S|⁻² ∑_{s, s' ∈ S} F(x + s - s')` of `F` over the differences of `S`. -/
noncomputable def bohrAvg (S : Finset ℕ) (F : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  ((#S : ℝ) ^ 2)⁻¹ * ∑ s ∈ S, ∑ s' ∈ S, F (x + s - s')

/-- The Fourier multiplier `|∑_{s ∈ S} e(sγ/p)|² / |S|²` of `bohrAvg S`. -/
noncomputable def bohrWeight (S : Finset ℕ) (γ : ZMod p) : ℝ :=
  Complex.normSq (∑ s ∈ S, stdAddChar ((s : ZMod p) * γ)) / (#S : ℝ) ^ 2

theorem sum_sum_stdAddChar (S : Finset ℕ) (γ : ZMod p) :
    ∑ s ∈ S, ∑ s' ∈ S, stdAddChar (((s : ZMod p) - (s' : ZMod p)) * γ) =
      ((#S : ℂ) ^ 2) * (bohrWeight S γ : ℂ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hS0 : (#S : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [bohrWeight, Complex.ofReal_div, ← Complex.mul_conj, map_sum]
  push_cast
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hS0), Finset.sum_mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  rw [← stdAddChar_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1; ring

theorem bohrWeight_nonneg (S : Finset ℕ) (γ : ZMod p) : 0 ≤ bohrWeight S γ := by
  unfold bohrWeight; exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

theorem bohrWeight_le_one (S : Finset ℕ) (γ : ZMod p) : bohrWeight S γ ≤ 1 := by
  unfold bohrWeight
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  rw [div_le_one (by positivity), Complex.normSq_eq_norm_sq]
  have : ‖∑ s ∈ S, stdAddChar ((s : ZMod p) * γ)‖ ≤ #S := by
    refine (norm_sum_le _ _).trans ?_
    simp
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

theorem rdft_const_mul (r : ℝ) (G : ZMod p → ℝ) (γ : ZMod p) :
    rdft (fun x => r * G x) γ = r * rdft G γ := by
  simp [rdft, Finset.mul_sum, mul_assoc]

theorem rdft_sum_shift (S : Finset ℕ) (F : ZMod p → ℝ) (γ : ZMod p) :
    rdft (fun x : ZMod p => ∑ s ∈ S, ∑ s' ∈ S, F (x + s - s')) γ =
      rdft F γ * ∑ s ∈ S, ∑ s' ∈ S, stdAddChar (((s : ZMod p) - (s' : ZMod p)) * γ) := by
  have key : ∀ u : ZMod p, ∑ x, (F (x + u) : ℂ) * stdAddChar (-(x * γ)) =
      rdft F γ * stdAddChar (u * γ) := by
    intro u
    rw [rdft, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; ring
  simp only [rdft, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s' _ => ?_
  rw [← Finset.sum_mul, show (∑ i, (F i : ℂ) * stdAddChar (-(i * γ))) = rdft F γ from rfl,
    ← key]
  refine sum_congr rfl fun x _ => ?_
  rw [add_sub_assoc]

/-- The Fourier coefficients of `bohrAvg S F` are those of `F` times `bohrWeight S`. -/
theorem rdft_bohrAvg (S : Finset ℕ) (F : ZMod p → ℝ) (γ : ZMod p) :
    rdft (bohrAvg S F) γ = rdft F γ * bohrWeight S γ := by
  have h := rdft_const_mul ((#S : ℝ) ^ 2)⁻¹ (fun x : ZMod p => ∑ s ∈ S, ∑ s' ∈ S, F (x + s - s')) γ
  rw [rdft_sum_shift, sum_sum_stdAddChar] at h
  change rdft (bohrAvg S F) γ = _ at h
  rw [h]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [bohrWeight]
  have hS0 : (#S : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  push_cast
  field_simp

/-- On the frequencies of a Bohr set the multiplier is close to `1`. -/
theorem norm_one_sub_bohrWeight_le {S : Finset ℕ} (hS : S.Nonempty) {γ : ZMod p} {κ : ℝ}
    (hκ : ∀ s ∈ S, ∀ s' ∈ S,
      ‖stdAddChar ((s : ZMod p) * γ) - stdAddChar ((s' : ZMod p) * γ)‖ ≤ κ) :
    ‖(1 : ℂ) - bohrWeight S γ‖ ≤ κ := by
  have hS0 : (#S : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hS0' : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have hw : (bohrWeight S γ : ℂ) = ((#S : ℂ) ^ 2)⁻¹ *
      ∑ s ∈ S, ∑ s' ∈ S, stdAddChar (((s : ZMod p) - (s' : ZMod p)) * γ) := by
    rw [sum_sum_stdAddChar]; field_simp
  have h1 : (1 : ℂ) = ((#S : ℂ) ^ 2)⁻¹ * ∑ s ∈ S, ∑ s' ∈ S, (1 : ℂ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp
  have hterm : ∀ s ∈ S, ∀ s' ∈ S,
      ‖(1 : ℂ) - stdAddChar (((s : ZMod p) - (s' : ZMod p)) * γ)‖ ≤ κ := by
    intro s hs s' hs'
    have e : stdAddChar ((s' : ZMod p) * γ) *
        (1 - stdAddChar (((s : ZMod p) - (s' : ZMod p)) * γ)) =
        stdAddChar ((s' : ZMod p) * γ) - stdAddChar ((s : ZMod p) * γ) := by
      rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul]
      congr 2; ring
    have := congrArg norm e
    rw [norm_mul, norm_stdAddChar_eq_one, one_mul] at this
    rw [this]; exact hκ s' hs' s hs
  rw [hw, h1, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  calc ‖((#S : ℂ) ^ 2)⁻¹‖ * ‖∑ s ∈ S, (∑ s' ∈ S, (1 : ℂ) -
        ∑ s' ∈ S, stdAddChar (((s : ZMod p) - (s' : ZMod p)) * γ))‖
      ≤ ((#S : ℝ) ^ 2)⁻¹ * ∑ s ∈ S, ∑ s' ∈ S, κ := by
        rw [norm_inv, norm_pow, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
        refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
        rw [← Finset.sum_sub_distrib]
        exact (norm_sum_le _ _).trans (sum_le_sum fun s' hs' => hterm s hs s' hs')
    _ = κ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          ← mul_assoc (#S : ℝ), ← sq, inv_mul_cancel_left₀ (pow_ne_zero 2 hS0'.ne')]

/-- Parseval for the multiplier: `∑_γ bohrWeight S γ = p / |S|` for `S ⊆ [0, p)`. -/
theorem sum_bohrWeight {S : Finset ℕ} (hS : S.Nonempty) (hSp : ∀ s ∈ S, s < p) :
    ∑ γ : ZMod p, bohrWeight S γ = p / #S := by
  classical
  have hS0 : (#S : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have key : (∑ γ : ZMod p, bohrWeight S γ : ℂ) = (p : ℂ) / #S := by
    have : ∀ γ : ZMod p, (bohrWeight S γ : ℂ) = ((#S : ℂ) ^ 2)⁻¹ *
        ∑ s ∈ S, ∑ s' ∈ S, stdAddChar (γ * ((s : ZMod p) - (s' : ZMod p))) := by
      intro γ
      rw [show (∑ s ∈ S, ∑ s' ∈ S, stdAddChar (γ * ((s : ZMod p) - (s' : ZMod p)))) =
        ∑ s ∈ S, ∑ s' ∈ S, stdAddChar (((s : ZMod p) - (s' : ZMod p)) * γ) by simp only [mul_comm],
        sum_sum_stdAddChar]
      field_simp
    simp only [this, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (univ : Finset (ZMod p))), sum_stdAddChar_mul_eq_ite]
    have hd : ∀ s ∈ S, ∑ s' ∈ S, (if (s : ZMod p) - s' = 0 then (p : ℂ) else 0) = p := by
      intro s hs
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' hs' hne
        rw [ite_eq_right_iff.2 fun h => absurd h ?_]
        rw [sub_eq_zero, zmod_natCast_eq_iff_of_lt (hSp s hs) (hSp s' hs')]
        exact fun h => hne h.symm
      · intro h; exact absurd hs h
    rw [Finset.sum_congr rfl hd]
    simp; field_simp
  have h : ((∑ γ : ZMod p, bohrWeight S γ : ℝ) : ℂ) = ((p / #S : ℝ) : ℂ) := by
    push_cast; exact key
  exact_mod_cast h


theorem bohrAvg_fourier (S : Finset ℕ) (E : ZMod p → ℝ) (x : ZMod p) :
    (p : ℂ) * bohrAvg S E x = ∑ γ, rdft E γ * bohrWeight S γ * stdAddChar (x * γ) := by
  rw [← sum_rdft_mul_stdAddChar]
  simp only [rdft_bohrAvg]

/-- If all Fourier coefficients of `E` are at most `θ`, then `|bohrAvg S E| ≤ θ / |S|`. -/
theorem abs_bohrAvg_le {S : Finset ℕ} (hS : S.Nonempty) (hSp : ∀ s ∈ S, s < p)
    {E : ZMod p → ℝ} {θ : ℝ} (hE : ∀ γ, ‖rdft E γ‖ ≤ θ) (x : ZMod p) :
    |bohrAvg S E x| ≤ θ / #S := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_neZero p
  have h := congrArg norm (bohrAvg_fourier S E x)
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h
  have key : (p : ℝ) * |bohrAvg S E x| ≤ p * (θ / #S) := by
    rw [h]
    calc _ ≤ ∑ γ, ‖rdft E γ * bohrWeight S γ * stdAddChar (x * γ)‖ := norm_sum_le _ _
      _ ≤ ∑ γ, θ * bohrWeight S γ := by
          refine sum_le_sum fun γ _ => ?_
          rw [norm_mul, norm_mul, norm_stdAddChar_eq_one, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (bohrWeight_nonneg S γ)]
          exact mul_le_mul_of_nonneg_right (hE γ) (bohrWeight_nonneg S γ)
      _ = p * (θ / #S) := by
          rw [← Finset.mul_sum, sum_bohrWeight hS hSp]; ring
  exact le_of_mul_le_mul_left key hp0

omit [NeZero p] in
theorem bohrAvg_mono (S : Finset ℕ) {F G : ZMod p → ℝ} (h : ∀ y, F y ≤ G y) (x : ZMod p) :
    bohrAvg S F x ≤ bohrAvg S G x :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _)
    (inv_nonneg.2 (sq_nonneg _))

omit [NeZero p] in
theorem bohrAvg_nonneg (S : Finset ℕ) {F : ZMod p → ℝ} (h : ∀ y, 0 ≤ F y) (x : ZMod p) :
    0 ≤ bohrAvg S F x :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _)

omit [NeZero p] in
theorem bohrAvg_add (S : Finset ℕ) (F G : ZMod p → ℝ) (x : ZMod p) :
    bohrAvg S (fun y => F y + G y) x = bohrAvg S F x + bohrAvg S G x := by
  simp only [bohrAvg, Finset.sum_add_distrib, mul_add]

omit [NeZero p] in
theorem bohrAvg_le_one {S : Finset ℕ} (hS : S.Nonempty) {F : ZMod p → ℝ} (h : ∀ y, F y ≤ 1)
    (x : ZMod p) : bohrAvg S F x ≤ 1 := by
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  calc bohrAvg S F x ≤ ((#S : ℝ) ^ 2)⁻¹ * ∑ s ∈ S, ∑ s' ∈ S, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _)
          (inv_nonneg.2 (sq_nonneg _))
    _ = 1 := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← sq,
          inv_mul_cancel₀ (pow_ne_zero 2 hS0.ne')]

/-! ### Bohr sets by pigeonhole -/

/-- The cell of `z` in the grid of mesh `σ` on the square `[-1, 1]²`. -/
noncomputable def bohrCell (σ : ℝ) (z : ℂ) : ℕ × ℕ := (⌊(z.re + 1) / σ⌋₊, ⌊(z.im + 1) / σ⌋₊)

theorem abs_sub_lt_one_of_natFloor_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ⌊a⌋₊ = ⌊b⌋₊) :
    |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_lt]; constructor <;> linarith

theorem abs_sub_lt_of_natFloor_div_eq {a b σ : ℝ} (hσ : 0 < σ) (ha : -1 ≤ a) (hb : -1 ≤ b)
    (h : ⌊(a + 1) / σ⌋₊ = ⌊(b + 1) / σ⌋₊) : |a - b| < σ := by
  have := abs_sub_lt_one_of_natFloor_eq (div_nonneg (by linarith) hσ.le)
    (div_nonneg (by linarith) hσ.le) h
  rwa [← sub_div, abs_div, abs_of_pos hσ, div_lt_one hσ, add_sub_add_right_eq_sub] at this

theorem norm_sub_lt_of_bohrCell_eq {σ : ℝ} (hσ : 0 < σ) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : bohrCell σ z = bohrCell σ w) : ‖z - w‖ < 2 * σ := by
  have hzr := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have hzi := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  have hwr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have hwi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hre := abs_sub_lt_of_natFloor_div_eq hσ hzr.1 hwr.1 (congrArg Prod.fst h)
  have him := abs_sub_lt_of_natFloor_div_eq hσ hzi.1 hwi.1 (congrArg Prod.snd h)
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < σ + σ := by
        rw [Complex.sub_re, Complex.sub_im]
        exact add_lt_add hre him
    _ = 2 * σ := by ring

theorem natFloor_add_one_div_lt {σ a : ℝ} (hσ : 0 < σ) (ha : a ≤ 1) :
    ⌊(a + 1) / σ⌋₊ < ⌊2 / σ⌋₊ + 1 :=
  Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hσ.le))

/-- **Bohr sets by pigeonhole.** For a finite set `T` of frequencies there are at least `n`
elements of `[0, L]` whose characters at all `γ ∈ T` are pairwise within `2σ`, provided
`((⌊2/σ⌋ + 1)²)^|T| n ≤ L + 1`. -/
theorem exists_bohrSet (T : Finset (ZMod p)) (L n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hn : ((⌊2 / σ⌋₊ + 1) * (⌊2 / σ⌋₊ + 1)) ^ #T * n ≤ L + 1) :
    ∃ S ⊆ range (L + 1), n ≤ #S ∧ ∀ γ ∈ T, ∀ s ∈ S, ∀ s' ∈ S,
      ‖stdAddChar ((s : ZMod p) * γ) - stdAddChar ((s' : ZMod p) * γ)‖ ≤ 2 * σ := by
  classical
  let f : ℕ → (T → ℕ × ℕ) := fun b γ => bohrCell σ (stdAddChar ((b : ZMod p) * γ.1))
  let t : Finset (T → ℕ × ℕ) :=
    Fintype.piFinset fun _ => range (⌊2 / σ⌋₊ + 1) ×ˢ range (⌊2 / σ⌋₊ + 1)
  have hf : ∀ b ∈ range (L + 1), f b ∈ t := by
    intro b _
    rw [Fintype.mem_piFinset]
    intro γ
    rw [mem_product, mem_range, mem_range]
    have hz := norm_stdAddChar_eq_one ((b : ZMod p) * γ.1)
    exact ⟨natFloor_add_one_div_lt hσ ((Complex.re_le_norm _).trans hz.le),
      natFloor_add_one_div_lt hσ ((Complex.im_le_norm _).trans hz.le)⟩
  have ht : t.Nonempty := ⟨fun _ => (0, 0), by simp [t]⟩
  have hcard : #t * n ≤ #(range (L + 1)) := by
    simpa [t, Fintype.card_coe] using hn
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hf ht hcard
  refine ⟨(range (L + 1)).filter (fun b => f b = y), filter_subset _ _, hy, ?_⟩
  intro γ hγ s hs s' hs'
  rw [mem_filter] at hs hs'
  have h := congrFun (hs.2.trans hs'.2.symm) ⟨γ, hγ⟩
  exact (norm_sub_lt_of_bohrCell_eq hσ (norm_stdAddChar_eq_one _).le
    (norm_stdAddChar_eq_one _).le h).le

/-- The size of the large spectrum `{c ≤ ‖X i‖}` from the `q`-th power sum. -/
theorem card_filter_mul_rpow_le {ι : Type*} [Fintype ι] (X : ι → ℂ) {c q : ℝ} (hc : 0 < c)
    (hq : 0 < q) : (#(univ.filter fun i => c ≤ ‖X i‖) : ℝ) * c ^ q ≤ ∑ i, ‖X i‖ ^ q := by
  classical
  calc (#(univ.filter fun i => c ≤ ‖X i‖) : ℝ) * c ^ q =
        ∑ i ∈ univ.filter (fun i => c ≤ ‖X i‖), c ^ q := by simp
    _ ≤ ∑ i ∈ univ.filter (fun i => c ≤ ‖X i‖), ‖X i‖ ^ q :=
        sum_le_sum fun i hi => Real.rpow_le_rpow hc.le (mem_filter.1 hi).2 hq.le
    _ ≤ ∑ i, ‖X i‖ ^ q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

end TopComb.NumberTheory.ThreePrimeWindows
