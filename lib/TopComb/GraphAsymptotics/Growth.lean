module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Choose

/-!
# Growth of sequences on the scale `k ^ d * k!`

The Betti numbers of the configuration spaces of `k` labelled points on a graph are compared with
the functions `k ^ d * k!`. If one of `k` labelled points is split off, a sequence `f` of dimensions
is replaced by `k ↦ k * f (k - 1)`. This module contains the calculus of this operator, and the
leading terms of the two families of sequences that count components of configuration spaces.

* `growthScale d` is the function `k ↦ k ^ d * k!`.
* `pointShift` is the operator `f ↦ (k ↦ k * f (k - 1))`, a linear map. It preserves the classes
  `O(k ^ d * k!)` and `o(k ^ d * k!)`.
* `shiftFactors r s` is the product of the commuting operators `r w • pointShift - 1`, `w ∈ s`.
* `wordTupleCount m k` is the number `k! * binom(k + m - 1, m - 1)` of `m`-tuples of words in which
  each of `k` letters occurs once. For `m = 0` it is `1` if `k = 0` and `0` otherwise.
* `mapWordCount m n k` is the number of ways to map some of `k` letters to a set with `m` elements
  and to distribute the others over `n` words.

## Main results

* `isLittleO_pointShift_sub_self`: if `f` has a leading term `c * (k ^ d * k!)`, then
  `pointShift f - f` lies in `o(k ^ d * k!)`.
* `isLittleO_aeval_pointShift_sub`: for such `f`, a polynomial `p` in `pointShift` acts on `f` as
  the number `p(1)`, up to `o(k ^ d * k!)`.
* `isLittleO_shiftFactors_sub`: `∏ (r w • pointShift - 1)` acts on `f` as `∏ (r w - 1)`, up to
  `o(k ^ d * k!)`.
* `isEquivalent_wordTupleCount`: `wordTupleCount m k ~ k ^ (m - 1) * k! / (m - 1)!` for `m ≥ 1`.
* `wordTupleCount_succ_sub_pointShift`: the difference `f - pointShift f` for the tuples of `m + 1`
  words is the number of tuples of `m` words.
* `isEquivalent_mapWordCount`: `mapWordCount m n k ~ e ^ m * k ^ (n - 1) * k! / (n - 1)!` for
  `n ≥ 1`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Sections 4 and 5.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Finset Nat Polynomial Topology

namespace TopComb.GraphAsymptotics

variable {f g e : ℕ → ℝ} {c : ℝ} {d d' m n : ℕ}

/-! ### The scale -/

/-- The function `k ↦ k ^ d * k!`. -/
def growthScale (d : ℕ) (k : ℕ) : ℝ := (k : ℝ) ^ d * k !

theorem growthScale_apply (d k : ℕ) : growthScale d k = (k : ℝ) ^ d * k ! := rfl

theorem growthScale_nonneg (d k : ℕ) : 0 ≤ growthScale d k := by
  unfold growthScale; positivity

theorem growthScale_pos (d : ℕ) {k : ℕ} (hk : 0 < k) : 0 < growthScale d k := by
  unfold growthScale; positivity

theorem eventually_growthScale_ne_zero (d : ℕ) : ∀ᶠ k in atTop, growthScale d k ≠ 0 :=
  (eventually_gt_atTop 0).mono fun _ hk => (growthScale_pos d hk).ne'

theorem isBigO_growthScale (h : d ≤ d') : growthScale d =O[atTop] growthScale d' := by
  refine IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun k hk => ?_)
  rw [Real.norm_of_nonneg (growthScale_nonneg _ _), Real.norm_of_nonneg (growthScale_nonneg _ _),
    one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (mod_cast hk) h) (by positivity)

theorem isLittleO_growthScale (h : d < d') : growthScale d =o[atTop] growthScale d' :=
  ((isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) h).comp_tendsto tendsto_natCast_atTop_atTop).mul_isBigO
    (isBigO_refl _ _)

/-- A sequence of natural numbers that is bounded by a sequence in `O(k ^ d * k!)` lies in
`O(k ^ d * k!)`. -/
theorem isBigO_natCast_of_le {a b : ℕ → ℕ} (hab : ∀ k, a k ≤ b k)
    (hb : (fun k => (b k : ℝ)) =O[atTop] growthScale d) :
    (fun k => (a k : ℝ)) =O[atTop] growthScale d :=
  (IsBigO.of_norm_le fun k => by simpa using hab k).trans hb

/-! ### The shift by one labelled point -/

/-- The operator `f ↦ (k ↦ k * f (k - 1))` on sequences of real numbers. If `f k` is the dimension
of a space attached to a set of `k` labels, then `pointShift f k` is the dimension of the sum of
these spaces over all ways to remove one of `k` labels. It is the operator `σ̂` of Section 4 of
arXiv:2510.00201. -/
def pointShift : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ where
  toFun f k := k * f (k - 1)
  map_add' f g := by ext k; simp [mul_add]
  map_smul' c f := by ext k; simp [mul_left_comm]

theorem pointShift_apply (f : ℕ → ℝ) (k : ℕ) : pointShift f k = k * f (k - 1) := rfl

@[simp]
theorem pointShift_apply_zero (f : ℕ → ℝ) : pointShift f 0 = 0 := by simp [pointShift_apply]

@[simp]
theorem pointShift_apply_succ (f : ℕ → ℝ) (k : ℕ) :
    pointShift f (k + 1) = (k + 1) * f k := by simp [pointShift_apply]

/-- The shift of a sequence of natural numbers. -/
theorem pointShift_natCast (a : ℕ → ℕ) :
    pointShift (fun k => (a k : ℝ)) = fun k => ((k * a (k - 1) : ℕ) : ℝ) := by
  ext k; simp [pointShift_apply]

/-- The iterates of the shift: `j` labelled points are split off one after the other. -/
theorem pointShift_pow_apply (j : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    (pointShift ^ j) f k = k.descFactorial j * f (k - j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [_root_.pow_succ', mul_apply_eq_comp]
    cases k with
    | zero => simp
    | succ k => rw [pointShift_apply_succ, ih, succ_descFactorial_succ, succ_sub_succ]
                push_cast; ring

/-- The value of the shift on `k ^ d * k!`. -/
theorem pointShift_growthScale (d k : ℕ) :
    pointShift (growthScale d) k = if k = 0 then 0 else ((k - 1 : ℕ) : ℝ) ^ d * k ! := by
  cases k with
  | zero => simp
  | succ k => simp [growthScale_apply, factorial_succ]; ring

theorem pointShift_growthScale_nonneg (d k : ℕ) : 0 ≤ pointShift (growthScale d) k :=
  mul_nonneg k.cast_nonneg (growthScale_nonneg _ _)

theorem pointShift_growthScale_le (d k : ℕ) :
    pointShift (growthScale d) k ≤ growthScale d k := by
  rw [pointShift_growthScale]
  split_ifs
  · exact growthScale_nonneg _ _
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mod_cast Nat.sub_le k 1) d) (by positivity)

theorem isBigO_pointShift_growthScale (d : ℕ) :
    pointShift (growthScale d) =O[atTop] growthScale d :=
  IsBigO.of_norm_le fun k => by
    rw [Real.norm_of_nonneg (pointShift_growthScale_nonneg _ _)]
    exact pointShift_growthScale_le d k

/-- The shift preserves `O(k ^ d * k!)`. -/
theorem isBigO_pointShift (h : f =O[atTop] growthScale d) :
    pointShift f =O[atTop] growthScale d :=
  ((isBigO_refl (fun k : ℕ => (k : ℝ)) atTop).mul
    (h.comp_tendsto (tendsto_sub_atTop_nat 1))).trans (isBigO_pointShift_growthScale d)

/-- The shift preserves `o(k ^ d * k!)`. This is Corollary 4.3 of arXiv:2510.00201. -/
theorem isLittleO_pointShift (h : f =o[atTop] growthScale d) :
    pointShift f =o[atTop] growthScale d :=
  ((isBigO_refl (fun k : ℕ => (k : ℝ)) atTop).mul_isLittleO
    (h.comp_tendsto (tendsto_sub_atTop_nat 1))).trans_isBigO (isBigO_pointShift_growthScale d)

/-- A bounded change of the argument does not change the leading term of `k`. -/
theorem isEquivalent_natCast_sub (l : ℕ) :
    (fun k : ℕ => ((k - l : ℕ) : ℝ)) ~[atTop] fun k => (k : ℝ) := by
  have h : (fun _ : ℕ => -(l : ℝ)) =o[atTop] fun k : ℕ => (k : ℝ) :=
    (isLittleO_const_id_atTop (-(l : ℝ))).comp_tendsto tendsto_natCast_atTop_atTop
  refine h.congr' ((eventually_ge_atTop l).mono fun k hk => ?_) EventuallyEq.rfl
  simp [Nat.cast_sub hk]

/-- A bounded change of the argument does not change the leading term of `k`. -/
theorem isEquivalent_natCast_add (l : ℕ) :
    (fun k : ℕ => ((k + l : ℕ) : ℝ)) ~[atTop] fun k => (k : ℝ) := by
  have h : (fun _ : ℕ => (l : ℝ)) =o[atTop] fun k : ℕ => (k : ℝ) :=
    (isLittleO_const_id_atTop (l : ℝ)).comp_tendsto tendsto_natCast_atTop_atTop
  exact h.congr' (.of_forall fun k => by simp) EventuallyEq.rfl

/-- The shift of `k ^ d * k!` has the leading term `k ^ d * k!`. This is the second formula of
Lemma 4.1 of arXiv:2510.00201. -/
theorem isEquivalent_pointShift_growthScale (d : ℕ) :
    pointShift (growthScale d) ~[atTop] growthScale d := by
  refine IsEquivalent.congr_left (((isEquivalent_natCast_sub 1).pow d).mul
    (IsEquivalent.refl (u := fun k : ℕ => (k ! : ℝ)))) ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  simp [pointShift_growthScale, hk]

/-- If `f` has a leading term `c * (k ^ d * k!)`, then `pointShift f - f` lies in
`o(k ^ d * k!)`. -/
theorem isLittleO_pointShift_sub_self
    (h : (fun k => f k - c * growthScale d k) =o[atTop] growthScale d) :
    (pointShift f - f) =o[atTop] growthScale d := by
  have h₁ := isLittleO_pointShift h
  have h₂ := (isEquivalent_pointShift_growthScale d).isLittleO.const_mul_left c
  refine ((h₁.add h₂).sub h).congr_left fun k => ?_
  simp only [Pi.sub_apply, pointShift_apply]
  ring

/-! ### Polynomials in the shift -/

theorem isBigO_aeval_pointShift (p : ℝ[X]) (h : f =O[atTop] growthScale d) :
    aeval pointShift p f =O[atTop] growthScale d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial j a =>
    have : (pointShift ^ j) f =O[atTop] growthScale d := by
      induction j with
      | zero => simpa using h
      | succ j ih => rw [_root_.pow_succ', mul_apply_eq_comp]; exact isBigO_pointShift ih
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact this.const_mul_left a

theorem isLittleO_aeval_pointShift (p : ℝ[X]) (h : f =o[atTop] growthScale d) :
    aeval pointShift p f =o[atTop] growthScale d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial j a =>
    have : (pointShift ^ j) f =o[atTop] growthScale d := by
      induction j with
      | zero => simpa using h
      | succ j ih => rw [_root_.pow_succ', mul_apply_eq_comp]; exact isLittleO_pointShift ih
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact this.const_mul_left a

/-- If `f` has a leading term `c * (k ^ d * k!)`, then a polynomial `p` in the shift acts on `f` as
the number `p(1)`, up to `o(k ^ d * k!)`. -/
theorem isLittleO_aeval_pointShift_sub (p : ℝ[X])
    (h : (fun k => f k - c * growthScale d k) =o[atTop] growthScale d) :
    (aeval pointShift p f - p.eval 1 • f) =o[atTop] growthScale d := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := (1 : ℝ)) (p := p)
  have h₁ := isLittleO_aeval_pointShift q (isLittleO_pointShift_sub_self h)
  have h₂ : aeval pointShift (p - C (p.eval 1)) f =
      aeval pointShift q (pointShift f - f) := by
    rw [hq, mul_comm, map_mul, mul_apply_eq_comp]
    simp
  have h₃ : aeval pointShift (p - C (p.eval 1)) f = aeval pointShift p f - p.eval 1 • f := by
    simp [Module.algebraMap_end_apply]
  rwa [← h₃, h₂]

section Factors

variable {W : Type*} (r : W → ℝ) (s : Finset W)

/-- The product of the commuting operators `r w • pointShift - 1` for `w ∈ s`, as a polynomial in
`pointShift`. -/
def shiftFactors : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ :=
  aeval pointShift (∏ w ∈ s, (C (r w) * X - 1))

@[simp]
theorem shiftFactors_empty (f : ℕ → ℝ) : shiftFactors r ∅ f = f := by simp [shiftFactors]

/-- One more factor of the product. -/
theorem shiftFactors_insert [DecidableEq W] {w : W} (hw : w ∉ s) (f : ℕ → ℝ) :
    shiftFactors r (insert w s) f =
      r w • pointShift (shiftFactors r s f) - shiftFactors r s f := by
  simp [shiftFactors, prod_insert hw, mul_apply_eq_comp, Module.algebraMap_end_apply]

theorem shiftFactors_insert_apply [DecidableEq W] {w : W} (hw : w ∉ s) (f : ℕ → ℝ) (k : ℕ) :
    shiftFactors r (insert w s) f k =
      r w * (k * shiftFactors r s f (k - 1)) - shiftFactors r s f k := by
  simp [shiftFactors_insert r s hw, pointShift_apply]

theorem isBigO_shiftFactors (h : f =O[atTop] growthScale d) :
    shiftFactors r s f =O[atTop] growthScale d :=
  isBigO_aeval_pointShift _ h

theorem isLittleO_shiftFactors (h : f =o[atTop] growthScale d) :
    shiftFactors r s f =o[atTop] growthScale d :=
  isLittleO_aeval_pointShift _ h

/-- If `f` has a leading term `c * (k ^ d * k!)`, then the product of the operators
`r w • pointShift - 1` acts on `f` as the product of the numbers `r w - 1`, up to
`o(k ^ d * k!)`. -/
theorem isLittleO_shiftFactors_sub
    (h : (fun k => f k - c * growthScale d k) =o[atTop] growthScale d) :
    (shiftFactors r s f - (∏ w ∈ s, (r w - 1)) • f) =o[atTop] growthScale d := by
  have := isLittleO_aeval_pointShift_sub (∏ w ∈ s, (C (r w) * X - 1)) h
  simpa [shiftFactors, eval_prod] using this

/-- The leading term of the product of the operators `r w • pointShift - 1`, applied to a sequence
with a leading term `c * (k ^ d * k!)`. -/
theorem isLittleO_shiftFactors_sub_growthScale
    (h : (fun k => f k - c * growthScale d k) =o[atTop] growthScale d) :
    (fun k => shiftFactors r s f k - (∏ w ∈ s, (r w - 1)) * c * growthScale d k)
      =o[atTop] growthScale d := by
  refine ((isLittleO_shiftFactors_sub r s h).add
    (h.const_mul_left (∏ w ∈ s, (r w - 1)))).congr_left fun k => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The induction step for one more factor: if `g` agrees with the product over `s`, applied to `f`,
up to `O(k ^ d * k!)`, then `r w * (k * g (k - 1)) - g k + e k` with `e ∈ O(k ^ d * k!)` agrees with
the product over `insert w s`, up to `O(k ^ d * k!)`. -/
theorem isBigO_sub_shiftFactors_insert [DecidableEq W] {w : W} (hw : w ∉ s)
    (hg : (g - shiftFactors r s f) =O[atTop] growthScale d) (he : e =O[atTop] growthScale d) :
    ((r w • pointShift g - g + e) - shiftFactors r (insert w s) f) =O[atTop] growthScale d := by
  refine ((((isBigO_pointShift hg).const_smul_left (r w)).sub hg).add he).congr_left fun k => ?_
  simp only [shiftFactors_insert r s hw, map_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

end Factors

/-! ### Tuples of words -/

/-- The number `k! * binom(k + m - 1, m - 1)` of `m`-tuples of words in which each of `k` letters
occurs exactly once. For `m = 0` it is `1` if `k = 0`, and `0` otherwise. It is the dimension of
the symmetric sequence `𝒜_m` of arXiv:2510.00201 in degree `k`. -/
def wordTupleCount (m k : ℕ) : ℕ := k ! * m.multichoose k

/-- The number of `m`-tuples of words for `m ≥ 1`, with a binomial coefficient. -/
theorem wordTupleCount_eq (hm : 1 ≤ m) (k : ℕ) :
    wordTupleCount m k = k ! * (k + m - 1).choose (m - 1) := by
  rw [wordTupleCount, multichoose_eq, Nat.add_comm m k]
  congr 1
  exact choose_symm_of_eq_add (by omega)

theorem wordTupleCount_succ (m k : ℕ) :
    wordTupleCount (m + 1) k = k ! * (k + m).choose m := by
  simp [wordTupleCount_eq]

@[simp]
theorem wordTupleCount_zero_right (m : ℕ) : wordTupleCount m 0 = 1 := by simp [wordTupleCount]

@[simp]
theorem wordTupleCount_zero_succ (k : ℕ) : wordTupleCount 0 (k + 1) = 0 := by
  simp [wordTupleCount]

@[simp]
theorem wordTupleCount_one (k : ℕ) : wordTupleCount 1 k = k ! := by simp [wordTupleCount]

/-- A tuple of `m + 1` words has an empty last word, or a letter can be removed from the end of the
last word. -/
theorem wordTupleCount_succ_eq_add (m k : ℕ) :
    wordTupleCount (m + 1) k = wordTupleCount m k + k * wordTupleCount (m + 1) (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simp only [wordTupleCount, multichoose_succ_succ, factorial_succ, succ_sub_one]; ring

/-- The difference `f - pointShift f` for the tuples of `m + 1` words is the number of tuples of
`m` words. -/
theorem wordTupleCount_succ_sub_pointShift (m : ℕ) :
    (fun k => (wordTupleCount (m + 1) k : ℝ)) -
      pointShift (fun k => (wordTupleCount (m + 1) k : ℝ)) = fun k => (wordTupleCount m k : ℝ) := by
  ext k
  rw [Pi.sub_apply, pointShift_natCast, wordTupleCount_succ_eq_add m k]
  push_cast; ring

/-- The number of `m`-tuples of words with `m ≥ 1` is asymptotic to
`k ^ (m - 1) * k! / (m - 1)!`. -/
theorem isEquivalent_wordTupleCount (hm : 1 ≤ m) :
    (fun k => (wordTupleCount m k : ℝ)) ~[atTop]
      fun k => 1 / ((m - 1)! : ℝ) * growthScale (m - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h₁ : (fun k : ℕ => ((k + m).choose m : ℝ)) ~[atTop] fun k => (k : ℝ) ^ m / m ! :=
    ((isEquivalent_choose m).comp_tendsto (tendsto_add_atTop_nat m)).trans
      (((isEquivalent_natCast_add m).pow m).div IsEquivalent.refl)
  refine ((IsEquivalent.refl (u := fun k : ℕ => (k ! : ℝ))).mul h₁).congr_left ?_
    |>.congr_right ?_
  · exact .of_forall fun k => by simp [wordTupleCount_succ]
  · exact .of_forall fun k => by simp [growthScale_apply]; ring

/-- The leading term of the number of `m`-tuples of words with `m ≥ 1`. -/
theorem isLittleO_wordTupleCount_sub (hm : 1 ≤ m) :
    (fun k => (wordTupleCount m k : ℝ) - 1 / ((m - 1)! : ℝ) * growthScale (m - 1) k)
      =o[atTop] growthScale (m - 1) :=
  (isEquivalent_wordTupleCount hm).isLittleO.trans_isBigO ((isBigO_refl _ _).const_mul_left _)

/-- The number of `m`-tuples of words lies in `O(k ^ d * k!)` for `m ≤ d + 1`. -/
theorem isBigO_wordTupleCount (h : m ≤ d + 1) :
    (fun k => (wordTupleCount m k : ℝ)) =O[atTop] growthScale d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine IsBigO.of_bound 1 ((eventually_ne_atTop 0).mono fun k hk => ?_)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp
  · exact ((isEquivalent_wordTupleCount hm).isBigO.trans
      ((isBigO_refl _ _).const_mul_left _)).trans (isBigO_growthScale (by omega))

/-- A sequence that agrees with a product of operators `r w • pointShift - 1`, applied to the number
of `m`-tuples of words, up to `O(k ^ (m - 2) * k!)`, has the leading term
`∏ (r w - 1) / (m - 1)! * (k ^ (m - 1) * k!)`. -/
theorem isLittleO_sub_of_isBigO_sub_shiftFactors {W : Type*} (r : W → ℝ)
    (s : Finset W) (hm : 2 ≤ m)
    (hg : (g - shiftFactors r s fun k => (wordTupleCount m k : ℝ)) =O[atTop] growthScale (m - 2)) :
    (fun k => g k - (∏ w ∈ s, (r w - 1)) / ((m - 1)! : ℝ) * growthScale (m - 1) k)
      =o[atTop] growthScale (m - 1) := by
  refine ((hg.trans_isLittleO (isLittleO_growthScale (by omega))).add
    (isLittleO_shiftFactors_sub_growthScale r s
      (isLittleO_wordTupleCount_sub (by omega : 1 ≤ m)))).congr_left fun k => ?_
  simp only [Pi.sub_apply]
  ring

/-- The form of `isLittleO_sub_of_isBigO_sub_shiftFactors` with an asymptotic equivalence, if no
factor `r w - 1` is zero. -/
theorem isEquivalent_of_isBigO_sub_shiftFactors {W : Type*} (r : W → ℝ)
    (s : Finset W) (hr : ∀ w ∈ s, r w ≠ 1) (hm : 2 ≤ m)
    (hg : (g - shiftFactors r s fun k => (wordTupleCount m k : ℝ)) =O[atTop] growthScale (m - 2)) :
    g ~[atTop] fun k => (∏ w ∈ s, (r w - 1)) / ((m - 1)! : ℝ) * growthScale (m - 1) k := by
  have hc : (∏ w ∈ s, (r w - 1)) / ((m - 1)! : ℝ) ≠ 0 :=
    div_ne_zero (prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 (hr w hw)) (by positivity)
  exact (isLittleO_sub_of_isBigO_sub_shiftFactors r s hm hg).trans_isBigO
    ((isBigO_refl _ _).const_mul_right hc)

/-! ### Maps and tuples of words -/

/-- The number of ways to choose a subset of `k` letters, to map it to a set with `m` elements, and
to distribute the other letters over `n` words. It is the dimension of the symmetric sequence
`𝒮_m ⊗ 𝒜_n` of arXiv:2510.00201 in degree `k`. -/
def mapWordCount (m n k : ℕ) : ℕ :=
  ∑ l ∈ range (k + 1), k.choose l * m ^ l * wordTupleCount n (k - l)

/-- The formula for the dimension of `𝒮_m ⊗ 𝒜_n` in the proof of Theorem 5.1 of
arXiv:2510.00201. -/
theorem mapWordCount_eq (hn : 1 ≤ n) (m k : ℕ) :
    (mapWordCount m n k : ℝ) =
      k ! * ∑ l ∈ range (k + 1), ((k - l + n - 1).choose (n - 1) : ℝ) * (m ^ l / l !) := by
  rw [mapWordCount, mul_sum]
  push_cast
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ k := by simpa [Nat.lt_succ_iff] using hl
  rw [wordTupleCount_eq hn, Nat.cast_choose ℝ hl']
  have h₁ : (l ! : ℝ) ≠ 0 := by positivity
  have h₂ : ((k - l)! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

@[simp]
theorem mapWordCount_zero_left (n k : ℕ) : mapWordCount 0 n k = wordTupleCount n k := by
  rw [mapWordCount, sum_eq_single 0] <;> simp +contextual

/-- Without words, all letters are mapped: the case `n = 0` of Theorem 5.1 of
arXiv:2510.00201. -/
@[simp]
theorem mapWordCount_zero_right (m k : ℕ) : mapWordCount m 0 k = m ^ k := by
  rw [mapWordCount, sum_eq_single k]
  · simp
  · intro l hl hlk
    obtain ⟨j, hj⟩ : ∃ j, k - l = j + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by have := mem_range.1 hl; omega)
    simp [hj]
  · simp

/-- Without words, the number lies in `o(k!)`. -/
theorem isLittleO_mapWordCount_zero_right (m : ℕ) :
    (fun k => (mapWordCount m 0 k : ℝ)) =o[atTop] growthScale 0 := by
  rw [isLittleO_iff_tendsto' ((eventually_growthScale_ne_zero 0).mono fun k hk h => (hk h).elim)]
  simpa [growthScale_apply] using FloorSemiring.tendsto_pow_div_factorial_atTop (m : ℝ)

/-- **The leading term of the dimension of `𝒮_m ⊗ 𝒜_n`**: for `n ≥ 1` the number
`mapWordCount m n k` is asymptotic to `e ^ m / (n - 1)! * (k ^ (n - 1) * k!)`. This is the statement
on dimensions in Theorem 5.1 of arXiv:2510.00201 for `n > 0`. The proof is by dominated
convergence. -/
theorem isEquivalent_mapWordCount (m : ℕ) (hn : 1 ≤ n) :
    (fun k => (mapWordCount m n k : ℝ)) ~[atTop]
      fun k => Real.exp m / ((n - 1)! : ℝ) * growthScale (n - 1) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hexp : HasSum (fun l : ℕ => (m : ℝ) ^ l / l !) (Real.exp m) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (m : ℝ)
  -- the binomial coefficients of the sum
  have hb (l : ℕ) : (fun k : ℕ => ((k - l + n).choose n : ℝ)) ~[atTop]
      fun k => (k : ℝ) ^ n / n ! :=
    ((isEquivalent_choose n).comp_tendsto
      ((tendsto_add_atTop_nat n).comp (tendsto_sub_atTop_nat l))).trans
      ((((isEquivalent_natCast_add n).comp_tendsto (tendsto_sub_atTop_nat l)).trans
        (isEquivalent_natCast_sub l)).pow n |>.div IsEquivalent.refl)
  have hlim (l : ℕ) :
      Tendsto (fun k : ℕ => ((k - l + n).choose n : ℝ) / (k : ℝ) ^ n) atTop (𝓝 (1 / n !)) := by
    have hne : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ n / n ! ≠ 0 :=
      (eventually_gt_atTop 0).mono fun k hk => by positivity
    have := ((isEquivalent_iff_tendsto_one hne).1 (hb l)).mul_const (1 / (n ! : ℝ))
    rw [one_mul] at this
    refine this.congr fun k => ?_
    simp only [Pi.div_apply]
    have : (n ! : ℝ) ≠ 0 := by positivity
    field_simp
  -- the summands are bounded by a constant multiple of the exponential series
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ((k + n).choose n : ℝ) / (k : ℝ) ^ n ≤ B :=
    ⟨1 / n ! + 1, ((hlim 0).eventually_le_const (lt_add_one _)).mono fun k hk => by simpa using hk⟩
  let F : ℕ → ℕ → ℝ := fun k l =>
    if l ≤ k then ((k - l + n).choose n : ℝ) / (k : ℝ) ^ n * ((m : ℝ) ^ l / l !) else 0
  have hF : Tendsto (fun k => ∑' l, F k l) atTop (𝓝 (∑' l : ℕ, 1 / n ! * ((m : ℝ) ^ l / l !))) := by
    refine tendsto_tsum_of_dominated_convergence (hexp.summable.mul_left B) (fun l => ?_)
      (hB.mono fun k hk l => ?_)
    · refine ((hlim l).mul_const _).congr' ((eventually_ge_atTop l).mono fun k hk => ?_)
      simp [F, hk]
    · have hB₀ : 0 ≤ B := le_trans (by positivity) hk
      by_cases hl : l ≤ k
      · simp only [F, ite_eq_left hl]
        rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hk) (by positivity)
        gcongr
        omega
      · simp only [F, ite_eq_right hl, norm_zero]
        positivity
  rw [tsum_mul_left, hexp.tsum_eq] at hF
  have hF' (k : ℕ) (hk : 0 < k) : ∑' l, F k l = mapWordCount m (n + 1) k / growthScale n k := by
    have h₀ : (k ! : ℝ) ≠ 0 := by positivity
    have h₁ : (k : ℝ) ^ n ≠ 0 := by positivity
    rw [tsum_eq_sum (s := range (k + 1)) fun l hl => ite_eq_right (by simpa using hl),
      mapWordCount_eq (by omega), growthScale_apply, mul_comm ((k : ℝ) ^ n),
      mul_div_mul_left _ _ h₀, sum_div]
    refine sum_congr rfl fun l hl => ?_
    simp only [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hl)), Nat.add_sub_cancel]
    rw [show k - l + (n + 1) - 1 = k - l + n by omega]
    ring
  have hc : Real.exp m / (n ! : ℝ) ≠ 0 := by positivity
  rw [isEquivalent_iff_tendsto_one ((eventually_growthScale_ne_zero n).mono fun k hk =>
    mul_ne_zero hc hk)]
  have h₁ := hF.div_const (Real.exp m / (n ! : ℝ))
  rw [one_div_mul_eq_div, div_self hc] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun k hk => ?_)
  rw [hF' k hk, Pi.div_apply, div_div, mul_comm (growthScale n k)]

/-- The leading term of the dimension of `𝒮_m ⊗ 𝒜_n` for `n ≥ 1`, in the form with a difference in
`o(k ^ (n - 1) * k!)`, as it is printed in Theorem 5.1 of arXiv:2510.00201. -/
theorem isLittleO_mapWordCount_sub (m : ℕ) (hn : 1 ≤ n) :
    (fun k => (mapWordCount m n k : ℝ) - Real.exp m / ((n - 1)! : ℝ) * growthScale (n - 1) k)
      =o[atTop] growthScale (n - 1) :=
  (isEquivalent_mapWordCount m hn).isLittleO.trans_isBigO ((isBigO_refl _ _).const_mul_left _)

/-- The dimension of `𝒮_m ⊗ 𝒜_n` lies in `o(k ^ n * k!)`, for all `m` and `n`. This is the first
statement in Theorem 5.1 of arXiv:2510.00201. -/
theorem isLittleO_mapWordCount (m n : ℕ) :
    (fun k => (mapWordCount m n k : ℝ)) =o[atTop] growthScale n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isLittleO_mapWordCount_zero_right m
  · exact ((isEquivalent_mapWordCount m hn).isBigO.trans
      ((isBigO_refl _ _).const_mul_left _)).trans_isLittleO (isLittleO_growthScale (by omega))

end TopComb.GraphAsymptotics
