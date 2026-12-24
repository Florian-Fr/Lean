module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Borel's lemma with parameters

G. E. Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.5.2 (p. 323): given
smooth functions `g₀, g₁, … : ℝᵐ → ℝ` there is a smooth `φ : ℝ × ℝᵐ → ℝ` with
`∂ⁱφ/∂xⁱ (0, y) = gᵢ(y)` for all `i` and `y`.

The function is the series `φ(x, y) = ∑ₙ xⁿ B(aₙ x) cₙ(y)` of the book, with a fixed bump
function `B` equal to `1` near `0` and vanishing for `|x| ≥ 1`, and constants `aₙ` growing fast
enough that the series of every derivative converges locally uniformly. The parameter space is a
finite-dimensional real normed space `E` and the values lie in a Banach space `F`.

* `TopComb.Whitney.exists_contDiff_taylor_repr`: the series form: there is a smooth `φ` with
  `φ(x, y) = ∑_{n < N} xⁿ cₙ(y) + x^N r_N(x, y)` for every `N`, with `r_N` smooth.
* `TopComb.Whitney.iteratedDeriv_pow_smul_zero`: for smooth `ρ : ℝ → F` and `k < N`, the `k`-th
  derivative of `x ↦ x^N ρ(x)` vanishes at `0`.
* `TopComb.Whitney.exists_contDiff_iteratedDeriv_eq`: Lemma VI.5.2.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function Finset
open scoped ContDiff

namespace TopComb.Whitney

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Bounds on iterated derivatives -/

/-- **Uniform bounds for compactly supported smooth functions.** Every iterated derivative of a
smooth function with compact support is bounded. -/
theorem exists_bound_iteratedFDeriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hf.continuous_iteratedFDeriv (m := k) (mod_cast le_top)).norm
    |>.bddAbove_range_of_hasCompactSupport (hc.iteratedFDeriv k).norm
  exact ⟨C, fun x => hC ⟨x, rfl⟩⟩

/-- **Iterated derivatives under a contraction.** Composing with a continuous linear map of norm
at most one does not increase the norm of an iterated derivative. -/
theorem norm_iteratedFDeriv_comp_le {X A Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : A → Y} (hf : ContDiff ℝ ∞ f) (L : X →L[ℝ] A) (hL : ‖L‖ ≤ 1) (k : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ k f (L x)‖ * ∏ _ : Fin k, ‖L‖
      ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * 1 := by
        gcongr
        rw [Finset.prod_const]
        exact pow_le_one₀ (norm_nonneg _) hL
    _ = _ := mul_one _

/-- **Leibniz bound for a product of a function of `x` and a function of `y`.** -/
theorem norm_iteratedFDeriv_prod_smul_le {u : ℝ → ℝ} {c : E → F} (hu : ContDiff ℝ ∞ u)
    (hc : ContDiff ℝ ∞ c) (k : ℕ) (p : ℝ × E) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × E => u q.1 • c q.2) p‖ ≤
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ‖iteratedDeriv i u p.1‖ *
        ‖iteratedFDeriv ℝ (k - i) c p.2‖ := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × E => u q.1) := hu.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × E => c q.2) := hc.comp contDiff_snd
  refine (norm_iteratedFDeriv_smul_le h1 h2 p (mod_cast le_top)).trans ?_
  gcongr with i hi
  · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact norm_iteratedFDeriv_comp_le hu (ContinuousLinearMap.fst ℝ ℝ E)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ E) i p
  · exact norm_iteratedFDeriv_comp_le hc (ContinuousLinearMap.snd ℝ ℝ E)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ E) (k - i) p

theorem summable_bound (k : ℕ) : Summable fun j : ℕ => (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ j :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-! ### The bump function and the terms of the series -/

/-- The bump function `B` of the proof of Lemma VI.5.2: smooth, equal to `1` on `[-1/2, 1/2]`
and to `0` outside `(-1, 1)`. -/
def borelBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem contDiff_borelBump : ContDiff ℝ ∞ (borelBump : ℝ → ℝ) := borelBump.contDiff

theorem borelBump_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) : borelBump t = 1 :=
  borelBump.one_of_mem_closedBall (by simpa [Real.dist_eq, borelBump] using ht)

/-- The function `z ↦ z^j B(z)`. -/
def borelProfile (j : ℕ) (z : ℝ) : ℝ := z ^ j * borelBump z

theorem contDiff_borelProfile (j : ℕ) : ContDiff ℝ ∞ (borelProfile j) :=
  (contDiff_id.pow j).mul contDiff_borelBump

theorem hasCompactSupport_borelProfile (j : ℕ) : HasCompactSupport (borelProfile j) :=
  borelBump.hasCompactSupport.mul_left

/-- The term `x ↦ x^j B(a x)` of the series. -/
def borelTerm (a : ℝ) (j : ℕ) (t : ℝ) : ℝ := t ^ j * borelBump (a * t)

theorem contDiff_borelTerm (a : ℝ) (j : ℕ) : ContDiff ℝ ∞ (borelTerm a j) :=
  (contDiff_id.pow j).mul (contDiff_borelBump.comp (contDiff_const.mul contDiff_id))

theorem borelTerm_eq {a : ℝ} (ha : a ≠ 0) (j : ℕ) :
    borelTerm a j = fun t => (a ^ j)⁻¹ * borelProfile j (a * t) := by
  funext t
  simp only [borelTerm, borelProfile, mul_pow]
  field_simp

theorem iteratedDeriv_borelTerm {a : ℝ} (ha : a ≠ 0) (j k : ℕ) (t : ℝ) :
    iteratedDeriv k (borelTerm a j) t =
      (a ^ j)⁻¹ * (a ^ k * iteratedDeriv k (borelProfile j) (a * t)) := by
  have hc : ContDiffAt ℝ k (fun t => borelProfile j (a * t)) t :=
    ((contDiff_borelProfile j).comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le
      (mod_cast le_top)
  rw [borelTerm_eq ha, iteratedDeriv_const_mul _ hc,
    iteratedDeriv_comp_const_mul ((contDiff_borelProfile j).of_le (mod_cast le_top))]

/-- Bounds `S j k` for the derivatives of `z ↦ z^j B(z)`. -/
theorem exists_borelProfile_bound :
    ∃ S : ℕ → ℕ → ℝ, ∀ j k z, ‖iteratedDeriv k (borelProfile j) z‖ ≤ S j k := by
  have h j k := exists_bound_iteratedFDeriv (contDiff_borelProfile j)
    (hasCompactSupport_borelProfile j) k
  choose S hS using h
  exact ⟨S, fun j k z => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hS j k z⟩

/-- **The derivatives of `x ↦ x^j B(a x)` of order `< j` are `O(1/a)`.** -/
theorem norm_iteratedDeriv_borelTerm_le {S : ℕ → ℕ → ℝ}
    (hS : ∀ j k z, ‖iteratedDeriv k (borelProfile j) z‖ ≤ S j k) {a : ℝ} (ha : 1 ≤ a)
    {j k : ℕ} (hkj : k < j) (t : ℝ) : ‖iteratedDeriv k (borelTerm a j) t‖ ≤ S j k / a := by
  have ha0 : 0 < a := one_pos.trans_le ha
  rw [iteratedDeriv_borelTerm ha0.ne', norm_mul, norm_mul, norm_inv, norm_pow, norm_pow,
    Real.norm_of_nonneg ha0.le]
  have hS0 : 0 ≤ S j k := (norm_nonneg _).trans (hS j k 0)
  have hpow : a ^ k * a = a ^ (k + 1) := (pow_succ a k).symm
  have hle : a ^ (k + 1) ≤ a ^ j := pow_le_pow_right₀ ha hkj
  calc (a ^ j)⁻¹ * (a ^ k * ‖iteratedDeriv k (borelProfile j) (a * t)‖)
      ≤ (a ^ j)⁻¹ * (a ^ k * S j k) := by gcongr; exact hS j k _
    _ = S j k / a * (a ^ (k + 1) / a ^ j) := by field_simp; ring
    _ ≤ S j k / a * 1 := by
        gcongr
        exact div_le_one_of_le₀ hle (by positivity)
    _ = S j k / a := mul_one _

/-! ### Cut-offs in the parameter -/

/-- The bump function on `E` underlying `paramCutoff`. -/
def paramBump [FiniteDimensional ℝ E] (R : ℕ) : ContDiffBump (0 : E) :=
  ⟨R + 1, R + 2, by positivity, by linarith⟩

/-- A smooth cut-off on `E`, equal to `1` on the closed ball of radius `R + 1`, with compact
support. -/
def paramCutoff [FiniteDimensional ℝ E] (R : ℕ) (y : E) : ℝ := paramBump (E := E) R y

theorem contDiff_paramCutoff [FiniteDimensional ℝ E] (R : ℕ) :
    ContDiff ℝ ∞ (paramCutoff (E := E) R) :=
  (paramBump (E := E) R).contDiff

theorem hasCompactSupport_paramCutoff [FiniteDimensional ℝ E] (R : ℕ) :
    HasCompactSupport (paramCutoff (E := E) R) :=
  (paramBump (E := E) R).hasCompactSupport

theorem paramCutoff_eq_one [FiniteDimensional ℝ E] {R : ℕ} {y : E} (hy : ‖y‖ ≤ R + 1) :
    paramCutoff R y = 1 :=
  (paramBump R).one_of_mem_closedBall (x := y) (by simpa [paramBump] using hy)

/-! ### The series -/

section Series

variable [FiniteDimensional ℝ E] (c : ℕ → E → F)

/-- Bounds for the derivatives of the cut-off coefficients `χ_R cₙ`. -/
theorem exists_cutoff_coeff_bound (hc : ∀ n, ContDiff ℝ ∞ (c n)) :
    ∃ C : ℕ → ℕ → ℕ → ℝ, ∀ R n l y,
      ‖iteratedFDeriv ℝ l (fun y : E => paramCutoff R y • c n y) y‖ ≤ C R n l := by
  have h R n l := exists_bound_iteratedFDeriv
    ((contDiff_paramCutoff (E := E) R).smul (hc n))
    ((hasCompactSupport_paramCutoff (E := E) R).smul_right) l
  choose C hC using h
  exact ⟨C, hC⟩

/-- The data of the construction: the bounds and the constants `aₙ`. -/
structure BorelData where
  /-- bounds for the profiles -/
  S : ℕ → ℕ → ℝ
  hS : ∀ j k z, ‖iteratedDeriv k (borelProfile j) z‖ ≤ S j k
  /-- bounds for the cut-off coefficients -/
  C : ℕ → ℕ → ℕ → ℝ
  hC : ∀ R n l y, ‖iteratedFDeriv ℝ l (fun y : E => paramCutoff R y • c n y) y‖ ≤ C R n l

variable {c}

namespace BorelData

variable (D : BorelData c)

theorem S_nonneg (j k : ℕ) : 0 ≤ D.S j k := (norm_nonneg _).trans (D.hS j k 0)

theorem C_nonneg (R n l : ℕ) : 0 ≤ D.C R n l := (norm_nonneg _).trans (D.hC R n l 0)

/-- `Kₙ = ∑_{R ≤ n} ∑_{l ≤ n} C R n l`. -/
def K (n : ℕ) : ℝ := ∑ R ∈ range (n + 1), ∑ l ∈ range (n + 1), D.C R n l

theorem K_nonneg (n : ℕ) : 0 ≤ D.K n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => D.C_nonneg _ _ _

theorem C_le_K {R n l : ℕ} (hR : R ≤ n) (hl : l ≤ n) : D.C R n l ≤ D.K n := by
  have h1 : D.C R n l ≤ ∑ l ∈ range (n + 1), D.C R n l :=
    Finset.single_le_sum (f := fun l => D.C R n l) (fun _ _ => D.C_nonneg _ _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
  exact h1.trans (Finset.single_le_sum (f := fun R => ∑ l ∈ range (n + 1), D.C R n l)
    (fun _ _ => Finset.sum_nonneg fun _ _ => D.C_nonneg _ _ _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hR)))

/-- `Σₙ = ∑_{j ≤ n} ∑_{k ≤ n} S j k`. -/
def Ssum (n : ℕ) : ℝ := ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), D.S j k

theorem S_le_Ssum {j k n : ℕ} (hj : j ≤ n) (hk : k ≤ n) : D.S j k ≤ D.Ssum n := by
  have h1 : D.S j k ≤ ∑ k ∈ range (n + 1), D.S j k :=
    Finset.single_le_sum (f := fun k => D.S j k) (fun _ _ => D.S_nonneg _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  exact h1.trans (Finset.single_le_sum (f := fun j => ∑ k ∈ range (n + 1), D.S j k)
    (fun _ _ => Finset.sum_nonneg fun _ _ => D.S_nonneg _ _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))

theorem Ssum_nonneg (n : ℕ) : 0 ≤ D.Ssum n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => D.S_nonneg _ _

/-- The constants `aₙ`. -/
def a (n : ℕ) : ℝ := 1 + D.Ssum n * (1 + D.K n) * 2 ^ n

theorem one_le_a (n : ℕ) : 1 ≤ D.a n := by
  have := D.Ssum_nonneg n; have := D.K_nonneg n
  unfold a; nlinarith [show (0 : ℝ) < 2 ^ n by positivity, mul_nonneg this (le_of_lt
    (show (0 : ℝ) < 2 ^ n by positivity))]

theorem a_pos (n : ℕ) : 0 < D.a n := one_pos.trans_le (D.one_le_a n)

/-- **The key estimate.** For `j ≤ n` and `k < j` the `k`-th derivative of `x ↦ x^j B(aₙ x)` is
at most `1 / ((1 + Kₙ) 2ⁿ)`. -/
theorem norm_iteratedDeriv_term_le {j k n : ℕ} (hjn : j ≤ n) (hkj : k < j) (t : ℝ) :
    ‖iteratedDeriv k (borelTerm (D.a n) j) t‖ ≤ ((1 + D.K n) * 2 ^ n)⁻¹ := by
  refine (norm_iteratedDeriv_borelTerm_le D.hS (D.one_le_a n) hkj t).trans ?_
  have hS := D.S_le_Ssum hjn (hkj.le.trans hjn)
  have hK := D.K_nonneg n
  have hP : 0 < (1 + D.K n) * 2 ^ n := by positivity
  rw [div_le_iff₀ (D.a_pos n)]
  calc D.S j k ≤ D.Ssum n := hS
    _ = ((1 + D.K n) * 2 ^ n)⁻¹ * (D.Ssum n * (1 + D.K n) * 2 ^ n) := by field_simp
    _ ≤ ((1 + D.K n) * 2 ^ n)⁻¹ * D.a n := by
        gcongr; unfold a; linarith

/-- The terms of the `m`-th shifted series `∑ⱼ xʲ B(a_{j+m} x) c_{j+m}(y)`. -/
def term (m j : ℕ) (p : ℝ × E) : F := borelTerm (D.a (j + m)) j p.1 • c (j + m) p.2

/-- The same terms with the coefficient cut off outside the ball of radius `R + 2`. -/
def cutTerm (R m j : ℕ) (p : ℝ × E) : F :=
  borelTerm (D.a (j + m)) j p.1 • ((paramCutoff R p.2 : ℝ) • c (j + m) p.2)

theorem cutTerm_eq_term {R m j : ℕ} {p : ℝ × E} (hp : ‖p.2‖ ≤ R + 1) :
    D.cutTerm R m j p = D.term m j p := by
  simp [cutTerm, term, paramCutoff_eq_one hp]

theorem term_add (N j : ℕ) (p : ℝ × E) : D.term 0 (j + N) p = p.1 ^ N • D.term N j p := by
  simp only [BorelData.term, borelTerm, add_zero, smul_smul]
  congr 1
  ring

variable (hc : ∀ n, ContDiff ℝ ∞ (c n))
include hc

theorem contDiff_cutTerm (R m j : ℕ) : ContDiff ℝ ∞ (D.cutTerm R m j) :=
  ((contDiff_borelTerm _ _).comp contDiff_fst).smul
    (((contDiff_paramCutoff R).smul (hc _)).comp contDiff_snd)

theorem contDiff_term (m j : ℕ) : ContDiff ℝ ∞ (D.term m j) :=
  ((contDiff_borelTerm _ _).comp contDiff_fst).smul ((hc _).comp contDiff_snd)

/-- **Uniform bounds for the cut-off terms.** -/
theorem norm_iteratedFDeriv_cutTerm_le {R m j k : ℕ} (hkj : k < j) (hR : R ≤ j + m)
    (p : ℝ × E) :
    ‖iteratedFDeriv ℝ k (D.cutTerm R m j) p‖ ≤ 2 ^ k * (1 / 2 : ℝ) ^ j := by
  set n := j + m
  have h := norm_iteratedFDeriv_prod_smul_le (contDiff_borelTerm (D.a n) j)
    ((contDiff_paramCutoff R).smul (hc n)) k p
  refine h.trans ?_
  have hK := D.K_nonneg n
  have hb : ∀ i ∈ range (k + 1), (k.choose i : ℝ) * ‖iteratedDeriv i (borelTerm (D.a n) j) p.1‖ *
      ‖iteratedFDeriv ℝ (k - i) (fun y : E => paramCutoff R y • c n y) p.2‖ ≤
      (k.choose i : ℝ) * (2 ^ n)⁻¹ := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := D.norm_iteratedDeriv_term_le (j := j) (k := i) (n := n) (by omega) (by omega) p.1
    have h2 : ‖iteratedFDeriv ℝ (k - i) (fun y : E => paramCutoff R y • c n y) p.2‖ ≤
        D.K n := (D.hC R n (k - i) p.2).trans (D.C_le_K hR (by omega))
    calc (k.choose i : ℝ) * ‖iteratedDeriv i (borelTerm (D.a n) j) p.1‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun y : E => paramCutoff R y • c n y) p.2‖
        ≤ (k.choose i : ℝ) * ((1 + D.K n) * 2 ^ n)⁻¹ * D.K n := by gcongr
      _ = (k.choose i : ℝ) * (((1 + D.K n) * 2 ^ n)⁻¹ * D.K n) := by ring
      _ ≤ (k.choose i : ℝ) * (2 ^ n)⁻¹ := by
        gcongr
        rw [mul_inv, mul_comm ((1 + D.K n)⁻¹), mul_assoc]
        calc (2 ^ n : ℝ)⁻¹ * ((1 + D.K n)⁻¹ * D.K n) ≤ (2 ^ n)⁻¹ * 1 := by
              gcongr
              rw [inv_mul_le_iff₀ (by positivity)]
              linarith
          _ = (2 ^ n)⁻¹ := mul_one _
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  gcongr
  rw [one_div, inv_pow]
  gcongr
  · norm_num
  · omega

variable [CompleteSpace F]

/-- The cut-off shifted series is smooth. -/
theorem contDiff_tsum_cutTerm (R m : ℕ) :
    ContDiff ℝ ∞ fun p => ∑' j, D.cutTerm R m j p := by
  refine contDiff_tsum_of_eventually (D.contDiff_cutTerm hc R m) (fun k _ => summable_bound k)
    fun k _ => ?_
  rw [Nat.cofinite_eq_atTop, eventually_atTop]
  exact ⟨k + R + 1, fun j hj p => D.norm_iteratedFDeriv_cutTerm_le hc (by omega) (by omega) p⟩

theorem summable_term (m : ℕ) (p : ℝ × E) : Summable fun j => D.term m j p := by
  obtain ⟨R, hR⟩ := exists_nat_ge ‖p.2‖
  have hp : ‖p.2‖ ≤ R + 1 := by linarith
  refine Summable.of_norm_bounded_eventually (summable_bound 0) ?_
  rw [Nat.cofinite_eq_atTop, eventually_atTop]
  refine ⟨R + 1, fun j hj => ?_⟩
  have h := D.norm_iteratedFDeriv_cutTerm_le hc (R := R) (m := m) (j := j) (k := 0)
    (by omega) (by omega) p
  rwa [norm_iteratedFDeriv_zero, D.cutTerm_eq_term hp] at h

/-- The `m`-th shifted series `Sₘ(x, y) = ∑ⱼ xʲ B(a_{j+m} x) c_{j+m}(y)`. -/
def shifted (m : ℕ) (p : ℝ × E) : F := ∑' j, D.term m j p

/-- **The shifted series are smooth.** -/
theorem contDiff_shifted (m : ℕ) : ContDiff ℝ ∞ (D.shifted m) := by
  refine contDiff_iff_contDiffAt.2 fun p₀ => ?_
  obtain ⟨R, hR⟩ := exists_nat_ge ‖p₀.2‖
  refine (D.contDiff_tsum_cutTerm hc R m).contDiffAt.congr_of_eventuallyEq ?_
  have hopen : IsOpen {p : ℝ × E | ‖p.2‖ < R + 1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  filter_upwards [hopen.mem_nhds (by show ‖p₀.2‖ < (R : ℝ) + 1; linarith)]
    with p hp
  exact tsum_congr fun j => (D.cutTerm_eq_term (le_of_lt hp)).symm

/-- The splitting `S₀ = ∑_{n < N} xⁿ B(aₙ x) cₙ(y) + x^N S_N`. -/
theorem shifted_zero_eq (N : ℕ) (p : ℝ × E) :
    D.shifted 0 p = ∑ n ∈ range N, D.term 0 n p + p.1 ^ N • D.shifted N p := by
  rw [shifted, shifted, ← (D.summable_term hc 0 p).sum_add_tsum_nat_add N]
  congr 1
  rw [← tsum_const_smul'']
  exact tsum_congr fun j => D.term_add N j p

end BorelData

end Series

/-! ### Correction terms -/

/-- `x ↦ (B(a x) - 1) / x^q` is smooth (it vanishes near `0`). -/
theorem contDiff_bump_sub_one_div (a : ℝ) (q : ℕ) :
    ContDiff ℝ ∞ fun t : ℝ => (borelBump (a * t) - 1) / t ^ q := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  by_cases ht : |a * t₀| < 1 / 2
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {t : ℝ | |a * t| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const
    filter_upwards [hopen.mem_nhds ht] with t ht
    rw [borelBump_eq_one (le_of_lt ht)]
    simp
  · have ht0 : t₀ ≠ 0 := by rintro rfl; simp at ht
    exact ((contDiff_borelBump.comp (contDiff_const.mul contDiff_id)).sub
      contDiff_const).contDiffAt.div (contDiff_id.pow q).contDiffAt (pow_ne_zero q ht0)

theorem pow_mul_bump_sub_one_div (a : ℝ) {n N : ℕ} (hn : n < N) (t : ℝ) :
    t ^ N * ((borelBump (a * t) - 1) / t ^ (N - n)) = t ^ n * (borelBump (a * t) - 1) := by
  by_cases ht : t = 0
  · subst ht
    have h0 : borelBump 0 = 1 := borelBump_eq_one (by norm_num)
    simp [h0, zero_pow (by omega : N ≠ 0)]
  · have hN : t ^ N = t ^ n * t ^ (N - n) := by rw [← pow_add]; congr 1; omega
    rw [hN]
    field_simp

/-- **Borel's lemma, series form.** For smooth `cₙ : E → F` there is a smooth
`φ : ℝ × E → F` such that for every `N`,
`φ(x, y) = ∑_{n < N} xⁿ cₙ(y) + x^N r_N(x, y)` with `r_N` smooth. -/
theorem exists_contDiff_taylor_repr [FiniteDimensional ℝ E] [CompleteSpace F]
    (c : ℕ → E → F) (hc : ∀ n, ContDiff ℝ ∞ (c n)) :
    ∃ φ : ℝ × E → F, ContDiff ℝ ∞ φ ∧ ∀ N : ℕ, ∃ r : ℝ × E → F, ContDiff ℝ ∞ r ∧
      ∀ p : ℝ × E, φ p = ∑ n ∈ range N, p.1 ^ n • c n p.2 + p.1 ^ N • r p := by
  obtain ⟨S, hS⟩ := exists_borelProfile_bound
  obtain ⟨C, hC⟩ := exists_cutoff_coeff_bound c hc
  let D : BorelData c := ⟨S, hS, C, hC⟩
  refine ⟨D.shifted 0, D.contDiff_shifted hc 0, fun N => ?_⟩
  refine ⟨fun p => ∑ n ∈ range N,
      ((borelBump (D.a n * p.1) - 1) / p.1 ^ (N - n)) • c n p.2 + D.shifted N p, ?_, ?_⟩
  · refine (ContDiff.sum fun n _ => ?_).add (D.contDiff_shifted hc N)
    exact ((contDiff_bump_sub_one_div (D.a n) _).comp contDiff_fst).smul
      ((hc n).comp contDiff_snd)
  · intro p
    rw [D.shifted_zero_eq hc N p, smul_add, Finset.smul_sum, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [smul_smul, pow_mul_bump_sub_one_div (D.a n) (Finset.mem_range.1 hn),
      BorelData.term, borelTerm, add_zero, ← add_smul]
    congr 1
    ring

/-! ### Derivatives at `0` -/

/-- **Derivatives of `x^N ρ(x)`.** For smooth `ρ : ℝ → F` and `k ≤ N` the `k`-th derivative of
`x ↦ x^N ρ(x)` is `x ↦ x^(N-k) ρₖ(x)` for a smooth `ρₖ`. -/
theorem exists_iteratedDeriv_pow_smul (N : ℕ) {ρ : ℝ → F} (hρ : ContDiff ℝ ∞ ρ) :
    ∀ k ≤ N, ∃ ρk : ℝ → F, ContDiff ℝ ∞ ρk ∧
      iteratedDeriv k (fun t => t ^ N • ρ t) = fun t => t ^ (N - k) • ρk t := by
  intro k
  induction k with
  | zero => intro _; exact ⟨ρ, hρ, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨ρk, hρk, h⟩ := ih (by omega)
    refine ⟨fun t => ((N - k : ℕ) : ℝ) • ρk t + t • deriv ρk t, ?_, ?_⟩
    · exact (contDiff_const.smul hρk).add (contDiff_id.smul (contDiff_infty_iff_deriv.1 hρk).2)
    · rw [iteratedDeriv_succ, h]
      funext t
      have hd1 : HasDerivAt (fun t : ℝ => t ^ (N - k)) (((N - k : ℕ) : ℝ) * t ^ (N - k - 1)) t :=
        by simpa using hasDerivAt_pow (N - k) t
      have hd2 : HasDerivAt ρk (deriv ρk t) t :=
        (hρk.differentiable (by simp)).differentiableAt.hasDerivAt
      have hd3 : HasDerivAt (fun t => t ^ (N - k) • ρk t)
          (t ^ (N - k) • deriv ρk t + (((N - k : ℕ) : ℝ) * t ^ (N - k - 1)) • ρk t) t :=
        hd1.smul hd2
      rw [hd3.deriv]
      have hNk : N - k = (N - (k + 1)) + 1 := by omega
      rw [hNk, pow_succ, Nat.add_sub_cancel]
      simp only [smul_add, smul_smul]
      rw [add_comm]
      congr 1
      ring_nf

/-- **The derivatives of `x^N ρ(x)` of order `< N` vanish at `0`.** -/
theorem iteratedDeriv_pow_smul_zero {N k : ℕ} (hk : k < N) {ρ : ℝ → F}
    (hρ : ContDiff ℝ ∞ ρ) : iteratedDeriv k (fun t => t ^ N • ρ t) 0 = 0 := by
  obtain ⟨ρk, -, h⟩ := exists_iteratedDeriv_pow_smul N hρ k hk.le
  rw [h]
  simp [zero_pow (by omega : N - k ≠ 0)]

/-- **Borel's lemma with parameters**, Bredon, *Introduction to Compact Transformation Groups*,
Lemma VI.5.2 (p. 323). For smooth functions `gᵢ : E → F` (`E` finite-dimensional) there is a
smooth `φ : ℝ × E → F` with `∂ⁱφ/∂xⁱ (0, y) = gᵢ(y)` for all `i` and `y`. -/
theorem exists_contDiff_iteratedDeriv_eq [FiniteDimensional ℝ E] [CompleteSpace F]
    (g : ℕ → E → F) (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    ∃ φ : ℝ × E → F, ContDiff ℝ ∞ φ ∧
      ∀ i y, iteratedDeriv i (fun t => φ (t, y)) 0 = g i y := by
  obtain ⟨φ, hφ, hrep⟩ := exists_contDiff_taylor_repr (fun i => ((i.factorial : ℝ)⁻¹) • g i)
    fun i => contDiff_const.smul (hg i)
  refine ⟨φ, hφ, fun i y => ?_⟩
  obtain ⟨r, hr, hrr⟩ := hrep (i + 1)
  have hfun : (fun t => φ (t, y)) = fun t => ∑ n ∈ range (i + 1),
      t ^ n • (((n.factorial : ℝ)⁻¹) • g n y) + t ^ (i + 1) • r (t, y) := by
    funext t; exact hrr (t, y)
  have hr' : ContDiff ℝ ∞ fun t => r (t, y) := hr.comp (contDiff_id.prodMk contDiff_const)
  have hA : ContDiffAt ℝ i (fun t : ℝ => ∑ n ∈ range (i + 1),
      t ^ n • (((n.factorial : ℝ)⁻¹) • g n y)) 0 :=
    (ContDiff.sum fun n _ => (contDiff_id.pow n).smul contDiff_const).contDiffAt
  have hB : ContDiffAt ℝ i (fun t : ℝ => t ^ (i + 1) • r (t, y)) 0 :=
    ((contDiff_id.pow _).smul hr').contDiffAt.of_le (mod_cast le_top)
  rw [hfun, iteratedDeriv_fun_add hA hB, iteratedDeriv_pow_smul_zero (by omega) hr', add_zero,
    iteratedDeriv_fun_sum (f := fun n (t : ℝ) => t ^ n • (((n.factorial : ℝ)⁻¹) • g n y))
      fun n _ => ((contDiff_id.pow n).smul contDiff_const).contDiffAt]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (Nat.lt_succ_self i))]
  · rw [iteratedDeriv_smul_const ((contDiff_id.pow i).contDiffAt.of_le (mod_cast le_top)),
      iteratedDeriv_fun_pow_zero, smul_smul]
    simp [Nat.factorial_ne_zero]
  · intro n hn hni
    rw [iteratedDeriv_smul_const ((contDiff_id.pow n).contDiffAt.of_le (mod_cast le_top)),
      iteratedDeriv_fun_pow_zero]
    simp [Ne.symm hni]

end TopComb.Whitney
