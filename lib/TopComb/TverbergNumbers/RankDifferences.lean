module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.Pi

/-!
# Iterated differences of functions on `ZMod p`

For a prime `p` and a vector space `M` over `ZMod p`, functions `ZMod p → M` have a translation
`f ↦ f (· + 1)` and a difference operator `diff`. A function has degree less than `s` if and only if
`diff ^ s` sends it to zero; here this is used as the definition of the degree.

* `diff_pow_mul_eq_zero`: degrees of products;
* `diff_pow_smul`: the rule for multiplication by the coordinate;
* `sum_eq_zero_of_diff_pow`: the sum of all values of a function of degree less than `p - 1` is
  zero;
* `eq_zero_of_diff_pow`: a function of degree less than `s` with `s` consecutive zeros is zero.

These facts are used in the rank bound in Section 3 of A. Lopez, P. Soberón, *Asymptotically sharp
bounds for the number of Tverberg partitions*, arXiv:2612.22686.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

variable {p : ℕ} {M N : Type*} [AddCommGroup M] [Module (ZMod p) M]
  [AddCommGroup N] [Module (ZMod p) N]

/-- The translation `f ↦ f (· + 1)` of functions on `ZMod p`. -/
def translate : Module.End (ZMod p) (ZMod p → M) where
  toFun f x := f (x + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The difference operator `f ↦ f (· + 1) - f`. -/
def diff : Module.End (ZMod p) (ZMod p → M) := translate - 1

@[simp] theorem translate_apply (f : ZMod p → M) (x : ZMod p) : translate f x = f (x + 1) := rfl

@[simp] theorem diff_apply (f : ZMod p → M) (x : ZMod p) : diff f x = f (x + 1) - f x := rfl

theorem translate_pow_apply (f : ZMod p → M) (k : ℕ) (x : ZMod p) :
    (translate ^ k) f x = f (x + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, translate_apply, ih]; congr 1; push_cast; ring

theorem commute_translate_diff : Commute (translate (M := M) (p := p)) diff :=
  (Commute.refl _).sub_right (Commute.one_right _)

theorem diff_pow_translate (f : ZMod p → M) (k : ℕ) :
    (diff ^ k) (translate f) = translate ((diff ^ k) f) := by
  have := (commute_translate_diff (M := M) (p := p)).pow_right k
  exact (LinearMap.congr_fun this f).symm

theorem diff_pow_succ_apply (f : ZMod p → M) (k : ℕ) :
    (diff ^ (k + 1)) f = (diff ^ k) (diff f) := by
  rw [pow_succ, mul_apply_eq_comp]

theorem diff_pow_succ_apply' (f : ZMod p → M) (k : ℕ) :
    (diff ^ (k + 1)) f = diff ((diff ^ k) f) := by
  rw [pow_succ', mul_apply_eq_comp]

theorem diff_pow_eq_zero_of_le {f : ZMod p → M} {i j : ℕ} (h : (diff ^ i) f = 0) (hij : i ≤ j) :
    (diff ^ j) f = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hij
  rw [pow_add, mul_apply_eq_comp, h, map_zero]

/-- Differences commute with linear maps of the values. -/
theorem diff_pow_comp (L : M →ₗ[ZMod p] N) (f : ZMod p → M) (k : ℕ) (x : ZMod p) :
    (diff ^ k) (fun y => L (f y)) x = L ((diff ^ k) f x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [diff_pow_succ_apply', diff_apply, ih, ih, diff_pow_succ_apply', diff_apply, map_sub]

/-- If `f` has degree less than `i` and `g` has degree less than `j`, then `f * g` has degree less
than `i + j - 1`. -/
theorem diff_pow_mul_eq_zero {f g : ZMod p → ZMod p} {i j k : ℕ} (hf : (diff ^ i) f = 0)
    (hg : (diff ^ j) g = 0) (hk : i + j ≤ k + 1) : (diff ^ k) (f * g) = 0 := by
  induction k generalizing f g i j with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : f = 0 := hf
      simp [this]
    · obtain rfl : j = 0 := by omega
      have : g = 0 := hg
      simp [this]
  | succ k ih =>
    rcases i with _ | i
    · have : f = 0 := hf
      simp [this]
    rcases j with _ | j
    · have : g = 0 := hg
      simp [this]
    have h : diff (f * g) = diff f * translate g + f * diff g := by
      ext x; simp; ring
    rw [diff_pow_succ_apply, h, map_add,
      ih (i := i) (j := j + 1) (by rwa [← diff_pow_succ_apply])
        (by rw [diff_pow_translate, hg, map_zero]) (by omega),
      ih (i := i + 1) (j := j) hf (by rwa [← diff_pow_succ_apply]) (by omega), add_zero]

/-- The product rule for the multiplication by the coordinate. -/
theorem diff_pow_smul (B : ZMod p → M) (s : ℕ) :
    (diff ^ (s + 1)) (fun x => x • B x) =
      (fun x => x • (diff ^ (s + 1)) B x) + (s + 1 : ZMod p) • translate ((diff ^ s) B) := by
  induction s with
  | zero => ext x; simp [add_smul, smul_sub]; abel
  | succ s ih =>
    rw [diff_pow_succ_apply', ih]
    ext x
    rw [diff_pow_succ_apply' B (s + 1), diff_pow_succ_apply' B s]
    simp only [diff_apply, Pi.add_apply, Pi.smul_apply, translate_apply, add_smul, smul_sub]
    push_cast
    module

variable [Fact p.Prime]

theorem sum_translate_pow :
    ∑ i ∈ Finset.range p, (translate (M := M) (p := p)) ^ i = diff ^ (p - 1) := by
  open Polynomial in
  have h : ∑ i ∈ Finset.range p, (X : (ZMod p)[X]) ^ i = (X - 1) ^ (p - 1) := by
    have h0 : (X - 1 : (ZMod p)[X]) ≠ 0 := by
      simpa using X_sub_C_ne_zero (1 : ZMod p)
    apply mul_right_cancel₀ h0
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le, sub_pow_char,
      one_pow]
  have := congrArg (Polynomial.aeval (translate (M := M) (p := p))) h
  simpa [diff] using this

/-- The sum of all values of a function of degree less than `p - 1` is zero. -/
theorem sum_eq_zero_of_diff_pow {f : ZMod p → M} (hf : (diff ^ (p - 1)) f = 0) : ∑ x, f x = 0 := by
  have h := congrFun hf 0
  rw [← sum_translate_pow (M := M), LinearMap.sum_apply, Finset.sum_apply] at h
  simp only [translate_pow_apply, zero_add, Pi.zero_apply] at h
  rw [← h]
  symm
  refine Finset.sum_bij' (fun i _ => (i : ZMod p)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro x _; simpa using ZMod.val_lt x
  · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hi)
  · simp
  · simp

/-- A function of degree less than `1` is constant. -/
theorem apply_eq_of_diff {f : ZMod p → M} (hf : diff f = 0) (x y : ZMod p) : f x = f y := by
  have h : ∀ (k : ℕ) (z : ZMod p), f (z + k) = f z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro z
      have := congrFun hf (z + k)
      rw [diff_apply, Pi.zero_apply, sub_eq_zero] at this
      rw [← ih z, ← this]; congr 1; push_cast; ring
  have := h (x - y).val y
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- A function of degree less than `s` that vanishes at `s` consecutive points is zero. -/
theorem eq_zero_of_diff_pow {f : ZMod p → M} {s : ℕ} (hf : (diff ^ s) f = 0) (x : ZMod p)
    (h : ∀ i < s, f (x + i) = 0) : f = 0 := by
  induction s generalizing f with
  | zero => exact hf
  | succ s ih =>
    have h1 : diff f = 0 := by
      refine ih (by rwa [← diff_pow_succ_apply]) fun i hi => ?_
      have := h (i + 1) (by omega)
      rw [diff_apply, h i (by omega), add_assoc, ← Nat.cast_succ, this, sub_zero]
    ext y
    rw [apply_eq_of_diff h1 y (x + (0 : ℕ)), h 0 (by omega), Pi.zero_apply]

/-- An affine function has degree less than `2`. -/
theorem diff_pow_two_affine (α β : ZMod p) : (diff ^ 2) (fun x : ZMod p => α * x + β) = 0 := by
  ext x; simp [pow_two]; ring

/-- A product of `s` affine functions has degree less than `s + 1`. -/
theorem diff_pow_prod_affine (α β : ℕ → ZMod p) (s : ℕ) :
    (diff ^ (s + 1)) (fun x : ZMod p => ∏ i ∈ Finset.range s, (α i * x + β i)) = 0 := by
  induction s with
  | zero => ext x; simp
  | succ s ih =>
    have : (fun x : ZMod p => ∏ i ∈ Finset.range (s + 1), (α i * x + β i)) =
        (fun x => ∏ i ∈ Finset.range s, (α i * x + β i)) * fun x => α s * x + β s := by
      ext x; rw [Finset.prod_range_succ, Pi.mul_apply]
    rw [this]
    exact diff_pow_mul_eq_zero ih (diff_pow_two_affine _ _) (by omega)

end TopComb.TverbergNumbers
