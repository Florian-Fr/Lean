module

public import TopComb.Por.Defs
public import TopComb.Por.Occurs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The stretched moment curve

The sequence `stretchedSeq d i = (τᵢ, τᵢ², …, τᵢ^d) ∈ ℝ^d` with `τᵢ = 2^((d+2)^i)`: points of the
moment curve with doubly exponentially growing parameters. Its Tverberg partitions are exactly
the colorful ones (`Por/StretchedConverse.lean`); this file has the basic facts.

* `lift_stretchedPts`: the lifted points `(1, x i)` have coordinates `2^(t·(d+2)^i)`.
* `affineIndependent_stretchedPts`: any `k ≤ d + 1` of the points are affinely independent
  (general position in the sense of arXiv:2205.04776).
* `exists_mem_convexHull_iff`: the convex hulls of the classes of a coloring share a point if and
  only if there are nonnegative weights, of total weight `1` on each class, whose weighted class
  sums agree.
-/

noncomputable section

open Finset

namespace TopComb

/-- The stretched moment curve: the point `i` is `(τᵢ, τᵢ², …, τᵢ^d)` with `τᵢ = 2^((d+2)^i)`. -/
def stretchedSeq (d i : ℕ) : Fin d → ℝ :=
  fun s => (2 : ℝ) ^ (((s : ℕ) + 1) * (d + 2) ^ i)

/-- The first `N` points of `stretchedSeq d`. -/
def stretchedPts (d N : ℕ) : Fin N → Fin d → ℝ := fun i => stretchedSeq d i

theorem lift_stretchedPts (d N : ℕ) (i : Fin N) {t : ℕ} (ht : t ≤ d) :
    lift (stretchedPts d N) i t = (2 : ℝ) ^ (t * (d + 2) ^ (i : ℕ)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp [lift]
  · have h : t - 1 < d := by omega
    simp only [lift, Nat.pos_iff_ne_zero.1 ht0, ↓reduceIte, h, ↓reduceDIte, stretchedPts,
      stretchedSeq]
    congr 2
    omega

/-- The parameters `τᵢ = 2^((d+2)^i)` are injective. -/
theorem stretched_param_injective (d : ℕ) :
    Function.Injective fun i : ℕ => (2 : ℝ) ^ ((d + 2) ^ i) := by
  intro i j h
  have h1 : (d + 2) ^ i = (d + 2) ^ j := by
    have := congrArg (Real.logb 2) h
    simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at this
    exact_mod_cast this
  exact Nat.pow_right_injective (by omega) h1

/-- **General position** of the stretched moment curve (in the sense of arXiv:2205.04776): any
`k ≤ d + 1` of the points are affinely independent. -/
theorem affineIndependent_stretchedPts {d N k : ℕ} (hk : k ≤ d + 1) (e : Fin k ↪ Fin N) :
    AffineIndependent ℝ (stretchedPts d N ∘ e) := by
  rw [affineIndependent_iff]
  intro s w hw hsum j hj
  set τ : Fin k → ℝ := fun a => (2 : ℝ) ^ ((d + 2) ^ (e a : ℕ)) with hτ
  set v : Fin k → ℝ := fun a => if a ∈ s then w a else 0 with hv
  have hinj : Function.Injective τ := fun a b h =>
    e.injective (Fin.ext (stretched_param_injective d h))
  have hv0 : v = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun i => ?_
    have hsum' : ∀ f : Fin k → ℝ, ∑ a, v a * f a = ∑ a ∈ s, w a * f a := fun f => by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ s)]
      simp only [hv, ite_mul, zero_mul]
      rw [sum_ite_of_true (fun a ha => (mem_filter.1 ha).2),
        sum_ite_of_false (fun a ha => (mem_filter.1 ha).2), sum_const_zero, add_zero]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    rw [hsum']
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · have h1 : ∀ a, τ a ^ (i : ℕ) = 1 := fun a => by rw [h0, pow_zero]
      simpa only [h1, mul_one] using hw
    · have := congrFun hsum ⟨(i : ℕ) - 1, by omega⟩
      rw [Finset.sum_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, stretchedPts, stretchedSeq,
        Pi.zero_apply] at this
      rw [← this]
      refine sum_congr rfl fun a _ => ?_
      rw [hτ, ← pow_mul]
      congr 2
      rw [Nat.sub_add_cancel h0, mul_comm]
  have := congrFun hv0 j
  simpa [hv, hj] using this

/-- The convex hulls of the classes of `c` share a point if and only if there are nonnegative
weights `y`, with total weight `1` on each class, whose weighted class sums agree. -/
theorem exists_mem_convexHull_iff {n d r : ℕ} (x : Fin n → Fin d → ℝ) (c : Fin n → Fin r) :
    (∃ p : Fin d → ℝ, ∀ j, p ∈ convexHull ℝ (x '' {k | c k = j})) ↔
      ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i with c i = j, y i = 1) ∧
        ∀ j j' (s : Fin d), ∑ i with c i = j, y i * x i s = ∑ i with c i = j', y i * x i s := by
  constructor
  · rintro ⟨p, hp⟩
    have : ∀ j, ∃ w : Fin n → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k, k ∉ {k | c k = j} → w k = 0) ∧
        ∑ k, w k = 1 ∧ ∑ k, w k • x k = p := fun j => (mem_convexHull_image_iff _ _ _).1 (hp j)
    choose W hW0 hWA hW1 hWp using this
    have hsum : ∀ j (f : Fin n → ℝ), ∑ i with c i = j, W (c i) i * f i = ∑ i, W j i * f i :=
      fun j f => by
        rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [h]
        · rw [hWA j i h, zero_mul]
    refine ⟨fun i => W (c i) i, fun i => hW0 _ _, fun j => ?_, fun j j' s => ?_⟩
    · simpa using (hsum j 1).trans (by simpa using hW1 j)
    · rw [hsum j (fun i => x i s), hsum j' (fun i => x i s)]
      have h1 := congrFun (hWp j) s
      have h2 := congrFun (hWp j') s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
  · rintro ⟨y, hy0, hy1, hys⟩
    rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j0⟩⟩
    · exact ⟨0, fun j => isEmptyElim j⟩
    refine ⟨fun s => ∑ i with c i = j0, y i * x i s, fun j => ?_⟩
    rw [mem_convexHull_image_iff]
    refine ⟨fun k => if c k = j then y k else 0, fun k => ?_, fun k hk => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hy0 k
      · exact le_rfl
    · simp only [Set.mem_ofPred_eq] at hk
      simp [hk]
    · rw [← sum_filter]
      exact hy1 j
    · funext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul]
      rw [← sum_filter, hys j j0 s]

end TopComb
