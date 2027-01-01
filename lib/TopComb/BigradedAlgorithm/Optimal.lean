module

public import TopComb.BigradedAlgorithm.Complexity
public import TopComb.MatrixLower.Transfer

/-! # Worst-case cost of minimal presentations and resolutions -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

open Filter Asymptotics CategoryTheory MatrixLower

variable [Fintype I] [Fintype J] [Fintype L] {n m : ℕ} {ω : ℝ}

/-- Theorem 15. Work and output of the algorithm on a free chain complex
with both matrices bounded by `n`. -/
def compute (ω : ℝ) (A : Matrix I J K) (P : Boundary K J L)
    (chain : A * P.mat = 0) (_hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n)
    (hl : Fintype.card L ≤ n) : Solution (homology A P) n × ℕ :=
  (solve A P chain hj hl, ⌈Work.solveCost ω n A P chain⌉₊)

theorem compute_le (h : 2 < ω) (hn : 0 < n) (A : Matrix I J K)
    (P : Boundary K J L) (chain : A * P.mat = 0)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) (hl : Fintype.card L ≤ n) :
    ((compute ω A P chain hi hj hl).2 : ℝ) ≤ (Work.multiplier ω + 1) * n ^ ω := by
  have hpos := Work.multiplier_pos h
  have hq : 1 ≤ (n : ℝ) ^ ω :=
    Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
  have hr := Work.solve_le h hn A P chain hi hj hl
  have he := Nat.ceil_mono hr
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ Work.multiplier ω * (n : ℝ) ^ ω)
  exact (Nat.cast_le.mpr he).trans (hc.le.trans (by linarith))

/-- The finite-size cost set includes smaller inputs and the empty computation. -/
def costs (K : Type u) [Field K] (ω : ℝ) (m : ℕ) : Set ℝ :=
  {x | x = 0 ∨ ∃ (n : ℕ) (_ : 0 < n) (_ : n ≤ m)
    (I J L : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype L)
    (A : Matrix I J K) (P : Boundary K J L) (h : A * P.mat = 0)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) (hl : Fintype.card L ≤ n),
    x = (compute ω A P h hi hj hl).2}

/-- Nondecreasing worst-case time in the operation model. -/
def worst (K : Type u) [Field K] (ω : ℝ) (m : ℕ) := sSup (costs K ω m)

variable (K) in
theorem costs_bound (h : 2 < ω) (m : ℕ) :
    (Work.multiplier ω + 1) * m ^ ω ∈ upperBounds (costs K ω m) := by
  have hpos := Work.multiplier_pos h
  rintro x (rfl | ⟨n, hn, hnm, I, J, L, i, j, l, A, P, hz, hi, hj, hl, rfl⟩)
  · positivity
  exact (compute_le h hn A P hz hi hj hl).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnm)
      (by linarith)) (by positivity))

variable (K) in
theorem worst_mono (h : 2 < ω) : Monotone (worst K ω) := by
  intro m l hml
  apply csSup_le_csSup ⟨_, costs_bound K h _⟩ ⟨0, Or.inl rfl⟩
  rintro x (hx | ⟨n, hn, hnm, data⟩)
  · exact .inl hx
  exact .inr ⟨n, hn, hnm.trans hml, data⟩

variable (K) in
theorem worst_le (h : 2 < ω) : worst K ω =O[atTop] (fun n : ℕ => (n : ℝ)^ω) := by
  refine isBigO_iff.mpr ⟨Work.multiplier ω + 1, Eventually.of_forall fun n => ?_⟩
  have hp : 0 ≤ worst K ω n := le_csSup ⟨_, costs_bound K h _⟩ (Or.inl rfl)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (by positivity)]
  exact csSup_le ⟨0, Or.inl rfl⟩ (costs_bound K h n)

/-- The one-call algorithm specialized to the inputs in Figure 6. -/
def specialize (K : Type u) [Field K] (ω : ℝ) : Solver K := by
  intro n _ E D
  let P := input E D
  let A : Matrix Empty (Index n) K := 0
  have chain : A * P.mat = 0 := Matrix.zero_mul _
  let run := compute ω A P chain
    (show Fintype.card Empty ≤ 2*n+1 by simp) (card_index n).le (card_index n).le
  let Q := run.1
  exact ⟨{
    I := Q.rows
    J := Q.cols
    Q := Q.out
    correct := ⟨Q.aug.transport (zeroPresentation (I := Empty) P).iso.symm⟩
    minimal := Q.minimal
  }, run.2⟩

theorem specialize_bound (h : 2 < ω) : Bounds (specialize K ω) (worst K ω) := by
  intro n hn E D
  apply le_csSup ⟨_, costs_bound K h _⟩
  exact .inr ⟨2*n+1, by omega, le_rfl, Empty, Index n, Index n,
    inferInstance, inferInstance, inferInstance, 0, input E D, Matrix.zero_mul _, by simp,
    (card_index n).le, (card_index n).le, rfl⟩

/-- Theorem 19. The lower hypothesis is the multiplication lower bound
applied to the specific one-call multiplication algorithm. -/
theorem theorem19 (h : 2 < ω)
    (hm : MultiplicationLower ω (specialize K ω)) :
    worst K ω =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ ω) :=
  theorem19_of_upper h hm (specialize_bound h) (worst_mono K h) (worst_le K h)

end TopComb.BigradedAlgorithm
