module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Pór's universality theorem: basic definitions

Vocabulary for the formalization of the part of Pór's Theorem 1.6 [Pór, *Universality of vector
sequences and universality of Tverberg partitions*, arXiv:1805.07197] that the affine
AP-conjecture uses: every colorful partition occurs as a Tverberg partition in every long enough
generic sequence of points.

A *sequence* of length `N` is a map `u : Fin N → ℕ → ℝ`; `u i t` is coordinate `t` of the `i`th
vector. Only the first `D` coordinates matter; using `ℕ` for coordinates makes prefixes and the
insertion of new coordinates free of casts.

* `OrdQ q D u`: the first `D` coordinate sequences are positive and *ordered `q`-increasing*: for
  positions `i < j` and coordinates `t + 1 < D`,
  `u j (t+1) / u j t > q · u i (t+1) / u i t`. This is Pór's "ordered and `q`-increasing"
  (Section 2), for all pairs of positions rather than consecutive ones (we only use a factor `q`).
* `prefMat u s`: the `p × p` matrix of the first `p` coordinates of the vectors `u (s a)`.
* `GP p u`: any `p` distinct vectors of `u`, cut to their first `p` coordinates, are linearly
  independent (`det ≠ 0`). Pór's "general position" of the `p`-dimensional prefix sequence.
* `lift x`: the vectors `(1, x i)` of a sequence of points `x i ∈ ℝ^d`.
-/

noncomputable section

namespace AdmissiblePrescribable

/-- The first `D` coordinates of `u` are positive and ordered `q`-increasing. -/
def OrdQ (q : ℝ) (D : ℕ) {n : ℕ} (u : Fin n → ℕ → ℝ) : Prop :=
  (∀ i, ∀ t < D, 0 < u i t) ∧
    ∀ i j : Fin n, i < j → ∀ t, t + 1 < D → q * (u i (t + 1) * u j t) < u j (t + 1) * u i t

/-- The `p × p` matrix whose row `a` is the first `p` coordinates of `u (s a)`. -/
def prefMat {N : ℕ} (u : Fin N → ℕ → ℝ) {p : ℕ} (s : Fin p → Fin N) : Matrix (Fin p) (Fin p) ℝ :=
  fun a t => u (s a) t

/-- Any `p` distinct vectors of `u`, cut to their first `p` coordinates, are linearly
independent. -/
def GP (p : ℕ) {N : ℕ} (u : Fin N → ℕ → ℝ) : Prop :=
  ∀ s : Fin p → Fin N, Function.Injective s → (prefMat u s).det ≠ 0

/-- The vectors `(1, x i) ∈ ℝ^{d+1}` (coordinates `≥ d + 1` are `0`). -/
def lift {M d : ℕ} (x : Fin M → Fin d → ℝ) : Fin M → ℕ → ℝ := fun i t =>
  if t = 0 then 1 else if h : t - 1 < d then x i ⟨t - 1, h⟩ else 0

theorem lift_zero {M d : ℕ} (x : Fin M → Fin d → ℝ) (i : Fin M) : lift x i 0 = 1 := by
  simp [lift]

theorem lift_succ {M d : ℕ} (x : Fin M → Fin d → ℝ) (i : Fin M) (s : Fin d) :
    lift x i (s + 1) = x i s := by
  simp [lift, s.isLt]

end AdmissiblePrescribable
