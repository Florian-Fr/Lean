module

public import TopComb.KTheory.Clutching.Idempotent
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Lifting paths of idempotents to paths of invertible matrices

A continuous family of idempotent matrices `e(y, t)` on `Y × [0, 1]`, `Y` compact, is conjugate
to its restriction to `t = 0` by a continuous family of invertible matrices `V(y, t)` with
`V(y, 0) = 1` (the covering homotopy property of vector bundles; Atiyah, *K-Theory*, Lemma 1.4.3,
in the form for idempotents). The proof is explicit: for idempotents `p`, `q`, the matrix
`v(p, q) = p q + (1 - p)(1 - q)` satisfies `v q = p v`, `v(p, p) = 1`, and is invertible when `p`
and `q` are close; by compactness one step `1 / n` is small enough uniformly in `y`, and `V` is the
product of the `n` matrices `v(e(y, min(t, (k + 1)/n)), e(y, min(t, k/n)))`.

* `TopComb.KTheory.exists_lift_idem`: the lifting theorem.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The matrix `p q + (1 - p)(1 - q)`, which maps the range of `q` to that of `p` and the range
of `1 - q` to that of `1 - p`. -/
def transportMat (p q : Matrix α α ℂ) : Matrix α α ℂ := p * q + (1 - p) * (1 - q)

theorem transportMat_self {p : Matrix α α ℂ} (hp : p * p = p) : transportMat p p = 1 := by
  simp only [transportMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hp]
  abel

theorem transportMat_mul {p q : Matrix α α ℂ} (hp : p * p = p) (hq : q * q = q) :
    transportMat p q * q = p * transportMat p q := by
  simp only [transportMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, hp, hq]
  simp only [← Matrix.mul_assoc, hp]
  abel

theorem continuous_transportMat : Continuous fun pq : Matrix α α ℂ × Matrix α α ℂ =>
    transportMat pq.1 pq.2 := by
  unfold transportMat; fun_prop

/-- Clamping `t ∈ [0, 1]` below `s ≥ 0`. -/
def clampMin (s : ℝ) (hs : 0 ≤ s) (t : unitInterval) : unitInterval :=
  ⟨min (t : ℝ) s, le_min t.2.1 hs, (min_le_left _ _).trans t.2.2⟩

theorem continuous_clampMin (s : ℝ) (hs : 0 ≤ s) : Continuous (clampMin s hs) :=
  Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _

theorem abs_min_sub_min_le (t a b : ℝ) : |min t a - min t b| ≤ |a - b| := by
  have := abs_min_sub_min_le_max t a t b
  simpa using this

/-- Uniform step size: an open condition holding on the diagonal of `[0, 1]²` holds for all
`|s - t| < δ`, uniformly over a compact parameter space. -/
theorem exists_pos_of_diag {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (G : C(Y × unitInterval × unitInterval, ℂ)) (hG : ∀ y t, G (y, t, t) ≠ 0) :
    ∃ δ > 0, ∀ y (s t : unitInterval), |(s : ℝ) - t| < δ → G (y, s, t) ≠ 0 := by
  set K := {p : Y × unitInterval × unitInterval | G p = 0}
  have hK : IsCompact K := (isClosed_eq G.continuous continuous_const).isCompact
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨1, one_pos, fun y s t _ h0 => ?_⟩
    have : (y, s, t) ∈ K := h0
    rw [hK0] at this; exact this
  · have hf : Continuous fun p : Y × unitInterval × unitInterval => |(p.2.1 : ℝ) - p.2.2| := by
      fun_prop
    obtain ⟨⟨y₀, s₀, t₀⟩, hp₀, hmin⟩ := hK.exists_isMinOn hKne hf.continuousOn
    refine ⟨|(s₀ : ℝ) - t₀|, ?_, fun y s t hst h0 => ?_⟩
    · refine abs_pos.2 (sub_ne_zero.2 fun h => ?_)
      have heq : s₀ = t₀ := Subtype.ext h
      subst heq
      exact hG y₀ s₀ hp₀
    · exact (not_lt.2 (hmin (show (y, s, t) ∈ K from h0))) hst

variable {Y : Type*} [TopologicalSpace Y]

/-- The partial products `v_{k-1} ⋯ v_0` of the lifting construction with `n` steps. -/
def liftProd (e : C(Y × unitInterval, Matrix α α ℂ)) (n : ℕ) :
    ℕ → Y × unitInterval → Matrix α α ℂ
  | 0 => fun _ => 1
  | k + 1 => fun p =>
      transportMat (e (p.1, clampMin ((k + 1 : ℕ) / n) (by positivity) p.2))
        (e (p.1, clampMin (k / n) (by positivity) p.2)) * liftProd e n k p

theorem continuous_liftProd (e : C(Y × unitInterval, Matrix α α ℂ)) (n k : ℕ) :
    Continuous (liftProd e n k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    refine Continuous.matrix_mul ?_ ih
    refine continuous_transportMat.comp (Continuous.prodMk ?_ ?_) <;>
      exact e.continuous.comp (continuous_fst.prodMk ((continuous_clampMin _ _).comp
        continuous_snd))

/-- **Lifting paths of idempotents.** A continuous family of idempotents `e` on `Y × [0, 1]`,
`Y` compact, is conjugate to `e(·, 0)` by a continuous family of invertible matrices `V` with
`V(·, 0) = 1`. -/
theorem exists_lift_idem [CompactSpace Y] (e : C(Y × unitInterval, Matrix α α ℂ))
    (he : ∀ p, e p * e p = e p) :
    ∃ V : C(Y × unitInterval, Matrix α α ℂ), (∀ p, (V p).det ≠ 0) ∧ (∀ y, V (y, 0) = 1) ∧
      ∀ y t, V (y, t) * e (y, 0) = e (y, t) * V (y, t) := by
  -- the determinant of `v(e(y, s), e(y, t))`
  let G : C(Y × unitInterval × unitInterval, ℂ) :=
    ⟨fun p => (transportMat (e (p.1, p.2.1)) (e (p.1, p.2.2))).det, by
      refine Continuous.matrix_det (continuous_transportMat.comp (Continuous.prodMk ?_ ?_))
      · exact e.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      · exact e.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩
  obtain ⟨δ, hδ, hG⟩ := exists_pos_of_diag G fun y t => by
    simp [G, transportMat_self (he (y, t))]
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N := n + 1 with hN
  have hstep : ∀ (k : ℕ) (t : unitInterval),
      |((clampMin ((k + 1 : ℕ) / N) (by positivity) t : unitInterval) : ℝ) -
        (clampMin (k / N) (by positivity) t : unitInterval)| < δ := by
    intro k t
    refine (abs_min_sub_min_le _ _ _).trans_lt ?_
    rw [Nat.cast_succ, add_div, add_sub_cancel_left, one_div, abs_of_pos (by positivity)]
    simpa [hN, one_div] using hn
  have hdet : ∀ k p, (liftProd e N k p).det ≠ 0 := by
    intro k p
    induction k with
    | zero => simp [liftProd]
    | succ k ih =>
      simp only [liftProd, Matrix.det_mul]
      exact mul_ne_zero (hG p.1 _ _ (hstep k p.2)) ih
  have hzero : ∀ k y, liftProd e N k (y, 0) = 1 := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [liftProd, ih, Matrix.mul_one]
      have h1 : clampMin ((k + 1 : ℕ) / N) (by positivity) (0 : unitInterval) = 0 :=
        Subtype.ext (by simp only [clampMin]; exact min_eq_left (by positivity))
      have h2 : clampMin (k / N) (by positivity) (0 : unitInterval) = 0 :=
        Subtype.ext (by simp only [clampMin]; exact min_eq_left (by positivity))
      rw [h1, h2, transportMat_self (he _)]
  have hconj : ∀ k y t, liftProd e N k (y, t) * e (y, 0) =
      e (y, clampMin (k / N) (by positivity) t) * liftProd e N k (y, t) := by
    intro k y t
    induction k with
    | zero =>
      have h0 : clampMin (((0 : ℕ) : ℝ) / N) (by positivity) t = 0 :=
        Subtype.ext (by simp [clampMin, min_eq_right t.2.1])
      simp only [liftProd, Matrix.one_mul, Matrix.mul_one]
      rw [h0]
    | succ k ih =>
      simp only [liftProd]
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, transportMat_mul (he _) (he _),
        Matrix.mul_assoc]
  refine ⟨⟨liftProd e N N, continuous_liftProd e N N⟩, fun p => hdet N p, fun y => hzero N y,
    fun y t => ?_⟩
  have hclamp : clampMin ((N : ℕ) / N) (by positivity) t = t :=
    Subtype.ext (by simp [clampMin, min_eq_left t.2.2])
  have := hconj N y t
  rw [hclamp] at this
  exact this

end TopComb.KTheory
