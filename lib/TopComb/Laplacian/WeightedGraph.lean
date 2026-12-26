module

public import TopComb.Laplacian.HodgeAlgebra
public import TopComb.Simplicial.GapCriterion

/-!
# Spectral gaps of weighted graphs

A weighted graph on a finite set `V` is given by a symmetric function `w : V → V → ℝ` with
nonnegative values. The degree of a vertex is `deg w v = ∑_u w v u`, the energy of a function is
`energy w f = ½ ∑_{u, v} w u v (f u - f v)²`, and `normSq w f = ∑_v deg w v f(v)²`. The predicate
`HasGap w μ` says that `μ normSq w f ≤ energy w f` for all `f` with `∑_v deg w v f(v) = 0`; for a
graph without isolated vertices it says that the second eigenvalue of the normalized Laplacian is at
least `μ`.

For the weights `0` and `1` these are the notions of `TopComb.Simplicial.Garland` for simple graphs
(`hasGap_ofGraph_iff`).

* `HasGap.centered`: `μ (normSq w f - (∑_v deg w v f v)² / ∑_v deg w v) ≤ energy w f` for all `f`;
* `eq_of_energy_eq_zero`: a function of energy zero is constant on the connected components.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian.WeightedGraph

variable {V : Type*} [Fintype V] (w : V → V → ℝ)

/-- The degree of a vertex of a weighted graph. -/
def deg (v : V) : ℝ := ∑ u, w v u

/-- The energy `½ ∑_{u, v} w u v (f u - f v)²` of a function on the vertices. -/
def energy (f : V → ℝ) : ℝ := (∑ u, ∑ v, w u v * (f u - f v) ^ 2) / 2

/-- The square of the norm of a function on the vertices, weighted by the degrees. -/
def normSq (f : V → ℝ) : ℝ := ∑ v, deg w v * f v ^ 2

/-- The weighted graph `w` has spectral gap at least `μ`. -/
def HasGap (μ : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ v, deg w v * f v = 0 → μ * normSq w f ≤ energy w f

variable {w}

theorem deg_nonneg (h0 : ∀ u v, 0 ≤ w u v) (v : V) : 0 ≤ deg w v :=
  Finset.sum_nonneg fun _ _ => h0 _ _

theorem normSq_nonneg (h0 : ∀ u v, 0 ≤ w u v) (f : V → ℝ) : 0 ≤ normSq w f :=
  Finset.sum_nonneg fun v _ => mul_nonneg (deg_nonneg h0 v) (sq_nonneg _)

theorem energy_nonneg (h0 : ∀ u v, 0 ≤ w u v) (f : V → ℝ) : 0 ≤ energy w f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (h0 _ _) (sq_nonneg _)) zero_le_two

theorem HasGap.mono {μ ν : ℝ} (h0 : ∀ u v, 0 ≤ w u v) (h : HasGap w μ) (hν : ν ≤ μ) :
    HasGap w ν := fun f hf =>
  (mul_le_mul_of_nonneg_right hν (normSq_nonneg h0 f)).trans (h f hf)

/-- The energy is `normSq w f - ∑_{u, v} w u v f(u) f(v)`. -/
theorem energy_eq_sub (hs : ∀ u v, w u v = w v u) (f : V → ℝ) :
    energy w f = normSq w f - ∑ u, f u * ∑ v, w u v * f v := by
  have h1 : ∑ u, ∑ v, w u v * f u ^ 2 = normSq w f :=
    Finset.sum_congr rfl fun u _ => by rw [deg, Finset.sum_mul]
  have h2 : ∑ u, ∑ v, w u v * f v ^ 2 = normSq w f := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hs]
  have h3 : ∑ u, ∑ v, w u v * (f u - f v) ^ 2 =
      ∑ u, ∑ v, w u v * f u ^ 2 + ∑ u, ∑ v, w u v * f v ^ 2 -
        2 * ∑ u, f u * ∑ v, w u v * f v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [energy, h3, h1, h2]
  ring

/-- The inequality of the spectral gap for functions whose mean need not be zero. -/
theorem HasGap.centered (h0 : ∀ u v, 0 ≤ w u v) {μ : ℝ} (h : HasGap w μ) (f : V → ℝ) :
    μ * (normSq w f - (∑ v, deg w v * f v) ^ 2 / ∑ v, deg w v) ≤ energy w f := by
  set T := ∑ v, deg w v with hT
  set m := ∑ v, deg w v * f v with hm
  rcases eq_or_ne T 0 with hT0 | hT0
  · have h1 : ∀ v, deg w v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => deg_nonneg h0 v).1 hT0 v (Finset.mem_univ v)
    have h2 : normSq w f = 0 := Finset.sum_eq_zero fun v _ => by rw [h1, zero_mul]
    rw [h2, hT0, div_zero, sub_zero, mul_zero]
    exact energy_nonneg h0 f
  · have h1 : ∑ v, deg w v * (f v - m / T) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [← hT, ← hm, mul_div_cancel₀ _ hT0, sub_self]
    have h2 : normSq w (fun v => f v - m / T) = normSq w f - m ^ 2 / T := by
      have h3 : normSq w (fun v => f v - m / T) =
          normSq w f - 2 * (m / T) * m + (m / T) ^ 2 * T := by
        rw [normSq, normSq, hm, hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [h3]
      field_simp
      ring
    have h3 : energy w (fun v => f v - m / T) = energy w f := by
      simp only [energy, sub_sub_sub_cancel_right]
    rw [← h2, ← h3]
    exact h _ h1

/-- A function of energy zero takes the same value at the ends of every edge. -/
theorem eq_of_energy_eq_zero (h0 : ∀ u v, 0 ≤ w u v) {f : V → ℝ} (hf : energy w f = 0) {u v : V}
    (huv : w u v ≠ 0) : f u = f v := by
  have h1 : ∑ u, ∑ v, w u v * (f u - f v) ^ 2 = 0 := by
    rw [energy, div_eq_zero_iff] at hf
    exact hf.resolve_right two_ne_zero
  have h2 : ∀ u v, 0 ≤ w u v * (f u - f v) ^ 2 := fun u v => mul_nonneg (h0 u v) (sq_nonneg _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => Finset.sum_nonneg fun v _ => h2 u v).1 h1
    u (Finset.mem_univ u)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h2 u v).1 h3 v (Finset.mem_univ v)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h4).resolve_left huv))

/-! ### Simple graphs -/

open Classical in
/-- The weights `0` and `1` of a simple graph. -/
def ofGraph (G : SimpleGraph V) (u v : V) : ℝ := if G.Adj u v then 1 else 0

omit [Fintype V] in
theorem ofGraph_nonneg (G : SimpleGraph V) (u v : V) : 0 ≤ ofGraph G u v := by
  rw [ofGraph]; split_ifs <;> norm_num

theorem deg_ofGraph (G : SimpleGraph V) (v : V) : deg (ofGraph G) v = Spectral.deg G v := by
  simp only [deg, ofGraph, Spectral.deg]

theorem energy_ofGraph (G : SimpleGraph V) (f : V → ℝ) :
    energy (ofGraph G) f = Spectral.energy G f := by
  simp only [energy, ofGraph, Spectral.energy, ite_mul, one_mul, zero_mul]

/-- For simple graphs the spectral gap is the one used in Garland's method for unweighted
complexes. -/
theorem hasGap_ofGraph_iff {G : SimpleGraph V} {μ : ℝ} :
    HasGap (ofGraph G) μ ↔ Spectral.HasGap G μ := by
  simp only [HasGap, Spectral.HasGap, normSq, Spectral.degNormSq, deg_ofGraph, energy_ofGraph]

end TopComb.Laplacian.WeightedGraph
