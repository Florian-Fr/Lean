module

public import TopComb.Discontinuity.AngularSphere
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# The spherical Jung bound in finite-dimensional inner product spaces

A set of unit vectors whose pairwise inner products exceed `-1 / dim E` has convex hull
disjoint from the origin. Equivalently, angular diameter strictly below the regular-simplex
angle prevents a convex combination from vanishing. This is the spherical Jung estimate used
in Theorems 3.3, 3.11, and 4.3 of arXiv:2511.07636.
-/

noncomputable section

namespace TopComb.Discontinuity

open Set Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The spherical Jung bound at the origin in an arbitrary finite-dimensional real inner
product space, including a subspace equipped with its induced inner product. -/
theorem zero_notMem_convexHull_of_inner_finrank (hdim : 0 < Module.finrank ℝ E) {A : Set E}
    (unit : ∀ x ∈ A, ‖x‖ = 1)
    (pair : ∀ x ∈ A, ∀ y ∈ A, -1 / (Module.finrank ℝ E : ℝ) < inner ℝ x y) :
    0 ∉ convexHull ℝ A := by
  classical
  let m := Module.finrank ℝ E
  have hm : (0 : ℝ) < m := by exact_mod_cast hdim
  intro hzero
  obtain ⟨ι, _, z, w, subset, ind, hpos, mass, hz⟩ :=
    eq_pos_convex_span_of_mem_convexHull hzero
  have mem (i : ι) : z i ∈ A := subset ⟨i, rfl⟩
  have count : Fintype.card ι ≤ m + 1 :=
    ind.card_le_finrank_succ.trans (Nat.succ_le_succ (vectorSpan ℝ (Set.range z)).finrank_le)
  have huniv : (univ : Finset ι).Nonempty := by
    by_contra! h
    simp [h] at mass
  have small (i : ι) : w i * ((m : ℝ) + 1) < 1 := by
    let L (j : ι) := w j * ((m : ℝ) * inner ℝ (z i) (z j) + 1)
    have positivity (j : ι) : 0 < L j := by
      have h := (div_lt_iff₀ hm).mp (pair _ (mem i) _ (mem j))
      exact mul_pos (hpos _) (by linarith)
    have row : ∑ j, w j * inner ℝ (z i) (z j) = 0 := by
      have h := congrArg (inner ℝ (z i)) hz
      simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using h
    have sum : ∑ j, L j = 1 := by
      calc
        _ = ∑ j, ((m : ℝ) * (w j * inner ℝ (z i) (z j)) + w j) := by
          apply sum_congr rfl
          intro j _
          dsimp [L]
          ring
        _ = 1 := by rw [sum_add_distrib, ← mul_sum, row, mass]; ring
    have diag : L i = w i * ((m : ℝ) + 1) := by
      unfold L
      rw [inner_self_eq_one_of_norm_eq_one (unit _ (mem i))]
      ring
    by_cases other : ∃ j, j ≠ i
    · obtain ⟨j, hj⟩ := other
      simpa only [diag, sum] using single_lt_sum hj (mem_univ i) (mem_univ j)
        (positivity j) (fun j _ _ => (positivity j).le)
    · have hu : (univ : Finset ι) = {i} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact by_contra fun h => other ⟨j, h⟩
      rw [hu, sum_singleton] at hz
      have nz : z i ≠ 0 := by intro eq; simpa [eq] using unit _ (mem i)
      exact False.elim ((smul_ne_zero (hpos i).ne' nz) hz)
  have lt := sum_lt_sum_of_nonempty huniv fun i _ => small i
  rw [← sum_mul, mass, one_mul] at lt
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at lt
  have upper : (Fintype.card ι : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast count
  linarith

/-- Angular separation below the regular-simplex angle excludes the origin from the convex
hull of the corresponding unit vectors. -/
theorem zero_notMem_convexHull_of_dist_lt (hdim : 0 < Module.finrank ℝ E)
    {A : Set (AngSphere E)}
    (pair : ∀ x ∈ A, ∀ y ∈ A,
      dist x y < Real.arccos (-1 / (Module.finrank ℝ E : ℝ))) :
    0 ∉ convexHull ℝ ((fun x : AngSphere E => (x : E)) '' A) := by
  apply zero_notMem_convexHull_of_inner_finrank hdim
  · rintro _ ⟨x, _, rfl⟩
    exact x.coe_norm
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := pair x hx y hy
    rw [AngSphere.dist_eq_arccos] at h
    exact lt_of_not_ge (fun hle => h.not_ge (Real.arccos_le_arccos hle))

/-- A common strict upper bound on angular diameters suffices for the spherical Jung bound. -/
theorem zero_notMem_convexHull_of_dist_le (hdim : 0 < Module.finrank ℝ E)
    {A : Set (AngSphere E)} {θ : ℝ}
    (hθ : θ < Real.arccos (-1 / (Module.finrank ℝ E : ℝ)))
    (pair : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ θ) :
    0 ∉ convexHull ℝ ((fun x : AngSphere E => (x : E)) '' A) :=
  zero_notMem_convexHull_of_dist_lt hdim fun x hx y hy => (pair x hx y hy).trans_lt hθ

end TopComb.Discontinuity
