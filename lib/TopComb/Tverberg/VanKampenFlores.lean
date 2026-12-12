module

public import TopComb.Tverberg.NumberBasic

@[expose] public section

/-!
# Generalized van Kampen–Flores from topological Tverberg

The constraint argument in arXiv:1510.07984, Theorem 3.2, works whenever
topological Tverberg holds in one higher target dimension. No prime-power
assumption is needed for this implication. We use `skelWeight`, which is
continuous and vanishes exactly on the requested skeleton, as the additional
coordinate.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N k : ℕ}

/-- Pigeonhole for arbitrary vertex bounds: a disjoint family has a face of
dimension at most `k` if `N + 2 ≤ r(k + 2)`. -/
theorem exists_card_le_of_disjoint_le (hN : N + 2 ≤ r * (k + 2))
    (σ : Fin r → Finset (Fin (N + 1)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) :
    ∃ i, (σ i).card ≤ k + 1 := by
  by_contra hc
  push Not at hc
  have hsum : ∑ i, (σ i).card ≤ N + 1 := by
    rw [← card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    exact (card_le_univ _).trans (by simp)
  have hlarge : ∑ _i : Fin r, (k + 2) ≤ ∑ i, (σ i).card :=
    sum_le_sum fun i _ => hc i
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlarge
  omega

/-- The constraint implication for any simplex satisfying the pigeonhole
bound. A Tverberg theorem in dimension `d + 1` forces coincidence on the
`k`-skeleton in dimension `d`. -/
theorem topPrescribableAt_skel_of_tverbergAt_of_le
    (hN : N + 2 ≤ r * (k + 2)) (h : TverbergAt r (d + 1) N) :
    TopPrescribableAt r d N (fun _ => k) := by
  intro f hf
  let F : (Fin (N + 1) → ℝ) → Fin (d + 1) → ℝ :=
    fun x j => if hj : (j : ℕ) < d then f x ⟨j, hj⟩ else skelWeight k x
  have hF : ContinuousOn F (Simplex N) := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases hj : (j : ℕ) < d
    · simp only [F, hj]
      exact (continuous_apply _).comp_continuousOn hf
    · simp only [F, hj]
      exact (continuous_skelWeight k).continuousOn
  obtain ⟨σ, _, hdisj, y, hy⟩ := h F hF
  simp only [Set.mem_image] at hy
  choose x hx hxy using hy
  obtain ⟨i₀, hi₀⟩ := exists_card_le_of_disjoint_le hN σ hdisj
  have hlast : ∀ i, skelWeight k (x i) = y (Fin.last d) := fun i => by
    have := congrFun (hxy i) (Fin.last d)
    simpa [F] using this
  have hzero : ∀ i, skelWeight k (x i) = 0 := fun i => by
    rw [hlast i, ← hlast i₀]
    exact skelWeight_eq_zero ((card_le_card (hx i₀).2).trans hi₀)
  refine ⟨fun i => supp (x i), ⟨fun i =>
    ⟨supp_nonempty_of_mem_Simplex (hx i).1,
      card_supp_le_of_skelWeight_eq_zero (hx i).1.1 (hzero i)⟩,
    fun i j hij => (hdisj i j hij).mono (hx i).2 (hx j).2⟩,
    ⟨fun j => y (Fin.castSucc j), fun i =>
      ⟨x i, mem_face_supp (hx i).1, ?_⟩⟩⟩
  funext j
  have := congrFun (hxy i) (Fin.castSucc j)
  simpa [F] using this

/-- The essential conclusion after Theorem 3.2 of arXiv:1510.07984:
topological Tverberg in dimension `d + 1` implies generalized
van Kampen–Flores in dimension `d`, for the same multiplicity. -/
theorem topPrescribableAt_skel_of_tverbergAt (hr : 1 ≤ r)
    (hk : (r - 1) * d ≤ r * k)
    (h : TverbergAt r (d + 1) ((r - 1) * (d + 2))) :
    TopPrescribableAt r d ((r - 1) * (d + 2)) (fun _ => k) := by
  apply topPrescribableAt_skel_of_tverbergAt_of_le (h := h)
  have hsub : r - 1 + 1 = r := Nat.sub_add_cancel hr
  nlinarith

/-- Generalized van Kampen–Flores in every target dimension (Theorem 3.2).
The integer inequality is equivalent to the paper's ceiling bound for
positive `r`. -/
theorem van_kampen_flores_general (hpp : IsPrimePow r)
    (hk : (r - 1) * d ≤ r * k) :
    TopPrescribableAt r d ((r - 1) * (d + 2)) (fun _ => k) := by
  exact topPrescribableAt_skel_of_tverbergAt (by have := hpp.two_le; omega) hk
    (tverbergAt_of_isPrimePow hpp (by simp [Nat.add_assoc]))

end TopComb
