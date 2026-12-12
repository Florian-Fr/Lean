module

public import ProjectiveCodes.Main
public import TopComb.OddMaps.Caratheodory

@[expose] public section

/-!
# The Carathéodory number

Corollaries 4.1 and 4.4 of arXiv:2106.14677 at the Carathéodory number `caraNum`.
Continuity is required for the compactness argument at the infimum. The projective-code
version in `Main` applies to arbitrary functions.
-/

noncomputable section
open scoped BigOperators
open TopComb TopComb.Rips TopComb.OddMaps
namespace ProjectiveCodes

/-- Corollary 4.1 of arXiv:2106.14677: the projective-code upper bound for the antipodal
Carathéodory number. -/
theorem corollary_4_1 {d n : ℕ} (hn : 1 ≤ n) :
    caraNum d n ≤ Real.pi - projCode d (n+1) :=
  caraNum_le_of_code hn le_rfl

/-- Corollary 4.4 of arXiv:2106.14677 at the Carathéodory number `c_n(S^d)`, for a continuous
map. Both antipodal hulls use the same coefficients. -/
theorem corollary_4_4_cara {d n : ℕ} (f : C(S d, Fin n → ℝ)) {δ : ℝ}
    (hδ : caraNum d n ≤ δ) :
    ∃ (X : Finset (S d)) (w : S d → ℝ), X.Nonempty ∧ X.card ≤ n + 1 ∧
      (∀ a ∈ X, 0 < w a) ∧ (∑ a ∈ X, w a = 1) ∧
      (∀ a ∈ X, ∀ b ∈ X, θ a b ≤ δ) ∧
      ∑ a ∈ X, w a • f a = ∑ a ∈ X, w a • f (-a) := by
  let F : C(S d, Fin n → ℝ) := ⟨fun x => f x - f (-x), by fun_prop⟩
  have hF : ∀ x, F (-x) = -F x := by intro x; simp [F]
  obtain ⟨X, w, hX, hc, hw, hs, hd, hz⟩ := exists_at_caraNum F hF
  refine ⟨X, w, hX, hc, hw, hs, fun a ha b hb => (hd a ha b hb).trans hδ, ?_⟩
  simpa [F, smul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hz

/-- Corollary 4.4 of arXiv:2106.14677 at `c_n(S^d)`, convex-hull form. -/
theorem corollary_4_4_cara_hulls {d n : ℕ} (f : C(S d, Fin n → ℝ)) {δ : ℝ}
    (hδ : caraNum d n ≤ δ) :
    ∃ X : Finset (S d), X.card ≤ n+1 ∧
      (∀ a ∈ X, ∀ b ∈ X, θ a b ≤ δ) ∧
      (convexHull ℝ (f '' (X : Set (S d))) ∩
        convexHull ℝ ((fun x => f (-x)) '' (X : Set (S d)))).Nonempty := by
  obtain ⟨X, w, _, hc, hw, hs, hd, he⟩ := corollary_4_4_cara f hδ
  refine ⟨X, hc, hd, ∑ a ∈ X, w a • f a, weighted_sum_mem_hull X w f
    (fun a ha => (hw a ha).le) hs, ?_⟩
  rw [he]
  exact weighted_sum_mem_hull X w (fun x => f (-x)) (fun a ha => (hw a ha).le) hs

end ProjectiveCodes
