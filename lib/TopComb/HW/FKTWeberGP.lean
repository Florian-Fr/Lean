module

public import TopComb.HW.FKTSlice
public import TopComb.PLTop.Whitney.Path

@[expose] public section

/-!
# Step B of Weber's theorem: dimensions of faces, and the dimension conditions of Lemma 5

* `card_le_of_subset_face`, `dimLE_closedFace`: an affinely independent set of points of `face T`
  has at most `#T` points, and `face T` has dimension at most `#T - 1`.
* `weber_gp_arith`: the dimension conditions of (vi) and (vii) in the proof of Weber's Lemma 5
  ([We67, §6]) hold for faces of dimension `≤ n` when `3n + 3 ≤ 2d`.
-/

noncomputable section

open Set Finset Module Metric Geometry

namespace TopComb.HW

variable {d : ℕ}

/-! ### Dimension of the link parts of the faces of `K` -/

section Weber

variable {N : ℕ}

/-- An affinely independent set of points of `face T` has at most `#T` points. -/
theorem card_le_of_subset_face {T : Finset (Fin (N + 1))} {s : Finset (Fin (N + 1) → ℝ)}
    (hs : AffineIndependent ℝ ((↑) : s → Fin (N + 1) → ℝ))
    (hsT : (s : Set (Fin (N + 1) → ℝ)) ⊆ face T) : #s ≤ #T := by
  classical
  have h1 : (s : Set (Fin (N + 1) → ℝ)) ⊆
      affineSpan ℝ ((T.image fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ) :
        Finset (Fin (N + 1) → ℝ)) : Set (Fin (N + 1) → ℝ)) := by
    intro x hx
    have hx' := hsT hx
    rw [face_eq_convexHull, ← Finset.coe_image] at hx'
    exact convexHull_subset_affineSpan _ hx'
  exact (hs.card_le_card_of_subset_affineSpan h1).trans Finset.card_image_le

/-- A closed face `T` has dimension `≤ #T - 1`. -/
theorem dimLE_closedFace (T : Finset (Fin (N + 1))) : DimLE (face T) ((#T : ℤ) - 1) := by
  classical
  rw [face_eq_convexHull, ← Finset.coe_image]
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.image_empty, Finset.coe_empty, convexHull_empty]
    exact dimLE_empty _
  refine dimLE_of_subset (convexHull_subset_affineSpan _) ?_
  rw [direction_affineSpan]
  have := finrank_vectorSpan_image_finset_le (k := ℝ)
    (fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) T
    (n := #T - 1) (by have := hne.card_pos; omega)
  have := hne.card_pos
  omega

/-! ### (vii): Weber's `C₄` -/

/-- **The dimension conditions of (vi) and (vii) in the metastable range.** For faces `σ, τ, T`
of `K` with at most `n + 1` vertices, a common face with `#ρ ≥ 1` vertices and `3n + 3 ≤ 2d`:
with `k₃ = #σ + #τ - #ρ - 1 - d` (Weber's `p + q - r - m`, the dimension of `Y`) and the link
sphere of dimension `m - 1`, `m = d + 1 - #ρ`, the conditions of (vi) hold;
with `k₄ = #σ + #τ - #ρ - d` (Weber's `p + q - r - m + 1`, the dimension of `C₁ ∪ C₂ ∪ C₃`) those
of (vii) hold. -/
theorem weber_gp_arith {n d p q r t : ℕ} (hd : 3 * n + 3 ≤ 2 * d) (hp : p ≤ n + 1)
    (hq : q ≤ n + 1) (ht : t ≤ n + 1) (hr : 1 ≤ r) :
    2 * ((p : ℤ) + q - r - 1 - d) + 3 ≤ (d : ℤ) + 1 - r ∧
      (p : ℤ) + q - r - 1 - d + t + 1 ≤ d ∧
      2 * ((p : ℤ) + q - r - d) + 3 ≤ d ∧ (p : ℤ) + q - r - d + t + 1 ≤ d := by
  omega

end Weber

end TopComb.HW
