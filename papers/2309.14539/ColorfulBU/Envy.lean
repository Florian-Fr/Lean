module

public import ColorfulBU.Simplex
public import TopComb.FairDivision.KKM

@[expose] public section

/-!
# Colorful Brouwer inequalities

Theorem 4.7 of arXiv:2309.14539 gives a point of the simplex and a row-column transversal of
a stochastic matrix of continuous functions whose selected entries are at most the
corresponding simplex coordinates. The closed comparison sets form KKM covers.
-/

noncomputable section

open Set TopComb TopComb.FairDivision
open scoped BigOperators

namespace ColorfulBU

/-- The package's face `simplexFace J` of the simplex is the library's face
`TopComb.FairDivision.simplexFace J`, read on `SimplexPoint d`. -/
theorem simplexFace_eq_preimage {d : ℕ} (J : Finset (Fin (d + 1))) :
    ColorfulBU.simplexFace J = Subtype.val ⁻¹' TopComb.FairDivision.simplexFace J := by
  ext x
  exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩

private theorem exists_pos_coordinate_le {d : ℕ} (x y : SimplexPoint d) :
    ∃ j, y.val j ≤ x.val j ∧ 0 < x.val j := by
  classical
  by_contra hn
  have hlt (j : Fin (d + 1)) (hj : 0 < x.val j) : x.val j < y.val j :=
    lt_of_not_ge (fun hle => hn ⟨j, hle, hj⟩)
  have hle (j : Fin (d + 1)) : x.val j ≤ y.val j := by
    by_cases hj : 0 < x.val j
    · exact (hlt j hj).le
    · exact (le_of_not_gt hj).trans (y.property.1 j)
  have hex : ∃ j, 0 < x.val j := by
    by_contra h
    have hnonpos (j : Fin (d + 1)) : x.val j ≤ 0 :=
      le_of_not_gt (fun hj => h ⟨j, hj⟩)
    have hsum : ∑ j, x.val j ≤ 0 := Finset.sum_nonpos (fun j _ => hnonpos j)
    rw [x.property.2] at hsum
    exact (not_le_of_gt zero_lt_one) hsum
  obtain ⟨j, hj⟩ := hex
  have hsum : ∑ i, x.val i < ∑ i, y.val i :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ _, hlt j hj⟩
  rw [x.property.2, y.property.2] at hsum
  exact (lt_irrefl (1 : ℝ)) hsum

private def rowComparisonSet {d : ℕ}
    (f : C(SimplexPoint d, Fin (d + 1) → SimplexPoint d))
    (i j : Fin (d + 1)) : Set (Fin (d + 1) → ℝ) :=
  Subtype.val '' {x : SimplexPoint d | (f x i).val j ≤ x.val j}

private theorem isClosed_rowComparisonSet {d : ℕ}
    (f : C(SimplexPoint d, Fin (d + 1) → SimplexPoint d)) (i j : Fin (d + 1)) :
    IsClosed (rowComparisonSet f i j) := by
  have hleft : Continuous (fun x : SimplexPoint d => (f x i).val j) :=
    (continuous_apply j).comp
      (continuous_subtype_val.comp ((continuous_apply i).comp f.continuous))
  have hright : Continuous (fun x : SimplexPoint d => x.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  exact ((isClosed_le hleft hright).isCompact.image continuous_subtype_val).isClosed

private theorem rowComparisonSet_isKKMCover {d : ℕ}
    (f : C(SimplexPoint d, Fin (d + 1) → SimplexPoint d)) (i : Fin (d + 1)) :
    IsKKMCover (rowComparisonSet f i) := by
  apply (isKKMCover_iff _).mpr
  refine ⟨fun j => isClosed_rowComparisonSet f i j, ?_⟩
  intro x hx
  let y : SimplexPoint d := ⟨x, hx⟩
  obtain ⟨j, hj, hpos⟩ := exists_pos_coordinate_le y (f y i)
  exact ⟨j, ⟨y, hj, rfl⟩, hpos⟩

/-- Theorem 4.7 of arXiv:2309.14539: a continuous stochastic matrix on the simplex has a
row-column transversal bounded above by the corresponding coordinates of one point. -/
theorem theorem_4_7 {d : ℕ}
    (f : C(SimplexPoint d, Fin (d + 1) → SimplexPoint d)) :
    ∃ x : SimplexPoint d, ∃ π : Equiv.Perm (Fin (d + 1)),
      ∀ i, (f x i).val (π i) ≤ x.val (π i) := by
  obtain ⟨x, hx, π, hπ⟩ :=
    colorful_kkm (rowComparisonSet f) (rowComparisonSet_isKKMCover f)
  refine ⟨⟨x, hx⟩, π, fun i => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hπ i
  change (f y i).val (π i) ≤ y.val (π i) at hy
  have heq : y = (⟨x, hx⟩ : SimplexPoint d) := Subtype.ext hyx
  simpa only [heq] using hy

/-- Theorem 4.7 of arXiv:2309.14539, with the stochastic rows given as a family of maps. -/
theorem theorem_4_7_family {d : ℕ} (f : Fin (d + 1) → C(SimplexPoint d, SimplexPoint d)) :
    ∃ x : SimplexPoint d, ∃ π : Equiv.Perm (Fin (d + 1)),
      ∀ i, (f i x).val (π i) ≤ x.val (π i) := by
  exact theorem_4_7 ⟨fun x i => f i x, continuous_pi fun i => (f i).continuous⟩

end ColorfulBU
