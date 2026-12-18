module

public import TransversalEquipartitions.DiagonalObstruction
public import TransversalEquipartitions.DiagonalRestriction
public import TransversalEquipartitions.RealizeDiagonal

/-!
# The dimension bounds for the homotopies in Sections 5 and 6

When `N + 1 = 2m + e`, two different equivariant homotopy classes on the diagonal
give a pair of product maps. No equivariant nonvanishing homotopy on the non-free
part of either the product or the join can connect their restrictions.
-/

@[expose] public section

noncomputable section

open TopComb.Dihedral

namespace TransversalEquipartitions

/-- Two maps satisfying the hypotheses on both the whole product and the non-free
part, separated under all four homotopy relations in Propositions 5.3 and 6.2. -/
def HasSeparatedMaps (N m e : ℕ) : Prop :=
  ∃ (f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ) (g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ),
    IsD4Map f₁ g₁ ∧ IsD4Map f₂ g₂ ∧ IsD4MapOn f₁ g₁ ∧ IsD4MapOn f₂ g₂ ∧
    (∀ x, NonFree x → x ∉ zeroSet f₁ g₁) ∧ (∀ x, NonFree x → x ∉ zeroSet f₂ g₂) ∧
    ¬ ProductHomotopicOn f₁ f₂ g₁ g₂ ∧ ¬ ProductHomotopic f₁ f₂ g₁ g₂ ∧
    ¬ JoinHomotopicOn f₁ f₂ g₁ g₂ ∧ ¬ JoinHomotopic f₁ f₂ g₁ g₂

/-- At equality in the dimension bound, both homotopy conclusions admit counterexamples. -/
theorem separated_maps_of_eq {N m e : ℕ} (hm : 0 < m) (h : N + 1 = 2 * m + e) :
    HasSeparatedMaps N m e := by
  obtain ⟨a, b, ⟨ha, ea, na⟩, ⟨hb, eb, nb⟩, hn⟩ := DiagonalPath.distinct_classes hm h
  obtain ⟨f₁, g₁, h₁, h₁', n₁, rfl⟩ := realize_diagonal ha ea na
  obtain ⟨f₂, g₂, h₂, h₂', n₂, rfl⟩ := realize_diagonal hb eb nb
  exact ⟨f₁, f₂, g₁, g₂, h₁, h₂, h₁', h₂', n₁, n₂, fun h => hn h.diag, fun h => hn h.diag,
    fun h => hn h.diag, fun h => hn h.diag⟩

/-- Counterexample to Proposition 5.3 of arXiv:2210.15423 at `m = 1`, where `N = ⌈3m/2⌉ + e − 1`. -/
theorem counterexample_5_3 (e : ℕ) : HasSeparatedMaps (1 + e) 1 e :=
  separated_maps_of_eq (by decide) (by omega)

/-- Counterexamples to Remark 5.4 and Proposition 6.2(a) and (b) of arXiv:2210.15423
at both critical values of `m`. -/
theorem counterexample_5_4_6_2 {m : ℕ} (hm : m = 2 ∨ m = 3) (e : ℕ) :
    HasSeparatedMaps ((3 * m + 1) / 2 + e) m e :=
  separated_maps_of_eq (by omega) (by omega)

/-- Counterexamples to Remark 6.3 of arXiv:2210.15423, with the two extra summands omitted. -/
theorem counterexample_6_3 {m : ℕ} (hm : m = 2 ∨ m = 3) :
    HasSeparatedMaps ((3 * m + 1) / 2) m 0 :=
  counterexample_5_4_6_2 hm 0

end TransversalEquipartitions
