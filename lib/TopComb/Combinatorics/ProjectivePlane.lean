module

public import Mathlib.Combinatorics.Configuration

@[expose] public section

/-!
# Point sets of lines in a finite projective plane

Lines have nontrivial point sets, and distinct lines have distinct point sets. These incidence
facts are used in Example 4.2 of arXiv:1608.04279.
-/

noncomputable section

namespace TopComb

variable {P L : Type*} [Fintype P] [Fintype L] [Membership P L]
  [Configuration.ProjectivePlane P L]

/-- A line of a finite projective plane contains distinct points (Example 4.2 of
arXiv:1608.04279). -/
theorem projectivePlane_line_nontrivial (l : L) : ∃ p q : P, p ≠ q ∧ p ∈ l ∧ q ∈ l := by
  classical
  have hc : 1 < Fintype.card {p : P // p ∈ l} := by
    have h := Configuration.ProjectivePlane.two_lt_pointCount P l
    simp only [Configuration.pointCount, Nat.card_eq_fintype_card] at h
    omega
  let : Nontrivial {p : P // p ∈ l} := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨p, q, hpq⟩ := exists_pair_ne {p : P // p ∈ l}
  exact ⟨p, q, fun h => hpq (Subtype.ext h), p.property, q.property⟩

/-- Every line of a finite projective plane contains a point (Example 4.2 of arXiv:1608.04279). -/
theorem projectivePlane_line_nonempty (l : L) : ∃ p : P, p ∈ l := by
  obtain ⟨p, _, _, hp, _⟩ := projectivePlane_line_nontrivial l
  exact ⟨p, hp⟩

/-- Lines of a finite projective plane are determined by their point sets
(Example 4.2 of arXiv:1608.04279). -/
theorem projectivePlane_line_set_injective : Function.Injective (fun l : L => {p : P | p ∈ l}) := by
  intro l m h
  obtain ⟨p, q, hpq, hpl, hql⟩ := projectivePlane_line_nontrivial l
  have hpm : p ∈ m := (Set.ext_iff.mp h p).mp hpl
  have hqm : q ∈ m := (Set.ext_iff.mp h q).mp hql
  exact (Configuration.Nondegenerate.eq_or_eq hpl hql hpm hqm).resolve_left hpq

end TopComb
