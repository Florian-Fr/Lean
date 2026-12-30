module

public import TopComb.TowerScatter.Lift

/-!
# Charges for preparing all Lift systems

The Boundary lists use a column header and a representative lookup
and row write for each face. Each system uses a header and the measured
work of scatter multiplication, including the entry at the graveyard.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

namespace Table

variable {A : Grading X} {B : Grading Y} {C : Grading Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} {a b : ℕ}
    (D : Table A B f a) (E : Table B C g b)

/-- Column starts, representative lookups and writes. -/
def formation := Nat.card A.Labels + 2 * D.records

theorem formation_bound : D.formation ≤ Nat.card A.Labels * (1+2*a) := by
  unfold formation
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 D.records_le) _).trans_eq (by ring)

/-- One initialization per system and all the scatter steps. -/
def systems :=
  have := A.finite
  let _ := Fintype.ofFinite A.Labels
  ∑ i, (1 + (D.demand E i).steps)

/-- Exact number of operations from the three list lengths. -/
theorem systems_eq :
    D.systems E = Nat.card A.Labels + D.records + 3 * (D.mul E).records := by
  have := A.finite
  let _ := Fintype.ofFinite A.Labels
  simp only [systems,records,demand_steps,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card,add_assoc]

theorem systems_bound : D.systems E ≤ Nat.card A.Labels * (1 + a + 3 * (a*b)) := by
  rw [systems_eq]
  exact (Nat.add_le_add (Nat.add_le_add_left D.records_le _)
    (Nat.mul_le_mul_left 3 (D.mul E).records_le)).trans_eq (by ring)

end Table

variable [Finite P] {S : Segment P k} {U : Presentation S.R} {M : Presentation S.C}
    {W : Presentation S.L} {a b : ℕ}

namespace Tables

variable (H : Tables S U M W a b)

/-- Total preparations in a three-term segment. -/
def preparation := H.incoming.formation + H.outgoing.formation +
  H.first.systems H.outgoing + H.incoming.systems H.outgoing

/-- Charges separated by the actual counts of generator and relation columns. -/
theorem separate :
    H.preparation ≤
      Nat.card U.R.graded.Labels * (1 + 2*a) +
      Nat.card M.R.graded.Labels * (1 + 2*b) +
      Nat.card M.R.rel.Labels * (1 + 2 + 3 * (2*b)) +
      Nat.card U.R.graded.Labels * (1 + a + 3 * (a*b)) :=
  Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add H.incoming.formation_bound H.outgoing.formation_bound)
    (H.first.systems_bound H.outgoing)) (H.incoming.systems_bound H.outgoing)

/-- With generator widths `a` and `b`, the preparation cost is linear in
the generator bound times the number of grades. -/
theorem preparation_le {n : ℕ} (hu : generators U.basis ≤ n)
    (hm : generators M.basis ≤ n) :
    H.preparation ≤ n * Nat.card P * (6 + 3*a + 8*b + 3*(a*b)) := by
  have hr : Nat.card M.R.rel.Labels ≤ n * Nat.card P :=
    M.bounds.1.trans (Nat.mul_le_mul_right _ hm)
  rw [generators_eq U.graphic] at hu
  rw [generators_eq M.graphic] at hm
  have hU := with_nodes _ hu
  have hM := with_nodes _ hm
  refine H.separate.trans ?_
  exact (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right _ hU) (Nat.mul_le_mul_right _ hM))
    (Nat.mul_le_mul_right _ hr)) (Nat.mul_le_mul_right _ hU)).trans_eq (by ring)

end Tables

end TopComb.TowerScatter
