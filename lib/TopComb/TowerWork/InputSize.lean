module

public import TopComb.TowerWork.Totals
public import TopComb.ForestResolution.Tower
public import TopComb.TowerEvents.Generators

/-!
# Work bounds in terms of the compact encoding

The size parameter of Theorem 25 of arXiv:2505.08755 is the number
of simplex generators plus the number of edge events. The threshold
of one unit accounts for a tower with empty complexes at every grade.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerEvents TopComb.TowerBases TopComb.ForestResolution

universe v

variable {P : Type u} [PartialOrder P] (k : Type) [Field k] [CharP k 2]
variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)]
    [∀ x, Finite (V x)] (T : Tower V) (lab : ∀ x, V x ↪ α)

section Degree

variable [Finite P]

theorem degree_count (d : ℕ) :
    generators (degree k T d).basis = ((encode T lab).stratum d).card := by
  have h := (degree k T d).graphic
  rw [generators_eq h]
  rw [degree_basis] at h
  exact row_count T lab _ h

theorem degree_le (d : ℕ) : generators (degree k T d).basis ≤ (encode T lab).size := by
  rw [degree_count]
  exact (Finset.card_filter_le _ _).trans (Nat.le_add_right _ _)

theorem right_le (d : ℕ) : generators (right k T d).basis ≤ (encode T lab).size := by
  cases d
  · exact degree_le k T lab 1
  · exact degree_le k T lab _

theorem middle_le (d : ℕ) : generators (middle k T d).basis ≤ (encode T lab).size := by
  cases d
  · exact degree_le k T lab 0
  · exact degree_le k T lab _

theorem target_le (d : ℕ) : generators (target k T d).basis ≤ (encode T lab).size := by
  cases d with
  | succ n => exact degree_le k T lab n
  | zero =>
    let A := target k T 0
    rw [generators_eq A.graphic]
    have hem : IsEmpty A.R.graded.Labels := by
      refine ⟨fun i => ?_⟩
      let s := A.R.graded.birth i
      have : Subsingleton ((T.segment k 0).L.obj s) :=
        (inferInstance : Subsingleton PUnit)
      have hi : (A.R.α.app s).hom (A.R.graded.columns.basis s ⟨i,le_rfl⟩) = 0 :=
        Subsingleton.elim _ _
      have hm := A.graphic.1.1 s (LinearMap.mem_ker.mpr hi)
      have hh := LinearMap.mem_ker.mp (coord_rad A.R.graded i rfl hm)
      rw [A.R.graded.columns.coord_of_mem (le_refl s)] at hh
      change (A.R.graded.columns.basis s).coord ⟨i,le_rfl⟩
        (A.R.graded.columns.basis s ⟨i,le_rfl⟩) = 0 at hh
      rw [Basis.coord_apply, Basis.repr_self,Finsupp.single_eq_same] at hh
      exact one_ne_zero hh
    simp

/-- The column bounds use the paper's two lists, even for empty inputs. -/
theorem encoded_columns (d : ℕ) :
    Nat.card (degree k T d).raw.rel.Labels ≤ (encode T lab).size * Nat.card P ∧
    Nat.card (degree k T d).raw.syz.Labels ≤ (encode T lab).size * TowerSize.edges P := by
  have h := (degree k T d).bounds
  exact ⟨h.1.trans (Nat.mul_le_mul_right _ (degree_le k T lab d)),
    h.2.trans (Nat.mul_le_mul_right _ (degree_le k T lab d))⟩

end Degree

variable [Fintype P]

/-- Per-degree label and edge visits in the scan of the Hasse diagram. -/
theorem encoded_scans (d : ℕ) :
    ∑ s, visits (degree k T d) s ≤ 4 * max 1 (encode T lab).size * size P :=
  scans _ (le_max_left _ _) ((degree_le k T lab d).trans (le_max_right _ _))

/-- The visits of Collapse and Generator and the queue and substitution
work for Lift and RelRel in one homology degree. -/
theorem encoded_work (d : ℕ) :
    ∃ L : ∀ s, List (Pivot (target k T d) s),
      (∀ s, Solves (target k T d) s (L s)) ∧
      work (right k T d) (middle k T d) (target k T d) L ≤
        32 * (max 1 (encode T lab).size)^2 * size P :=
  work_le _ _ _ (le_max_left _ _)
    ((right_le k T lab d).trans (le_max_right _ _))
    ((middle_le k T lab d).trans (le_max_right _ _))
    ((target_le k T lab d).trans (le_max_right _ _))

end TopComb.TowerWork
