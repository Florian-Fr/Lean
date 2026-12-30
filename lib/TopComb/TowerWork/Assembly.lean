module

public import TopComb.TowerWork.Write
public import TopComb.TowerWork.Reduction

/-!
# Sparse output and operation bounds in the compact size parameters

The four conclusions use the same graded matrices. The first two estimates
include the cost of writing the nonzero entries of each matrix. The last
estimate charges the three scans, the forest solves, and writing both
block matrices of the implicit representation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerBases TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

open TopComb.TowerEvents

universe v

variable [Fintype P] (k) [CharP k 2]
variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)]
    [∀ x, Finite (V x)] (T : Tower V) (lab : ∀ x, V x ↪ α)

/-- The scan and the sparse presentation together. -/
theorem presentation_work (d : ℕ) :
    let A := degree k T d
    let n := max 1 (encode T lab).size
    ∑ s, visits A s + nnz A.R.rel A.R.graded A.R.p ≤ 6 * n * size P := by
  intro A n
  have hw := (first_entries A).trans
    (Nat.mul_le_mul_right _ ((encoded_columns k T lab d).1.trans
      (Nat.mul_le_mul (le_max_right 1 _) (Nat.le_add_right _ (TowerSize.edges P)))))
  have hs : ∑ s, visits A s ≤ 4 * n * size P := encoded_scans k T lab d
  exact (Nat.add_le_add hs hw).trans_eq (by unfold n size; ring)

/-- The forest systems for RelRel and the entries of its unreduced matrix. -/
theorem relation_work (d : ℕ) :
    let A := degree k T d
    let n := (encode T lab).size
    ∃ L : ∀ s, List (Pivot A s), (∀ s, Solves A s (L s)) ∧
      ∑ s, Nat.card (A.F.chords s) * cost A s (L s) +
        nnz A.raw.syz A.raw.rel A.raw.q ≤ 12 * n^2 * TowerSize.edges P := by
  intro A n
  have hg : generators A.basis ≤ n := degree_le k T lab d
  choose L hL hc using tree_solver A
  refine ⟨L,hL,?_⟩
  have hh (s : P) : Nat.card (A.F.chords s) * cost A s (L s) ≤
      TowerSize.incoming s * (10 * n^2) := by
    have hu := A.F.chords_bound A.R.graded s (A.graphic.1.2.1 s)
    rw [← generators_eq A.graphic] at hu
    exact (Nat.mul_le_mul (hu.trans (Nat.mul_le_mul_left _ hg))
      ((hc s).trans (Nat.mul_le_mul_left _ hg))).trans_eq (by ring)
  refine (Nat.add_le_add (Finset.sum_le_sum fun s _ => hh s) (second_write A hg)).trans_eq ?_
  rw [← Finset.sum_mul,TowerSize.sum_incoming]
  ring

/-- The resulting PiRep in (16) and an operation bound including sparse output. -/
theorem assembled (d : ℕ) :
    let U := right k T d
    let M := middle k T d
    let W := target k T d
    let n := max 1 (encode T lab).size
    IsPiRep (T.segment k d) (piRepSegment k T d) ∧
      ∃ L : ∀ s, List (Pivot W s), (∀ s, Solves W s (L s)) ∧
        work U M W L + writes (T.segment k d) U M W ≤ 40 * n^2 * size P := by
  intro U M W n
  obtain ⟨L,hL,hw⟩ := encoded_work k T lab d
  have hh : (encode T lab).size ≤ n := le_max_right _ _
  have h := writes_le (T.segment k d) U M W ((right_le k T lab d).trans hh)
    ((middle_le k T lab d).trans hh) ((target_le k T lab d).trans hh)
  exact ⟨piRep_spec k T d,L,hL,(Nat.add_le_add hw h).trans_eq (by unfold n; ring)⟩

end TopComb.TowerWork
