module

public import TopComb.TowerScatter.Batch
public import TopComb.TowerScatter.Bound

/-!
# Putting the decoding and Lift counts into PiRep

Theorem 25 of arXiv:2505.08755. The charges include a pass over the
compact representation for the entire tower. For the three degrees of
a homology segment the additional charges are the grade visits, the
Boundary scans, the two products of Lift, the forest systems and the
nonzero output entries.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

open TopComb.TowerEvents

universe v

variable [Fintype P] (k) [CharP k 2]
    {α : Type v} {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)]
    (T : Tower V) (lab : ∀ x, V x ↪ α) {L : List P}

/-- Decode all degrees, scan the presentation at one degree and emit its nonzero
entries. The coefficient depends only on the maximum simplex dimension. -/
theorem decode_presentation (j : ℕ) (h : Events.Order Finset.univ L) {d : ℕ}
    (hd : ∀ s (σ : Finset (V s)), σ ∈ T.K s → σ.card ≤ d+1) :
    let D := encode T lab
    let A := degree k T j
    (Events.sweep D L).2 + (∑ s, visits A s) + nnz A.R.rel A.R.graded A.R.p ≤
      (Events.factor (d+1) + 6) * max 1 D.size * size P := by
  intro D A
  rw [Events.sweep_eq,add_assoc]
  refine (Nat.add_le_add (Events.fixed_dimension T lab h hd)
    (presentation_work k T lab j)).trans_eq ?_
  unfold D
  ring

/-- For every linear extension the compact lists yield the correct simplex labels.
Combining the preparation and decoding charges with the matrix assembly gives a
quadratic bound uniform in the simplex dimension. -/
theorem decode_assembly (j : ℕ) (h : Events.Order Finset.univ L) :
    let D := encode T lab
    let U := right k T j
    let M := middle k T j
    let W := target k T j
    let n := max 1 D.size
    (∀ x, ((Events.sweep D L).1 x : Set (Finset α)) = faces T lab x) ∧
      IsPiRep (T.segment k j) (piRepSegment k T j) ∧
      ∃ R : ∀ s, List (Pivot W s), (∀ s, Solves W s (R s)) ∧
        work U M W R + writes (T.segment k j) U M W + (data k T lab j).preparation +
          (Events.sweep D L).2 ≤ 74 * n^2 * size P := by
  intro D U M W n
  rw [Events.sweep_eq]
  obtain ⟨hπ,R,hR,hc⟩ := with_preparation k T lab j
  exact ⟨(Events.evaluate T lab h).1,hπ,R,hR,
    (Nat.add_le_add hc (Events.all_dimensions T lab h)).trans_eq (by unfold n D; ring)⟩

end TopComb.TowerScatter
