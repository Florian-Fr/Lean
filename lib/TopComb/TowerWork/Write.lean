module

public import TopComb.TowerWork.Sparse

/-!
# Storage for the two block matrices of PiRep

In (16) the upper differential uses five nonzero blocks and the
lower differential uses two. The cost of emitting one entry per
nonzero coefficient is bounded using the selected forests, even when
the number of first relations greatly exceeds the number of generators.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerBases TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

variable [Finite P] {n : ℕ}

theorem with_nodes (A : Grading X) (h : Nat.card A.Labels ≤ n) :
    Nat.card A.Labels ≤ n * Nat.card P := by
  cases isEmpty_or_nonempty P with
  | inl he =>
    have : IsEmpty A.Labels := ⟨fun i => he.false (A.birth i)⟩
    simp
  | inr => exact h.trans (Nat.le_mul_of_pos_right _ Nat.card_pos)

theorem first_write (A : Presentation X) (h : generators A.basis ≤ n) :
    nnz A.R.rel A.R.graded A.R.p ≤ 2 * (n^2 * Nat.card P) := by
  refine (first_entries A).trans (Nat.mul_le_mul_right 2 (A.bounds.1.trans
    (Nat.mul_le_mul_right _ (h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)))) |>.trans ?_)
  exact le_of_eq (by ring)

theorem second_write (A : Presentation X) (h : generators A.basis ≤ n) :
    nnz A.raw.syz A.raw.rel A.raw.q ≤ 2 * (n^2 * TowerSize.edges P) := by
  refine (second_entries A).trans ((Nat.mul_le_mul
    (A.bounds.2.trans (Nat.mul_le_mul_right _ h)) (Nat.add_le_add_right h 1)).trans ?_)
  have hh := Nat.mul_le_mul_right (TowerSize.edges P)
    (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  nlinarith only [hh]

variable (S : Segment P k) (U : Presentation S.R) (V : Presentation S.C) (W : Presentation S.L)

/-- Entries written in the two matrices of equation (16), block by block. -/
def writes :=
  let F := lifts S U V W
  nnz U.R.graded V.R.graded F.d + nnz V.R.rel V.R.graded V.R.p +
    nnz U.R.graded W.R.rel (corrected S U V W).θ +
    nnz V.R.rel W.R.rel F.r + nnz W.raw.syz W.raw.rel W.raw.q +
    nnz V.R.graded W.R.graded F.e + nnz W.R.rel W.R.graded W.R.p

theorem writes_le (hu : generators U.basis ≤ n) (hv : generators V.basis ≤ n)
    (hw : generators W.basis ≤ n) :
    writes S U V W ≤ 8 * n^2 * size P := by
  have hu' := hu
  have hv' := hv
  have hw' := hw
  rw [generators_eq U.graphic] at hu'
  rw [generators_eq V.graphic] at hv'
  rw [generators_eq W.graphic] at hw'
  let F := lifts S U V W
  have hd := (dense U.R.graded V.R.graded F.d).trans
    (Nat.mul_le_mul (with_nodes _ hu') hv')
  have he := (dense V.R.graded W.R.graded F.e).trans
    (Nat.mul_le_mul (with_nodes _ hv') hw')
  have hr : nnz V.R.rel W.R.rel F.r ≤ (n * Nat.card P) * n :=
    (solved_entries W V.R.rel (V.R.p ≫ F.e)).trans
      (Nat.mul_le_mul (V.bounds.1.trans (Nat.mul_le_mul_right _ hv)) hw)
  have hc : nnz U.R.graded W.R.rel (corrected S U V W).θ ≤ (n * Nat.card P) * n :=
    (solved_entries W U.R.graded (F.d ≫ F.e)).trans (Nat.mul_le_mul (with_nodes _ hu') hw)
  unfold writes size
  dsimp only [F] at hd he hr
  nlinarith only [hd,he,hr,hc,first_write V hv,first_write W hw,second_write W hw,
    Nat.zero_le (n^2 * TowerSize.edges P)]

end TopComb.TowerWork
