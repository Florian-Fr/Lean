module

public import TopComb.TowerWork.Solver
public import TopComb.Combinatorics.InverseAckermann

/-!
# Summing the scans and forest systems over all grades

The size of the Hasse diagram includes both nodes and arcs. The two
types of right hand side for Lift are indexed by first relations and by
generators. RelRel uses one further forest system per chord.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerBases TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}
variable [Fintype P] {n : ℕ}

/-- The quantity `t = t₀ + t₁` in §4.3. -/
def size (P : Type u) [PartialOrder P] := Nat.card P + TowerSize.edges P

theorem sum_headers (P : Type u) [PartialOrder P] [Fintype P] :
    ∑ s : P, (1 + TowerSize.incoming s) = size P := by
  rw [Finset.sum_add_distrib,TowerSize.sum_incoming,size]
  simp [Nat.card_eq_fintype_card]

theorem scans (A : Presentation X) (hn : 1 ≤ n) (hg : generators A.basis ≤ n) :
    ∑ s, visits A s ≤ 4 * n * size P := by
  refine (Finset.sum_le_sum fun s _ => visits_bound A s hn hg).trans ?_
  rw [← Finset.mul_sum,sum_headers]

theorem scans_inverse (A : Presentation X) (hn : 1 ≤ n) (hg : generators A.basis ≤ n) :
    ∑ s, visits A s ≤ 4 * n * size P * inverseAckermann n :=
  (scans A hn hg).trans (Nat.le_mul_of_pos_right _ (one_le_inverseAckermann _))

/-- Number of calls of the forest solver at this grade in both steps
of Lift and in RelRel. -/
def calls (U : Presentation Z) (V : Presentation Y) (W : Presentation X) (s : P) :=
  TowerSize.born U.R.graded s + TowerSize.born V.R.rel s + Nat.card (W.F.chords s)

theorem calls_bound (U : Presentation Z) (V : Presentation Y) (W : Presentation X)
    (hu : generators U.basis ≤ n) (hv : generators V.basis ≤ n) (hw : generators W.basis ≤ n)
    (s : P) :
    calls U V W s ≤ 2 * n * (1 + TowerSize.incoming s) := by
  have := U.R.graded.finite
  have h₁ : TowerSize.born U.R.graded s ≤ Nat.card U.R.graded.Labels :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have h₂ := TowerSize.first_at V.R V.graphic.1 s
  have h₃ := W.F.chords_bound W.R.graded s (W.graphic.1.2.1 s)
  rw [generators_eq U.graphic] at hu
  rw [generators_eq V.graphic] at hv
  rw [generators_eq W.graphic] at hw
  have h₄ := Nat.mul_le_mul_left (TowerSize.incoming s) hw
  unfold calls
  nlinarith only [hu,hv,h₁,h₂,h₃,h₄,Nat.zero_le (TowerSize.incoming s * n)]

/-- All calls use a valid leaf order. Each substitution includes its
initial degree queue and its entire scan of incident entries. -/
theorem systems (U : Presentation Z) (V : Presentation Y) (W : Presentation X)
    (hu : generators U.basis ≤ n) (hv : generators V.basis ≤ n) (hw : generators W.basis ≤ n) :
    ∃ L : ∀ s, List (Pivot W s), (∀ s, Solves W s (L s)) ∧
      ∑ s, calls U V W s * cost W s (L s) ≤ 20 * n^2 * size P := by
  choose L hL hc using tree_solver W
  refine ⟨L,hL,?_⟩
  rw [← sum_headers P, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have hh := Nat.mul_le_mul (calls_bound U V W hu hv hw s)
    ((hc s).trans (Nat.mul_le_mul_left 10 hw))
  exact hh.trans_eq (by ring)

/-- The total of the three scans and the forest solves in a chain segment. -/
def work (U : Presentation Z) (V : Presentation Y) (W : Presentation X)
    (L : ∀ s, List (Pivot W s)) :=
  ∑ s, (visits U s + visits V s + visits W s + calls U V W s * cost W s (L s))

theorem work_le (U : Presentation Z) (V : Presentation Y) (W : Presentation X)
    (hn : 1 ≤ n) (hu : generators U.basis ≤ n) (hv : generators V.basis ≤ n)
    (hw : generators W.basis ≤ n) :
    ∃ L : ∀ s, List (Pivot W s), (∀ s, Solves W s (L s)) ∧
      work U V W L ≤ 32 * n^2 * size P := by
  obtain ⟨L,hL,hc⟩ := systems U V W hu hv hw
  refine ⟨L,hL,?_⟩
  simp only [work,Finset.sum_add_distrib]
  have h₁ := scans U hn hu
  have h₂ := scans V hn hv
  have h₃ := scans W hn hw
  have h₄ := Nat.mul_le_mul_right (size P) (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  nlinarith only [h₁,h₂,h₃,h₄,hc]

end TopComb.TowerWork
