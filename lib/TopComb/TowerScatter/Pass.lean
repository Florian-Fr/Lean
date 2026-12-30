module

public import TopComb.TowerScatter.Update

/-!
# One evaluation per grade

Evaluate Collapse and Generator on the label lists along a linear
extension. A grade reads the active records stored by its predecessors.
The charged evaluation includes the edge dictionaries and the actual
duplicate checks, and never recomputes a predecessor.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

open Finset TopComb.TowerEvents

universe v

namespace Events

variable {α : Type v} (D : Code P α)

/-- A reverse list of grades with all predecessors available on each visit. -/
inductive Order : Finset P → List P → Prop
  | nil : Order ∅ []
  | step {s : Finset P} {L : List P} (y : P) (h : Order s L) (hy : y ∉ s)
      (prev : ∀ x, x ⋖ y → x ∈ s) : Order (insert y s) (y :: L)

theorem linearize (s : Finset P) (hs : ∀ y ∈ s, ∀ x, x ⋖ y → x ∈ s) :
    ∃ L, Order s L := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨y,hy⟩ := Finset.exists_maximal hn
      have hp (z) (hz : z ∈ s.erase y) (x) (h : x ⋖ z) : x ∈ s.erase y := by
        have hzs := (mem_erase.mp hz).2
        refine mem_erase.mpr ⟨?_,hs z hzs x h⟩
        intro he
        subst x
        exact h.lt.not_ge (hy.2 hzs h.le)
      obtain ⟨L,hL⟩ := ih _ (erase_ssubset hy.1) hp
      refine ⟨y :: L,?_⟩
      have hh := Order.step y hL (notMem_erase _ _)
        (fun x hx => mem_erase.mpr ⟨hx.lt.ne,hs y hy.1 x hx⟩)
      rwa [insert_erase hy.1] at hh
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨[],Order.nil⟩

/-- One edge header, dictionary costs, then a test, an indexed insert
slot and the vertex scan for each incoming simplex. -/
def edgeCharge (x y : P) (B : Finset (Finset α)) :=
  1 + (fill x y D.C.toList).2 + ∑ σ ∈ B, (2 + (update D x y σ).steps)

variable [Finite P]

/-- The header and generator list at a grade, then all edge charges. -/
def gradeCharge (M : Active P α) (y : P) :=
  1 + 2 * D.S.card + ∑ x ∈ parents y, edgeCharge D x y (M x)

/-- Cached active records and accumulated charge for a list of grades. -/
def run : List P → Active P α × ℕ
  | [] => (fun _ => ∅,0)
  | y :: L =>
    let r := run L
    (Function.update r.1 y (gather D r.1 y),gradeCharge D r.1 y + r.2)

theorem charge_congr (M N : Active P α) (y : P) (h : ∀ x, x ⋖ y → M x = N x) :
    gradeCharge D M y = gradeCharge D N y := by
  unfold gradeCharge
  congr 1
  refine sum_congr rfl fun x hx => ?_
  simp only [parents,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hx
  rw [h _ hx]

variable {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)]
    (T : Tower V) (lab : ∀ s, V s ↪ α)

/-- The actual one-pass computation agrees with the recursive decoder and
charges every grade once. -/
theorem run_spec {s : Finset P} {L : List P} (h : Order s L) :
    let C := encode T lab
    (∀ x ∈ s, (run C L).1 x = C.atNode x) ∧
      (run C L).2 = ∑ x ∈ s, gradeCharge C C.atNode x := by
  let C := encode T lab
  induction h with
  | nil => simp [run]
  | @step s L y h hy prev ih =>
    have hprev : ∀ x, x ⋖ y → (run C L).1 x = C.atNode x :=
      fun x hx => ih.1 x (prev x hx)
    have hf : gather C (run C L).1 y = C.atNode y := by
      apply Finset.coe_injective
      rw [gather_eq T lab _ _ (fun x hx => by rw [hprev x hx]; exact reconstruct T lab x)]
      exact (reconstruct T lab y).symm
    constructor
    · intro x hx
      change Function.update (run C L).1 y (gather C (run C L).1 y) x = _
      rcases mem_insert.mp hx with rfl | hm
      · rw [Function.update_self]
        exact hf
      rw [Function.update_of_ne (show x ≠ y from fun e => hy (e ▸ hm))]
      exact ih.1 x hm
    change gradeCharge C (run C L).1 y + (run C L).2 =
      ∑ x ∈ insert y s, gradeCharge C C.atNode x
    rw [sum_insert hy,charge_congr C _ _ _ hprev,ih.2]

end Events

end TopComb.TowerScatter
