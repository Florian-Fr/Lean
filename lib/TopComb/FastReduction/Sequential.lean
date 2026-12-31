module

public import TopComb.FastReduction.Procedure

/-!
# Comparison with sequential pivot operations

For a concatenation, the pivots produced on the earlier columns
can be supplied to the scan on the later columns. The original
accepted labels are the union of the two outputs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

variable {k : Type} [Field k] {V W : Type u} [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

variable [AddCommGroup V] [Module k V] (f : V →ₗ[k] W)
open TopComb.TowerAlgorithm.Elimination

theorem concat (p : Panel ι W) (l m : List V) :
    let e := run B p f m
    let a := run B e.pivots f l
    let r := run B p f (l ++ m)
    r.pivots = a.pivots ∧ r.kept = e.kept ∪ a.kept := by
  induction l with
  | nil => simp [run]
  | cons x l ih =>
    dsimp only at ih ⊢
    rw [List.cons_append,run,run]
    simp only [update,ih.1,ih.2]
    split
    · exact ⟨rfl,rfl⟩
    exact ⟨rfl,by ext z; simp⟩

/-- Feed original columns through an inherited elimination map. -/
def feed (p : Panel ι W) (l : List V) := l.map fun x => (x,action B p (f x))

/-- The full action, including the effect of inherited pivots, agrees
with the sequential scan. So do all accepted labels. -/
def Agrees (p : Panel ι W) (l : List V) (r : Output ι V W) : Prop :=
  (act B r.panel).comp (action B p) = action B (run B p f l).pivots ∧
    r.kept = (run B p f l).kept

theorem leaf (p : Panel ι W) (q : ℕ) (l : List V) (h : l.length ≤ 1) :
    Agrees B f p l (solve B 0 q (feed B f p l)) := by
  cases l with
  | nil => simp [feed,solve,Agrees,run,act_empty]
  | cons x xs =>
    have h0 : xs = [] := by simpa using h
    subst xs
    simp only [feed,List.map_cons,List.map_nil,solve,single,Agrees,run,update]
    cases (locate B (action B p (f x)) (rows ι)).1 <;> simp [action,act_empty,act_one]

theorem feed_batch (p : Panel ι W) (l m : List V) (r : Output ι V W)
    (e : Agrees B f p m r) {b q : ℕ} (hp : r.panel.length ≤ b)
    (hl : l.length ≤ b) (hr : Nat.card ι ≤ q*b) :
    batch B b q r.panel (feed B f p l) = feed B f (run B p f m).pivots l := by
  rw [batch_eq _ _ _ hp (by simpa [feed]) hr]
  simp only [feed,applyAll,List.map_map,Function.comp_def]
  refine List.map_congr_left fun x _ => ?_
  exact congrArg (Prod.mk x) (LinearMap.congr_fun e.1 (f x))

end TopComb.FastReduction
