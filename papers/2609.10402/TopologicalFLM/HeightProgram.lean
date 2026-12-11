module

public import TopologicalFLM.FacetAction
public import TopologicalFLM.ClosureOutput
public import TopologicalFLM.CupPowers

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Finset
namespace Sheets
variable {V : Type} [LinearOrder V] (s : V → V)

/-- Each variable is indexed by a simplex orbit, not by its projected vertices. -/
abbrev Key (V : Type) := Finset (Finset V)
def key (a : Finset V) : Key V := {a,a.image s}
theorem key_eq (h : Function.Involutive s) {a b : Finset V} :
    key s a = key s b ↔ a = b ∨ a = b.image s := by
  constructor
  · intro e
    have : a ∈ key s b := e ▸ (by simp [key] : a ∈ key s a)
    simpa [key] using this
  rintro (rfl|rfl)
  · rfl
  have eq : (b.image s).image s = b := by
    rw [Finset.image_image,show s ∘ s = id by funext v;exact h v,Finset.image_id]
  unfold key;rw [eq,Finset.pair_comm]

def ordered (a : Finset V) := (a.sort (· ≤ ·)).mergeSort fun x y => decide (min x (s x) ≤ min y (s y))
def changes : List V → Bool
  | [] => true
  | [_] => true
  | x::y::r => xor (decide (x < s x)) (decide (y < s y)) && changes (y::r)
abbrev Equation (V : Type) := List (Key V) × Bool
def equation (a : Finset V) : Equation V := ((a.sort (· ≤ ·)).map (fun x => key s (a.erase x)),changes s (ordered s a))
def system (faces : Finset (Finset V)) (n : ℕ) :=
  (faces.filter (fun a => a.card=n+1)).image (equation s)
def Satisfies (f : Key V → Bool) (e : Equation V) :=
  (e.1.map f).foldl xor false = e.2
def Exact (K : AbstractSimplicialComplex V) (n : ℕ) := ∃ f,∀ a ∈ K,a.card=n+1 → Satisfies f (equation s a)

abbrev Solver (V : Type) := Finset (Equation V) → Bool
def compute (test : Solver V) (fs : Facets V) (L : ℕ) :=
  let D := depth 8 L
  let faces := expand fs D
  Nat.findGreatest (fun n => test (system s faces n) ≠ true) D

variable {K : AbstractSimplicialComplex V} (t : Involution K)
abbrev QuotientSpace := Quot (fun x y : K.Realization => t.map x = y)
variable (w : Height.H (QuotientSpace t) 1)
def PowerNonzero : ℕ → Prop
  | 0 => True
  | n+1 => Height.power w n ≠ 0
/-- The sheet-change cocycle represents w₁, with its powers evaluated by
Alexander–Whitney on the ordered orbit Δ-complex. -/
def FormulaInput := ∀ n,Height.power w n = 0 ↔ Exact t.s K (n+1)
/-- Classical inequality between SW height and mapping index. -/
def IndexInput := ∀ d,IndexLE t.map d → ∀ n,d < n+1 → Height.power w n = 0

theorem width (faces : Finset (Finset V)) (n) (e : Equation V) (h : e ∈ system s faces n) :
    e.1.length = n+1 := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  simpa [equation] using (mem_filter.mp ha).2
end Sheets
end TopologicalFLM.Algorithms
