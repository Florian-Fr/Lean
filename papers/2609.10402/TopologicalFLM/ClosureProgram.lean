module

public import TopologicalFLM.GradedParts

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Table
variable {F C : Type}

/-- Coordinates for an expanded complex. The black boxes are the ordinary
cohomology table, basis extraction by elimination, and solving a linear system. -/
structure Ops (F C : Type) where
  one : C
  atoms : ℕ → List C
  times : ℕ → ℕ → C → C → C
  thin : ℕ → List C → List C
  solve : ℕ → (s : List C) → C → Fin s.length → F
abbrev Grid (C : Type) (D : ℕ) := Vector (Vector (List C) (D+1)) (D+1)
def tabulate (D : ℕ) (g : ℕ → ℕ → List C) : Grid C D :=
  Vector.ofFn fun k => Vector.ofFn fun d => g k.val d.val
def get {D} (g : Grid C D) (k d : ℕ) :=
  if h : k ≤ D ∧ d ≤ D then (g.get ⟨k,by omega⟩).get ⟨d,by omega⟩ else []
theorem get_tabulate (g : ℕ → ℕ → List C) {k d D : ℕ} (hk : k ≤ D) (hd : d ≤ D) :
    get (tabulate D g) k d = g k d := by simp [tabulate,get,hk,hd,Vector.get];rfl

namespace Ops
variable (o : Ops F C) (r : ℕ) {D : ℕ}
def seed (k d : ℕ) : List C := if k ≠ 1 then [] else if d = 0 then [o.one] else if d ≤ r then o.atoms d else []
def pool (g : Grid C D) (k d : ℕ) : List C :=
  o.seed r k d ++ (List.range d).flatMap fun a => if a = 0 ∨ k = 0 then [] else
    (get g (previous k) a).flatMap fun x => (get g 1 (d-a)).map (o.times a (d-a) x)
def rounds (D : ℕ) : ℕ → Grid C D
  | 0 => tabulate D fun _ _ => []
  | n+1 =>
    let t := rounds D n
    tabulate D fun k d => o.thin d (o.pool r t k d)
def answer (D : ℕ) := o.rounds r D (D+1)
theorem pool_spec (g : Grid C D) (k d : ℕ) (z : C) :
    z ∈ o.pool r g k d ↔ z ∈ o.seed r k d ∨ ∃ a b, 1 ≤ k ∧ 0 < a ∧ 0 < b ∧ a+b=d ∧
      ∃ x ∈ get g (previous k) a, ∃ y ∈ get g 1 b,o.times a b x y = z := by
  simp only [pool,List.mem_append,List.mem_flatMap,List.mem_range]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨a,ha,h⟩
    split_ifs at h with e
    · simp at h
    exact ⟨a,d-a,by omega,by omega,by omega,by omega,by simpa only [List.mem_flatMap,List.mem_map] using h⟩
  rintro ⟨a,b,hk,ha,hb,h,x,hx,y,hy,he⟩
  refine ⟨a,by omega,?_⟩
  rw [ite_eq_right (by omega),show d-a=b by omega,List.mem_flatMap]
  exact ⟨x,hx,List.mem_map.mpr ⟨y,hy,he⟩⟩
def Has (g : Grid C D) (k : ℕ) : Prop := ∃ d ∈ List.range (D+1),0 < d ∧ (get g k d).length > 0
instance (g : Grid C D) (k : ℕ) : Decidable (Has g k) := by unfold Has;infer_instance
def lengthOut (g : Grid C D) := Nat.findGreatest (Has g) D
def entry (g : Grid C D) (a b : ℕ) (x y : C) : Fin (get g 1 (a+b)).length → F :=
  o.solve (a+b) (get g 1 (a+b)) (o.times a b x y)
end Ops
end TopologicalFLM.Algorithms
