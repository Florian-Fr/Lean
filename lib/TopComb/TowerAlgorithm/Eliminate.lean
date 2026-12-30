module

public import TopComb.TowerAlgorithm.Pivot

/-!
# Ordered column elimination and the quotient test

The reducer keeps a list of normalized pivots. To test a new
column, apply those pivots in order and search the resulting vector.
Inherited pivots may be supplied before the scan. They change the
kernel against which the current columns are tested.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open scoped Classical

universe u

namespace TopComb.TowerAlgorithm

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

namespace Elimination

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

/-- A list of pivot operations, newest at the head. -/
def action : List (ι × W) → W →ₗ[k] W
  | [] => LinearMap.id
  | e :: l => (clear B e).comp (action l)

/-- A state after processing a suffix of the input in reverse list order. -/
structure State (ι V W : Type u) where
  /-- The pivot operations, including the inherited ones. -/
  pivots : List (ι × W)
  /-- Original columns accepted during this scan. -/
  kept : Set V
  /-- Probes, field operations and one test per column. -/
  work : ℕ

/-- Expand all previous pivots, then scan for a new one. -/
def update (r : State ι V W) (f : V →ₗ[k] W) (x : V) : State ι V W :=
  let y := action B r.pivots (f x)
  let u := locate B y (rows ι)
  let t := r.work + 2 * Nat.card ι * r.pivots.length + u.2 + 1
  match u.1 with
  | none => ⟨r.pivots,r.kept,t⟩
  | some i => ⟨normalized B i y :: r.pivots,insert x r.kept,t + Nat.card ι + 1⟩

/-- Reduce all columns, retaining only the accepted original columns. -/
def run (l : List (ι × W)) (f : V →ₗ[k] W) : List V → State ι V W
  | [] => ⟨l,∅,0⟩
  | x :: xs => update B (run l f xs) f x

/-- The kernel consists of the inherited dependencies together with the
span of the newly selected columns. -/
theorem invariant (l : List (ι × W)) (f : V →ₗ[k] W) (L : List V) :
    let M := LinearMap.ker ((action B l).comp f)
    let r := run B l f L
    LinearMap.ker ((action B r.pivots).comp f) = M ⊔ Submodule.span k r.kept ∧
      r.kept = greedy M L := by
  let M := LinearMap.ker ((action B l).comp f)
  induction L with
  | nil => simp [run,greedy]
  | cons x xs ih =>
    let r := run B l f xs
    let F := (action B r.pivots).comp f
    have hker : LinearMap.ker F = M ⊔ Submodule.span k r.kept := ih.1
    have he : M.mkQ x ∈ Submodule.span k (M.mkQ '' greedy M xs) ↔ F x = 0 := by
      rw [← show r.kept = greedy M xs from ih.2,greedy_test,← hker,LinearMap.mem_ker]
    have hx : greedy M (x :: xs) = if F x = 0 then r.kept else insert x r.kept := by
      rw [greedy,he,show r.kept = greedy M xs from ih.2]
    change LinearMap.ker ((action B (update B r f x).pivots).comp f) =
        M ⊔ Submodule.span k (update B r f x).kept ∧
      (update B r f x).kept = greedy M (x :: xs)
    rw [hx]
    unfold update
    cases hh : (locate B (F x) (rows ι)).1 with
    | none =>
      have h0 := no_pivot B (F x) hh
      unfold F at hh
      rw [LinearMap.comp_apply] at hh
      simp only [hh,ite_eq_left h0]
      exact ⟨hker,trivial⟩
    | some i =>
      have hi := (locate_spec B _ _).2 i hh
      have hn : F x ≠ 0 := fun h => hi (by rw [h,map_zero])
      unfold F at hh
      rw [LinearMap.comp_apply] at hh
      simp only [hh,ite_eq_right hn]
      refine ⟨?_,trivial⟩
      change LinearMap.ker ((clear B (normalized B i (F x))).comp F) =
        M ⊔ Submodule.span k (insert x r.kept)
      rw [kernel_step B F x i hi,hker,Submodule.span_insert,sup_assoc,
        sup_comm (Submodule.span k r.kept)]

theorem final_kernel (l : List (ι × W)) (f : V →ₗ[k] W) (L : List V) :
    LinearMap.ker ((action B (run B l f L).pivots).comp f) =
      LinearMap.ker ((action B l).comp f) ⊔ Submodule.span k {x | x ∈ L} := by
  rw [(invariant B l f L).1,(invariant B l f L).2]
  ext x
  rw [← greedy_test,← greedy_test,greedy_span]

end Elimination

end TopComb.TowerAlgorithm
