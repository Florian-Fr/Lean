module

public import TopComb.TowerRuntime.Arithmetic
public import TopComb.TowerRuntime.Assembly
public import TopComb.TowerAncestry.Main
public import TopComb.TowerStorage.Sweep

/-!
# Ordered reduction including the principal matrix copies

The preprocessing bound pays for both orders, event tables, the first
two differentials, the reachability table and principal restrictions.
The last term counts field operations on the resulting matrices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open TopComb.TowerAlgorithm TopComb.TowerOrder TopComb.TowerStorage
open scoped Classical

universe u v

namespace TopComb.TowerRuntime

variable {P : Type u} [PartialOrder P]

variable [Fintype P] (D : Hasse P) {α : Type v} {V : P → Type u}
    [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    (k : Type) [Field k] [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α) (j : ℕ)

/-- Work up to and including the construction of every principal matrix. -/
def staged (F : ∀ s, List (Pivot (streams D (degree k T j)).run s)) :=
  let O := streams D (degree k T j)
  overhead D k T lab j + ((Events.sweep (encode T lab) (sort D).1).2 + O.first + O.second F)
    + TowerAncestry.work D O.run

/-- Computed input and output specifications, common to both implementations. -/
def Principal :=
  let A := (streams D (degree k T j)).run
  (∀ x, (Dictionary.decode T lab (sort D).1 x : Set (Finset α)) = faces T lab x) ∧
    Minimal A.minimal ∧
    (∀ s, TowerAncestry.matrix D A s =
      ((TowerAncestry.inherited D A s).reverse ++ (A.F.cycleList s).reverse).map
        (TowerAncestry.coords D A s)) ∧
    (∀ s, (tiled D A s).1 = Set.range (A.F.reduce.value s))

theorem principal : Principal D k T lab j :=
  ⟨Dictionary.decode_exact T lab (sort_order D),Order.minimal _,
    TowerAncestry.matrix_eq D _,retained D _⟩

theorem staged_le {ω : ℝ} (hω : 2 ≤ ω) :
    let N := max 1 (encode T lab).size
    let A := (streams D (degree k T j)).run
    ∃ F : ∀ s, List (Pivot A s), (∀ s, Solves A s (F s)) ∧
      (staged D k T lab j F : ℝ) ≤ 141 * (N : ℝ)^ω * (size P : ℝ)^(ω+1) := by
  intro N A
  have hn : 1 ≤ N := le_max_left _ _
  have hg : generators A.basis ≤ N := (degree_le k T lab j).trans (le_max_right _ _)
  obtain ⟨_,_,_,_,_,F,hF,hc⟩ := resolution D k T lab j
  refine ⟨F,hF,?_⟩
  have hu : (staged D k T lab j F : ℝ) ≤
      109 * (N : ℝ)^2 * size P + 32 * (N : ℝ)^2 * (size P : ℝ)^3 := by
    exact_mod_cast Nat.add_le_add hc (TowerAncestry.work_bound D A hn hg)
  linarith only [hu,absorb (t := size P) hn hω,cubic (t := size P) hn hω]

open StrassenProduct

/-- The minimal second differential by a specified subcubic computation. -/
theorem subcubic :
    let N := max 1 (encode T lab).size
    let A := (streams D (degree k T j)).run
    Principal D k T lab j ∧ exponent < 2.808 ∧
      (∀ s, (seven D A s).1 = Set.range (A.F.reduce.value s)) ∧
      ∃ F : ∀ s, List (Pivot A s), (∀ s, Solves A s (F s)) ∧
        ((staged D k T lab j F + ∑ s, (seven D A s).2 : ℕ) : ℝ) ≤
          1595 * (N : ℝ)^exponent * (size P : ℝ)^(exponent+1) := by
  intro N A
  have hn : 1 ≤ N := le_max_left _ _
  have hg : generators A.basis ≤ N := (degree_le k T lab j).trans (le_max_right _ _)
  obtain ⟨F,hF,hc⟩ := staged_le D k T lab j exponent_gt.le
  refine ⟨principal D k T lab j,exponent_bound,seven_selected D A,F,hF,?_⟩
  rw [Nat.cast_add]
  linarith only [hc,seven_total D A hn hg]

end TopComb.TowerRuntime
