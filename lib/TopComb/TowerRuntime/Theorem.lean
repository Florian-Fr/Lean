module

public import TopComb.TowerRuntime.Reduction
public import TopComb.TowerRuntime.Exponent

/-!
# Theorem 25(3) at the exponent of square multiplication

The bound is uniform over all finite diagrams. Each square product
can be evaluated by a circuit of the charged size. The constant
depends on the field and the exponent, independently of the tower.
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

open ProductCircuits

/-- The cost and correctness statements refer to one order on records,
one order on grades and the same interval of columns at each grade. -/
def Reduced (a C : ℝ) :=
  let N := max 1 (encode T lab).size
  let A := (streams D (degree k T j)).run
  Principal D k T lab j ∧
    (∀ s, ∀ b ∈ (tiled D A s).2.calls, Square k b (price k b)) ∧
    ∃ F : ∀ s, List (Pivot A s), (∀ s, Solves A s (F s)) ∧
      ((staged D k T lab j F + ∑ s, cost (price k) (tiled D A s).2 : ℕ) : ℝ) ≤
        C * (N : ℝ)^a * (size P : ℝ)^(a+1)

/-- Transfer of any attainable exponent above two, with the same power,
including all principal matrix formation work. -/
theorem transfer {a : ℝ} (ha : a ∈ admissible k) (h : 2 < a) :
    Reduced D k T lab j a
      (141 + (Classical.choose ha) * FastReduction.constant a) := by
  let N := max 1 (encode T lab).size
  let A := (streams D (degree k T j)).run
  have hn : 1 ≤ N := le_max_left _ _
  have hg : generators A.basis ≤ N := (degree_le k T lab j).trans (le_max_right _ _)
  obtain ⟨F,hF,hc⟩ := staged_le D k T lab j h.le
  refine ⟨principal D k T lab j,fun _ b _ => spec_at k b,F,hF,?_⟩
  have H := Classical.choose_spec ha
  have ht := costs D A H.1 (fun d => H.2 (2^d)) hn hg h
  rw [Nat.cast_add]
  linarith only [hc,ht]

/-- Uniform constant for the strict upper exponents of matrix multiplication. -/
def coefficient {a : ℝ} (h : omegaMM k < a) :=
  141 + Classical.choose (show a ∈ admissible k by rw [dyadic_iff]; exact rate k h) *
    FastReduction.constant a

/-- Every exponent strictly above the arithmetic circuit exponent of
square multiplication works for the minimal second differential. -/
theorem reduction {a : ℝ} (h : omegaMM k < a) :
    Reduced D k T lab j a (coefficient k h) :=
  transfer D k T lab j ((dyadic_iff k).symm.subset (rate k h)) ((bounds k).1.trans_lt h)

/-- The infimum need not itself be attained. -/
theorem minimal {ε : ℝ} (h : 0 < ε) :
    Reduced D k T lab j (omegaMM k + ε) (coefficient k (lt_add_of_pos_right _ h)) :=
  reduction D k T lab j (lt_add_of_pos_right _ h)

end TopComb.TowerRuntime
