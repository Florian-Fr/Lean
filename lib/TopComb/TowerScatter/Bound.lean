module

public import TopComb.TowerScatter.Charges
public import TopComb.TowerScatter.Width

/-!
# Generator lifts and sparse right-hand sides in the compact size parameters

For fixed maximum dimension the preparations take linear work per
grade. Even without a dimension ceiling the bound for the full list of
charges of Theorem 25(4) remains quadratic in the compact input size
times the size of the Hasse diagram.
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

variable {α : Type v} {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)]
    (k) [CharP k 2] (T : Tower V) (lab : ∀ s, V s ↪ α)

section Sizes

variable [Finite P]

/-- A single pair of tables for each requested degree. -/
def data (n : ℕ) := (by_width k T lab n).some

/-- The two lists have width at most `d+1` on a tower of dimension at most `d`. -/
theorem bounded (j : ℕ) {d : ℕ}
    (hd : ∀ s (σ : Finset (V s)), σ ∈ T.K s → σ.card ≤ d+1) :
    (data k T lab j).preparation ≤
      (encode T lab).size * Nat.card P * (6 + 11*(d+1) + 3*(d+1)^2) := by
  have h := width_le T lab hd
  refine ((data k T lab j).preparation_le
    (right_le k T lab j) (middle_le k T lab j)).trans (Nat.mul_le_mul_left _ ?_)
  have h' := Nat.mul_le_mul h h
  nlinarith only [h,h']

/-- §4.3 with explicit constants, also uniform in the degree and the simplex dimension. -/
theorem quadratic (j : ℕ) :
    (data k T lab j).preparation ≤ 23 * (encode T lab).size^2 * Nat.card P := by
  let n := (encode T lab).size
  let w := width (encode T lab)
  have ha : w ≤ n := width_size T lab
  have hb : w^2 ≤ 2*n := width_square T lab
  have hc : 6 + 3*w + 8*w + 3*(w*w) ≤ 6 + 17*n := by nlinarith only [ha,hb]
  have he : n ≤ n^2 := Nat.le_self_pow (by decide) n
  refine ((data k T lab j).preparation_le
    (right_le k T lab j) (middle_le k T lab j)).trans
    ((Nat.mul_le_mul_left _ hc).trans ?_)
  change n * Nat.card P * (6 + 17*n) ≤ 23 * n^2 * Nat.card P
  nlinarith only [Nat.mul_le_mul_right (Nat.card P) he]

end Sizes

variable [Fintype P]

/-- The assembled PiRep with operation counts for the two Boundary scans,
both sparse products, the forest systems, grade visits and sparse output. -/
theorem with_preparation (j : ℕ) :
    let U := right k T j
    let M := middle k T j
    let W := target k T j
    let n := max 1 (encode T lab).size
    IsPiRep (T.segment k j) (piRepSegment k T j) ∧
      ∃ L : ∀ s, List (Pivot W s), (∀ s, Solves W s (L s)) ∧
        work U M W L + writes (T.segment k j) U M W + (data k T lab j).preparation ≤
          63 * n^2 * size P := by
  intro U M W n
  obtain ⟨hπ,L,hL,hc⟩ := assembled k T lab j
  have he : (data k T lab j).preparation ≤ 23 * n^2 * size P :=
    (quadratic k T lab j).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _))
      (Nat.le_add_right _ _))
  exact ⟨hπ,L,hL,(Nat.add_le_add hc he).trans_eq (by unfold n; ring)⟩

end TopComb.TowerScatter
