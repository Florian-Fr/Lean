import RandomThresholds.LocalGlobalIncidence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Quantitative recursive face partition. A planar separator is not built into
this definition: a concrete separator theorem must supply the split tree.
Unlike a disk splitting tree, its regions need only be sets of triangles.
This permits separators that enclose holes. -/

namespace RandomThresholds.LocalGlobal

open Finset

variable {F E : Type*} [DecidableEq F] [DecidableEq E]
variable (D : TriangleIncidence F E)

/-- A recursive disjoint split of subsets of the actual domain triangles. -/
inductive FaceSplitTree : Finset F → Type _
  | leaf (S : Finset F) : FaceSplitTree S
  | node {S T : Finset F} (hS : S ⊆ D.faces) (hT : T ⊆ D.faces)
      (hd : Disjoint S T) (left : FaceSplitTree S) (right : FaceSplitTree T) :
      FaceSplitTree (S ∪ T)

namespace FaceSplitTree

variable {D}

def leaves : {S : Finset F} → FaceSplitTree D S → List (Finset F)
  | _, .leaf S => [S]
  | _, .node _ _ _ l r => l.leaves ++ r.leaves

def cutCost : {S : Finset F} → FaceSplitTree D S → ℕ
  | _, .leaf _ => 0
  | _, .node (S := S) (T := T) _ _ _ l r => (D.cut S T).card + l.cutCost + r.cutCost

theorem totalArea {S : Finset F} (t : FaceSplitTree D S) :
    (t.leaves.map Finset.card).sum = S.card := by
  induction t with
  | leaf S => simp [leaves]
  | node hS hT hd l r ihl ihr =>
    simp only [leaves, List.map_append, List.sum_append, ihl, ihr, card_union_of_disjoint hd]

theorem totalPerimeter {S : Finset F} (t : FaceSplitTree D S) :
    (t.leaves.map D.perimeter).sum = D.perimeter S + 2 * t.cutCost := by
  induction t with
  | leaf S => simp [leaves, cutCost]
  | node hS hT hd l r ihl ihr =>
    simp only [leaves, List.map_append, List.sum_append, ihl, ihr, cutCost]
    have h := D.perimeter_union hS hT hd
    omega

/-- Leaves stop at scale `m`; internal cuts cost at most `C√area`, and each
child has at least one sixth of its parent's area. -/
inductive Balanced (m : ℕ) (C : ℝ) : {S : Finset F} → FaceSplitTree D S → Prop
  | leaf {S : Finset F} (hS : S.card ≤ m) : Balanced m C (.leaf S)
  | node {S T : Finset F} {hS : S ⊆ D.faces} {hT : T ⊆ D.faces}
      {hd : Disjoint S T} {l : FaceSplitTree D S} {r : FaceSplitTree D T}
      (large : m < (S ∪ T).card)
      (leftBalance : (S ∪ T).card ≤ 6 * S.card)
      (rightBalance : (S ∪ T).card ≤ 6 * T.card)
      (cost : ((D.cut S T).card : ℝ) ≤ C * Real.sqrt (S ∪ T).card)
      (hl : Balanced m C l) (hr : Balanced m C r) : Balanced m C (.node hS hT hd l r)

theorem Balanced.leaf_area {m : ℕ} {C : ℝ} {S : Finset F} {t : FaceSplitTree D S}
    (h : Balanced m C t) : ∀ A ∈ t.leaves, A.card ≤ m := by
  induction h with
  | leaf hS => simpa [leaves] using hS
  | node large lb rb cost hl hr ihl ihr =>
    intro A hA
    simp only [leaves, List.mem_append] at hA
    exact hA.elim (ihl A) (ihr A)

/-- Concavity gain bounded uniformly for a 1/6-balanced split. -/
theorem sqrt_split_gain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a + b ≤ 6 * a) (hr : a + b ≤ 6 * b) :
    Real.sqrt (a+b) ≤ 8 * (Real.sqrt a + Real.sqrt b - Real.sqrt (a+b)) := by
  have hab : 0 ≤ a+b := add_nonneg ha hb
  have hsmall : 0 ≤ (a+b)/6 := by positivity
  have h1 : Real.sqrt ((a+b)/6) ≤ Real.sqrt a := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt ((a+b)/6) ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith)
  have hprod := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← pow_two, Real.sq_sqrt hsmall] at hprod
  have hsqa := Real.sq_sqrt ha
  have hsqb := Real.sq_sqrt hb
  have hsqab := Real.sq_sqrt hab
  have hsq : (9/8 * Real.sqrt (a+b))^2 ≤ (Real.sqrt a + Real.sqrt b)^2 := by
    nlinarith
  have hp : 0 ≤ 9/8 * Real.sqrt (a+b) := by positivity
  have hq : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  have hle : 9/8 * Real.sqrt (a+b) ≤ Real.sqrt a + Real.sqrt b := by
    exact (sq_le_sq₀ hp hq).mp hsq
  linarith

/-- The telescoping potential for separator costs. -/
noncomputable def potential (m A : ℕ) : ℝ := (A : ℝ) / Real.sqrt ((m : ℝ)/6) - Real.sqrt A

theorem potential_nonneg {m A : ℕ} (hm : 0 < m) (hA : m ≤ 6*A) : 0 ≤ potential m A := by
  have hmp : (0:ℝ) < (m:ℝ)/6 := by positivity
  have hAreal : (m : ℝ) ≤ 6*(A : ℝ) := by exact_mod_cast hA
  have hA' : (m:ℝ)/6 ≤ (A:ℝ) := by linarith
  have hs := Real.sqrt_le_sqrt hA'
  have hspos := Real.sqrt_pos.2 hmp
  unfold potential
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hspos).2
  calc
    Real.sqrt (A:ℝ) * Real.sqrt ((m:ℝ)/6) ≤ Real.sqrt A * Real.sqrt A :=
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ = A := by rw [← pow_two, Real.sq_sqrt (by positivity)]

/-- Summing all recursive separator costs pays only O(A/√m), not O(A log A). -/
theorem Balanced.cutCost_le_potential {m : ℕ} {C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    {S : Finset F} {t : FaceSplitTree D S} (h : Balanced m C t)
    (hbig : m ≤ 6*S.card) : (t.cutCost : ℝ) ≤ 8 * C * potential m S.card := by
  induction h with
  | leaf hS =>
    simp only [cutCost, Nat.cast_zero]
    exact mul_nonneg (by positivity) (potential_nonneg hm hbig)
  | @node S T hS hT hd l r large lb rb cost hl hr ihl ihr =>
    have hleft : m ≤ 6*S.card := (Nat.le_of_lt large).trans lb
    have hright : m ≤ 6*T.card := (Nat.le_of_lt large).trans rb
    have hl' := ihl hleft
    have hr' := ihr hright
    have hcard : (S ∪ T).card = S.card + T.card := card_union_of_disjoint hd
    have hgain := sqrt_split_gain (a := (S.card:ℝ)) (b := (T.card:ℝ))
      (by positivity) (by positivity) (by exact_mod_cast hcard.symm ▸ lb)
      (by exact_mod_cast hcard.symm ▸ rb)
    have hgain' := mul_le_mul_of_nonneg_left hgain hC
    simp only [cutCost, Nat.cast_add]
    rw [hcard, Nat.cast_add] at cost
    rw [hcard]
    unfold potential at hl' hr' ⊢
    rw [Nat.cast_add, add_div]
    nlinarith

theorem Balanced.totalPerimeter_le {m : ℕ} {C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    {S : Finset F} {t : FaceSplitTree D S} (h : Balanced m C t)
    (hbig : m ≤ 6*S.card) :
    ((t.leaves.map D.perimeter).sum : ℝ) ≤ D.perimeter S + 16*C*S.card/Real.sqrt ((m:ℝ)/6) := by
  have hp := h.cutCost_le_potential hm hC hbig
  rw [totalPerimeter, Nat.cast_add, Nat.cast_mul]
  push_cast
  unfold potential at hp
  have hnonneg : 0 ≤ C * Real.sqrt (S.card:ℝ) := by positivity
  rw [mul_div_assoc]
  nlinarith

end FaceSplitTree
end RandomThresholds.LocalGlobal
