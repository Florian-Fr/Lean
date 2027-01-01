module

public import TopComb.ProductObstruction.Images

/-! # Two countable bounded ultrametric spaces -/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex TopComb.Persistence TopComb.OperationStability
open TopComb.RipsOperations TopComb.DiscreteCohomology
open scoped Classical TensorProduct

namespace TopComb.ProductObstruction

variable {I X k : Type} [MetricSpace X] [Field k]

/-- Increasing thresholds in the interval from one to two. -/
def height (i : ℕ) := (2 : ℝ) - 1 / ((i : ℝ) + 1)

theorem height_lt (i : ℕ) : height i < 2 :=
  sub_lt_self _ (by positivity)

theorem height_increases : StrictMono height := by
  intro i j hij
  unfold height
  have h : (i : ℝ) + 1 < (j : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hij
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) h) _

theorem height_ge (i : ℕ) : 1 ≤ height i := by
  simpa [show height 0 = 1 by norm_num [height]] using height_increases.monotone (Nat.zero_le i)

/-- Two copies of the natural numbers with distinct metrics. -/
@[ext] structure Site (b : Bool) where
  /-- Index of the point. -/
  index : ℕ
deriving DecidableEq

/-- Distance parameter of a site in each copy. -/
def weight {b : Bool} (x : Site b) := if b then height x.index else 3

theorem one_le_weight {b : Bool} (x : Site b) : 1 ≤ weight x := by
  unfold weight
  split
  · exact height_ge _
  · norm_num

/-- Off-diagonal distances are maxima of the two point weights. -/
def gap {b : Bool} (x y : Site b) : ℝ := if x = y then 0 else max (weight x) (weight y)

theorem gap_ge {b : Bool} {x y : Site b} (h : x ≠ y) : 1 ≤ gap x y := by
  rw [gap, ite_eq_right h]
  exact (one_le_weight x).trans (le_max_left _ _)

/-- The first copy uses the increasing weights. The second is equidistant. -/
instance (b : Bool) : MetricSpace (Site b) where
  dist := gap
  dist_self _ := by simp [gap]
  dist_comm x y := by simp [gap, eq_comm, max_comm]
  dist_triangle x y z := by
    by_cases hx : x = y
    · subst y; simp [gap]
    by_cases hy : y = z
    · subst y; simp [gap]
    have h₁ := gap_ge hx
    have h₂ := gap_ge hy
    by_cases hz : x = z
    · rw [gap, ite_eq_left hz]
      linarith
    rw [gap, ite_eq_right hz]
    have h₃ : weight x ≤ gap x y := by rw [gap, ite_eq_right hx]; exact le_max_left _ _
    have h₄ : weight z ≤ gap y z := by rw [gap, ite_eq_right hy]; exact le_max_right _ _
    exact max_le (by linarith) (by linarith)
  eq_of_dist_eq_zero {x y} h := by
    by_contra he
    have := gap_ge he
    linarith

/-- The initial labels on either factor. -/
def sites (b : Bool) : Sites ℕ (Site b) where
  label := ⟨Site.mk, Site.index, fun _ => rfl, fun _ => rfl⟩
  sep _ _ hx := by_contra fun he => (gap_ge he).not_gt hx

/-- Product labels and the sup metric. -/
def grid : Sites (ℕ × ℕ) (Site true × Site false) where
  label := (sites true).label.prodCongr (sites false).label
  sep x y h := by
    change max (dist x.1 y.1) (dist x.2 y.2) < 1 at h
    exact Prod.ext ((sites _).sep _ _ (max_lt_iff.mp h).1) ((sites _).sep _ _ (max_lt_iff.mp h).2)

theorem first (n : ℕ) : (sites true).Stage (height (n+1)) (collapse n) where
  le := height_ge _
  idem i := by unfold collapse; split <;> simp_all
  spec i j := by
    by_cases he : i = j
    · subst j; rw [dist_self]; exact iff_of_true (by linarith [height_ge (n+1)]) rfl
    have hne : (sites true).label i ≠ (sites true).label j := (sites true).label.injective.ne he
    change gap ((sites true).label i) ((sites true).label j) < _ ↔ _
    rw [gap, ite_eq_right hne, max_lt_iff]
    change height i < _ ∧ height j < _ ↔ _
    rw [height_increases.lt_iff_lt, height_increases.lt_iff_lt]
    unfold collapse
    split <;> split <;> omega

theorem second (n : ℕ) : (sites false).Stage (height (n+1)) id where
  le := height_ge _
  idem _ := rfl
  spec i j := by
    by_cases he : i = j
    · subst j; rw [dist_self]; exact iff_of_true (by linarith [height_ge (n+1)]) rfl
    have hne : (sites false).label i ≠ (sites false).label j :=
      (sites false).label.injective.ne he
    change gap ((sites false).label i) ((sites false).label j) < _ ↔ i = j
    rw [gap, ite_eq_right hne]
    simp [weight, he, show ¬ (3 : ℝ) < height (n+1) by linarith [height_lt (n+1)]]

theorem product_stage (n : ℕ) : grid.Stage (height (n+1)) (Prod.map (collapse n) id) where
  le := height_ge _
  idem i := Prod.ext ((first n).idem _) rfl
  spec i j := by
    change max (dist ((sites true).label i.1) ((sites true).label j.1))
      (dist ((sites false).label i.2) ((sites false).label j.2)) < _ ↔ _
    rw [max_lt_iff, (first n).spec, (second n).spec]
    simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd]

end TopComb.ProductObstruction
