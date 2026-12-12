module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Convex hulls on a supporting hyperplane

Restriction of a convex hull to the zero hyperplane of a linear functional that is nonnegative
on its generators, a counting lemma for disjoint families, and the coordinate maps of
`Fin (d + 1) → ℝ` onto its first `d` coordinates and its last coordinate. These are the lifting
steps of the dimension inductions in Theorems 2.2 and 3.2 of arXiv:1608.04279.
-/

open Finset

namespace TopComb

/-- Fewer than `#K` distinguished elements cannot meet every member of a disjoint family. -/
theorem exists_mem_disjoint_of_card_lt {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : α → Finset β) (hX : Pairwise fun i j => Disjoint (X i) (X j))
    (K : Finset α) (B : Finset β) (hcard : #B < #K) :
    ∃ i ∈ K, Disjoint (X i) B := by
  classical
  by_contra h
  have hex (i : K) : ∃ b : B, b.val ∈ X i := by
    have hn : ¬ Disjoint (X i) B := fun hi => h ⟨i, i.property, hi⟩
    simpa only [Finset.disjoint_left, not_forall, not_not, exists_prop,
      Subtype.exists, and_comm] using hn
  choose b hb using hex
  have hinj : Function.Injective b := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (hX (fun hh => hne (Subtype.ext hh))) (hb i)
      (hij ▸ hb j)
  have hle := Fintype.card_le_of_injective b hinj
  simp only [Fintype.card_coe] at hle
  omega

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear functional nonnegative on a set is nonnegative on its convex hull. -/
theorem linearMap_nonneg_of_mem_convexHull (f : E →ₗ[ℝ] ℝ) {s : Set E}
    (hs : ∀ x ∈ s, 0 ≤ f x) {x : E} (hx : x ∈ convexHull ℝ s) : 0 ≤ f x := by
  apply convexHull_min (t := {y | 0 ≤ f y}) hs _ hx
  intro x hx y hy a b ha hb _
  change 0 ≤ f (a • x + b • y)
  simpa using add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- On the zero hyperplane, points of a convex hull use only points on that hyperplane. -/
theorem mem_convexHull_zero_of_nonneg (f : E →ₗ[ℝ] ℝ) {s : Set E}
    (hs : ∀ x ∈ s, 0 ≤ f x) {x : E} (hx : x ∈ convexHull ℝ s) (hfx : f x = 0) :
    x ∈ convexHull ℝ {y ∈ s | f y = 0} := by
  let C := convexHull ℝ {y ∈ s | f y = 0}
  have hconv : Convex ℝ {y | 0 ≤ f y ∧ (f y = 0 → y ∈ C)} := by
    intro u hu v hv a b ha hb hab
    refine ⟨by simpa using add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1), ?_⟩
    intro hz
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hv.2 (by simpa [ha0, hb1] using hz)
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [hb0, ha1] using hu.2 (by simpa [hb0, ha1] using hz)
    have hab0 : a * f u + b * f v = 0 := by simpa using hz
    have hu0 : f u = 0 := by
      have := mul_nonneg hb hv.1
      nlinarith [hu.1, hv.1, lt_of_le_of_ne ha (Ne.symm ha0)]
    have hv0 : f v = 0 := by
      have := mul_nonneg ha hu.1
      nlinarith [hu.1, hv.1, lt_of_le_of_ne hb (Ne.symm hb0)]
    exact convex_convexHull ℝ _ (hu.2 hu0) (hv.2 hv0) ha hb hab
  exact (convexHull_min (t := {y | 0 ≤ f y ∧ (f y = 0 → y ∈ C)}) (fun y hy =>
    ⟨hs y hy, fun hy0 => subset_convexHull ℝ _ ⟨hy, hy0⟩⟩) hconv hx).2 hfx

/-- Projection from the hyperplane used in the dimension induction. -/
def initLinear (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x j := x j.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The last coordinate is the height above the hyperplane. -/
def lastLinear (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x (Fin.last d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem initLinear_snoc (d : ℕ) (x : Fin d → ℝ) (t : ℝ) :
    initLinear d (Fin.snoc x t) = x := by
  funext j
  simp [initLinear]

@[simp] theorem lastLinear_snoc (d : ℕ) (x : Fin d → ℝ) (t : ℝ) :
    lastLinear d (Fin.snoc x t) = t := by simp [lastLinear]

end TopComb
