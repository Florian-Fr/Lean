module

public import TopComb.AlgebraicHelly.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-! # Sharpness in dimension two, arXiv:1508.02380 -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical


private def half (a : ℝ × ℝ) (b : ℝ) : Set (Fin 2 → ℝ) :=
  {x | a.1 * x 0 + a.2 * x 1 ≤ b}

private theorem lower {n : ℕ} {S : Set (Fin 2 → ℝ)} (a : Fin (n+1) → ℝ × ℝ)
    (b : ℝ) (z : Fin (n+1) → Fin 2 → ℤ)
    (hz : ∀ i, grid (z i) ∈ S)
    (hm : ∀ i j, i ≠ j → grid (z i) ∈ half (a j) b)
    (hs : ∀ x ∈ S, (∀ i, x ∈ half (a i) b) → False) : ¬ Bound (Hit S) n := by
  intro hb
  let U (i) := half (a i) b
  have hc (i) (_ : i ∈ univ) : Convex ℝ (U i) := by
    refine convex_halfSpace_le ⟨?_,?_⟩ b
    · intro x y; simp only [Pi.add_apply]; ring
    · intro c x; simp only [Pi.smul_apply,smul_eq_mul]; ring
  have h (t : Finset (Fin (n+1))) (_ : t ⊆ univ) (ht : #t ≤ n) : Hit S (cut U t) := by
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
      (show #t < #univ by simpa using Nat.lt_succ_of_le ht)
    exact ⟨_, hz i, fun j hj => hm i j (by rintro rfl; contradiction)⟩
  obtain ⟨x,hx,hx'⟩ := hb U univ hc h
  exact hs x hx fun i => hx' i (mem_univ _)

/-- Theorem 1.1, lower bound. Four closed half-planes isolate the missing origin. -/
theorem dense_sharp : ∃ S : Set (Fin 2 → ℝ), Dense S ∧ ¬ Bound (Hit S) 3 := by
  refine ⟨{0}ᶜ,dense_compl_singleton _,?_⟩
  refine lower ![(1,0),(-1,0),(0,1),(0,-1)] 0
    ![![1,0],![-1,0],![0,1],![0,-1]] ?_ ?_ ?_
  · intro i hi
    have h : grid _ = (0 : Fin 2 → ℝ) := hi
    have h₁ := congrFun h 0
    have h₂ := congrFun h 1
    have he := And.intro h₁ h₂
    fin_cases i <;> norm_num [grid] at he
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [half,grid]
  · intro x hx ha
    apply hx
    change x = 0
    have h := And.intro (And.intro (ha 0) (ha 1)) (And.intro (ha 2) (ha 3))
    norm_num [half] at h
    ext i
    fin_cases i <;> norm_num <;> linarith

private def evenGrid : AddSubgroup (Fin 2 → ℤ) where
  carrier := {x | ∀ i, x i % 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    rw [Pi.add_apply,Int.add_emod,hx i,hy i]; decide
  neg_mem' := by
    intro x hx i
    rw [Pi.neg_apply]
    have := hx i
    omega

private theorem grid_inj : Function.Injective (grid (d := 2)) := by
  intro a b h
  ext i
  exact Int.cast_injective (α := ℝ) (congrFun h i)

set_option maxHeartbeats 450000 in
/-- Theorem 1.2, lower bound for the proper full-rank sublattice `2ℤ²`. -/
theorem grid_sharp : ∃ H : AddSubgroup (Fin 2 → ℤ), H ≠ ⊤ ∧
    ¬ Bound (Hit (lattice 2 \ translate H 0)) 5 := by
  refine ⟨evenGrid,?_,?_⟩
  · intro h
    have hh : ![1,0] ∈ evenGrid := by rw [h]; trivial
    have he : (![1,0] : Fin 2 → ℤ) 0 % 2 = 0 := hh 0
    contradiction
  let z : Fin 6 → Fin 2 → ℤ := ![![1,0],![-1,0],![0,1],![0,-1],![1,1],![-1,-1]]
  refine lower ![(2,-1),(-2,1),(-1,2),(1,-2),(1,1),(-1,-1)] 1 z ?_ ?_ ?_
  · intro i
    refine ⟨⟨z i,rfl⟩,?_⟩
    rintro ⟨w,hw,he⟩
    have hz : w = z i := by simpa using grid_inj he
    subst w
    have h : z i 0 % 2 = 0 ∧ z i 1 % 2 = 0 := ⟨hw 0,hw 1⟩
    fin_cases i <;> norm_num [z] at h
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [z,half,grid]
  · rintro _ ⟨⟨x,rfl⟩,hx⟩ ha
    have h := And.intro (And.intro (ha 0) (ha 1))
      (And.intro (And.intro (ha 2) (ha 3)) (And.intro (ha 4) (ha 5)))
    norm_num [half,grid] at h
    have he : x = 0 := by
      ext i
      have ha : (-1 : ℝ) < x i := by fin_cases i <;> norm_num <;> linarith
      have hb : (x i : ℝ) < 1 := by fin_cases i <;> norm_num <;> linarith
      norm_cast at ha hb
      rw [Pi.zero_apply]
      omega
    subst x
    exact hx ⟨0,evenGrid.zero_mem,by simp⟩

end TopComb.AlgebraicHelly
