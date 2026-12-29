module

public import TopComb.QuantitativeDBS.Upper
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Small subsystems with exactly the same integer solutions -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

open AlgebraicHelly
variable {n k h : ℕ} {I : Type}


/-- Row residual `a x - b`. -/
abbrev Row (n : ℕ) := (Fin n → ℝ) →ᴬ[ℝ] ℝ

/-- Weak halfspace corresponding to a row. -/
def half (g : Row n) := {x | g x ≤ 0}

/-- Integer points in a set. -/
def points (P : Set (Fin n → ℝ)) := lattice n ∩ P

/-- A uniform bound on the size of a subsystem retaining exactly the given integer points. -/
def Rows (n k h : ℕ) :=
  ∀ {J : Type} (g : J → Row n) (s : Finset J) (T : Finset (Fin n → ℝ)),
    #T = k → points (cut (half ∘ g) s) = T →
    ∃ t ⊆ s, #t ≤ h ∧ points (cut (half ∘ g) t) = T

theorem half_convex (g : Row n) : Convex ℝ (half g) :=
  (convex_Iic (𝕜 := ℝ) (0 : ℝ)).affine_preimage g.toAffineMap

theorem convex_finite (U : I → Set (Fin n → ℝ)) (s : Finset I) (T : Finset (Fin n → ℝ))
    (hc : ∀ i ∈ s, Convex ℝ (U i)) (ht : #T = k) (he : points (cut U s) = T) :
    ∃ t ⊆ s, #t ≤ limit n k ∧ points (cut U t) = T := by
  by_contra! hn
  have ha : Many (lattice n) (k+1) (cut U s) := by
    apply quantitative_bound n k U s hc
    intro t hts hle
    have hsub : (T : Set (Fin n → ℝ)) ⊆ points (cut U t) := by
      rw [← he]
      exact Set.inter_subset_inter (Set.Subset.refl _) (cut_anti hts)
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ points (cut U t) ⊆ T from
      fun h => hn t hts hle (Set.Subset.antisymm h hsub))
    refine ⟨insert x T,by rw [card_insert_of_notMem hx', ht],?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hx
    exact hsub hy
  obtain ⟨w,hw,h⟩ := ha
  have hs : w ⊆ T := by
    intro x hx
    exact (show x ∈ (T : Set (Fin n → ℝ)) by rw [← he]; exact h x hx)
  have := card_le_card hs
  omega

theorem rows_limit (n k : ℕ) : Rows n k (limit n k) := by
  intro J g s T ht he
  exact convex_finite _ s T (fun i _ => half_convex (g i)) ht he

theorem rows_exist (n k : ℕ) : ∃ h, Rows n k h := ⟨limit n k,by
  intro J g
  exact rows_limit n k g⟩

/-- The least uniform bound of Theorem 1. -/
def number (n k : ℕ) := Nat.find (rows_exist n k)

theorem rows_number (n k : ℕ) : Rows n k (number n k) := by
  intro J g
  exact Nat.find_spec (rows_exist n k) g

/-- Theorem 1 of arXiv:1405.2480, with the explicit ceiling bound. -/
theorem number_le (n k : ℕ) : number n k ≤ limit n k :=
  Nat.find_min' (rows_exist n k) (by intro J g; exact rows_limit n k g)

/-- Theorem 1 in matrix form. No boundedness hypothesis is necessary. -/
theorem system {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (T : Finset (Fin n → ℝ)) (ht : #T = k) (he : points {x | A.mulVec x ≤ b} = T) :
    ∃ s : Finset (Fin m), #s ≤ number n k ∧
      points {x | ∀ i ∈ s, A.mulVec x i ≤ b i} = T := by
  let a (i) := ((LinearMap.proj i).comp A.toLin').toContinuousLinearMap
  let g (i) : Row n := (a i).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (b i)
  have ha (s) : cut (half ∘ g) s = {x | ∀ i ∈ s, A.mulVec x i ≤ b i} := by
    ext x
    change (∀ i ∈ s, (A.mulVec x i - b i) ≤ 0) ↔ _
    simp
  have hh : points (cut (half ∘ g) univ) = T := by
    rw [ha,← he]
    simp [Pi.le_def]
  obtain ⟨s,_,hs,hm⟩ := rows_number n k g _ T ht hh
  exact ⟨s,hs,by rwa [← ha]⟩

end TopComb.QuantitativeDBS
