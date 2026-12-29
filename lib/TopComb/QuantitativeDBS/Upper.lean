module

public import TopComb.QuantitativeDBS.Fibers
public import TopComb.AlgebraicHelly.Lattice
import Mathlib.Tactic.Ring

/-! # The bound in Theorem 1 of arXiv:1405.2480 -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

open AlgebraicHelly
variable {n k : ℕ}

/-- The printed bound with natural subtraction performed last. The quotient is
the ceiling of `2(k + 1) / 3`. -/
def limit (n k : ℕ) := 2^n * ((2*k+4)/3) + 2 - 2*((2*k+4)/3)

theorem two_pow_ge (hn : 0 < n) : 2 ≤ 2^n := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn

theorem limit_eq (hn : 0 < n) (k : ℕ) :
    limit n k = (2^n - 2) * ((2*k+4)/3) + 2 := by
  have h := two_pow_ge hn
  have he : 2^n = (2^n-2)+2 := by omega
  unfold limit
  nth_rw 1 [he]
  rw [add_mul]
  omega

theorem pack (hn : 0 < n) : Packing (lattice n) (k+1) (limit n k) := by
  intro J fj p A T hi hp ht hT hm ha hta hpa hc
  let W := univ.image p
  let X := W ∪ T
  have hd : Disjoint W T := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hpa i (hta _ h).2
  have hx (x) (h : x ∈ X) : x ∈ lattice n ∧ ((∃ i, p i = x) ∨ x ∈ A) := by
    rcases mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨hp i,Or.inl ⟨i,rfl⟩⟩
    exact ⟨(hta _ h).1, Or.inr (hta _ h).2⟩
  have h (x) (hx' : x ∈ X) (y) (hy' : y ∈ X) (hn : x ≠ y) (he : parity x = parity y) :
      midpoint ℝ x y ∈ T := by
    obtain ⟨hx₁,hx₂⟩ := hx _ hx'
    obtain ⟨hy₁,hy₂⟩ := hx _ hy'
    apply hT _ _ (grid_mid hx₁ hy₁ he)
    rcases hx₂ with ⟨i,rfl⟩|h₁ <;> rcases hy₂ with ⟨j,rfl⟩|h₂
    · exact hm i j (fun e => hn (congrArg p e))
    · exact ha i y h₂
    · rw [midpoint_comm]; exact ha j x h₁
    · exact hc x h₁ y h₂
  have he : Fintype.card (Fin n → Fin 2) = 2^n := by simp
  have hb := fiber_bound parity (show T ⊆ X from subset_union_right) h (he.symm ▸ two_pow_ge hn)
  rw [he,show #X = Fintype.card J + #T by
    rw [card_union_of_disjoint hd,card_image_of_injective _ hi,card_univ]] at hb
  rw [limit_eq hn]
  exact (Nat.le_of_add_le_add_right hb).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

/-- The finite convex quantitative intersection bound, including dimension zero. -/
theorem quantitative_bound (n k : ℕ) : Bound (Many (lattice n) (k+1)) (limit n k) := by
  intro J U s hc ht
  by_cases hn : 0 < n
  · have hp : Packing (lattice n) (k+1) (limit n k) := by
      intro J fj p; exact pack hn p
    exact hp.bound (discrete_grid (Set.Subset.refl _)) U s hc ht
  have he : n = 0 := by omega
  subst n
  obtain ⟨t,hk,hw⟩ := ht ∅ (empty_subset _) (by simp)
  have hp : #t ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim ..
  have h0 : k = 0 := by omega
  subst k
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #t by omega)
  refine ⟨{x},by simp,fun y hy => ?_⟩
  have hyx := mem_singleton.mp hy
  subst y
  refine ⟨(hw x hx).1,fun i hi => ?_⟩
  obtain ⟨v,hv,ha⟩ := ht {i} (singleton_subset_iff.mpr hi) (by simp [limit])
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #v by omega)
  exact Subsingleton.elim z x ▸ (ha z hz).2 i (mem_singleton_self _)

end TopComb.QuantitativeDBS
