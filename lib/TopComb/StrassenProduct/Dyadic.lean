module

public import TopComb.StrassenProduct.Run

/-!
# Orders of the square multiplications

Every charge on the bill is for a dyadic square no wider than
the input size after rounding. The leaves use no matrix products.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.StrassenProduct

open TopComb.FastReduction

variable {k : Type} [Field k] {V W : Type u} [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

theorem solve_dyadic (d q : ℕ) (l : List (V × W)) (b : ℕ)
    (h : b ∈ (solve B d q l).bill.calls) : ∃ e ≤ d, b = 2^e := by
  induction d generalizing q l with
  | zero =>
    cases l with
    | nil => simp [solve] at h
    | cons a _ =>
      rcases a with ⟨x,y⟩
      rw [solve,single] at h
      split at h <;> simp at h
  | succ d ih =>
    rw [solve,FastReduction.join,Bill.node] at h
    simp only [Bill.plus,Bill.tile,List.append_nil,List.mem_append,List.mem_replicate,
      or_self] at h
    rcases h with (h|h)|⟨_,h⟩
    · obtain ⟨e,he,rfl⟩ := ih _ _ h
      exact ⟨e,Nat.le_succ_of_le he,rfl⟩
    · obtain ⟨e,he,rfl⟩ := ih _ _ h
      exact ⟨e,Nat.le_succ_of_le he,rfl⟩
    · exact ⟨d,Nat.le_succ _,h⟩

variable [AddCommGroup V] [Module k V] (f : V →ₗ[k] W)

theorem two_dyadic (d : ℕ) (l m : List V) (b : ℕ)
    (h : b ∈ (two B f d l m).2.calls) : ∃ e ≤ d, b = 2^e := by
  simp only [two,Bill.plus,Bill.tile,List.mem_append,List.mem_replicate] at h
  rcases h with (h|h)|⟨_,h⟩
  · exact solve_dyadic B _ _ _ b h
  · exact solve_dyadic B _ _ _ b h
  · exact ⟨d,le_rfl,h⟩

end TopComb.StrassenProduct
