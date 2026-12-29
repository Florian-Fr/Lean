module

public import TopComb.AlgebraicHelly.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The multicolor triangle bound -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical


/-- A complete graph covered by at most `k` triangle-free graphs has at most `n`
vertices. Assigning each edge any covering color gives the coloring formulation. -/
def TriangleBound (k n : ℕ) : Prop :=
  ∀ {I J : Type} (s : Finset I) (C : Finset J) (e : J → I → I → Prop),
    #C ≤ k → (∀ c i j, e c i j → e c j i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ c ∈ C, e c i j) →
    (∀ c ∈ C, ∀ i ∈ s, ∀ j ∈ s, ∀ l ∈ s, i ≠ j → i ≠ l → j ≠ l →
      e c i j → e c i l → ¬ e c j l) → #s ≤ n

theorem triangle_zero : TriangleBound 0 1 := by
  intro I J s C e hc _ he _
  rw [card_le_one]
  intro i hi j hj
  by_contra hn
  obtain ⟨c,hc',_⟩ := he i hi j hj hn
  exact (card_pos.mpr ⟨_,hc'⟩).not_ge hc

theorem TriangleBound.step {k n : ℕ} (h : TriangleBound k n) :
    TriangleBound (k+1) ((k+1)*n+1) := by
  intro I J s C e hc hs he ht
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  let U (c) := (s.erase i).filter (e c i)
  have hu (c) (hc' : c ∈ C) : #(U c) ≤ n := by
    have hmem {j} (hj : j ∈ U c) : j ∈ s :=
      (mem_erase.mp (mem_filter.mp hj).1).2
    refine h (U c) (C.erase c) e (by rw [card_erase_of_mem hc']; omega) hs ?_ ?_
    · intro j hj l hl hn
      obtain ⟨d,hd,hjl⟩ := he j (hmem hj) l (hmem hl) hn
      refine ⟨d,mem_erase.mpr ⟨?_,hd⟩,hjl⟩
      rintro rfl
      exact ht d hd i hi j (hmem hj) l (hmem hl)
        (mem_erase.mp (mem_filter.mp hj).1).1.symm (mem_erase.mp (mem_filter.mp hl).1).1.symm
        hn (mem_filter.mp hj).2 (mem_filter.mp hl).2 hjl
    · exact fun d hd j hj l hl m hm =>
        ht d (mem_erase.mp hd).2 j (hmem hj) l (hmem hl) m (hmem hm)
  have hsub : s.erase i ⊆ C.biUnion U := by
    intro j hj
    obtain ⟨c,hc',he'⟩ := he i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    exact mem_biUnion.mpr ⟨c,hc',mem_filter.mpr ⟨hj,he'⟩⟩
  rw [← card_erase_add_one hi]
  exact Nat.add_le_add_right ((card_le_card hsub).trans
    ((card_biUnion_le_card_mul C U n hu).trans (Nat.mul_le_mul_right n hc))) _

theorem triangle_exists (k : ℕ) : ∃ n, TriangleBound k n := by
  induction k with
  | zero => exact ⟨_,triangle_zero⟩
  | succ _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨_,h.step⟩

/-- One less than the multicolor triangle Ramsey number; the empty palette gives one. -/
def triangleMax (k : ℕ) := Nat.find (triangle_exists k)

theorem triangle_max (k : ℕ) : TriangleBound k (triangleMax k) :=
  Nat.find_spec (triangle_exists k)

end TopComb.AlgebraicHelly
