module

public import TopComb.ShortIE.Coefficients
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin

/-! # Listing the nonzero terms

In Theorem 1.1 of arXiv:1207.2591 the signs come from parity. The
algorithm lists the sets of indices with nonzero coefficients. Fixed
length words can be used to enumerate all candidates, as repetitions
allow shorter nonempty sets.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset

variable {n k : ℕ} {V : Diagram n} {T : Finset (Fin n)}

/-- Candidate sets obtained as ranges of words. -/
def candidates (n k : ℕ) : Diagram n :=
  (univ : Finset (Fin k → Fin n)).image fun f => univ.image f

theorem mem_candidates (h : T.Nonempty) (hk : #T ≤ k) : T ∈ candidates n k := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨e⟩ : Nonempty (T ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  let f : Fin k → Fin n := Function.extend e (fun y : T => y.val) (fun _ => x)
  refine mem_image.mpr ⟨f,mem_univ _,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    by_cases hi : ∃ t, e t = i
    · obtain ⟨t,rfl⟩ := hi
      unfold f
      rw [e.injective.extend_apply]
      exact t.property
    simpa [f,Function.extend,hi] using hx
  intro y hy
  exact mem_image.mpr ⟨e ⟨y,hy⟩,mem_univ _,e.injective.extend_apply _ _ _⟩

/-- The output, with the coefficient of `T` given by `(-1)^(#T+1)`. -/
def output (V : Diagram n) :=
  let L := best V n
  (candidates n (score V L)).filter fun T => T ≠ ∅ ∧ keep V L T

theorem mem_output : T ∈ output V ↔ T ≠ ∅ ∧ keep V (best V n) T = true := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
    ⟨mem_candidates (nonempty_iff_ne_empty.mpr h.1) (size_keep h.2),h⟩⟩

theorem coeff_of_mem (h : T ∈ output V) : coeff V T = (-1)^(#T+1) := by
  obtain ⟨h₁,h₂⟩ := mem_output.mp h
  simp [coeff,h₁,sign,h₂,pow_succ]

theorem coeff_abs (h : T ∈ output V) : |coeff V T| = 1 := by
  simp [coeff_of_mem h,abs_pow]

theorem coeff_ne_zero : coeff V T ≠ 0 ↔ T ∈ output V := by
  constructor
  · intro h
    by_cases ht : T = ∅
    · exact (h (ht.symm ▸ coeff_empty V)).elim
    refine mem_output.mpr ⟨ht,?_⟩
    by_contra hh
    exact h (by simp [coeff,sign,ht,hh])
  intro h he
  have := coeff_abs h
  simp [he] at this

/-- The sum of binomial coefficients from `1` through `k`. -/
def terms (n k : ℕ) := ∑ i ∈ range k, n.choose (i+1)

theorem output_bound (hm : 2 ≤ #V) (hn : ∀ A ∈ V, A.Nonempty) :
    #(output V) ≤ terms n (bound n #V) := by
  let P (i : ℕ) := (univ : Finset (Fin n)).powersetCard (i+1)
  have hs : output V ⊆ (range (bound n #V)).biUnion P := by
    intro T ht
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_output.mp ht).1)
    have hc := (size_keep (mem_output.mp ht).2).trans (best_bound V hm hn)
    exact mem_biUnion.mpr ⟨#T-1,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨subset_univ _,by omega⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (by simp [P,terms]))

end TopComb.ShortIE
