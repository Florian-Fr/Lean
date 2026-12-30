module

public import TopComb.PosetSorting.GapRankFiber
public import TopComb.PosetSorting.GapRankJump
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Recurrence for ranked words

Count pairs of a full word and an adjacent cut that merges to a prescribed
pair of gaps. Grouped by the shorter word, the potential jumps sum to the
largest difference on a tied edge, or zero. Grouped by the full word, the
jumps telescope along one of three segments. These are the two sides of
the recurrence.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace TopComb.PosetSorting.GapModel

variable {V E Q : Type*} {P : GapModel V E} {π : V → Q} {F : Finset E}
    {g : V → ℝ} [Fintype V] [Fintype E]

theorem mem_words_iff {k l u : ℕ} {J : V → Fin (k+l+u+4)} :
    J ∈ P.words F k l u ↔ P.Base F J ∧ P.Gaps J k l := by
  rw [words, mem_filter_univ]
  constructor
  · rintro ⟨hs,h₀,ht,h₁,h₂,hm,he⟩
    exact ⟨⟨hs,h₀,by omega,hm,he⟩,h₁,h₂⟩
  · rintro ⟨⟨hs,h₀,ht,hm,he⟩,h₁,h₂⟩
    exact ⟨hs,h₀,by omega,h₁,h₂,hm,he⟩

private theorem marked_sum (P : GapModel V E) (F : Finset E) (k l u n : ℕ)
    (hn : n = k+l+u+4) (v : ℝ) :
    (∑ R ∈ (univ : Finset (V → Fin n)).filter (P.Base F),
      if P.Gaps R k l then v else 0) = v * (#(P.words F k l u) : ℝ) := by
  subst n
  have he : ((univ : Finset (V → Fin (k+l+u+4))).filter (P.Base F)).filter
      (fun R => P.Gaps R k l) = P.words F k l u := by
    ext J
    simp only [mem_filter,mem_univ,true_and,mem_words_iff]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]

private theorem sum_by_word (P : GapModel V E) (F : Finset E) (k l u : ℕ) (g : V → ℝ) :
    (∑ J ∈ P.words F k l u, ∑ w ∈ P.lifts F J, P.jump g w.1 w.2) =
      ∑ R ∈ (univ : Finset (V → Fin (k+l+u+4+1))).filter (P.Base F),
        ∑ i, if P.Gaps (mergeRank i ∘ R) k l then P.jump g R i else 0 := by
  conv => lhs; simp only [lifts, sum_filter]
  rw [sum_comm,steps,sum_product]
  refine sum_congr rfl fun R hr => sum_congr rfl fun i _ => ?_
  have h := (mem_filter.1 hr).2
  change (∑ J ∈ P.words F k l u, if mergeRank i ∘ R = J then P.jump g R i else 0) = _
  rw [Finset.sum_ite_eq _ (mergeRank i ∘ R) (fun _ => P.jump g R i)]
  simp [mem_words_iff,h.merge]

variable [Fintype Q]

/-- Count merges of adjacent ranks, weighted by potential differences. -/
theorem word_recurrence (P : GapModel V E) (k l u : ℕ)
    (hp : Projection P F π) (hc : Fintype.card Q = k+l+u+5)
    (hb : Bounds P) (hn : ∀ e ∉ P.B, 0 ≤ P.G.grad g e) (hg : P.G.Free (F \ P.B) g) :
    (∑ J ∈ P.words F k l u, P.weight g J) =
      (g P.y - g P.x) * (#(P.words F (k+1) l u) : ℝ) +
      (g P.z - g P.y) * (#(P.words F k (l+1) u) : ℝ) +
      ((g P.t - g P.o) - (g P.z - g P.x)) * (#(P.words F k l (u+1)) : ℝ) := by
  have h₁ : (∑ J ∈ P.words F k l u, P.weight g J) =
      ∑ J ∈ P.words F k l u, ∑ w ∈ P.lifts F J, P.jump g w.1 w.2 := by
    exact sum_congr rfl fun _ hj => (sum_lifts hp hc hb (mem_words_iff.1 hj).1 hn hg).symm
  let n := k+l+u+4+1
  rw [h₁, sum_by_word, ← marked_sum P F (k+1) l u n (by unfold n; omega),
    ← marked_sum P F k (l+1) u n (by unfold n; omega),
    ← marked_sum P F k l (u+1) n (by unfold n; omega),
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun R hr => sum_jump_gaps (mem_filter.1 hr).2 hp hc hg k l

end TopComb.PosetSorting.GapModel
