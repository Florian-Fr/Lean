module

public import TopComb.BigradedAlgorithm.Redundant

/-! # The pivot-pair invariant and the simultaneous deletion test -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

variable {a : I → Grade} {A : Matrix I J K} [Fintype I] [Fintype J] [Fintype L]
  {b : J → Grade}

omit [Fintype I] in
theorem earlier_antisymm {o : OrderKey I} {i j : I} (h : Earlier o i j)
    (h' : Earlier o j i) : i = j := by
  let _ := o.ord
  exact le_antisymm h h'

theorem same_tie {i j : I} (he : a i = a j) :
    Earlier (byGrade a) i j ↔ Earlier (byGrade (Prod.swap ∘ a)) i j := by
  change (toLex (toLex (a i), Fintype.equivFin I i) ≤
    toLex (toLex (a j), Fintype.equivFin I j)) ↔
    toLex (toLex (a i).swap, Fintype.equivFin I i) ≤
    toLex (toLex (a j).swap, Fintype.equivFin I j)
  simp [he, Prod.Lex.toLex_le_toLex]

omit [Fintype J] in
theorem Tips.matched (t : Tips A a) (j : J) : Match a t.deg A (t.lx j) j ↔
    t.lx j = t.cx j := by
  constructor
  · intro h
    have h₁ := OrderKey.before (t.lex j) (t.colex j).1
    have h₂ := OrderKey.before (t.colex j) (t.lex j).1
    have he : a (t.cx j) = a (t.lx j) := by
      refine (t.graded.le (t.colex j).1).eq_or_lt.resolve_right ?_ |>.trans h.2.symm
      intro hl
      exact sorted_strict (a := Prod.swap ∘ a)
        (show (a (t.cx j)).swap < (a (t.lx j)).swap from
          Prod.swap_lt_swap.mpr (hl.trans_eq h.2.symm)) h₂
    exact earlier_antisymm h₂ ((same_tie he).mp h₁)
  · intro he
    exact ⟨t.lex j, by simp [deg, ← he]⟩

namespace Kernel

variable (H : Kernel A b L)

omit [Fintype I] in
/-- The diagonal-pair test of Theorem 11(ii). -/
theorem keep_iff (j : J) :
    H.keep j ↔ ¬ ∃ l, H.tips.lx l = j ∧ H.tips.cx l = j := by
  apply not_congr
  constructor
  · rintro ⟨l, h⟩
    have he : H.tips.lx l = j := by
      let _ := (byGrade b).ord
      exact pivot_unique (H.tips.lex l) h.1
    subst j
    exact ⟨l, rfl, ((H.tips.matched l).mp h).symm⟩
  · rintro ⟨l, rfl, h⟩
    exact ⟨l, (H.tips.matched l).mpr h.symm⟩


variable {N : Type} [Fintype N] (G : Kernel A b N)

omit [Fintype I] in
theorem pair_precedes (l : L) : ∃ j, G.tips.lx j = H.tips.lx l ∧
    Earlier (byGrade (Prod.swap ∘ b)) (G.tips.cx j) (H.tips.cx l) := by
  let x := H.mat.col l
  let y := G.coords *ᵥ x
  have hz : A *ᵥ x = 0 := by
    unfold x
    rw [← mulVec_single_one]
    exact H.null _
  have hxy : G.mat *ᵥ y = x := G.right x hz
  have h : (G.mat *ᵥ y) (H.tips.lx l) ≠ 0 := by rw [hxy]; exact (H.tips.lex l).1
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hne, hne'⟩ := mul_ne_zero_iff.mp hj
  have h₁ := OrderKey.before (G.tips.lex j) hne
  obtain ⟨r, hr, hr'⟩ := OrderKey.survives G.tips.left (G.tips.lex j) hne'
  obtain ⟨s, hs, hs'⟩ := OrderKey.survives G.tips.right (G.tips.colex j) hne'
  rw [hxy] at hr' hs'
  have h₂ := OrderKey.before (H.tips.lex l) hr'
  have h₃ := OrderKey.before (H.tips.colex l) hs'
  have aux {o : OrderKey J} {i j k : J} (h₁ : Earlier o i j) (h₂ : Earlier o j k) :
      Earlier o i k := by
    let _ := o.ord
    exact le_trans h₁ h₂
  exact ⟨j, earlier_antisymm (aux hr h₂) h₁, aux hs h₃⟩

omit [Fintype I] in
/-- Theorem 11(i). Both choices have exactly the same set of pivot pairs. -/
theorem pivot_pairs :
    Set.range (fun l => (H.tips.lx l, H.tips.cx l)) =
      Set.range (fun j => (G.tips.lx j, G.tips.cx j)) := by
  suffices key : ∀ {L N : Type} [Fintype L] [Fintype N] (H : Kernel A b L)
      (G : Kernel A b N), Set.range (fun l => (H.tips.lx l, H.tips.cx l)) ⊆
        Set.range (fun j => (G.tips.lx j, G.tips.cx j)) from
    Set.Subset.antisymm (key H G) (key G H)
  intro L N _ _ H G
  rintro _ ⟨l, rfl⟩
  obtain ⟨j, he, h₁⟩ := H.pair_precedes G l
  obtain ⟨m, hm, h₂⟩ := G.pair_precedes H j
  have hml : m = l := H.tips.left _ _ _ (H.tips.lex m)
    ((hm.trans he).symm ▸ H.tips.lex l)
  subst m
  exact ⟨j, Prod.ext he (earlier_antisymm h₁ h₂)⟩

end Kernel

end TopComb.BigradedAlgorithm
