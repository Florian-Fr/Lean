module

public import TopComb.PosetSorting.GapDegree
public import TopComb.PosetSorting.GapFormDegree
public import TopComb.PosetSorting.GapPoset

/-!
# Quadratic inequalities for gap counts of a linear extension

Place the two marks of each gap at a prescribed distance and fix the
distance from bottom to top. In a simple refinement of this system,
the mixed degrees on the distinguished face count linear extensions.
Leaving two directions free gives the six entries of the gap form.

This proves the inequalities used in Section 3 of Chan, Pak and Panova,
*On the cross-product conjecture for the number of linear extensions*.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.PosetSorting

namespace GapModel

variable {V E : Type*} [Fintype V] [Fintype E] {P : GapModel V E} {h : E → ℝ}

theorem Resolution.form (R : P.Resolution h) (k l u : ℕ)
    (hc : k+l+u+6 = Fintype.card V) :
    GapForm (#(P.words P.B (k+2) l u)) (#(P.words P.B k (l+2) u))
      (#(P.words P.B k l (u+2))) (#(P.words P.B (k+1) l (u+1)))
      (#(P.words P.B k (l+1) (u+1))) (#(P.words P.B (k+1) (l+1) u)) := by
  obtain ⟨L,d⟩ := directions_exist P k l u
  have hg := gapForm_degree R.bounded R.simple R.valid L
    (by rw [d.length,card_B];omega) (d.support R) P.first P.second P.outer
    (fun _ hB hv => valid_first R.bounds hB (R.refines _ hv))
    (fun _ hB hv => valid_second R.bounds hB (R.refines _ hv))
    (fun _ hB hv => valid_outer R.bounds hB (R.refines _ hv))
  have eq {A : List (E → ℝ)} {i j t : ℕ} (ha : P.Directions A i j t)
      (he : i+j+t=k+l+u+2) :
      P.G.degree h P.B A = (#(P.words P.B i j t) : ℝ) :=
    degree_words R ha R.valid (Subset.refl _) (by rw [card_B];omega)
  rw [eq d.fst.fst (by omega),eq d.snd.snd (by omega),eq d.out.out (by omega),
    eq d.out.fst (by omega),eq d.out.snd (by omega),eq d.snd.fst (by omega)] at hg
  exact hg

end GapModel

variable {X : Type*} [Fintype X] {r : X → X → Prop} [IsPartialOrder X r]
    {x y z : X}

open GapPoset in
private theorem chain_form (hxy : r x y) (hyz : r y z) (hne : x ≠ y)
    (hne' : y ≠ z) (k l : ℕ) (hsize : k+l+4 ≤ Fintype.card X) :
    HasGapForm r x y z (k+1) (l+1) := by
  have hxz : x ≠ z := fun e => hne (antisymm_of r hxy (e.symm ▸ hyz))
  let P := model r x y z
  obtain ⟨h,hs,hv,href,hl⟩ := Network.simple_refinement (strict hxy hyz hne hne')
    (solve (r := r) hne hxz hne')
  have H : P.Resolution h := ⟨bounds r x y z,bounded r x y z,hs,hv,href,hl⟩
  let u := Fintype.card X - (k+l+4)
  have hc := card_vertex X
  have hd : k+l+u+6 = Fintype.card (Vertex X) := by unfold u; omega
  have hform := H.form k l u hd
  unfold P at hform
  rw [card_words r x y z (k+2) l u (by omega),card_words r x y z k (l+2) u (by omega),
    card_words r x y z k l (u+2) (by omega),card_words r x y z (k+1) l (u+1) (by omega),
    card_words r x y z k (l+1) (u+1) (by omega),card_words r x y z (k+1) (l+1) u (by omega)] at hform
  simpa only [HasGapForm,Nat.cast_succ,Nat.cast_add,Nat.cast_ofNat,add_assoc,
    show (1:ℤ)+1 = 2 by decide, show (2:ℤ)+1 = 1+2 by decide] using hform


private theorem zero_large_gap (r : X → X → Prop) (x y z : X) (a b : ℤ)
    (h : Fintype.card X < a + b) : signedGapCount r x y z a b = 0 := by
  by_contra! hne
  obtain ⟨s,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hs
  have hb : position s z ≤ Fintype.card X := card_le_univ _
  omega

/-- The six gap counts satisfy the mixed quadratic inequality and all three
log-concavity bounds, with no comparability hypothesis on the marks. -/
theorem hasGapForm (r : X → X → Prop) [IsPartialOrder X r] (x y z : X)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) : HasGapForm r x y z k l := by
  by_cases he : ¬ r y x ∧ ¬ r z y ∧ ¬ r z x
  · by_cases hh : k+l+2 ≤ Fintype.card X
    · obtain ⟨hpo,hxy,hyz,hne,hne'⟩ := chainOrder_spec he
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      have ha := chain_form hxy hyz hne hne' k l (by omega)
      unfold HasGapForm at ha ⊢
      simp (disch := omega) only [signedGapCount_chainOrder he.1 z] at ha
      exact ha
    · unfold HasGapForm
      rw [zero_large_gap r x y z ((k:ℤ)+2) l (by omega),
        zero_large_gap r x y z k ((l:ℤ)+2) (by omega),
        zero_large_gap r x y z ((k:ℤ)+1) ((l:ℤ)+1) (by omega)]
      constructor
      · simp
      · simp
      · simp
      · intro u v; simp [sq_nonneg]
  · have hz (i j : ℤ) (hi : 0 < i) (hj : 0 < j) : signedGapCount r x y z i j = 0 :=
      Nat.eq_zero_of_not_pos fun hp =>
        he ((signedGapCount_pos_iff_unrestricted r x y z hi hj).mp hp).1
    unfold HasGapForm
    rw [hz (k+2) l (by omega) (by omega),hz k (l+2) (by omega) (by omega),
      hz k l (by omega) (by omega),hz (k+1) l (by omega) (by omega),
      hz k (l+1) (by omega) (by omega),hz (k+1) (l+1) (by omega) (by omega)]
    constructor <;> simp

end TopComb.PosetSorting
