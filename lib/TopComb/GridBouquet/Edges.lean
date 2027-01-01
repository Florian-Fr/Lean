module

public import TopComb.GridBouquet.Comb
public import TopComb.GridWire.Range

/-!
# The complementary edges of the comb

The horizontal unit segments above the bottom row have endpoints
in the comb, disjoint open interiors, and cover its complement.
-/

@[expose] public section

noncomputable section

open TopComb.GridWire unitInterval

namespace TopComb.GridBouquet

variable {p q : ℕ}

/-- One horizontal edge of positive height. -/
def bar (i : Fin p × Fin q) : C(I, ↥(Wire p q)) where
  toFun t := ⟨((i.1.val:ℝ)+t.val,(i.2.val:ℝ)+1),
    ⟨segment_bounds t.property,segment_bounds (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)⟩,
    .inr ⟨i.2.val+1,by simp⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.add continuous_subtype_val).prodMk continuous_const

theorem bar_comb (i : Fin p × Fin q) (t : I) :
    bar i t ∈ comb p q ↔ t = 0 ∨ t = 1 := by
  change (i.2.val:ℝ) + 1 = 0 ∨ (∃ j : ℕ, (i.1.val:ℝ) + t.val = j) ↔ _
  constructor
  · rintro (h | ⟨j,h⟩)
    · linarith [Nat.cast_nonneg (α := ℝ) i.2.val]
    rcases le_or_gt j i.1.val with h₁|h₁
    · left
      have hu : (j:ℝ) ≤ i.1.val := by exact_mod_cast h₁
      exact Subtype.ext (show t.val = 0 by linarith [t.property.1])
    right
    have hl : (i.1.val:ℝ)+1 ≤ j := by exact_mod_cast h₁
    exact Subtype.ext (show t.val = 1 by linarith [t.property.2])
  rintro (rfl|rfl)
  · exact .inr ⟨i.1.val,by simp⟩
  exact .inr ⟨i.1.val+1,by simp⟩

theorem bar_sep {i j : Fin p × Fin q} {s t : I} (h : bar i s = bar j t)
    (hn : bar i s ∉ comb p q) : i = j ∧ s = t := by
  rw [bar_comb,not_or] at hn
  have hs : 0 < s.val := lt_of_le_of_ne s.property.1 (fun he => hn.1 (Subtype.ext he.symm))
  have hu : s.val < 1 := lt_of_le_of_ne s.property.2 (fun he => hn.2 (Subtype.ext he))
  have hx : (i.1.val:ℝ)+s.val = (j.1.val:ℝ)+t.val :=
    congrArg (fun z : ↥(Wire p q) => z.val.1) h
  have hy : (i.2.val:ℝ)+1 = (j.2.val:ℝ)+1 :=
    congrArg (fun z : ↥(Wire p q) => z.val.2) h
  have he : i.1.val = j.1.val := by
    rcases lt_trichotomy i.1.val j.1.val with hl|hl|hl
    · have hm : (i.1.val:ℝ)+1 ≤ j.1.val := by exact_mod_cast hl
      linarith [t.property.1]
    · exact hl
    have hm : (j.1.val:ℝ)+1 ≤ i.1.val := by exact_mod_cast hl
    linarith [t.property.2]
  rw [he] at hx
  refine ⟨Prod.ext (Fin.ext he) (Fin.ext ?_),Subtype.ext (add_left_cancel hx)⟩
  exact_mod_cast add_right_cancel hy

theorem bar_onto (z : ↥(Wire p q)) :
    z ∈ comb p q ∨ ∃ (i : Fin p × Fin q) (t : I), bar i t = z := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,he⟩ := z
  dsimp at hx hy he
  rcases he with he|⟨j,rfl⟩
  · exact .inl (.inr he)
  cases j with
  | zero => exact .inl (.inl (by simp))
  | succ j =>
    have hj : j < q := by exact_mod_cast hy.2
    rcases span_line hx with ⟨i,h⟩|⟨i,t,ht,h⟩
    · exact .inl (.inr ⟨i.val,h⟩)
    exact .inr ⟨(i,⟨j,hj⟩),⟨t,ht⟩,Subtype.ext (Prod.ext h.symm (Nat.cast_succ j).symm)⟩

end TopComb.GridBouquet
