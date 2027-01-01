module

public import TopComb.GridWire.Affine

/-!
# Image of the drawing map

Each horizontal or vertical line is a union of elementary grid edges
and grid vertices. This includes a line of length zero.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.GridWire

open TopComb.SquareBraids Finset AbstractSimplicialComplex

variable {p q : ℕ}


theorem integer_bounds {i : Fin (p+1)} : 0 ≤ (i.val:ℝ) ∧ (i.val:ℝ) ≤ p := by
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩

theorem segment_bounds {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {i : Fin p} :
    0 ≤ (i.val:ℝ)+t ∧ (i.val:ℝ)+t ≤ p :=
  ⟨add_nonneg (Nat.cast_nonneg _) ht.1,(add_le_add_right ht.2 _).trans
    (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩

theorem xy_mem (v : Site p q) : xy v ∈ Wire p q :=
  ⟨⟨integer_bounds,integer_bounds⟩,.inl ⟨_,rfl⟩⟩

theorem range_draw (x : (grid p q).Realization) : draw x.val ∈ Wire p q := by
  rcases cases_real x with ⟨u,h⟩|⟨e,t,ht,h⟩
  · rw [h,draw_vertex]
    exact xy_mem u
  rw [← h]
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · rw [horizontal]
    exact ⟨⟨segment_bounds ht,integer_bounds⟩,.inr ⟨_,rfl⟩⟩
  rw [vertical]
  exact ⟨⟨integer_bounds,segment_bounds ht⟩,.inl ⟨_,rfl⟩⟩

theorem span_line {r : ℝ} (hr : 0 ≤ r ∧ r ≤ (p : ℝ)) :
    (∃ i : Fin (p+1), r = i.val) ∨
      (∃ i : Fin p, ∃ t ∈ Set.Icc (0:ℝ) 1, r = (i.val : ℝ)+t) := by
  obtain ⟨hl,hu⟩ := hr
  rcases hu.eq_or_lt with h|h
  · exact .inl ⟨Fin.last p,h⟩
  have hf := Nat.floor_le hl
  have hi : ⌊r⌋₊ < p := by exact_mod_cast hf.trans_lt h
  refine .inr ⟨⟨⌊r⌋₊,hi⟩,r-⌊r⌋₊,⟨sub_nonneg.mpr hf,?_⟩,?_⟩
  · linarith [Nat.lt_floor_add_one r]
  dsimp
  ring

/-- The coordinate drawing with codomain restricted to the wireframe. -/
def point (x : (grid p q).Realization) : ↥(Wire p q) := ⟨draw x.val,range_draw x⟩

theorem surjective : Function.Surjective (point (p := p) (q := q)) := by
  rintro ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩
  dsimp at hx hy hm
  rcases hm with ⟨i,rfl⟩|⟨j,rfl⟩
  · let a : Fin (p+1) := ⟨i,Nat.lt_succ_iff.mpr (by exact_mod_cast hx.2)⟩
    rcases span_line hy with ⟨b,rfl⟩|⟨b,t,ht,rfl⟩
    · refine ⟨(grid p q).vertex (toLex (a,b)),Subtype.ext ?_⟩
      simp only [point,vertex_val,draw_vertex]
      rfl
    exact ⟨⟨_,along_mem (Sum.inr (a,b)) ht⟩,Subtype.ext (vertical a b t)⟩
  let b : Fin (q+1) := ⟨j,Nat.lt_succ_iff.mpr (by exact_mod_cast hy.2)⟩
  rcases span_line hx with ⟨a,rfl⟩|⟨a,t,ht,rfl⟩
  · refine ⟨(grid p q).vertex (toLex (a,b)),Subtype.ext ?_⟩
    simp only [point,vertex_val,draw_vertex]
    rfl
  exact ⟨⟨_,along_mem (Sum.inl (a,b)) ht⟩,Subtype.ext (horizontal a b t)⟩

end TopComb.GridWire
