module

public import TopComb.GridWire.Affine

/-!
# Inverse barycentric coordinates on the wireframe

A product of two piecewise-linear tent functions recovers each
barycentric coordinate on every grid edge.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.GridWire

open TopComb.SquareBraids Finset AbstractSimplicialComplex

variable {p q : ℕ}


/-- Hat function centred at the integer i. -/
def tent (i : ℕ) (x : ℝ) := max 0 (1 - |x - i|)

theorem tent_edge {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i k : ℕ) :
    tent k (i+t) = (if i = k then 1-t else 0) + (if i+1 = k then t else 0) := by
  obtain ⟨h₁,h₂⟩ := ht
  unfold tent
  by_cases hi : i = k
  · subst k
    simp only [ite_true,ite_eq_right (by omega : i+1 ≠ i),add_zero]
    rw [abs_of_nonneg (by linarith),max_eq_right (by linarith)]
    ring
  rw [ite_eq_right hi,zero_add]
  by_cases hk : i+1 = k
  · subst k
    rw [ite_eq_left rfl,Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith),
      max_eq_right (by linarith)]
    ring
  rw [ite_eq_right hk,max_eq_left]
  rcases lt_or_gt_of_ne hi with h|h
  · have he : (i:ℝ)+2 ≤ k := by exact_mod_cast (show i+2 ≤ k by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have he : (k:ℝ)+1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem tent_site (i k : ℕ) : tent k i = if i = k then 1 else 0 := by
  simpa using tent_edge (t := 0) ⟨le_rfl,zero_le_one⟩ i k

/-- The coefficient at a site in terms of Cartesian coordinates. -/
def weight (v : Site p q) (x : ℝ × ℝ) :=
  tent (ofLex v).1.val x.1 * tent (ofLex v).2.val x.2

theorem weight_site (u v : Site p q) :
    weight v (xy u) = Finsupp.single u (1 : ℝ) v := by
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective u
  obtain ⟨⟨a,b⟩,rfl⟩ := toLex.surjective v
  simp [weight,xy,tent_site,Finsupp.single_apply,Fin.val_inj]
  split_ifs <;> grind

theorem weight_along (v : Site p q) (e : Move p q) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : weight v (draw (along e t)) = along e t v := by
  obtain ⟨⟨a,b⟩,rfl⟩ := toLex.surjective v
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · rw [horizontal]
    simp [weight,tent_edge ht,tent_site,along,Finsupp.single_apply,ends,Fin.ext_iff]
    split_ifs <;> simp_all
  rw [vertical]
  simp [weight,tent_edge ht,tent_site,along,Finsupp.single_apply,ends,Fin.ext_iff]
  split_ifs <;> simp_all

theorem weight_draw (x : (grid p q).Realization) (v : Site p q) :
    weight v (draw x.val) = x.val v := by
  rcases cases_real x with ⟨u,h⟩|⟨e,t,ht,h⟩
  · rw [h,draw_vertex,weight_site]
  rw [← h,weight_along v e ht]

theorem injective : Function.Injective fun x : (grid p q).Realization => draw x.val := by
  intro x y h
  exact Subtype.ext (Finsupp.ext fun v =>
    (weight_draw x v).symm.trans ((congrArg (weight v) h).trans (weight_draw y v)))

end TopComb.GridWire
