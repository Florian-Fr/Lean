module

public import ColorfulBU.Covering

@[expose] public section

/-!
# The colorful Borsuk–Ulam theorem

The rows of a matrix lie in intersecting cube facets when a column that maximizes absolute value
in two distinct rows has entries of the same strict sign. Theorem 1.1 of arXiv:2309.14539 follows
by applying the colorful antipodal covering theorem to the positive maximum sets of the rows.
-/

noncomputable section

open Set TopComb TopComb.Examples

namespace ColorfulBU

/-- Rows in intersecting cube facets, as defined before Theorem 1.1 of arXiv:2309.14539. -/
def RowsICF {d : ℕ} (A : Fin (d + 1) → Fin (d + 1) → ℝ) : Prop :=
  ∀ a b, a ≠ b → ∀ j,
    (∀ i, |A a i| ≤ |A a j|) → (∀ i, |A b i| ≤ |A b j|) → 0 < A a j * A b j

/-- Theorem 1.1 of arXiv:2309.14539: an odd matrix-valued map has either incompatible cube
facets or a nonnegative transversal of row maxima. -/
theorem theorem_1_1 {d : ℕ}
    (f : C(Sphere d, Fin (d + 1) → Fin (d + 1) → ℝ))
    (hf : ∀ x, f (-x) = -f x) :
    ∃ x, ¬RowsICF (f x) ∨ ∃ π : Equiv.Perm (Fin (d + 1)),
      ∀ i, 0 ≤ f x (π i) i ∧ ∀ j, |f x (π i) j| ≤ |f x (π i) i| := by
  classical
  by_cases hbad : ∃ x, ¬RowsICF (f x)
  · obtain ⟨x, hx⟩ := hbad
    exact ⟨x, Or.inl hx⟩
  have hgood : ∀ x, RowsICF (f x) := by simpa using hbad
  let A (j i : Fin (d + 1)) : Set (Sphere d) :=
    {x | 0 ≤ f x j i ∧ ∀ k, |f x j k| ≤ |f x j i|}
  have hcont (j i : Fin (d + 1)) : Continuous (fun x => f x j i) :=
    (continuous_apply i).comp ((continuous_apply j).comp f.continuous)
  have hA (j i : Fin (d + 1)) : IsClosed (A j i) := by
    change IsClosed ({x | 0 ≤ f x j i} ∩ {x | ∀ k, |f x j k| ≤ |f x j i|})
    apply (isClosed_le continuous_const (hcont j i)).inter
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (hcont j k).abs (hcont j i).abs
  have hcov (j : Fin (d + 1)) (x : Sphere d) : ∃ i, x ∈ A j i ∨ -x ∈ A j i := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |f x j i|)
      Finset.univ_nonempty
    have hmax : ∀ k, |f x j k| ≤ |f x j i| := fun k => hi k (Finset.mem_univ k)
    refine ⟨i, ?_⟩
    by_cases hpos : 0 ≤ f x j i
    · exact Or.inl ⟨hpos, hmax⟩
    · right
      change 0 ≤ f (-x) j i ∧ ∀ k, |f (-x) j k| ≤ |f (-x) j i|
      simp only [hf, Pi.neg_apply, abs_neg]
      exact ⟨by linarith, hmax⟩
  have hdisj (j k i : Fin (d + 1)) (hjk : j ≠ k) :
      Disjoint (A j i) ((fun x => -x) ⁻¹' A k i) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hk : 0 ≤ -f x k i ∧ ∀ l, |f x k l| ≤ |f x k i| := by
      simpa only [A, Set.mem_ofPred_eq, Set.mem_preimage, hf, Pi.neg_apply, abs_neg] using hx'
    have hprod := hgood x j k hjk i hx.2 hk.2
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hx.1 (by linarith))) hprod
  obtain ⟨x, π, hπ⟩ := theorem_3_3_pos A hA hcov hdisj
  refine ⟨x, Or.inr ⟨π.symm, fun i => ?_⟩⟩
  simpa only [A, Equiv.apply_symm_apply, Set.mem_ofPred_eq] using hπ (π.symm i)

end ColorfulBU
