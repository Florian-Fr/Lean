module

public import TopComb.GridVacancy.Coordinates

/-!
# An embedding of the unordered configuration space

The vertex masses and the products at distinct pairs determine the
particles. A nonzero row isolates one particle and determines all its
coordinates by division by the vertex mass.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

/-- The occupied mass at each vertex and the correlations off the diagonal. -/
abbrev Data (V : Type) := (V → ℝ) × (V → V → ℝ)

/-- The complementary mass, with correlations unchanged. -/
def flip (z : Data V) : Data V := (fun v => 1-z.1 v,z.2)

theorem involution (z : Data V) : flip (flip z) = z := by
  simp [flip]

theorem continuous_flip : Continuous (flip (V:=V)) := by
  unfold flip
  fun_prop

/-- The product at two distinct vertices contributed by a single particle. -/
def pair (x : K.Realization) (v w : V) : ℝ :=
  if v = w then 0 else x.val v * x.val w

variable [Fintype α]

/-- Symmetric coordinates of a labeled placement. -/
def profile (x : Layout K α) : Data V :=
  (fun v => ∑ i, (x.val i).val v, fun v w => ∑ i, pair (x.val i) v w)

theorem continuous_profile : Continuous (profile (K:=K) (α:=α)) := by
  have h (i : α) (v : V) : Continuous fun x : Layout K α => (x.val i).val v :=
    (continuous_apply v).comp ((continuous_realization_coe K).comp
      ((continuous_apply i).comp continuous_subtype_val))
  exact (continuous_pi fun v => continuous_finsetSum _ (fun i _ => h i v)).prodMk
    (continuous_pi fun v => continuous_pi fun w => continuous_finsetSum _ fun i _ => by
      by_cases he : v = w
      · simp only [pair,he,ite_true]
        exact continuous_const
      simp only [pair,ite_eq_right he]
      exact (h i v).mul (h i w))

theorem mass (x : Layout K α) {i : α} {v : V} (hi : (x.val i).val v ≠ 0) :
    (profile x).1 v = (x.val i).val v := by
  apply sum_eq_single_of_mem i (mem_univ _)
  exact fun j _ h => (x.property j i h v).resolve_right hi

theorem product (x : Layout K α) {i : α} {v : V} (hi : (x.val i).val v ≠ 0)
    (w : V) : (profile x).2 v w = pair (x.val i) v w := by
  apply sum_eq_single_of_mem i (mem_univ _)
  intro j _ h
  simp [pair,(x.property j i h v).resolve_right hi]

theorem recover (x y : Layout K α) (e : profile x = profile y) (i : α) :
    ∃ j, x.val i = y.val j := by
  obtain ⟨v,hv⟩ := active (x.val i)
  obtain ⟨j,hj⟩ : ∃ j, (y.val j).val v ≠ 0 := by
    by_contra! h
    apply hv
    rw [← mass x hv,e]
    exact sum_eq_zero fun k _ => h k
  have hm := (mass x hv).symm.trans ((congrArg (fun z : Data V => z.1 v) e).trans (mass y hj))
  refine ⟨j,Subtype.ext (Finsupp.ext fun w => ?_)⟩
  by_cases hh : v = w
  · exact hh ▸ hm
  have hp := (product x hv w).symm.trans
    ((congrArg (fun z : Data V => z.2 v w) e).trans (product y hj w))
  simp only [pair,ite_eq_right hh,hm] at hp
  exact mul_left_cancel₀ hj hp

theorem orbit (x y : Layout K α) (h : profile x = profile y) :
    ∃ σ : Equiv.Perm α, ∀ i, x.val i = y.val (σ i) := by
  choose f hf using recover x y h
  have hi : Function.Injective f := by
    intro i j he
    obtain ⟨v,hv⟩ := active (x.val i)
    exact unique x hv (v := v) (by rw [hf j,← he,← hf i]; exact hv)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

end TopComb.GridVacancy
