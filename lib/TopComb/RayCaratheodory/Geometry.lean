module

public import TopComb.RayCaratheodory.Rays

@[expose] public section

/-!
# Geometry of the tests

The height-one hyperplane is exactly the affine span of the current
transversal. An active transversal meets the chosen ray at the reciprocal
of the height of its direction. The half-space hypothesis in general
position gives a covering simplex.
-/

noncomputable section

namespace TopComb.RayCaratheodory

open Module Finset
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type} {A : ι → Finset E}

variable [Fintype κ]

/-- Equation of the hyperplane in Theorem 1.4. -/
theorem height_one (B : Basis κ ℝ E) (x : E) :
    x ∈ affineSpan ℝ (Set.range B) ↔ height B x = 1 := by
  constructor
  · let H : AffineSubspace ℝ E := {
      carrier := {v | height B v = 1}
      smul_vsub_vadd_mem' := by
        intro r a b c ha hb hc
        change height B a = 1 at ha
        change height B b = 1 at hb
        change height B c = 1 at hc
        change height B (r • (a - b) + c) = 1
        simp [ha, hb, hc] }
    have h : affineSpan ℝ (Set.range B) ≤ H := by
      apply affineSpan_le.mpr
      rintro _ ⟨i, rfl⟩
      exact height_vertex B i
    exact fun m => h m
  · rw [height_apply]
    intro one
    have m := affineCombination_mem_affineSpan (w := fun i => B.repr x i) one B
    rwa [affineCombination_eq_linear_combination _ _ _ one, B.sum_repr] at m

variable [Nonempty κ] {p : E} {T U : Face A κ}

lemma Active.height_pos (h : Active T p) : 0 < height T.B p := by
  rw [height_apply]
  exact sum_pos (fun i _ => h i) univ_nonempty

/-- Exact position of the ray intersection. -/
theorem Active.meets (h : Active T p) (t : ℝ) :
    t • p ∈ convexHull ℝ (Set.range T.B) ↔ t = (height T.B p)⁻¹ := by
  constructor
  · intro m
    have eq := (height_one T.B _).mp (convexHull_subset_affineSpan _ m)
    rw [map_smul, smul_eq_mul] at eq
    exact eq_inv_of_mul_eq_one_left eq
  · rintro rfl
    have m := (convex_convexHull ℝ (Set.range T.B)).sum_mem (t := univ)
      (w := fun i => (height T.B p)⁻¹ * T.B.repr p i) (z := T.B)
      (fun i _ => (mul_pos (inv_pos.mpr h.height_pos) (h i)).le)
      (by rw [← mul_sum, ← height_apply, inv_mul_cancel₀ h.height_pos.ne'])
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    simpa only [mul_smul, ← smul_sum, T.B.sum_repr] using m

/-- Each move in the algorithm finds a strictly earlier intersection. -/
theorem Earlier.before (h : Earlier p T U) (act : Active T p) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ s • p ∈ convexHull ℝ (Set.range U.B) ∧
      t • p ∈ convexHull ℝ (Set.range T.B) :=
  ⟨_, _, inv_pos.mpr h.2.1.height_pos, by
    simpa only [one_div] using one_div_lt_one_div_of_lt act.height_pos h.2.2,
     (h.2.1.meets _).mpr rfl, (act.meets _).mpr rfl⟩

variable [Fintype ι] [FiniteDimensional ℝ E]

/-- Theorem 1.4 with affine independence of each transversal together with zero. -/
theorem general_position (count : Fintype.card ι = finrank ℝ E + 1)
    (ne : ∀ i, (A i).Nonempty)
    (gp : ∀ (c : Fin (finrank ℝ E) ↪ ι) (v : Fin (finrank ℝ E) → E),
      (∀ i, v i ∈ A (c i)) →
        AffineIndependent ℝ (fun o : Option (Fin (finrank ℝ E)) => o.elim 0 v))
    (h : HalfSpace A (Fin (finrank ℝ E))) : ∃ f, Covers A f := by
  refine transversal_theorem count ne ?_ h
  intro c v m
  have aff := gp c v m
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ none] at aff
  let j (i : Fin (finrank ℝ E)) : {o : Option (Fin (finrank ℝ E)) // o ≠ none} :=
    ⟨some i, by simp⟩
  have inj : Function.Injective j := fun i k e => Option.some.inj (congrArg Subtype.val e)
  simpa [Function.comp_def, j] using aff.comp j inj

end TopComb.RayCaratheodory
