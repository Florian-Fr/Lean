import TopComb.BorsukUlam
import TopComb.BorsukUlamLyusternikShnirelman

/-!
# Consequences of the Borsuk–Ulam theorem

The sphere `Sⁿ` is `TopComb.Examples.Sphere n`, the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`.
-/

open TopComb TopComb.Examples

/-- At every moment there are two antipodal points of the earth with the same temperature and the
same air pressure. -/
example (temperature pressure : Sphere 2 → ℝ) (ht : Continuous temperature)
    (hp : Continuous pressure) :
    ∃ x, temperature x = temperature (-x) ∧ pressure x = pressure (-x) := by
  have hf : Continuous fun x => ![temperature x, pressure x] := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [ht, hp]
  obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq le_rfl hf
  exact ⟨x, by simpa using congrFun hx 0, by simpa using congrFun hx 1⟩

/-- The sphere `Sⁿ` does not embed in `ℝⁿ`. -/
example (n : ℕ) (f : Sphere n → EuclideanSpace ℝ (Fin n)) (hf : Continuous f) :
    ¬ Function.Injective f := by
  intro hinj
  obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq_euclidean le_rfl hf
  have hx' : (x : EuclideanSpace ℝ (Fin (n + 1))) = -x := congrArg Subtype.val (hinj hx)
  have h2 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hx'
  have h0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h1 := mem_sphere_zero_iff_norm.mp x.property
  simp [h0] at h1

/-- If three closed sets cover `S²`, one of them contains two antipodal points. -/
example (F : Fin 3 → Set (Sphere 2)) (hF : ∀ i, IsClosed (F i)) (hcov : ⋃ i, F i = Set.univ) :
    ∃ i x, x ∈ F i ∧ -x ∈ F i :=
  BorsukUlam.exists_antipodal_mem_of_closed_cover F hF hcov
