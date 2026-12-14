module

public import TopComb.BorsukUlam
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-!
# Surjectivity of odd maps of spheres

An odd self-map of a sphere is onto. Orthogonal projection onto the complement of a target
point reduces the assertion to the zero form of the Borsuk–Ulam theorem. This is Corollary 2.2
of arXiv:2309.14539.
-/

noncomputable section

open Metric

namespace TopComb.BorsukUlam

open Examples

/-- A continuous odd self-map of a sphere is surjective
(Corollary 2.2 of arXiv:2309.14539). -/
theorem surjective_of_odd {d : ℕ} {f : Sphere d → Sphere d}
    (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) : Function.Surjective f := by
  intro p
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let L : Submodule ℝ E := Submodule.span ℝ {(p : E)}
  let K : Submodule ℝ E := Lᗮ
  have hp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hp0 : (p : E) ≠ 0 := by
    intro h
    simp [h] at hp
  have hdim : Module.finrank ℝ K ≤ d := by
    have h := L.finrank_add_finrank_orthogonal
    have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hp0
    have hE : Module.finrank ℝ E = d + 1 := by simp [E]
    change Module.finrank ℝ L + Module.finrank ℝ K = Module.finrank ℝ E at h
    omega
  let g : Sphere d → K := fun x => K.orthogonalProjectionOnto (f x : E)
  have hg : Continuous g := K.orthogonalProjectionOnto.continuous.comp
    (continuous_subtype_val.comp hf)
  have hgo : ∀ x, g (-x) = -g x := by
    intro x
    simp [g, hodd]
  obtain ⟨x, hx⟩ := exists_zero_of_odd_finrank hdim hg hgo
  have hmem : (f x : E) ∈ L := by
    have h := (Submodule.orthogonalProjectionOnto_eq_zero_iff).mp hx
    simpa [K] using h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hnorm : ‖(f x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (f x).property
  have habs : |c| = 1 := by
    have h := congrArg norm hc
    simpa [norm_smul, hp, hnorm, Real.norm_eq_abs] using h
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with hc1 | hc1
  · refine ⟨x, Subtype.ext ?_⟩
    simpa [hc1] using hc.symm
  · refine ⟨-x, Subtype.ext ?_⟩
    have hfx : (f x : E) = -(p : E) := by simpa [hc1] using hc.symm
    simp [hodd, hfx]

end TopComb.BorsukUlam
