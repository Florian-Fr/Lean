module

public import SymRestr.Lib.Torus.ProjectiveProducts
public import SymRestr.Lib.Torus.Ideal

/-!
# Zeros of equivariant maps on products of spheres with a torus action

Let the torus `T = (S¹)ˢ` act on `(S^{2n-1})ˢ`, the `j`-th coordinate by scalar multiplication on
the unit sphere of the `j`-th factor `ℂⁿ`. A continuous equivariant map to a sum of characters with
weights `w_l ∈ ℤˢ` has a zero if the product `∏_l ⟨w_l, x⟩` of the weights does not lie in the ideal
`(x₁ⁿ, …, x_sⁿ)` of `ℚ[x₁, …, x_s]`.

* `SymRestr.exists_zero_torus_spheres`: this statement.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TopComb ComplexProjectionBundle

namespace SymRestr

/-- **Zeros on products of spheres.** Let the torus act coordinatewise on `(S^{2n-1})ˢ` and let
`F : (S^{2n-1})ˢ → ℂ^ι` be a continuous map with `F_l (t z) = t^{w_l} F_l (z)` for weights
`w_l ∈ ℤˢ`. If the product `∏_l ∑_j w_{l j} x_j` is not in the ideal `(x₁ⁿ, …, x_sⁿ)` of
`ℚ[x₁, …, x_s]`, then `F` has a zero. -/
theorem exists_zero_torus_spheres {s n : ℕ} {ι : Type*} [Fintype ι] (w : ι → Fin s → ℤ)
    (hw : ∏ l, ∑ j, (w l j : ℚ) • MvPolynomial.X j ∉
      Ideal.span (Set.range fun j : Fin s ↦ (MvPolynomial.X j : MvPolynomial (Fin s) ℚ) ^ n))
    (F : (Fin s → Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) → ι → ℂ) (hF : Continuous F)
    (hFw : ∀ (t : Fin s → Circle) z l, F (t • z) l = (∏ j, (t j : ℂ) ^ w l j) * F z l) :
    ∃ z, F z = 0 := by
  by_contra! h0
  obtain ⟨a, ha, hP⟩ := (not_mem_powIdeal_iff n _).1 hw
  let e := Fintype.equivFin ι
  let q : C(Fin s → (modelBundle n).Sph,
      Fin s → Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    ⟨Pi.map fun _ ↦ (modelBundle n).toUnitSphere, by fun_prop⟩
  have hq (t : Fin s → Circle) (x) : q (t • x) = t • q x :=
    funext fun j ↦ (modelBundle n).toUnitSphere_smul (t j) (x j)
  have h := classify_weights_eq_zero ℚ (isOrbitMap_linePi s n) (spheresToJoin s n)
    (spheresToJoin_smul s n) (fun l ↦ w (e.symm l))
    (fun l ↦ ⟨fun x ↦ F (q x) (e.symm l), (continuous_apply _).comp (hF.comp q.continuous)⟩)
    (fun l t x ↦ by
      change F (q (t • x)) _ = _
      rw [hq, hFw]
      rfl)
    fun x ↦ by
      obtain ⟨l, hl⟩ := Function.ne_iff.1 (h0 (q x))
      exact ⟨e l, by simpa using hl⟩
  refine hP ?_
  rw [← e.symm.prod_comp]
  exact coeff_eq_zero_of_classify ℚ s n _ h a ha

end SymRestr
