module

public import PaperLib.AlgebraicTopology.Sphere.HopfClassification
public import TopComb.Homotopy.Sphere

/-!
# Factoring homotopy equivalences through spheres

* `TopComb.exists_homotopyEquiv_of_comp`: if `S` and `X` are homotopy equivalent to the unit
  sphere of a space of dimension at least two and `g ∘ f : S → Y` is a homotopy equivalence, then
  `f : S → X` is a homotopy equivalence. Transported to the sphere, `f` has a homotopy left
  inverse, so its mapping degree is a unit, and a self-map of the sphere of unit degree is a
  homotopy equivalence (Hopf). Unit spheres of spaces of equal finite dimension are
  homeomorphic (`TopComb.unitSphereHomeomorph`), so the sphere may be taken Euclidean.
-/

@[expose] public section

noncomputable section

open ContinuousMap

namespace TopComb

/-- The case of a space `E` in the lowest universe, where the Hopf classification applies. -/
private theorem exists_homotopyEquiv_of_comp_aux {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : 2 ≤ Module.finrank ℝ E) {S X Y : Type*}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y] (f : C(S, X)) (g : C(X, Y))
    (hS : Nonempty (S ≃ₕ Metric.sphere (0 : E) 1)) (hX : Nonempty (X ≃ₕ Metric.sphere (0 : E) 1))
    (hgf : ∃ e : S ≃ₕ Y, ⇑e = g ∘ f) : ∃ e : S ≃ₕ X, ⇑e = f := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨ψ⟩ := hS
  obtain ⟨φ⟩ := hX
  obtain ⟨k, hk⟩ := hgf
  have hkf : k.toFun = g.comp f := ContinuousMap.ext fun x => congrFun hk x
  -- `f` transported to the sphere, and a left inverse up to homotopy
  let a := φ.toFun.comp (f.comp ψ.invFun)
  let b := ψ.toFun.comp (k.invFun.comp (g.comp φ.invFun))
  have hφ (u : C(Metric.sphere (0 : E) 1, X)) : (φ.invFun.comp (φ.toFun.comp u)).Homotopic u :=
    (φ.left_inv.comp (.refl u)).trans (by rw [ContinuousMap.id_comp])
  have hba : (b.comp a).Homotopic (.id _) := by
    have h1 : (b.comp a).Homotopic (ψ.toFun.comp ((k.invFun.comp k.toFun).comp ψ.invFun)) := by
      rw [hkf]
      exact (Homotopic.refl ψ.toFun).comp ((Homotopic.refl k.invFun).comp
        ((Homotopic.refl g).comp (hφ (f.comp ψ.invFun))))
    have h2 : (ψ.toFun.comp ((k.invFun.comp k.toFun).comp ψ.invFun)).Homotopic
        (ψ.toFun.comp ψ.invFun) :=
      ((Homotopic.refl ψ.toFun).comp (k.left_inv.comp (.refl ψ.invFun))).trans
        (by rw [ContinuousMap.id_comp])
    exact h1.trans (h2.trans ψ.right_inv)
  have hunit : IsUnit a.sphereDegree := IsUnit.of_mul_eq_one b.sphereDegree (by
    rw [mul_comm, ← sphereDegree_comp, hba.sphereDegree_eq, sphereDegree_id])
  obtain ⟨a', ha'a, haa'⟩ := (exists_homotopic_comp_id_iff_isUnit_sphereDegree hE).mpr hunit
  have hψ : (f.comp (ψ.invFun.comp ψ.toFun)).Homotopic f :=
    ((Homotopic.refl f).comp ψ.left_inv).trans (by rw [ContinuousMap.comp_id])
  refine ⟨⟨f, ψ.invFun.comp (a'.comp φ.toFun), ?_, ?_⟩, rfl⟩
  · -- `ψ⁻¹ ∘ a' ∘ φ ∘ f ≃ ψ⁻¹ ∘ a' ∘ a ∘ ψ ≃ ψ⁻¹ ∘ ψ ≃ id`
    have h1 : ((ψ.invFun.comp (a'.comp φ.toFun)).comp f).Homotopic
        (ψ.invFun.comp ((a'.comp a).comp ψ.toFun)) :=
      (Homotopic.refl ψ.invFun).comp ((Homotopic.refl a').comp
        ((Homotopic.refl φ.toFun).comp hψ.symm))
    have h2 : (ψ.invFun.comp ((a'.comp a).comp ψ.toFun)).Homotopic (ψ.invFun.comp ψ.toFun) :=
      ((Homotopic.refl ψ.invFun).comp (ha'a.comp (.refl ψ.toFun))).trans
        (by rw [ContinuousMap.id_comp])
    exact h1.trans (h2.trans ψ.left_inv)
  · -- `f ∘ ψ⁻¹ ∘ a' ∘ φ ≃ φ⁻¹ ∘ a ∘ a' ∘ φ ≃ φ⁻¹ ∘ φ ≃ id`
    have h1 : (f.comp (ψ.invFun.comp (a'.comp φ.toFun))).Homotopic
        (φ.invFun.comp ((a.comp a').comp φ.toFun)) :=
      (hφ (f.comp ψ.invFun)).symm.comp (.refl (a'.comp φ.toFun))
    have h2 : (φ.invFun.comp ((a.comp a').comp φ.toFun)).Homotopic (φ.invFun.comp φ.toFun) :=
      ((Homotopic.refl φ.invFun).comp (haa'.comp (.refl φ.toFun))).trans
        (by rw [ContinuousMap.id_comp])
    exact h1.trans (h2.trans φ.left_inv)

/-- If `S` and `X` are homotopy equivalent to the sphere of `E` (of dimension at least one) and
`g ∘ f : S → Y` is a homotopy equivalence, then `f` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 2 ≤ Module.finrank ℝ E) {S X Y : Type*} [TopologicalSpace S]
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(S, X)) (g : C(X, Y))
    (hS : Nonempty (S ≃ₕ Metric.sphere (0 : E) 1)) (hX : Nonempty (X ≃ₕ Metric.sphere (0 : E) 1))
    (hgf : ∃ e : S ≃ₕ Y, ⇑e = g ∘ f) : ∃ e : S ≃ₕ X, ⇑e = f := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hF : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let h := (unitSphereHomeomorph (ContinuousLinearEquiv.ofFinrankEq hF)).toHomotopyEquiv
  obtain ⟨ψ⟩ := hS
  obtain ⟨φ⟩ := hX
  exact exists_homotopyEquiv_of_comp_aux (hF ▸ hE) f g ⟨ψ.trans h⟩ ⟨φ.trans h⟩ hgf

end TopComb
