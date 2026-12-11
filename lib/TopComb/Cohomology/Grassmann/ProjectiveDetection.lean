module

public import TopComb.Homotopy.GrassmannStability
public import TopComb.Cohomology.Grassmann.Projective
public import TopComb.Cohomology.Projective.CupRings
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Grassmann.Duality
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.Generators
public import TopComb.Cohomology.Singular

public section

/-!
# Detection of cup powers by projective subspaces

Projective subspaces of a complex Grassmannian detect integral cup powers.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannProjectiveDetection.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

private theorem rank_projective_test (r n : ℕ) (h : r < n) :
    ∃ f : C(ComplexProjectiveSpace r, CGr r n), f.IsNConnected 3 := by
  let φ := ((ComplexProjectiveSpace.homeomorphProjectivization r).trans
    (finiteGrassmannian.projectivizationHomeomorph ℂ (r+1))).trans (grassmannDuality ℂ (k := r) (l := 1) rfl).symm
  have hφ := φ.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected 3
  rcases eq_or_lt_of_le (show r+1 ≤ n by omega) with hn | hn
  · subst n
    exact ⟨_, hφ⟩
  · obtain ⟨L⟩ : Nonempty (EuclideanSpace ℂ (Fin (r+1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :=
      EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hn.le)
    have hg := complex_grassmannian_inclusion_connected L (Nat.lt_succ_self r) hn
    exact ⟨_, (hg.mono (by omega : 3 ≤ 2*(r+1-r)+1)).comp hφ⟩

/-- There is a 3-connected projective test map in complex dimension the larger of
the rank and corank. Restriction along it is an isomorphism in degree two. -/
theorem complex_grassmannian_projective_test (r n : ℕ) (hr : 0 < r) (hn : r < n) :
    ∃ f : C(ComplexProjectiveSpace (max r (n-r)), CGr r n), f.IsNConnected 3 := by
  rcases le_total (n-r) r with h | h
  · rw [max_eq_left h]
    exact rank_projective_test r n hn
  · rw [max_eq_right h]
    obtain ⟨f, hf⟩ := rank_projective_test (n-r) n (by omega)
    let e := grassmannDuality ℂ (k := n-r) (l := r) (by omega : n-r+r=n)
    exact ⟨_, (e.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected 3).comp hf⟩

/-- One integral degree-two class has powers restricting to additive generators of the
positive even cohomology of the projective test space. -/
theorem complex_grassmannian_detected_generators (r n : ℕ) (hr : 0 < r) (hn : r < n) :
    ∃ (f : C(ComplexProjectiveSpace (max r (n-r)), CGr r n)) (x : Class (CGr r n) ℤ 2),
      ∀ l, l < max r (n-r) →
        Function.Bijective (fun c : ℤ => c • pull f (co ℤ) _ (posPower x l)) := by
  obtain ⟨f, hf⟩ := complex_grassmannian_projective_test r n hr hn
  obtain ⟨z, hz⟩ := complex_power_generators (max r (n-r))
  have : IsIso (pull f (co ℤ) 2) := hf.isIso_singularCohomologyMap ℤ ℤ (co ℤ) (by decide : 2 < 3)
  obtain ⟨x, hx⟩ := (asIso (pull f (co ℤ) 2)).toLinearEquiv.surjective z
  change pull f (co ℤ) 2 x = z at hx
  refine ⟨f, x, fun l hl => ?_⟩
  simpa only [power_map, hx] using hz l hl

/-- The powers with exponents through the larger of the rank and corank have infinite order. -/
theorem complex_grassmannian_degree_two_powers (r n : ℕ) (hr : 0 < r) (hn : r < n) :
    ∃ x : Class (CGr r n) ℤ 2, ∀ l, l < max r (n-r) →
      Function.Injective (fun c : ℤ => c • posPower x l) := by
  obtain ⟨f, x, hx⟩ := complex_grassmannian_detected_generators r n hr hn
  refine ⟨x, fun l hl a b hab => (hx l hl).injective ?_⟩
  exact (map_zsmul (pull f (co ℤ) _).hom.toAddMonoidHom _ _).symm.trans
    ((congrArg (pull f (co ℤ) _) hab).trans (map_zsmul (pull f (co ℤ) _).hom.toAddMonoidHom _ _))

end TopComb.Geometry
