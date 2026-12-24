module

public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# The first homology group of lens spaces and of `S¹ × Sᵐ`

`H₁(X; ℤ)` is the first homology group of the integral singular chain complex
`(TauCeti.singularChains ℤ).obj (TopCat.of X)` (`TopComb.SingularH₁ X`).

* `TopComb.SingularH₁.addEquivOfHomeomorph`: homeomorphic spaces have isomorphic `H₁`.
* `TopComb.SingularH₁.nonempty_addEquiv_of_fundamentalGroup`: for a path-connected space whose
  fundamental group is isomorphic to a commutative group `A`, `H₁(X; ℤ) ≅ A` (the Hurewicz
  theorem in degree one, `TauCeti.HurewiczOne.hurewiczHomologyAddEquiv`).
* `TopComb.nonempty_addEquiv_singularH₁_lensSpace`: `H₁(L(m; ℓ₀, …, ℓⱼ); ℤ) ≅ ℤ/m` for `j ≥ 1`,
  in particular `H₁(L(k, 1); ℤ) ≅ ℤ_k` (`π₁ ≅ ℤ/m`,
  `TauCeti.LensSpace.fundamentalGroupMulEquiv`).
* `TopComb.nonempty_addEquiv_singularH₁_circle_prod_sphere`: `H₁(S¹ × Sᵐ; ℤ) ≅ ℤ` for `m ≥ 2`
  (`π₁(S¹ × Sᵐ) = π₁(S¹) × π₁(Sᵐ) = ℤ`), and
  `TopComb.nonempty_addEquiv_singularH₁_sphere_prod_sphere` for the unit circle of `ℝ²` in place
  of `S¹ ⊆ ℂ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Metric TauCeti TauCeti.HurewiczOne

namespace TopComb

/-- **The first integral singular homology group** `H₁(X; ℤ)`. -/
abbrev SingularH₁ (X : Type) [TopologicalSpace X] : Type :=
  ((singularChains ℤ).obj (TopCat.of X)).homology 1

namespace SingularH₁

/-- **Homeomorphic spaces have isomorphic first homology groups.** -/
def addEquivOfHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    SingularH₁ X ≃+ SingularH₁ Y :=
  (((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 1).mapIso
    ((singularChains ℤ).mapIso (TopCat.isoOfHomeo e))).toLinearEquiv).toAddEquiv

/-- **Hurewicz in degree one.** If `X` is path connected and `π₁(X, x)` is isomorphic to a
commutative group `A`, then `H₁(X; ℤ)` is isomorphic to `A` (written additively). -/
theorem nonempty_addEquiv_of_fundamentalGroup {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] {A : Type*} [CommGroup A] (x : X) (e : FundamentalGroup X x ≃* A) :
    Nonempty (SingularH₁ X ≃+ Additive A) :=
  ⟨(hurewiczHomologyAddEquiv (X := TopCat.of X) x).symm.trans
    (MulEquiv.toAdditive ((MulEquiv.abelianizationCongr e).trans
      (Group.Abelianization.equivOfComm (H := A)).symm))⟩

end SingularH₁

/-- **`H₁(L(m; ℓ₀, …, ℓⱼ); ℤ) ≅ ℤ/m`** for `j ≥ 1`. In particular `H₁(L(k, 1); ℤ) ≅ ℤ_k`. -/
theorem nonempty_addEquiv_singularH₁_lensSpace (m : ℕ) [NeZero m] {j : ℕ} (hj : 1 ≤ j)
    (ℓ : Fin (j + 1) → (ZMod m)ˣ) : Nonempty (SingularH₁ (LensSpace m ℓ) ≃+ ZMod m) := by
  let s : sphere (0 : EuclideanSpace ℂ (Fin (j + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨e⟩ := SingularH₁.nonempty_addEquiv_of_fundamentalGroup (LensSpace.mk m ℓ s)
    (LensSpace.fundamentalGroupMulEquiv m ℓ hj (x := LensSpace.mk m ℓ s) ⟨s, rfl⟩)
  exact ⟨e⟩

/-- **`H₁(S¹ × Sᵐ; ℤ) ≅ ℤ`** for `m ≥ 2`, `S¹ ⊆ ℂ` the unit circle and `Sᵐ` the unit sphere of
`ℝᵐ⁺¹`. -/
theorem nonempty_addEquiv_singularH₁_circle_prod_sphere {m : ℕ} (hm : 2 ≤ m) :
    Nonempty (SingularH₁ (Circle × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≃+ ℤ) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (by omega)
  let s : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have : Unique (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) s) :=
    { default := 1, uniq := fun _ => Subsingleton.elim _ _ }
  obtain ⟨e⟩ := SingularH₁.nonempty_addEquiv_of_fundamentalGroup ((1 : Circle), s)
    (((FundamentalGroup.prodMulEquiv (1 : Circle) s).trans MulEquiv.prodUnique).trans
      (Circle.fundamentalGroupMulEquiv 1))
  exact ⟨e⟩

/-- **`H₁(S¹ × Sᵐ; ℤ) ≅ ℤ`** for `m ≥ 2`, `S¹` the unit circle of `ℝ²` and `Sᵐ` the unit sphere
of `ℝᵐ⁺¹`. -/
theorem nonempty_addEquiv_singularH₁_sphere_prod_sphere {m : ℕ} (hm : 2 ≤ m) :
    Nonempty (SingularH₁ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_addEquiv_singularH₁_circle_prod_sphere hm
  let c : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
    (Complex.orthonormalBasisOneI.repr.symm.unitSphereIsometryEquiv.toHomeomorph)
  exact ⟨(SingularH₁.addEquivOfHomeomorph (c.prodCongr (Homeomorph.refl _))).trans e⟩

end TopComb
