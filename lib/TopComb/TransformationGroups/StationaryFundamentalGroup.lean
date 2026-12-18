module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Algebra.MulAction

/-!
# Stationary points of connected groups and the fundamental group

Proposition IV.9.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), which does not use local smoothness: if a path connected group `G` acts on `X` and
`h ∈ G` fixes `x ∈ X`, then the automorphism of `π₁(X, x)` induced by `h` is inner.

* `exists_mapOfEq_smul_eq_conj`: Proposition IV.9.1. A path from `e` to `h` in `G` gives a
  homotopy `(t, y) ↦ γ(t) y` from the identity of `X` to the translation by `h`; the trace of `x`
  along this homotopy is a loop `c` at `x` with `h_#(γ) = c γ c⁻¹`.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [PathConnectedSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- **Translations by stationary elements act on `π₁` by inner automorphisms** (Bredon,
*Introduction to Compact Transformation Groups*, Proposition IV.9.1 (p. 215)). Let a path
connected group `G` act on `X`, and let `h ∈ G` fix `x ∈ X`. Then the automorphism of
`π₁(X, x)` induced by the translation `y ↦ h y` is conjugation by an element of `π₁(X, x)`. -/
theorem exists_mapOfEq_smul_eq_conj {x : X} {h : G} (hx : h • x = x) :
    ∃ c : FundamentalGroup X x, ∀ γ : FundamentalGroup X x,
      FundamentalGroup.mapOfEq ⟨(h • ·), continuous_const_smul h⟩ hx γ = c * γ * c⁻¹ := by
  let p := PathConnectedSpace.somePath (1 : G) h
  let g : C(X, X) := ⟨(h • ·), continuous_const_smul h⟩
  let F : (ContinuousMap.id X).Homotopy g :=
    { toFun := fun q => p q.1 • q.2
      continuous_toFun := (p.continuous.comp continuous_fst).smul continuous_snd
      map_zero_left := fun y => by simp
      map_one_left := fun y => by simp [g] }
  let α := FundamentalGroupoidFunctor.homotopicMapsNatIso F
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk (h • x) :=
    α.app (FundamentalGroupoid.mk x)
  let e : FundamentalGroupoid.mk (h • x) ⟶ FundamentalGroupoid.mk x :=
    eqToHom (congrArg FundamentalGroupoid.mk hx)
  refine ⟨.of (a ≫ e), fun γ => ?_⟩
  let m : FundamentalGroupoid.mk (h • x) ⟶ FundamentalGroupoid.mk (h • x) :=
    (FundamentalGroupoid.map g).map γ.asHom
  have hid : (FundamentalGroupoid.map (ContinuousMap.id X)).map γ.asHom = γ.asHom := by
    change Path.Homotopic.Quotient.map γ.asHom (ContinuousMap.id X) = γ.asHom
    generalize γ.asHom = q
    induction q using Quotient.inductionOn
    rfl
  have hnat : γ.asHom ≫ a = a ≫ m := by
    rw [← hid]
    exact α.naturality γ.asHom
  have hm : m = inv a ≫ γ.asHom ≫ a := by
    rw [IsIso.eq_inv_comp]
    exact hnat.symm
  ext1
  change eqToHom (congrArg FundamentalGroupoid.mk hx).symm ≫ m ≫ e =
    Groupoid.inv (a ≫ e) ≫ γ.asHom ≫ a ≫ e
  rw [hm, Groupoid.inv_eq_inv, IsIso.inv_comp, inv_eqToHom]
  simp only [Category.assoc]

end TopComb
