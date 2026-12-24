module

public import TopComb.Homotopy.FiniteGeneration.ProductPair
public import TauCeti.Topology.Homotopy.MappingPath.Homotopy
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# The homotopy fibre of a null-homotopic map

The homotopy fibre of a map `f : X → Y` which is homotopic to the constant map with value `y` is
homotopy equivalent over `X` to `ΩY × X`. Hence its homology is finitely generated in degree `n` if
the homology of `X` and of `ΩY` is, in degrees at most `n`; and the kernel of the projection to
`H_n(X)` is finitely generated already if the homology of `X` is in degrees below `n`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex TauCeti
open scoped unitInterval Topology.Homotopy

namespace TopComb

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homotopy fibre of a constant map is the product of the loop space and the source. -/
def constPathFiberHomeomorph (X : Type) [TopologicalSpace X] (y : Y) :
    MappingPathFiber (ContinuousMap.const X y) y ≃ₜ Ω Y y × X where
  toFun p := (⟨p.val.2, p.property.1, p.property.2⟩, p.val.1)
  invFun q := ⟨(q.2, q.1.toContinuousMap), q.1.source, q.1.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.prodMk (continuous_induced_rng.2
    (continuous_snd.comp continuous_subtype_val)) (continuous_fst.comp continuous_subtype_val)
  continuous_invFun := (continuous_snd.prodMk
    (continuous_induced_dom.comp continuous_fst)).subtype_mk _

variable {f : C(X, Y)} {y : Y} (H : f.Homotopy (ContinuousMap.const X y))

/-- The homotopy fibre of a null-homotopic map is homotopy equivalent to `ΩY × X`. -/
noncomputable def pathFiberHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (MappingPathFiber f y) (Ω Y y × X) :=
  (H.mappingPathFiberHomotopyEquiv y).trans (constPathFiberHomeomorph X y).toHomotopyEquiv

theorem pathFiberHomotopyEquiv_snd (p : MappingPathFiber f y) :
    (pathFiberHomotopyEquiv H p).2 = p.val.1 := by
  have h := congrArg (fun h ↦ h p) (H.mappingPathFiberEquiv y).comp_toFun
  rw [ContinuousMap.comp_apply, MappingPathFiber.proj_apply, MappingPathFiber.proj_apply,
    ContinuousMap.Homotopy.mappingPathFiberEquiv_toFun] at h
  exact (congrArg (fun q : MappingPathFiber (ContinuousMap.const X y) y ↦ q.val.1)
    (H.mappingPathFiberHomotopyEquiv_apply y p)).trans h

theorem isIso_homologyMap_pathFiberHomotopyEquiv (R : Type) [Ring R] (n : ℕ) :
    IsIso (homologyMap ((singularChains R).map
      (TopCat.ofHom (pathFiberHomotopyEquiv H).toFun)) n) :=
  (pathFiberHomotopyEquiv H).isIso_homologyMap (ModuleCat.of R R) n

variable (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : ℕ}
  [PathConnectedSpace X] [PathConnectedSpace (Ω Y y)]
  (hY : ∀ j ≤ n, Module.Finite R (((singularChains R).obj (TopCat.of (Ω Y y))).homology j))
  (hX : ∀ j < n, Module.Finite R (((singularChains R).obj (TopCat.of X)).homology j))
include H hY hX

/-- The homology of the homotopy fibre of a null-homotopic map in degree `n`. -/
theorem finite_homology_pathFiber
    (hX' : Module.Finite R (((singularChains R).obj (TopCat.of X)).homology n)) :
    Module.Finite R (((singularChains R).obj (TopCat.of (MappingPathFiber f y))).homology n) := by
  have := finite_homology_prod R (TopCat.of (Ω Y y)) (TopCat.of X) (Path.refl y) hY hX hX'
  have hi := isIso_homologyMap_pathFiberHomotopyEquiv H R n
  exact @Module.Finite.equiv _ _ _ _ _ _ _ _ this (asIso (homologyMap ((singularChains R).map
      (TopCat.ofHom (pathFiberHomotopyEquiv H).toFun)) n)).toLinearEquiv.symm

/-- The kernel of the projection of the homotopy fibre of a null-homotopic map is finitely
generated on homology in degree `n`. -/
theorem finite_ker_pathFiber :
    Module.Finite R (LinearMap.ker (homologyMap ((singularChains R).map
      (TopCat.ofHom (MappingPathFiber.proj f y))) n).hom) := by
  let F := TopCat.of (Ω Y y)
  let c : F := Path.refl y
  let P := TopPair.ofSubset (CartesianMonoidalCategory.fst F (TopCat.of X) ⁻¹' {c})
  have hq := finite_quotient_range_prod R F (TopCat.of X) c hY hX
  let G := singularChains R ⋙ homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n
  let ε : TopCat.of (MappingPathFiber f y) ⟶ F ⊗ TopCat.of X :=
    TopCat.ofHom (pathFiberHomotopyEquiv H).toFun
  let e := G.map ε
  let i := G.map P.map
  let s := G.map (CartesianMonoidalCategory.snd F (TopCat.of X))
  let r := G.map (TopCat.ofHom (MappingPathFiber.proj f y))
  have hi : IsIso e := isIso_homologyMap_pathFiberHomotopyEquiv H R n
  have hes : e ≫ s = r := (G.map_comp _ _).symm.trans (congrArg G.map
    (TopCat.ext fun p ↦ (pathFiberHomotopyEquiv_snd H p).trans
      (MappingPathFiber.proj_apply f y p).symm))
  have his : IsIso (i ≫ s) := by
    have := isIso_pointFiber_snd F (TopCat.of X) c
    have h : IsIso (G.map (P.map ≫ CartesianMonoidalCategory.snd F (TopCat.of X))) := inferInstance
    exact (G.map_comp _ _) ▸ h
  -- The kernel of the projection meets the image of `{c} × X` trivially.
  have hq' : Module.Finite R (_ ⧸ LinearMap.range i.hom) := hq
  refine Module.Finite.of_injective ((LinearMap.range i.hom).mkQ ∘ₗ e.hom ∘ₗ
    (LinearMap.ker r.hom).subtype) ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, hx⟩ h
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have h₁ : s (e x) = 0 := (ConcreteCategory.congr_hom hes x).trans hx
  have h₂ : (i ≫ s) z = 0 := (congrArg s hz).trans h₁
  have h₃ : z = 0 := (ModuleCat.mono_iff_injective (i ≫ s)).1 inferInstance
    (h₂.trans (map_zero _).symm)
  have h₄ : e x = 0 := hz.symm.trans ((congrArg i h₃).trans (map_zero _))
  exact Subtype.ext ((ModuleCat.mono_iff_injective e).1 inferInstance
    (h₄.trans (map_zero _).symm))

end TopComb
