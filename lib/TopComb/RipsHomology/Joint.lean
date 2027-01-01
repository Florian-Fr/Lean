module

public import TopComb.RipsOperations.MetricWedge
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Homology of Rips complexes of metric wedges

Restriction to the two sides detects singular cohomology classes at every
scale. The field universal coefficient theorem then gives joint epimorphy of
the homology maps from the sides. The natural inclusion of reduced homology
transfers the resulting identity on the two collapse maps to reduced homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti TopComb.OperationStability

namespace TopComb.RipsOperations

/-- Singular homology with coefficients in the field of two elements. -/
abbrev hFunctor (m : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- Reduced singular homology with the same coefficients. -/
abbrev rFunctor (m : ℕ) := reducedSingularHomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) m

variable {X Y W : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace W]
  {x : X} {y : Y} (G : Wedge x y W)

private theorem pull_dual {U V : TopCat.{0}} (f : U ⟶ V) (m : ℕ)
    {A : ModuleCat.{0} (ZMod 2)} {a b : (hFunctor m).obj V ⟶ A}
    (h : (hFunctor m).map f ≫ a = (hFunctor m).map f ≫ b)
    (φ : Module.Dual (ZMod 2) A) :
    pull (ZMod 2) m f ((V.singularCohomologyDualEquiv m).symm (φ.comp a.hom)) =
      pull (ZMod 2) m f ((V.singularCohomologyDualEquiv m).symm (φ.comp b.hom)) := by
  apply (U.singularCohomologyDualEquiv (k := ZMod 2) m).injective
  unfold pull
  rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap,
    TopCat.singularCohomologyDualEquiv_singularCohomologyMap, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact congrArg (fun g : (hFunctor m).obj U ⟶ A => φ.comp g.hom) h

/-- The inclusions of the two sides of the Rips wedge are jointly epic on
singular homology, including in degree zero. -/
theorem Wedge.joint_epi (m : ℕ) (r : ℝ) {A : ModuleCat.{0} (ZMod 2)}
    {a b : (hFunctor m).obj ((openRips W).obj r) ⟶ A}
    (h₁ : (hFunctor m).map (lift G.left G.short_left (le_refl r)) ≫ a =
      (hFunctor m).map (lift G.left G.short_left (le_refl r)) ≫ b)
    (h₂ : (hFunctor m).map (lift G.right G.short_right (le_refl r)) ≫ a =
      (hFunctor m).map (lift G.right G.short_right (le_refl r)) ≫ b) :
    a = b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp
  intro φ
  rw [map_sub, sub_eq_zero]
  have h := G.joint (ZMod 2) m r (pull_dual _ m h₁ φ) (pull_dual _ m h₂ φ)
  have h' := (((openRips W).obj r).singularCohomologyDualEquiv (k := ZMod 2) m).symm.injective h
  exact LinearMap.congr_fun h' v


private theorem Wedge.fold_identity (m : ℕ) (r : ℝ) :
    let H := hFunctor m
    let i := lift G.left G.short_left (le_refl r)
    let j := lift G.right G.short_right (le_refl r)
    let p := lift G.project G.short_project (le_refl r)
    let q := lift G.swap.project G.swap.short_project (le_refl r)
    let c := lift (fun _ : W => x) (short_const x) (le_refl r)
    𝟙 _ + H.map (c ≫ i) = H.map (p ≫ i) + H.map (q ≫ j) := by
  intro H i j p q c
  have hip : i ≫ p = 𝟙 _ :=
    (lift_comp G.short_left G.short_project short_id (funext G.project_left) _ _).trans
      (lift_id r)
  have hjq : j ≫ q = 𝟙 _ :=
    (lift_comp G.short_right G.swap.short_project short_id (funext G.swap.project_left) _ _).trans
      (lift_id r)
  have hjp : j ≫ p = j ≫ c :=
    (lift_comp G.short_right G.short_project (short_const x) (funext G.project_right) _ _).trans
      (lift_comp G.short_right (short_const x) (short_const x) rfl _ _).symm
  have hiq : i ≫ q ≫ j = i ≫ c ≫ i := by
    have h₁ : i ≫ q = lift (fun _ : X => y) (short_const y) (le_refl r) :=
      lift_comp G.short_left G.swap.short_project (short_const y)
        (funext G.swap.project_right) _ _
    have h₂ : i ≫ c = lift (fun _ : X => x) (short_const x) (le_refl r) :=
      lift_comp G.short_left (short_const x) (short_const x) rfl _ _
    rw [← Category.assoc, h₁, ← Category.assoc, h₂]
    exact (lift_comp (short_const y) G.short_right (short_const (G.left x))
      (funext fun _ => G.base.symm) _ _).trans
      (lift_comp (short_const x) G.short_left (short_const (G.left x)) rfl _ _).symm
  apply G.joint_epi m r
  · change H.map i ≫ _ = H.map i ≫ _
    rw [Preadditive.comp_add, Preadditive.comp_add, Category.comp_id, ← H.map_comp,
      ← H.map_comp, ← H.map_comp, hiq, ← Category.assoc i p, hip, Category.id_comp]
  change H.map j ≫ _ = H.map j ≫ _
  rw [Preadditive.comp_add, Preadditive.comp_add, Category.comp_id, ← H.map_comp,
    ← H.map_comp, ← H.map_comp, ← Category.assoc j q, hjq, Category.id_comp,
    ← Category.assoc j p, hjp, Category.assoc, add_comm]

private theorem transfer_identity {U : TopCat.{0}} (m : ℕ) {f g c : U ⟶ U}
    (h : 𝟙 _ + (hFunctor m).map c = (hFunctor m).map f + (hFunctor m).map g) :
    𝟙 _ + (rFunctor m).map c = (rFunctor m).map f + (rFunctor m).map g := by
  let ι : rFunctor m ⟶ hFunctor m := reducedSingularHomologyι (ModuleCat.of (ZMod 2) (ZMod 2)) m
  apply (cancel_mono (ι.app U)).mp
  rw [Preadditive.add_comp, Preadditive.add_comp, Category.id_comp, ι.naturality,
    ι.naturality, ι.naturality, ← Preadditive.comp_add, ← h, Preadditive.comp_add,
    Category.comp_id]

/-- The Rips inclusions from the two sides are jointly epic on reduced
singular homology, at every scale. -/
theorem Wedge.joint_epi_reduced (m : ℕ) (r : ℝ) {A : ModuleCat.{0} (ZMod 2)}
    {a b : (rFunctor m).obj ((openRips W).obj r) ⟶ A}
    (h₁ : (rFunctor m).map (lift G.left G.short_left (le_refl r)) ≫ a =
      (rFunctor m).map (lift G.left G.short_left (le_refl r)) ≫ b)
    (h₂ : (rFunctor m).map (lift G.right G.short_right (le_refl r)) ≫ a =
      (rFunctor m).map (lift G.right G.short_right (le_refl r)) ≫ b) :
    a = b := by
  have h := transfer_identity m (G.fold_identity m r)
  have ha := congrArg (· ≫ a) h
  have hb := congrArg (· ≫ b) h
  simp only [Functor.map_comp, Preadditive.add_comp, Category.id_comp,
    Category.assoc, h₁, h₂] at ha hb
  exact add_right_cancel (ha.trans hb.symm)

end TopComb.RipsOperations
