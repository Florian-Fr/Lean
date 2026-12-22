module

public import TopComb.BurnsideRing.BundleRetractMaps
public import TopComb.BurnsideRing.CartanContinuousComparison

/-!
# Local charts on a continuous equivariant retract

Fix a base point and compare its idempotent with those of nearby points.
Wherever the comparison matrix is invertible, it identifies the fibre at
the base point with the varying fibre. These open sets cover the base and
the resulting atlas has continuous coordinate changes and action matrices.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace TopComb.BurnsideRing

open Averaging

variable {G : Type} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {B C : DiscreteBundle ℂ G X} {ι κ : Type*}

namespace ContinuousBundle

namespace Charts

variable (E : ContinuousBundle G X)

/-- Pointwise inclusion in the ambient representation. -/
abbrev inc (x : X) : Fibre E.family x ⟶ E.ambient.V :=
  E.incl.app (ActionCategory.objEquiv G X x)

/-- Pointwise projection from the ambient representation. -/
abbrev pr (x : X) : E.ambient.V ⟶ Fibre E.family x :=
  E.proj.app (ActionCategory.objEquiv G X x)

theorem split (x : X) : inc E x ≫ pr E x = 𝟙 _ :=
  NatTrans.congr_app E.retract (ActionCategory.objEquiv G X x)

def project (x : X) := pr E x ≫ inc E x

theorem project_sq (x : X) : project E x ≫ project E x = project E x := by
  unfold project
  rw [Category.assoc, ← Category.assoc (inc E x), split, Category.id_comp]

theorem project_matrix : MatrixContinuous (project E) := E.regular

def move (x y : X) := comparison (project E x) (project E y)

theorem move_matrix (x : X) : MatrixContinuous (move E x) := by
  have h₀ := MatrixContinuous.const (X := X) (𝟙 E.ambient.V)
  have hx := MatrixContinuous.const (X := X) (project E x)
  have hy := project_matrix E
  unfold move comparison
  simp only [sub_eq_add_neg]
  exact (hx.comp hy).add ((h₀.add hx.neg).comp (h₀.add hy.neg))

/-- The open set on which the comparison is invertible. -/
def domain (x : X) : Set X := {y | (Regular.matrix E.ambient.V (move E x y)).det ≠ 0}

theorem isOpen_domain (x : X) : IsOpen (domain E x) :=
  isOpen_ne_fun (((Regular.matrix_continuous_iff E.ambient.V _).mp (move_matrix E x)).matrix_det)
    continuous_const

theorem mem_domain (x : X) : x ∈ domain E x := by
  change (Regular.matrix E.ambient.V (comparison (project E x) (project E x))).det ≠ 0
  rw [comparison_self _ (project_sq E x), Regular.matrix_id, Matrix.det_one]
  exact one_ne_zero

/-- The inverse comparison, extended by matrix inversion off the chart. -/
def back (x y : X) : E.ambient.V ⟶ E.ambient.V :=
  (Regular.matrix E.ambient.V).symm (Regular.matrix E.ambient.V (move E x y))⁻¹

theorem move_back (x y : X) (hy : y ∈ domain E x) :
    move E x y ≫ back E x y = 𝟙 _ := by
  apply (Regular.matrix E.ambient.V).injective
  rw [Regular.matrix_comp, Regular.matrix_id, back, LinearEquiv.apply_symm_apply,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)]

theorem back_move (x y : X) (hy : y ∈ domain E x) :
    back E x y ≫ move E x y = 𝟙 _ := by
  apply (Regular.matrix E.ambient.V).injective
  rw [Regular.matrix_comp, Regular.matrix_id, back, LinearEquiv.apply_symm_apply,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)]

theorem back_matrix (x : X) : MatrixOn (domain E x) (back E x) := by
  apply Regular.inverse_continuous E.ambient.V
    ((move_matrix E x).pull (continuous_subtype_val (p := fun y => y ∈ domain E x)))
  · exact fun y => move_back E x y y.property
  · exact fun y => y.property

theorem move_intertwines (x y : X) :
    project E x ≫ move E x y = move E x y ≫ project E y :=
  comparison_intertwines _ _ (project_sq E x) (project_sq E y)

theorem back_intertwines (x y : X) (hy : y ∈ domain E x) :
    project E y ≫ back E x y = back E x y ≫ project E x := by
  have h := congrArg (fun t => back E x y ≫ t ≫ back E x y) (move_intertwines E x y)
  rw [Category.assoc, move_back E x y hy, Category.comp_id, Category.assoc,
    ← Category.assoc (back E x y), back_move E x y hy, Category.id_comp] at h
  exact h.symm

abbrev model (x : X) := FGModuleCat.of ℂ (Fin (Module.finrank ℂ (Fibre E.family x)) → ℂ)

def basisIso (x : X) : Fibre E.family x ≅ model E x where
  hom := FGModuleCat.ofHom (Module.finBasis ℂ (Fibre E.family x)).equivFun.toLinearMap
  inv := FGModuleCat.ofHom (Module.finBasis ℂ (Fibre E.family x)).equivFun.symm.toLinearMap
  hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext
    (Module.finBasis ℂ (Fibre E.family x)).equivFun.symm_apply_apply)
  inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext
    (Module.finBasis ℂ (Fibre E.family x)).equivFun.apply_symm_apply)

/-- Transport a basis of the central fibre to the nearby fibre. -/
def frame (x y : X) : model E x ⟶ Fibre E.family y :=
  (basisIso E x).inv ≫ inc E x ≫ move E x y ≫ pr E y

def coord (x y : X) : Fibre E.family y ⟶ model E x :=
  inc E y ≫ back E x y ≫ pr E x ≫ (basisIso E x).hom

theorem frame_inc (x y : X) :
    frame E x y ≫ inc E y = (basisIso E x).inv ≫ inc E x ≫ move E x y := by
  unfold frame
  rw [Category.assoc, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ move E x y ≫ project E y = _
  rw [← move_intertwines, ← Category.assoc (inc E x), project,
    ← Category.assoc (inc E x), split, Category.id_comp]

theorem frame_coord (x y : X) (hy : y ∈ domain E x) :
    frame E x y ≫ coord E x y = 𝟙 _ := by
  unfold coord
  rw [← Category.assoc, frame_inc, Category.assoc, Category.assoc, ← Category.assoc (move E x y),
    move_back E x y hy, Category.id_comp, ← Category.assoc (inc E x), split, Category.id_comp,
    Iso.inv_hom_id]

theorem coord_frame (x y : X) (hy : y ∈ domain E x) :
    coord E x y ≫ frame E x y = 𝟙 _ := by
  unfold coord frame
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (pr E x)]
  change inc E y ≫ back E x y ≫ project E x ≫ move E x y ≫ pr E y = _
  rw [← Category.assoc (back E x y), ← back_intertwines E x y hy, Category.assoc,
    ← Category.assoc (back E x y), back_move E x y hy, Category.id_comp, project,
    ← Category.assoc (inc E y), ← Category.assoc (inc E y), split, Category.id_comp, split]

theorem frame_matrix (x : X) :
    MatrixOn (domain E x) (fun y => frame E x y ≫ inc E y) := by
  have hm : MatrixOn (domain E x) (move E x) :=
    MatrixOn.iff_coordinates.mpr fun l => (move_matrix E x l).continuousOn
  exact ((MatrixOn.const (basisIso E x).inv).comp
    ((MatrixOn.const (inc E x)).comp hm)).congr fun y _ => frame_inc E x y

theorem coord_matrix (x : X) :
    MatrixOn (domain E x) (fun y => pr E y ≫ coord E x y) := by
  have hm : MatrixOn (domain E x) (project E) :=
    MatrixOn.iff_coordinates.mpr fun l => (project_matrix E l).continuousOn
  apply (hm.comp ((back_matrix E x).comp
    (MatrixOn.const (pr E x ≫ (basisIso E x).hom)))).congr
  intro y _
  exact (Category.assoc (pr E y) (inc E y) _).symm

def actionAt (g : G) : E.ambient.V ⟶ E.ambient.V := FGModuleCat.ofHom (E.ambient.ρ g)

theorem action_eq (i j : X) (g : G) (x : X) :
    frame E i x ≫ E.family.map (step g (ActionCategory.objEquiv G X x)) ≫ coord E j (g • x) =
      (frame E i x ≫ inc E x) ≫ actionAt E g ≫ pr E (g • x) ≫ coord E j (g • x) := by
  have hn : E.family.map (step g (ActionCategory.objEquiv G X x)) ≫ inc E (g • x) =
      inc E x ≫ actionAt E g :=
    E.incl.naturality (step g (ActionCategory.objEquiv G X x))
  erw [Category.assoc (frame E i x), ← Category.assoc (inc E x), ← hn, Category.assoc (E.family.map _),
    ← Category.assoc (inc E (g • x)), split, Category.id_comp]

theorem action_matrix [ContinuousConstSMul G X] (i j : X) (g : G) :
    MatrixOn (domain E i ∩ (fun x => g • x) ⁻¹' domain E j)
      (fun x => frame E i x ≫ E.family.map (step g (ActionCategory.objEquiv G X x)) ≫
        coord E j (g • x)) := by
  have hc := (coord_matrix E j).pull (continuous_const_smul g)
  exact (((frame_matrix E i).mono Set.inter_subset_left).comp
    ((MatrixOn.const (actionAt E g)).comp (hc.mono Set.inter_subset_right))).congr
      (fun x _ => action_eq E i j g x)

end Charts

open Charts

variable (E : ContinuousBundle G X) [ContinuousConstSMul G X]

/-- The local trivializations of a continuous equivariant retract. -/
def atlas : BundleAtlas E.family X where
  rank x := Module.finrank ℂ (Fibre E.family x)
  domain := domain E
  isOpen := isOpen_domain E
  cover := fun x _ => Set.mem_iUnion.mpr ⟨x, mem_domain E x⟩
  coord i x := (coord E i x).hom.hom
  frame i x := (frame E i x).hom.hom
  frame_coord i x hx v :=
    congrArg (fun t => t.hom.hom v) (coord_frame E i x hx)
  coord_frame i x hx v :=
    congrArg (fun t => t.hom.hom v) (frame_coord E i x hx)
  continuous_action i j g u :=
    MatrixOn.apply (D := Fin (Module.finrank ℂ (Fibre E.family j)) → ℂ) (action_matrix E i j g) u

theorem realizes_atlas : E.atlas.Realizes E.incl E.proj :=
  ⟨E.retract, frame_matrix E, coord_matrix E⟩

end ContinuousBundle
end TopComb.BurnsideRing
