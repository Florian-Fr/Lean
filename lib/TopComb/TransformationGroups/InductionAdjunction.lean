module

public import TopComb.TransformationGroups.TwistedProduct
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

/-!
# Induction is left adjoint to restriction

For a subgroup `H` of a topological group `G`, an `H`-space `A` and a `G`-space `Y`, equivariant
maps `G ×_H A → Y` correspond to `H`-equivariant maps `A → Y` (T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, Proposition I.(4.3)), and so do their equivariant homotopy classes
(display I.(4.7)):

* `TwistedProduct.inductionEquiv`: `F ↦ (a ↦ F [e, a])`, with inverse `f ↦ ([g, a] ↦ g f(a))`;
* `TwistedProduct.inductionHomotopyEquiv`: the bijection `[G ×_H A, Y]_G ≃ [A, Y]_H`.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology

namespace TopComb.TwistedProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {A : Type*} [TopologicalSpace A] [MulAction H A]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The `H`-map `A → Y`, `a ↦ F [e, a]`, of a `G`-map `F : G ×_H A → Y`. -/
def restrictInduction (F : EquivariantMap G (TwistedProduct H A) Y) : EquivariantMap H A Y where
  toFun a := F (mk 1 a)
  continuous_toFun := F.continuous.comp continuous_mk_one
  map_smul' h a := by
    change F (mk 1 (h • a)) = (h : G) • F (mk 1 a)
    rw [mk_one_smul, F.map_smul]

omit [ContinuousSMul G Y] in
@[simp]
theorem restrictInduction_apply (F : EquivariantMap G (TwistedProduct H A) Y) (a : A) :
    restrictInduction F a = F (mk 1 a) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G Y] in
theorem extendInduction_wd (f : EquivariantMap H A Y) (g : G) (h : H) (a : A) :
    (g * h) • f a = g • f (h • a) := by
  rw [f.map_smul, Subgroup.smul_def, mul_smul]

/-- The `G`-map `G ×_H A → Y`, `[g, a] ↦ g f(a)`, of an `H`-map `f : A → Y`. -/
def extendInduction (f : EquivariantMap H A Y) : EquivariantMap G (TwistedProduct H A) Y where
  toFun := lift (fun g a => g • f a) (extendInduction_wd f)
  continuous_toFun :=
    continuous_lift (H := H) (continuous_fst.smul (f.continuous.comp continuous_snd))
  map_smul' g z := by
    induction z using ind with
    | hp g' a =>
      change lift (H := H) (fun g a => g • f a) (extendInduction_wd f) (g • mk g' a) =
        g • lift (H := H) (fun g a => g • f a) (extendInduction_wd f) (mk g' a)
      rw [smul_mk, lift_mk, lift_mk, mul_smul]

@[simp]
theorem extendInduction_mk (f : EquivariantMap H A Y) (g : G) (a : A) :
    extendInduction f (mk g a) = g • f a := by
  change lift (H := H) (fun g a => g • f a) (extendInduction_wd f) (mk g a) = g • f a
  exact lift_mk _ _ g a

omit [ContinuousSMul G Y] in
theorem restrictInduction_mk (F : EquivariantMap G (TwistedProduct H A) Y) (g : G) (a : A) :
    g • restrictInduction F a = F (mk g a) := by
  rw [restrictInduction_apply, ← F.map_smul, smul_mk, mul_one]

/-- Induction is left adjoint to restriction: `G`-maps `G ×_H A → Y` correspond to `H`-maps
`A → Y` by `F ↦ (a ↦ F [e, a])`, with inverse `f ↦ ([g, a] ↦ g f(a))`. -/
def inductionEquiv : EquivariantMap G (TwistedProduct H A) Y ≃ EquivariantMap H A Y where
  toFun := restrictInduction
  invFun := extendInduction
  left_inv F := DFunLike.ext _ _ fun z => by
    induction z using ind with
    | hp g a => rw [extendInduction_mk, restrictInduction_mk]
  right_inv f := DFunLike.ext _ _ fun a => by
    rw [restrictInduction_apply, extendInduction_mk, one_smul]

@[simp]
theorem inductionEquiv_apply (F : EquivariantMap G (TwistedProduct H A) Y) (a : A) :
    inductionEquiv F a = F (mk 1 a) :=
  rfl

@[simp]
theorem inductionEquiv_symm_apply_mk (f : EquivariantMap H A Y) (g : G) (a : A) :
    inductionEquiv.symm f (mk g a) = g • f a :=
  extendInduction_mk f g a

/-- The restriction of a `G`-homotopy between `G`-maps `G ×_H A → Y` to `A`. -/
def restrictInductionHomotopy {F₀ F₁ : EquivariantMap G (TwistedProduct H A) Y}
    (K : EquivariantHomotopy F₀ F₁) :
    EquivariantHomotopy (restrictInduction F₀) (restrictInduction F₁) where
  toFun p := K (p.1, mk 1 p.2)
  continuous_toFun := K.continuous.comp (continuous_fst.prodMk (continuous_mk_one.comp
    continuous_snd))
  map_zero_left a := K.apply_zero _
  map_one_left a := K.apply_one _
  prop' t h a := by
    change K (t, mk 1 (h • a)) = (h : G) • K (t, mk 1 a)
    rw [mk_one_smul, K.map_smul]

omit [ContinuousSMul G Y] in
theorem extendInductionHomotopy_wd {F₀ F₁ : EquivariantMap G (TwistedProduct H A) Y}
    (K : EquivariantHomotopy (restrictInduction F₀) (restrictInduction F₁)) (t : unitInterval)
    (g : G) (h : H) (a : A) : (g * h) • K (t, a) = g • K (t, h • a) := by
  rw [K.map_smul, Subgroup.smul_def, mul_smul]

/-- The map `I × (G ×_H A) → Y`, `(t, [g, a]) ↦ g K(t, a)`. -/
def extendInductionHomotopyFun {F₀ F₁ : EquivariantMap G (TwistedProduct H A) Y}
    (K : EquivariantHomotopy (restrictInduction F₀) (restrictInduction F₁))
    (p : unitInterval × TwistedProduct H A) : Y :=
  lift (fun g a => g • K (p.1, a)) (extendInductionHomotopy_wd K p.1) p.2

omit [ContinuousSMul G Y] in
theorem extendInductionHomotopyFun_mk {F₀ F₁ : EquivariantMap G (TwistedProduct H A) Y}
    (K : EquivariantHomotopy (restrictInduction F₀) (restrictInduction F₁)) (t : unitInterval)
    (g : G) (a : A) : extendInductionHomotopyFun K (t, mk g a) = g • K (t, a) :=
  lift_mk _ _ g a

/-- The extension to `G ×_H A` of an `H`-homotopy between the restrictions of two `G`-maps. -/
def extendInductionHomotopy [ContinuousConstSMul H A]
    {F₀ F₁ : EquivariantMap G (TwistedProduct H A) Y}
    (K : EquivariantHomotopy (restrictInduction F₀) (restrictInduction F₁)) :
    EquivariantHomotopy F₀ F₁ where
  toFun := extendInductionHomotopyFun K
  continuous_toFun := by
    refine (continuous_prod_iff (H := H) (A := A)).2 ?_
    simp only [extendInductionHomotopyFun_mk]
    exact (continuous_fst.comp continuous_snd).smul (K.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  map_zero_left z := by
    induction z using ind with
    | hp g a =>
      change extendInductionHomotopyFun K (0, mk g a) = F₀ (mk g a)
      rw [extendInductionHomotopyFun_mk, K.apply_zero, restrictInduction_mk]
  map_one_left z := by
    induction z using ind with
    | hp g a =>
      change extendInductionHomotopyFun K (1, mk g a) = F₁ (mk g a)
      rw [extendInductionHomotopyFun_mk, K.apply_one, restrictInduction_mk]
  prop' t g z := by
    induction z using ind with
    | hp g' a =>
      change extendInductionHomotopyFun K (t, g • mk g' a) =
        g • extendInductionHomotopyFun K (t, mk g' a)
      rw [smul_mk, extendInductionHomotopyFun_mk, extendInductionHomotopyFun_mk, mul_smul]

/-- Induction is left adjoint to restriction on equivariant homotopy classes:
`[G ×_H A, Y]_G ≃ [A, Y]_H`, `[F] ↦ [a ↦ F [e, a]]`. -/
def inductionHomotopyEquiv [ContinuousConstSMul H A] :
    EquivariantHomotopyClasses G (TwistedProduct H A) Y ≃ EquivariantHomotopyClasses H A Y :=
  Quotient.congr inductionEquiv fun _ _ =>
    ⟨fun ⟨K⟩ => ⟨restrictInductionHomotopy K⟩, fun ⟨K⟩ => ⟨extendInductionHomotopy K⟩⟩

theorem inductionHomotopyEquiv_mk [ContinuousConstSMul H A]
    (F : EquivariantMap G (TwistedProduct H A) Y) :
    inductionHomotopyEquiv (EquivariantHomotopyClasses.mk F) =
      EquivariantHomotopyClasses.mk (inductionEquiv F) :=
  rfl

end TopComb.TwistedProduct
