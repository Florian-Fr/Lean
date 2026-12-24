module

public import TopComb.EquivariantHomotopy.StableStemSplitting.StemBasis
public import TopComb.EquivariantHomotopy.StableSplitting.GradedChangeOfGroups

/-!
# Stable homotopy groups of products with a free orbit

Let `W` be a finite group. For a `W`-space `Y` the `W`-space `W × Y` with the diagonal action is
induced from the `W`-space `Y` with the action of the trivial subgroup, hence

`ω_nᵂ(X; (W × Y)⁺) ≅ ω_n(X; Y⁺)`

for each pointed `W`-space `X` and each integer `n` (`TopComb.freeProductEquiv`). For `Y = W^p` this
is the isomorphism `ω_nᵂ((W^{p+1})⁺) ≅ ω_n((W^p)⁺)` (`TopComb.freePowerEquiv`), see T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, (8.3), p. 156. Here the groups `ω_n` of a space without
an action are the equivariant groups for the trivial subgroup of `W`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint

namespace TopComb

/- The trivial subgroup acts on `Y⁺` and on `(W × Y)⁺` by restriction of the action of `W`. -/
attribute [local instance 3000] SemigroupAction.toSMul MulAction.toSemigroupAction

/-- A group acting on `Y` by homeomorphisms acts on `Y⁺` by homeomorphisms. -/
theorem continuousConstSMul_addBasepoint (W : Type*) [Group W] (Y : Type*) [TopologicalSpace Y]
    [MulAction W Y] [ContinuousConstSMul W Y] : ContinuousConstSMul W (AddBasepoint Y) :=
  ⟨fun w ↦ ((continuous_const_smul w).sumMap continuous_id).congr fun t ↦ by
    rcases t with t | t <;> rfl⟩

attribute [local instance] continuousConstSMul_addBasepoint

variable {W : Type*} [Group W] [TopologicalSpace W] [DiscreteTopology W]
  {Y : Type*} [TopologicalSpace Y] [MulAction W Y] [ContinuousConstSMul W Y]

/-- The pointed map `Y⁺ → (W × Y)⁺`, `y ↦ (1, y)`, as an equivariant map for the trivial
subgroup of `W`. -/
def freeProductInclusion : PointedEquivariantMap (⊥ : Subgroup W) (AddBasepoint Y)
    (AddBasepoint (W × Y)) (Sum.inr ()) (Sum.inr ()) :=
  ⟨⟨⟨Sum.map (fun y ↦ ((1 : W), y)) id, (Continuous.prodMk_right 1).sumMap continuous_id⟩,
    fun h t ↦ by
      obtain ⟨h, hh⟩ := h
      obtain rfl := Subgroup.mem_bot.1 hh
      exact (congrArg _ (one_smul (⊥ : Subgroup W) t)).trans (one_smul (⊥ : Subgroup W) _).symm⟩,
    rfl⟩

/-- The action of a discrete group on `(W × Y)⁺` is continuous. -/
theorem continuousSMul_addBasepoint_prod : ContinuousSMul W (AddBasepoint (W × Y)) :=
  ⟨continuous_prod_of_discrete_left.2 fun w ↦ continuous_const_smul w⟩

/-- The pointed `W`-map `W₊ ∧ Y⁺ → (W × Y)⁺`, `[w, y] ↦ (w, w y)`, where `W₊ ∧ Y⁺` is induced from
the trivial subgroup. -/
def inducedToProduct : PointedEquivariantMap W
    (PointedInduced (H := (⊥ : Subgroup W)) (Sum.inr () : AddBasepoint Y)) (AddBasepoint (W × Y))
      PointedInduced.base (Sum.inr ()) :=
  have := continuousSMul_addBasepoint_prod (W := W) (Y := Y)
  PointedInduced.extend AddBasepoint.smul_base freeProductInclusion

/-- The value `[w, y] ↦ (w, w y)`. -/
theorem inducedToProduct_mk (w : W) (y : Y) :
    (inducedToProduct (W := W)).1 (PointedInduced.mk w (Sum.inl y : AddBasepoint Y)) =
      Sum.inl (w, w • y) := by
  have := continuousSMul_addBasepoint_prod (W := W) (Y := Y)
  refine (PointedInduced.extend_apply AddBasepoint.smul_base freeProductInclusion w _).trans ?_
  exact congrArg (fun a : W ↦ (Sum.inl (a, w • y) : AddBasepoint (W × Y))) (mul_one w)

/-- The map `W × Y → W₊ ∧ Y⁺`, `(w, y) ↦ [w, w⁻¹ y]`, is continuous. -/
theorem continuous_mk_inv_smul : Continuous fun p : W × Y ↦ (PointedInduced.mk p.1
    (Sum.inl (p.1⁻¹ • p.2)) : PointedInduced (H := (⊥ : Subgroup W))
      (Sum.inr () : AddBasepoint Y)) := by
  refine continuous_prod_of_discrete_left.2 fun w ↦ ?_
  have h1 : Continuous fun t : AddBasepoint Y ↦ (PointedInduced.mk 1 t :
      PointedInduced (H := (⊥ : Subgroup W)) (Sum.inr () : AddBasepoint Y)) :=
    PointedInduced.continuous_mk_one
  have h2 : Continuous fun y : Y ↦ w • (PointedInduced.mk 1 (Sum.inl (w⁻¹ • y)) :
      PointedInduced (H := (⊥ : Subgroup W)) (Sum.inr () : AddBasepoint Y)) :=
    (h1.comp (continuous_inl.comp (continuous_const_smul w⁻¹))).const_smul w
  refine h2.congr fun y ↦ ?_
  exact (PointedInduced.smul_mk w 1 _).trans
    (congrArg (fun a ↦ PointedInduced.mk a (Sum.inl (w⁻¹ • y))) (mul_one w))

/-- The pointed `W`-map `(W × Y)⁺ → W₊ ∧ Y⁺`, `(w, y) ↦ [w, w⁻¹ y]`. -/
def productToInduced : PointedEquivariantMap W (AddBasepoint (W × Y))
    (PointedInduced (H := (⊥ : Subgroup W)) (Sum.inr () : AddBasepoint Y)) (Sum.inr ())
      PointedInduced.base :=
  ⟨⟨⟨Sum.elim (fun p ↦ PointedInduced.mk p.1 (Sum.inl (p.1⁻¹ • p.2))) fun _ ↦ PointedInduced.base,
      continuous_sum_dom.2 ⟨continuous_mk_inv_smul, continuous_const⟩⟩, by
    rintro w (p | t)
    · refine Eq.trans ?_ (PointedInduced.smul_mk w p.1 _).symm
      change PointedInduced.mk (w * p.1) (Sum.inl ((w * p.1)⁻¹ • w • p.2)) = _
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
    · exact (PointedInduced.smul_base w).symm⟩, rfl⟩

/-- The composite `(W × Y)⁺ → W₊ ∧ Y⁺ → (W × Y)⁺` is the identity. -/
theorem inducedToProduct_comp :
    (inducedToProduct (W := W) (Y := Y)).comp productToInduced = .id W (Sum.inr ()) :=
  Subtype.ext (EquivariantMap.ext fun t ↦ by
    rcases t with ⟨w, y⟩ | ⟨⟨⟩⟩
    · refine (inducedToProduct_mk w (w⁻¹ • y)).trans ?_
      rw [smul_inv_smul]
      rfl
    · exact (inducedToProduct (W := W) (Y := Y)).2)

/-- The composite `W₊ ∧ Y⁺ → (W × Y)⁺ → W₊ ∧ Y⁺` is the identity. -/
theorem productToInduced_comp :
    (productToInduced (W := W) (Y := Y)).comp inducedToProduct = .id W PointedInduced.base := by
  refine (PointedInduced.equiv PointedInduced.smul_base).injective
    (Subtype.ext (EquivariantMap.ext fun t ↦ ?_))
  rcases t with y | ⟨⟨⟩⟩
  · refine (congrArg (productToInduced (W := W) (Y := Y)).1 (inducedToProduct_mk 1 y)).trans ?_
    exact congrArg (fun y' ↦ PointedInduced.mk 1 (Sum.inl y')) (inv_smul_smul (1 : W) y)
  · exact (PointedInduced.restrict ((productToInduced (W := W) (Y := Y)).comp
      inducedToProduct)).2.trans (PointedInduced.restrict (.id W PointedInduced.base)).2.symm

variable [Finite W] {X : Type*} [TopologicalSpace X] [MulAction W X] [ContinuousConstSMul W X]
  {x₀ : X} (hx₀ : ∀ g : W, g • x₀ = x₀)

variable (Y) in
/-- **Stable homotopy groups of the product with a free orbit**: for a finite group `W`, a pointed
`W`-space `X`, a `W`-space `Y` and the diagonal action on `W × Y`, the composite

`ω_n(X; Y⁺) ≅ ω_nᵂ(X; W₊ ∧ Y⁺) ≅ ω_nᵂ(X; (W × Y)⁺)`

of the isomorphism (6.14) of T. tom Dieck, *Transformation Groups*, for the trivial subgroup and
the map induced by `[w, y] ↦ (w, w y)`. -/
def freeProductEquiv (n : ℤ) :
    GradedStableClasses (resFix (⊥ : Subgroup W) hx₀)
      (resFix (⊥ : Subgroup W) (AddBasepoint.smul_base (G := W) (Z := Y))) n ≃+
        GradedStableClasses hx₀ (AddBasepoint.smul_base (G := W) (Z := W × Y)) n :=
  (gradedWirthmullerEquiv (⊥ : Subgroup W) hx₀
    (resFix (⊥ : Subgroup W) (AddBasepoint.smul_base (G := W) (Z := Y))) n).trans
    { toFun := gradedMapHom (.id W x₀) inducedToProduct n
      invFun := gradedMapHom (.id W x₀) productToInduced n
      left_inv z := by
        refine (DFunLike.congr_fun (gradedMapHom_comp (.id W x₀) inducedToProduct (.id W x₀)
          productToInduced n) z).trans ?_
        rw [productToInduced_comp]
        exact DFunLike.congr_fun (gradedMapHom_id n) z
      right_inv z := by
        refine (DFunLike.congr_fun (gradedMapHom_comp (.id W x₀) productToInduced (.id W x₀)
          inducedToProduct n) z).trans ?_
        rw [inducedToProduct_comp]
        exact DFunLike.congr_fun (gradedMapHom_id n) z
      map_add' := map_add _ }

/-- The isomorphism `TopComb.freeProductEquiv` is the isomorphism (6.14) followed by the map induced
by `[w, y] ↦ (w, w y)`. -/
theorem freeProductEquiv_apply (n : ℤ) (z : GradedStableClasses (resFix (⊥ : Subgroup W) hx₀)
      (resFix (⊥ : Subgroup W) (AddBasepoint.smul_base (G := W) (Z := Y))) n) :
    freeProductEquiv Y hx₀ n z = gradedMapHom (.id W x₀) inducedToProduct n
      (gradedWirthmullerEquiv (⊥ : Subgroup W) hx₀
        (resFix (⊥ : Subgroup W) (AddBasepoint.smul_base (G := W) (Z := Y))) n z) := rfl

/-! ### The powers of the group -/

section Powers

variable (W) (p : ℕ)

omit [DiscreteTopology W] [Finite W] in
/-- The `W`-map `W × W^p → W^{p+1}`, `(w, y) ↦ (w, y_1, …, y_p)`, for the diagonal actions. -/
def consPower : EquivariantMap W (W × (Fin p → W)) (Fin (p + 1) → W) :=
  ⟨⟨fun q ↦ Fin.cons q.1 q.2, by fun_prop⟩, fun w q ↦ funext fun i ↦ by
    refine Fin.cases rfl (fun i ↦ rfl) i⟩

omit [DiscreteTopology W] [Finite W] in
/-- The `W`-map `W^{p+1} → W × W^p`, inverse to `TopComb.consPower`. -/
def unconsPower : EquivariantMap W (Fin (p + 1) → W) (W × (Fin p → W)) :=
  ⟨⟨fun f ↦ (f 0, fun i ↦ f i.succ), by fun_prop⟩, fun _ _ ↦ rfl⟩

omit [DiscreteTopology W] [Finite W] in
/-- The composite `W^{p+1} → W × W^p → W^{p+1}` is the identity. -/
theorem consPower_comp : (consPower W p).comp (unconsPower W p) = .id W _ :=
  EquivariantMap.ext fun f ↦ Fin.cons_self_tail f

omit [DiscreteTopology W] [Finite W] in
/-- The composite `W × W^p → W^{p+1} → W × W^p` is the identity. -/
theorem unconsPower_comp : (unconsPower W p).comp (consPower W p) = .id W _ :=
  EquivariantMap.ext fun _ ↦ rfl

variable {W}

/-- **The isomorphism** `ω_nᵂ(X; (W^{p+1})⁺) ≅ ω_n(X; (W^p)⁺)` for a finite group `W`, a pointed
`W`-space `X` and the diagonal action on `W^{p+1}`; for `X = S⁰` this is (8.3) of T. tom Dieck,
*Transformation Groups*, p. 156. The groups on the right hand side are those for the trivial
subgroup of `W`. The isomorphism is the composite of `TopComb.freeProductEquiv` for `Y = W^p` and
the homeomorphism `W × W^p ≅ W^{p+1}`. -/
def freePowerEquiv (n : ℤ) :
    GradedStableClasses hx₀ (AddBasepoint.smul_base (G := W) (Z := Fin (p + 1) → W)) n ≃+
      GradedStableClasses (resFix (⊥ : Subgroup W) hx₀)
        (resFix (⊥ : Subgroup W) (AddBasepoint.smul_base (G := W) (Z := Fin p → W))) n :=
  AddEquiv.trans
    { toFun := gradedMapHom (.id W x₀) (AddBasepoint.map (unconsPower W p)) n
      invFun := gradedMapHom (.id W x₀) (AddBasepoint.map (consPower W p)) n
      left_inv z := by
        refine (DFunLike.congr_fun (gradedMapHom_comp (.id W x₀) (AddBasepoint.map
          (unconsPower W p)) (.id W x₀) (AddBasepoint.map (consPower W p)) n) z).trans ?_
        rw [AddBasepoint.map_comp, consPower_comp, AddBasepoint.map_id]
        exact DFunLike.congr_fun (gradedMapHom_id n) z
      right_inv z := by
        refine (DFunLike.congr_fun (gradedMapHom_comp (.id W x₀) (AddBasepoint.map
          (consPower W p)) (.id W x₀) (AddBasepoint.map (unconsPower W p)) n) z).trans ?_
        rw [AddBasepoint.map_comp, unconsPower_comp, AddBasepoint.map_id]
        exact DFunLike.congr_fun (gradedMapHom_id n) z
      map_add' := map_add _ }
    (freeProductEquiv (Fin p → W) hx₀ n).symm

end Powers

end TopComb
