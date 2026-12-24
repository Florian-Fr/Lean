module

public import TopComb.EquivariantHomotopy.StableSplittingLie.GradedWirthmullerLie
public import TopComb.EquivariantHomotopy.StableStemSplitting.FreePowers

/-!
# Stable homotopy groups of products with a free orbit of a compact Lie group

Let `W` be a compact Lie group and let `M` be the tangent space of `W` at the unit element. For a
`W`-space `Y` the `W`-space `W × Y` with the diagonal action is induced from the space `Y` with the
action of the trivial subgroup, hence

`ω_nᵂ(X; (W × Y)⁺) ≅ ω_n(X; S^M ∧ Y⁺)`

for each pointed `W`-space `X` and each integer `n` (`TopComb.freeProductEquivLie`). For `Y = W^p`
this is the isomorphism `ω_nᵂ((W^{p+1})⁺) ≅ ω_n(S^M ∧ (W^p)⁺)` (`TopComb.freePowerEquivLie`), see
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (8.3), p. 156. Here the groups `ω_n` of a
space without an action are the equivariant groups for the trivial subgroup of `W`. For a finite
group `W` the space `M` is zero, and the isomorphism is `TopComb.freePowerEquiv`.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti

open scoped ContDiff Manifold

universe v

namespace TopComb

section Spaces

variable {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {Y : Type*} [TopologicalSpace Y] [MulAction W Y] [ContinuousSMul W Y]

variable (W Y) in
/-- The pointed map `Y⁺ → (W × Y)⁺`, `y ↦ (1, y)`, as an equivariant map for the trivial
subgroup of `W`. -/
def orbitProductInclusion : PointedEquivariantMap (⊥ : Subgroup W) (AddBasepoint Y)
    (AddBasepoint (W × Y)) (Sum.inr ()) (Sum.inr ()) :=
  ⟨⟨⟨Sum.map (fun y ↦ ((1 : W), y)) id, (Continuous.prodMk_right 1).sumMap continuous_id⟩,
    fun h t ↦ by
      obtain ⟨h, hh⟩ := h
      obtain rfl := Subgroup.mem_bot.1 hh
      exact (congrArg _ (one_smul (⊥ : Subgroup W) t)).trans (one_smul (⊥ : Subgroup W) _).symm⟩,
    rfl⟩

variable (W Y) in
/-- The pointed `W`-map `W₊ ∧ Y⁺ → (W × Y)⁺`, `[w, y] ↦ (w, w y)`, where `W₊ ∧ Y⁺` is induced from
the trivial subgroup. -/
def inducedToOrbitProduct : PointedEquivariantMap W
    (PointedInduced (H := (⊥ : Subgroup W)) (Sum.inr () : AddBasepoint Y)) (AddBasepoint (W × Y))
      PointedInduced.base (Sum.inr ()) :=
  PointedInduced.extend AddBasepoint.smul_base (orbitProductInclusion W Y)

/-- The value `[w, y] ↦ (w, w y)`. -/
theorem inducedToOrbitProduct_mk (w : W) (y : Y) :
    (inducedToOrbitProduct W Y).1 (PointedInduced.mk w (Sum.inl y : AddBasepoint Y)) =
      Sum.inl (w, w • y) := by
  refine (PointedInduced.extend_apply AddBasepoint.smul_base (orbitProductInclusion W Y) w _).trans
    ?_
  exact congrArg (fun a : W ↦ (Sum.inl (a, w • y) : AddBasepoint (W × Y))) (mul_one w)

variable (W Y) in
/-- The pointed `W`-map `(W × Y)⁺ → W₊ ∧ Y⁺`, `(w, y) ↦ [w, w⁻¹ y]`. -/
def orbitProductToInduced : PointedEquivariantMap W (AddBasepoint (W × Y))
    (PointedInduced (H := (⊥ : Subgroup W)) (Sum.inr () : AddBasepoint Y)) (Sum.inr ())
      PointedInduced.base :=
  ⟨⟨⟨Sum.elim (fun p ↦ PointedInduced.mk p.1 (Sum.inl (p.1⁻¹ • p.2))) fun _ ↦ PointedInduced.base,
      continuous_sum_dom.2 ⟨Collapse.continuous_mk.comp (TwistedProduct.continuous_mk'.comp
        (continuous_fst.prodMk (continuous_inl.comp (continuous_fst.inv.smul continuous_snd)))),
          continuous_const⟩⟩, by
    rintro w (p | t)
    · refine Eq.trans ?_ (PointedInduced.smul_mk w p.1 _).symm
      change PointedInduced.mk (w * p.1) (Sum.inl ((w * p.1)⁻¹ • w • p.2)) = _
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
    · exact (PointedInduced.smul_base w).symm⟩, rfl⟩

/-- The composite `(W × Y)⁺ → W₊ ∧ Y⁺ → (W × Y)⁺` is the identity. -/
theorem inducedToOrbitProduct_comp :
    (inducedToOrbitProduct W Y).comp (orbitProductToInduced W Y) = .id W (Sum.inr ()) :=
  Subtype.ext (EquivariantMap.ext fun t ↦ by
    rcases t with ⟨w, y⟩ | ⟨⟨⟩⟩
    · refine (inducedToOrbitProduct_mk w (w⁻¹ • y)).trans ?_
      rw [smul_inv_smul]
      rfl
    · exact (inducedToOrbitProduct W Y).2)

/-- The composite `W₊ ∧ Y⁺ → (W × Y)⁺ → W₊ ∧ Y⁺` is the identity. -/
theorem orbitProductToInduced_comp [CompactSpace W] :
    (orbitProductToInduced W Y).comp (inducedToOrbitProduct W Y) = .id W PointedInduced.base := by
  have : ContinuousSMul W (PointedInduced (H := (⊥ : Subgroup W)) (Sum.inr () : AddBasepoint Y)) :=
    PointedInduced.continuousSMul
  refine (PointedInduced.equiv PointedInduced.smul_base).injective
    (Subtype.ext (EquivariantMap.ext fun t ↦ ?_))
  rcases t with y | ⟨⟨⟩⟩
  · refine (congrArg (orbitProductToInduced W Y).1 (inducedToOrbitProduct_mk 1 y)).trans ?_
    exact congrArg (fun y' ↦ PointedInduced.mk 1 (Sum.inl y')) (inv_smul_smul (1 : W) y)
  · exact (PointedInduced.restrict ((orbitProductToInduced W Y).comp
      (inducedToOrbitProduct W Y))).2.trans
        (PointedInduced.restrict (.id W PointedInduced.base)).2.symm

end Spaces

/-! ### The isomorphisms -/

section Equiv

/-- The isomorphism of the groups `ω_nᴳ(X; Y)` and `ω_nᴳ(X; Y')` of inverse pointed `G`-maps
`Y → Y'` and `Y' → Y`. -/
def GradedStableClassesOver.targetEquiv {G : Type*} [Group G] (𝒜 : AdmissibleReps G)
    {X Y Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}
    [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'} {hy₀' : ∀ g : G, g • y₀' = y₀'}
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (β' : PointedEquivariantMap G Y' Y y₀' y₀)
    (h : β'.comp β = .id G y₀) (h' : β.comp β' = .id G y₀') (n : ℤ) :
    GradedStableClassesOver 𝒜 hx₀ hy₀ n ≃+ GradedStableClassesOver 𝒜 hx₀ hy₀' n where
  toFun := GradedStableClassesOver.mapHom (.id G x₀) β n
  invFun := GradedStableClassesOver.mapHom (.id G x₀) β' n
  left_inv z := by
    refine (DFunLike.congr_fun (GradedStableClassesOver.mapHom_comp (.id G x₀) β (.id G x₀)
      β' n) z).trans ?_
    rw [h]
    exact DFunLike.congr_fun (GradedStableClassesOver.mapHom_id n) z
  right_inv z := by
    refine (DFunLike.congr_fun (GradedStableClassesOver.mapHom_comp (.id G x₀) β' (.id G x₀)
      β n) z).trans ?_
    rw [h']
    exact DFunLike.congr_fun (GradedStableClassesOver.mapHom_id n) z
  map_add' := map_add _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] {I : ModelWithCorners ℝ E N} [I.Boundaryless]
  {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [ChartedSpace N W]
  [LieGroup I ∞ W] [T2Space W] [CompactSpace W] {h₀ : IsClosed ((⊥ : Subgroup W) : Set W)}
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [DistribMulAction (⊥ : Subgroup W) M] [SMulCommClass (⊥ : Subgroup W) ℝ M]
  {θ : M ≃ₗ[ℝ] Subgroup.QuotientModelSpace I (⊥ : Subgroup W)}
  (hM : ∀ (h : (⊥ : Subgroup W)) (l : M), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I h₀; ∀ (h : (⊥ : Subgroup W)) l, θ (h • l) = h • θ l)
  (Y : Type*) [TopologicalSpace Y] [MulAction W Y] [ContinuousSMul W Y]
  {X : Type*} [TopologicalSpace X] [MulAction W X] [ContinuousSMul W X] {x₀ : X}
  (hx₀ : ∀ g : W, g • x₀ = x₀)

/-- **Stable homotopy groups of the product with a free orbit**: for a compact Lie group `W` with
the tangent space `M` at the unit element, a pointed `W`-space `X`, a `W`-space `Y` and the diagonal
action on `W × Y`, the composite

`ω_n(X; S^M ∧ Y⁺) ≅ ω_nᵂ(X; W₊ ∧ Y⁺) ≅ ω_nᵂ(X; (W × Y)⁺)`

of the isomorphism (6.14) of T. tom Dieck, *Transformation Groups*, for the trivial subgroup and
the map induced by `[w, y] ↦ (w, w y)`. -/
def freeProductEquivLie (n : ℤ) :
    GradedStableClassesOver (AdmissibleReps.continuous (⊥ : Subgroup W))
      (resFix (⊥ : Subgroup W) hx₀)
        (suspBase M (resFix (⊥ : Subgroup W) (AddBasepoint.smul_base (G := W) (Z := Y)))) n ≃+
      GradedStableClassesOver (AdmissibleReps.continuous W) hx₀
        (AddBasepoint.smul_base (G := W) (Z := W × Y)) n :=
  (GradedStableClassesOver.wirthmullerCompactLie hM hθ n).trans
    (GradedStableClassesOver.targetEquiv _ hx₀ (inducedToOrbitProduct W Y)
      (orbitProductToInduced W Y) orbitProductToInduced_comp inducedToOrbitProduct_comp n)

/-- The isomorphism `TopComb.freeProductEquivLie` is the isomorphism (6.14) followed by the map
induced by `[w, y] ↦ (w, w y)`. -/
theorem freeProductEquivLie_apply (n : ℤ) (z : GradedStableClassesOver
      (AdmissibleReps.continuous (⊥ : Subgroup W)) (resFix (⊥ : Subgroup W) hx₀)
        (suspBase M (resFix (⊥ : Subgroup W) (AddBasepoint.smul_base (G := W) (Z := Y)))) n) :
    freeProductEquivLie hM hθ Y hx₀ n z = GradedStableClassesOver.mapHom (.id W x₀)
      (inducedToOrbitProduct W Y) n
        (GradedStableClassesOver.wirthmullerCompactLie (hx₀ := hx₀) hM hθ n z) := rfl

/-- **The isomorphism** `ω_nᵂ(X; (W^{p+1})⁺) ≅ ω_n(X; S^M ∧ (W^p)⁺)` for a compact Lie group `W`
with the tangent space `M` at the unit element, a pointed `W`-space `X` and the diagonal action on
`W^{p+1}`; for `X = S⁰` this is (8.3) of T. tom Dieck, *Transformation Groups*, p. 156. The groups
on the right hand side are those for the trivial subgroup of `W`. The isomorphism is the composite
of `TopComb.freeProductEquivLie` for `Y = W^p` and the homeomorphism `W × W^p ≅ W^{p+1}`. -/
def freePowerEquivLie (p : ℕ) (n : ℤ) :
    GradedStableClassesOver (AdmissibleReps.continuous W) hx₀
      (AddBasepoint.smul_base (G := W) (Z := Fin (p + 1) → W)) n ≃+
        GradedStableClassesOver (AdmissibleReps.continuous (⊥ : Subgroup W))
          (resFix (⊥ : Subgroup W) hx₀) (suspBase M (resFix (⊥ : Subgroup W)
            (AddBasepoint.smul_base (G := W) (Z := Fin p → W)))) n :=
  (GradedStableClassesOver.targetEquiv _ hx₀ (AddBasepoint.map (unconsPower W p))
    (AddBasepoint.map (consPower W p))
      (by rw [AddBasepoint.map_comp, consPower_comp, AddBasepoint.map_id])
        (by rw [AddBasepoint.map_comp, unconsPower_comp, AddBasepoint.map_id]) n).trans
    (freeProductEquivLie hM hθ (Fin p → W) hx₀ n).symm

end Equiv

end TopComb
