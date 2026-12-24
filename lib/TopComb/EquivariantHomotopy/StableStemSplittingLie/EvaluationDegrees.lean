module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.DegreeDetection
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransferComposition
public import TopComb.EquivariantHomotopy.StableTransfersLie.InducedAlong

/-!
# The values of a stable map at fixed points and their degrees

Let `G` be a compact Lie group and `z ∈ ω₀ᴳ(X⁺; Y⁺)` a stable map between `G`-spaces. For a subgroup
`H` and a point `x ∈ X^H` the composite of the restriction of `z` to `H` with the `H`-map
`S⁰ → X⁺`, `1 ↦ x`, is an element of `ω₀ᴴ(Y⁺)`, the value of `z` at `x`
(`TopComb.LiePlusClasses.evaluation`).

* `TopComb.LiePlusClasses.evaluation_comp`: the value of `w ∘ z` at `x` is the composite of the
  restriction of `w` with the value of `z` at `x`.
* `TopComb.LiePlusClasses.lieDegree_evaluation_eq`: the degrees `d_{L,C}` of the values of `z`
  depend only on the subgroup `L` of `G`, the point `x ∈ X^L` and `C ⊆ Y^L`, and they are invariant
  under conjugation: the degree for `L`, `g x`, `g C` is the degree for `g⁻¹ L g`, `x`, `C`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(8.14), Exercise 3,
p. 278.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti MulAction

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

/-! ### Representatives of conjugate maps -/

section Semiconj

variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
  {X₁ X₂ : Type*} [TopologicalSpace X₁] [T2Space X₁] [MulAction G₁ X₁] [ContinuousConstSMul G₁ X₁]
  [TopologicalSpace X₂] [T2Space X₂] [MulAction G₂ X₂] [ContinuousConstSMul G₂ X₂]
  {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
  {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  [DistribMulAction G₁ V₁] [SMulCommClass G₁ ℂ V₁]
  {V₂ : Type} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  [DistribMulAction G₂ V₂] [SMulCommClass G₂ ℂ V₂]

/-- **The degrees of conjugate maps agree**: let `F₁ : S^{V₁} ∧ S⁰ → S^{V₁} ∧ X₁⁺` be a pointed
`G₁`-map and `F₂ : S^{V₂} ∧ S⁰ → S^{V₂} ∧ X₂⁺` a pointed `G₂`-map which are related by a linear
isomorphism `φ : V₁ ≅ V₂` and a map `β : X₁ → X₂`. If `φ` maps `V₁^{H₁}` onto `V₂^{H₂}`, and `β`
maps `X₁^{H₁}` to `X₂^{H₂}` and `C₁` and its complement to `C₂` and its complement, then
`d_{H₁,C₁}[F₁] = d_{H₂,C₂}[F₂]`. -/
theorem componentDegree_eq_of_semiconj (φ : V₁ ≃ₗ[ℝ] V₂) (β : X₁ → X₂)
    (hφ : ∀ v, v ∈ repFixed V₁ H₁ ↔ φ v ∈ repFixed V₂ H₂)
    (hV : 0 < finrank ℝ (repFixed V₁ H₁))
    {C₁ : Set (FixedCopy H₁ X₁)} (hC₁ : IsClopen C₁) {C₂ : Set (FixedCopy H₂ X₂)}
    (hC₂ : IsClopen C₂)
    (hβ : ∀ x : FixedCopy H₁ X₁, ∃ x' : FixedCopy H₂ X₂, x'.1 = β x.1 ∧ (x ∈ C₁ ↔ x' ∈ C₂))
    (F₁ : PointedEquivariantMap G₁ (RepSuspension G₁ V₁ (ZeroSphere.fix.{0} G₁))
      (RepSuspension G₁ V₁ (AddBasepoint.smul_base (G := G₁) (Z := X₁))) Smash.base Smash.base)
    (F₂ : PointedEquivariantMap G₂ (RepSuspension G₂ V₂ (ZeroSphere.fix.{0} G₂))
      (RepSuspension G₂ V₂ (AddBasepoint.smul_base (G := G₂) (Z := X₂))) Smash.base Smash.base)
    (hb : ∀ v : OnePoint V₁, F₁.1 (Smash.mk v (Sum.inl PUnit.unit)) = Smash.base →
      F₂.1 (Smash.mk (v.map φ) (Sum.inl PUnit.unit)) = Smash.base)
    (hF : ∀ (v w : OnePoint V₁) (x : X₁),
      F₁.1 (Smash.mk v (Sum.inl PUnit.unit)) = Smash.mk w (Sum.inl x) →
        F₂.1 (Smash.mk (v.map φ) (Sum.inl PUnit.unit)) = Smash.mk (w.map φ) (Sum.inl (β x))) :
    componentDegree hC₁ (stableClass (.mk F₁)) = componentDegree hC₂ (stableClass (.mk F₂)) := by
  obtain ⟨f, hf, h1⟩ := exists_isClopenPart hV hC₁ F₁
  let ψ : repFixed V₁ H₁ ≃ₗ[ℝ] repFixed V₂ H₂ := φ.ofSubmodules _ _ (by
    ext w
    refine ⟨?_, fun hw ↦ ⟨φ.symm w, (hφ _).2 ?_, φ.apply_symm_apply w⟩⟩
    · rintro ⟨v, hv, rfl⟩
      exact (hφ v).1 hv
    · rwa [φ.apply_symm_apply])
  let e : OnePoint (repFixed V₁ H₁) ≃ₜ OnePoint (repFixed V₂ H₂) :=
    ψ.toContinuousLinearEquiv.toHomeomorph.onePointCongr
  have he (v : OnePoint (repFixed V₁ H₁)) :
      (e v).map Subtype.val = (v.map Subtype.val).map φ := by
    cases v with
    | infty => rfl
    | coe v => rfl
  let f' : C(OnePoint (repFixed V₂ H₂), OnePoint (repFixed V₂ H₂)) :=
    (e : C(_, _)).comp (f.comp (e.symm : C(_, _)))
  have hf' (v) : f' (e v) = e (f v) := congrArg (fun t ↦ e (f t)) (e.symm_apply_apply v)
  have h2 : IsClopenPart C₂ F₂ f' := fun v₂ ↦ by
    obtain ⟨v, rfl⟩ := e.surjective v₂
    rw [hf', he]
    rcases hf v with ⟨h, h'⟩ | ⟨w, x, h, h', h''⟩
    · exact .inl ⟨hb _ h, congrArg e h'⟩
    · obtain ⟨x', hx', hC⟩ := hβ x
      refine .inr ⟨e w, x', ?_, fun hx ↦ congrArg e (h' (hC.2 hx)),
        fun hx ↦ congrArg e (h'' (hC.not.2 hx))⟩
      rw [he, hx']
      exact hF _ _ _ h
  have h3 : finrank ℝ (repFixed V₁ H₁) = finrank ℝ (repFixed V₂ H₂) := ψ.finrank_eq
  rw [h1, h2.componentDegree_eq (h3 ▸ hV), ← h3]
  exact selfMapDegree_eq_of_semiconj e fun v ↦ (hf' v).symm

end Semiconj

namespace LiePlusClasses

open AdmissibleReps StableClassesOver

/-! ### Values at fixed points -/

section Values

variable {G : Type} [Group G] [TopologicalSpace G] {X Y Z : Type*}
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z]
  [MulAction G Z]

/-- **The value** in `ω₀ᴴ(Y⁺)` of a stable `G`-map `z ∈ ω₀ᴳ(X⁺; Y⁺)` at a point `x ∈ X^H`: the
composite of the restriction of `z` to `H` with the `H`-map `S⁰ → X⁺`, `1 ↦ x`. -/
def evaluation (H : Subgroup G) (x : X) (hx : ∀ h : H, h • x = x) :
    StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := X))
      (AddBasepoint.smul_base (G := G) (Z := Y)) →+ LiePlusClasses H Y :=
  restrictAlong (ZeroSphere.fix.{0} H) (AddBasepoint.smul_base (G := G) (Z := X))
    (AddBasepoint.smul_base (G := G) (Z := Y))
      (ZeroSphere.toPoint (resFix H (AddBasepoint.smul_base (G := G) (Z := X))) (Sum.inl x)
        fun h ↦ congrArg Sum.inl (hx h))

/-- The value of `w ∘ z` at `x` is the composite of the restriction of `w` with the value of `z`. -/
theorem evaluation_comp (H : Subgroup G) (x : X) (hx : ∀ h : H, h • x = x)
    (w : StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := Y))
      (AddBasepoint.smul_base (G := G) (Z := Z)))
    (z : StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := X))
      (AddBasepoint.smul_base (G := G) (Z := Y))) :
    evaluation H x hx (w ⊚ₛ z) =
      (resHomSubgroup H w : StableClassesOver (continuous H) (AddBasepoint.smul_base (G := H)
        (Z := Y)) (AddBasepoint.smul_base (G := H) (Z := Z))) ⊚ₛ evaluation H x hx z :=
  restrictAlong_comp _ w z

/-- The value at `x` on a representative. -/
theorem evaluation_stableClassOver (H : Subgroup G) (x : X) (hx : ∀ h : H, h • x = x)
    {U : ComplexRep G} (hU : U ∈ continuous G)
    (F : PointedEquivariantMap G (RepSuspension G U (AddBasepoint.smul_base (G := G) (Z := X)))
      (RepSuspension G U (AddBasepoint.smul_base (G := G) (Z := Y))) Smash.base Smash.base) :
    ∃ F' : PointedEquivariantMap H (RepSuspension H (U.res H.subtype) (ZeroSphere.fix.{0} H))
      (RepSuspension H (U.res H.subtype) (AddBasepoint.smul_base (G := H) (Z := Y))) Smash.base
        Smash.base,
      evaluation H x hx (stableClassOver hU (.mk F)) = stableClassOver (V := U.res H.subtype)
        (mem_comap.1 (continuous_le_comap_subtype H hU)) (.mk F') ∧
      ∀ v : OnePoint U, F'.1 (Smash.mk v (Sum.inl PUnit.unit)) =
        (toRes H (AddBasepoint.smul_base (G := G) (Z := Y)) U).1
          (F.1 (Smash.mk v (Sum.inl x))) := by
  let p : PointedEquivariantMap H ZeroSphere.{0} (AddBasepoint X) (Sum.inr ()) (Sum.inr ()) :=
    ZeroSphere.toPoint (resFix H (AddBasepoint.smul_base (G := G) (Z := X))) (Sum.inl x)
      fun h ↦ congrArg Sum.inl (hx h)
  let q := repSmashMap (ZeroSphere.fix.{0} H) (resFix H (AddBasepoint.smul_base (G := G)
    (Z := X))) (U.res H.subtype) p
  have h1 : ofMap (continuous H) (ZeroSphere.fix.{0} H) (resFix H (AddBasepoint.smul_base (G := G)
      (Z := X))) p = stableClassOver (V := U.res H.subtype) (mem_comap.1
        (continuous_le_comap_subtype H hU)) (.mk q) := (stableClassOver_mk_repSmashMap _ p).symm
  refine ⟨(resMap H F).comp q, ?_, fun v ↦ rfl⟩
  exact (congrArg (fun a ↦ (resHomSubgroup H (stableClassOver hU (.mk F)) :
    StableClassesOver (continuous H) (resFix H (AddBasepoint.smul_base (G := G) (Z := X)))
      (resFix H (AddBasepoint.smul_base (G := G) (Z := Y)))) ⊚ₛ a) h1).trans
        (resHomSubgroup_comp_stableClassOver H hU (.mk F) (.mk q))

omit [TopologicalSpace X] [MulAction G X] in
/-- The degrees of a class over the continuous representations on a representative. -/
theorem lieDegree_stableClassOver [T2Space Y] [ContinuousConstSMul G Y] {L : Subgroup G}
    {C : Set (FixedCopy L Y)} (hC : IsClopen C) {U : ComplexRep G} (hU : U ∈ continuous G)
    (c : RepClasses (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := Y)) U) :
    lieDegree hC (stableClassOver hU c) = componentDegree hC (stableClass c) :=
  congrArg (componentDegree hC) (toStableClasses_stableClassOver hU c)

/-- **The degrees of the values of a stable map**: let `z ∈ ω₀ᴳ(X⁺; Y⁺)`, let `M ⊆ H` and `K` be
subgroups of `G`, and `L ⊆ M`, `L' ⊆ K` subgroups with `L' = g⁻¹ L g`. For a point `x ∈ X^K` with
`g x ∈ X^M` the degree at `L` and `C ⊆ Y^L` of the value of the restriction of `z` to `H` at `g x`
is the degree at `L'` and `D = g⁻¹ C ⊆ Y^{L'}` of the value of `z` at `x`. -/
theorem lieDegree_evaluation_eq [T2Space Y] [ContinuousConstSMul G Y]
    (z : StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := X))
      (AddBasepoint.smul_base (G := G) (Z := Y)))
    {H K : Subgroup G} {M : Subgroup H} {L : Subgroup M} {L' : Subgroup K} (g : G)
    (hL : ∀ l ∈ L, ∃ l' ∈ L', (l' : G) = g⁻¹ * l * g)
    (hL' : ∀ l' ∈ L', ∃ l ∈ L, (l : G) = g * l' * g⁻¹) {x : X} (hx : ∀ k : K, k • x = x)
    {x' : X} (hx' : ∀ m : M, m • x' = x') (hxx : x' = g • x)
    {C : Set (FixedCopy L Y)} (hC : IsClopen C) {D : Set (FixedCopy L' Y)} (hD : IsClopen D)
    (hCD : ∀ (y : FixedCopy L Y) (y' : FixedCopy L' Y), y.1 = g • y'.1 → (y ∈ C ↔ y' ∈ D)) :
    lieDegree hC (evaluation M x' hx' (resHomSubgroup H z : StableClassesOver (continuous H)
      (AddBasepoint.smul_base (G := H) (Z := X)) (AddBasepoint.smul_base (G := H) (Z := Y)))) =
        lieDegree hD (evaluation K x hx z) := by
  have key (U : ComplexRep G) (hU : U ∈ continuous G) (u₀ : U) (hu₀ : u₀ ≠ 0)
      (hu₀' : ∀ g : G, g • u₀ = u₀) (c : RepClasses (AddBasepoint.smul_base (G := G) (Z := X))
        (AddBasepoint.smul_base (G := G) (Z := Y)) U) :
      lieDegree hC (evaluation M x' hx' (resHomSubgroup H (stableClassOver hU c) :
        StableClassesOver (continuous H) (AddBasepoint.smul_base (G := H) (Z := X))
          (AddBasepoint.smul_base (G := H) (Z := Y)))) =
        lieDegree hD (evaluation K x hx (stableClassOver hU c)) := by
    obtain ⟨F, rfl⟩ : ∃ F, PointedEquivariantHomotopyClasses.mk F = c := Quotient.exists_rep c
    have hU' := mem_comap.1 (continuous_le_comap_subtype H hU)
    obtain ⟨F₁, h1, h1'⟩ := evaluation_stableClassOver (G := H) M x' hx' (U := U.res H.subtype)
      hU' (resMap (V := U) H F)
    obtain ⟨F₂, h2, h2'⟩ := evaluation_stableClassOver K x hx hU F
    have h3 : (resHomSubgroup H (stableClassOver hU (.mk F)) :
        StableClassesOver (continuous H) (AddBasepoint.smul_base (G := H) (Z := X))
          (AddBasepoint.smul_base (G := H) (Z := Y))) =
        stableClassOver (V := U.res H.subtype) hU' (.mk (resMap (V := U) H F)) :=
      resHom_stableClassOver _ hU (.mk F)
    let φ : U ≃ₗ[ℝ] U := DistribMulAction.toLinearEquiv ℝ U g⁻¹
    rw [h3, h1, h2, lieDegree_stableClassOver, lieDegree_stableClassOver]
    have h6 (v : OnePoint U) : F.1 (Smash.mk (v.map φ) (Sum.inl x)) =
        g⁻¹ • F.1 (Smash.mk v (Sum.inl x')) := by
      rw [← F.1.map_smul, hxx]
      refine congrArg F.1 (Eq.trans ?_ (congrArg (fun y : X ↦ (Smash.mk (g⁻¹ • v) (Sum.inl y) :
        RepSuspension G U (AddBasepoint.smul_base (G := G) (Z := X)))) (inv_smul_smul g x).symm))
      cases v with
      | infty => rfl
      | coe v => rfl
    have h7 (v : OnePoint U) (q : RepSuspension M ((U.res H.subtype).res M.subtype)
        (AddBasepoint.smul_base (G := M) (Z := Y)))
        (hq : F₁.1 (Smash.mk v (Sum.inl PUnit.unit)) = q) : F.1 (Smash.mk v (Sum.inl x')) =
          (ofRes H (AddBasepoint.smul_base (G := G) (Z := Y)) U).1 ((ofRes M
            (AddBasepoint.smul_base (G := H) (Z := Y)) (U.res H.subtype)).1 q) := by
      rw [← hq, h1' v, ofRes_toRes]
      exact (ofRes_toRes H (AddBasepoint.smul_base (G := G) (Z := Y)) _).symm
    let V₁ : ComplexRep M := (U.res H.subtype).res M.subtype
    let V₂ : ComplexRep K := U.res K.subtype
    let φ' : V₁ ≃ₗ[ℝ] V₂ := φ
    refine componentDegree_eq_of_semiconj φ' (g⁻¹ • ·) ?_ ?_ hC hD ?_ F₁ F₂ ?_ ?_
    · intro (v : U)
      refine ⟨fun hv l' hl' ↦ ?_, fun hv l hl ↦ ?_⟩
      · obtain ⟨l, hl, e⟩ := hL' l' hl'
        have h5 : ((l : H) : G) • v = v := hv l hl
        change (l' : G) • g⁻¹ • v = g⁻¹ • v
        rw [smul_smul, ← (show g⁻¹ * ((l : H) : G) = l' * g⁻¹ by rw [e]; group), mul_smul, h5]
      · obtain ⟨l', hl', e⟩ := hL l hl
        have h5 : (l' : G) • g⁻¹ • v = g⁻¹ • v := hv l' hl'
        change ((l : H) : G) • v = v
        rw [smul_smul, e, mul_assoc, mul_inv_cancel, mul_one, mul_smul] at h5
        exact smul_left_cancel g⁻¹ h5
    · refine finrank_pos_iff_exists_ne_zero.2 ⟨⟨u₀, fun l _ ↦ hu₀' ((l : H) : G)⟩, fun h ↦ hu₀ ?_⟩
      exact congrArg Subtype.val h
    · intro y
      refine ⟨⟨g⁻¹ • y.1, fun l' ↦ ?_⟩, rfl, hCD _ _ (smul_inv_smul g y.1).symm⟩
      obtain ⟨l, hl, e⟩ := hL' l' l'.2
      have h5 : ((l : H) : G) • y.1 = y.1 := y.2 ⟨l, hl⟩
      change ((l' : K) : G) • g⁻¹ • y.1 = g⁻¹ • y.1
      rw [smul_smul, ← (show g⁻¹ * ((l : H) : G) = l' * g⁻¹ by rw [e]; group), mul_smul, h5]
    · intro v hv
      refine (h2' _).trans ((congrArg (toRes K (AddBasepoint.smul_base (G := G) (Z := Y)) U).1
        ((h6 v).trans ?_)).trans (toRes K (AddBasepoint.smul_base (G := G) (Z := Y)) U).2)
      rw [show F.1 (Smash.mk v (Sum.inl x')) = Smash.base from h7 v _ hv]
      exact Smash.smul_base g⁻¹
    · intro v w y hv
      have h8 : F.1 (Smash.mk v (Sum.inl x')) = (Smash.mk (show OnePoint U from w) (Sum.inl y) :
        RepSuspension G U (AddBasepoint.smul_base (G := G) (Z := Y))) := h7 v _ hv
      refine (h2' _).trans ((congrArg (toRes K (AddBasepoint.smul_base (G := G) (Z := Y)) U).1
        ((h6 v).trans (congrArg (g⁻¹ • ·) h8))).trans ?_)
      cases w with
      | infty => rfl
      | coe w => rfl
  induction z using stableClassOver_induction with | _ U₀ hU₀ c
  have hU := line_prod_mem hU₀
  rw [← stableClassOver_stab hU (.refl _) c]
  exact key _ hU ((1 : ℂ), (0 : U₀)) (fun h ↦ one_ne_zero (α := ℂ) (congrArg Prod.fst h))
    (fun g ↦ Prod.ext rfl (smul_zero g)) _

end Values

end LiePlusClasses

end TopComb
