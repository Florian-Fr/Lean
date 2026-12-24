module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransferIndependence

/-!
# Transfers and the composition of stable maps

Let `H` be a closed subgroup of a compact Lie group `G`, and let `X`, `Y`, `Z` be pointed
`G`-spaces. For the transfer `t : ω₀ᴴ(X; Y) → ω₀ᴳ(X; Y)` of the orbit `G/H` and a stable `G`-map
`z ∈ ω₀ᴳ(Y; Z)` the equality `t(res(z) ∘ w) = z ∘ t(w)` holds
(`TopComb.StableClassesOver.orbitTransferLie_comp`). For the stable class `z` of a pointed `G`-map
this is `TopComb.StableClassesOver.orbitTransferLie_mapHom`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(6.14), (6.15), pp. 147–148.
-/

@[expose] public section

noncomputable section

open Set Topology Module TauCeti
open scoped ContDiff Manifold

universe v

namespace TopComb

/-! ### Representatives -/

namespace OrbitTube

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G} [CompactSpace H] {L : Type*} [NormedAddCommGroup L]
  [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {s : LocalSection H L} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [DistribMulAction H W] (T : OrbitTube s V W) [FiniteDimensional ℝ W] [ContinuousSMul G V]
  [SMulCommClass H ℝ W] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [DistribMulAction G U] [ContinuousSMul G U] [SMulCommClass G ℝ V]
  [SMulCommClass G ℝ U]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀) {Z : Type*} [TopologicalSpace Z]
  [MulAction G Z] [ContinuousSMul G Z] {z₀ : Z} (hz₀ : ∀ g : G, g • z₀ = z₀)

omit [FiniteDimensional ℝ V] [SMulCommClass G ℝ V] [SMulCommClass G ℝ U] in
/-- The transfer on representatives of the composite with a `G`-map `F : S^U ∧ Y → S^U ∧ Z`. -/
theorem orbitMap_comp (F : PointedEquivariantMap G (RepSuspension G U hy₀) (RepSuspension G U hz₀)
      Smash.base Smash.base)
    (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (resFix H hy₀)) Smash.base Smash.base) :
    T.orbitMap hx₀ hz₀ ((resMap H F).comp f) =
      (repSmashMap (suspBase U hy₀) (suspBase U hz₀) V F).comp (T.orbitMap hx₀ hy₀ f) := by
  refine Smash.map_ext fun a z ↦ ?_
  rcases T.tube_cases (B := X) a with ⟨g, w, hw, rfl⟩ | ⟨h, -⟩
  · refine (T.orbitMap_mk hx₀ hz₀ _ g hw.le z).trans ?_
    refine Eq.trans ?_ (congrArg (repSmashMap (suspBase U hy₀) (suspBase U hz₀) V F).1
      (T.orbitMap_mk hx₀ hy₀ f g hw.le z)).symm
    have h1 : g • (ofRes H hz₀ U).1 (((resMap H F).comp f).1 ((toRes H hx₀ U).1 (g⁻¹ • z))) =
        F.1 (g • (ofRes H hy₀ U).1 (f.1 ((toRes H hx₀ U).1 (g⁻¹ • z)))) :=
      (congrArg (g • ·) (ofRes_toRes H hz₀ _)).trans (F.1.map_smul g _).symm
    exact congrArg (fun y ↦ (Smash.mk
      (g • sphereAdd T.sum (((0 : L) : OnePoint L), ballExpand w)) y :
        RepSuspension G V (suspBase U hz₀))) h1
  · exact (T.orbitMap_of_forall_ne hx₀ hz₀ _ h z).trans ((congrArg _
      (T.orbitMap_of_forall_ne hx₀ hy₀ f h z)).trans (repSmashMap _ _ V F).2).symm

end OrbitTube

/-! ### Stable classes -/

namespace StableClassesOver

variable {G : Type v} [Group G]

section Stab

variable {X Y Z : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  {hz₀ : ∀ g : G, g • z₀ = z₀}

/-- The composite with `id ∧ F : S^V ∧ S^U ∧ Y → S^V ∧ S^U ∧ Z` as a composite of maps of the
spaces `S^{V ⊕ U} ∧ X`, `S^{V ⊕ U} ∧ Y` and `S^{V ⊕ U} ∧ Z`. -/
theorem assocClasses_repSmashMap_comp {V U : ComplexRep G}
    (F : PointedEquivariantMap G (RepSuspension G U hy₀) (RepSuspension G U hz₀)
      Smash.base Smash.base)
    (f : PointedEquivariantMap G (RepSuspension G V (suspBase U hx₀))
      (RepSuspension G V (suspBase U hy₀)) Smash.base Smash.base) :
    (assocClasses (.mk ((repSmashMap (suspBase U hy₀) (suspBase U hz₀) V F).comp f)) :
      RepClasses hx₀ hz₀ (V × U)) =
        composeRep (V := V × U) (stab (ComplexRep.Iso.refl (V.prod U)).toEquiv
          (ComplexRep.Iso.refl (V.prod U)).map_smul (.mk F)) (assocClasses (.mk f)) := by
  refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
    fun z ↦ ?_))
  let φ := (ComplexRep.Iso.refl (V.prod U)).toEquiv.restrictScalars ℝ
  let y := f.1 ((assocInv hx₀).1 z)
  change (assocMap hz₀).1 ((repSmashMap (suspBase U hy₀) (suspBase U hz₀) V F).1 y) =
    sphereSumHomeomorph hz₀ φ ((repSmashMap (suspBase U hy₀) (suspBase U hz₀) V F).1
      ((sphereSumHomeomorph hy₀ φ).symm (sphereSumHomeomorph hy₀ φ y)))
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The composite of the restriction of a stable `G`-map with a stable `H`-map, on representatives
over the same representation of `G`. -/
theorem resHomSubgroup_comp_stableClassOver [TopologicalSpace G] (H : Subgroup G)
    {X : Type*} [TopologicalSpace X] [MulAction H X] {x₀ : X} {hx₀ : ∀ h : H, h • x₀ = x₀}
    {U : ComplexRep G} (hU : U ∈ AdmissibleReps.continuous G) (d : RepClasses hy₀ hz₀ U)
    (c : RepClasses hx₀ (resFix H hy₀) (U.res H.subtype)) :
    ((resHomSubgroup H (stableClassOver hU d) :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hy₀) (resFix H hz₀)) ⊚ₛ
          stableClassOver (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU)) c :
            StableClassesOver (AdmissibleReps.continuous H) hx₀ (resFix H hz₀)) =
      stableClassOver (V := U.res H.subtype) (AdmissibleReps.mem_comap.1
        (continuous_le_comap_subtype H hU)) (composeRep (G := H) (V := U.res H.subtype)
          (resRep (V := U) H d) c) := by
  have h1 : (resHomSubgroup H (stableClassOver hU d) :
      StableClassesOver (AdmissibleReps.continuous H) (resFix H hy₀) (resFix H hz₀)) =
        stableClassOver (V := U.res H.subtype) (AdmissibleReps.mem_comap.1
          (continuous_le_comap_subtype H hU)) (resRep (V := U) H d) := resHom_stableClassOver _ hU d
  rw [h1]
  exact comp_stableClassOver _ _ _

end Stab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} [CompactSpace H]
  {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}
  {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {z₀ : Z}
  {hz₀ : ∀ g : G, g • z₀ = z₀}
  (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)

/-- **The transfer and the composition**: for the transfer `t` of the orbit `G/H` of a compact Lie
group `G`, a stable `G`-map `z ∈ ω₀ᴳ(Y; Z)` and a stable `H`-map `w ∈ ω₀ᴴ(X; Y)` the equality
`t(res(z) ∘ w) = z ∘ t(w)` holds. -/
theorem orbitTransferLie_comp (z : StableClassesOver (AdmissibleReps.continuous G) hy₀ hz₀)
    (w : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (resFix H hy₀)) :
    (orbitTransferLie hL hθ ((resHomSubgroup H z : StableClassesOver (AdmissibleReps.continuous H)
      (resFix H hy₀) (resFix H hz₀)) ⊚ₛ w) :
        StableClassesOver (AdmissibleReps.continuous G) hx₀ hz₀) =
      z ⊚ₛ (orbitTransferLie hL hθ w :
        StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀) := by
  obtain ⟨ι, hι⟩ := exists_isTangentLift θ hθ
  obtain ⟨V, hV, v, hv⟩ := exists_complexRep_isotropy I hH
  have := V.smulCommClass_real
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨W, _, _, _, _, _, hW, j, hj, hjH, hjc⟩ :=
    exists_normal_representation (V := V) hι.map_smul hv
  obtain ⟨r₀, hr₀, h⟩ := exists_orbitTube_lieExp hL hι.map_smul hι.isCompl.1 hι.isCompl.2 hv hW j hj
    hjH hjc
  obtain ⟨s, hs, T, -, -⟩ := h _ hr₀ le_rfl
  have hst : IsTangentSection I hH θ s := ⟨ι, hι, _, hr₀, hs⟩
  have key (U : ComplexRep G) (hU : U ∈ AdmissibleReps.continuous G) (d : RepClasses hy₀ hz₀ U)
      (c : RepClasses (resFix H hx₀) (resFix H hy₀) (U.res H.subtype)) :
      (orbitTransferLie hL hθ ((resHomSubgroup H (stableClassOver hU d) :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hy₀) (resFix H hz₀)) ⊚ₛ
          stableClassOver (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU)) c) :
            StableClassesOver (AdmissibleReps.continuous G) hx₀ hz₀) =
        stableClassOver hU d ⊚ₛ (orbitTransferLie hL hθ (stableClassOver (AdmissibleReps.mem_comap.1
          (continuous_le_comap_subtype H hU)) c) :
            StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀) := by
    have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 hU
    have : FiniteDimensional ℝ U := FiniteDimensional.complexToReal U
    have hVU := AdmissibleReps.prod_mem hV hU
    induction c using Quotient.inductionOn with | h f
    induction d using Quotient.inductionOn with | h F
    refine (congrArg (orbitTransferLie hL hθ) (resHomSubgroup_comp_stableClassOver H hU (.mk F)
      (.mk f))).trans ((orbitTransferLie_stableClassOver hL hθ hst hV T hU
        ((resMap H F).comp f)).trans ?_)
    rw [T.orbitMap_comp hx₀ hy₀ hz₀ F f, assocClasses_repSmashMap_comp]
    refine (comp_stableClassOver hVU _ _).symm.trans ?_
    exact congrArg₂ (fun a b ↦ a ⊚ₛ b) (stableClassOver_stab hVU (.refl (V.prod U)) (.mk F))
      (orbitTransferLie_stableClassOver hL hθ hst hV T hU f).symm
  obtain ⟨U₀, hU₀, c, rfl⟩ := exists_res_eq (AdmissibleReps.isCofinalAlong_continuous hH)
    (continuous_le_comap_subtype H) w
  induction z using stableClassOver_induction with | _ U₁ hU₁ d
  have hU := AdmissibleReps.prod_mem hU₁ hU₀
  rw [← stableClassOver_stab hU (.swap U₀ U₁) d, ← stableClassOver_stab (W := (U₁.prod U₀).res
    H.subtype) (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU))
      ((ComplexRep.Iso.refl (U₁.prod U₀)).resSum H.subtype) c]
  exact key _ hU _ _

end StableClassesOver

end TopComb
