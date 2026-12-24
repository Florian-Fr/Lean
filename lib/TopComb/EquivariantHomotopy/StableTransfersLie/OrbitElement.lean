module

public import TopComb.EquivariantHomotopy.StableTransfersLie.RestrictedStems
public import TopComb.EquivariantHomotopy.WirthmullerLie.StemInductionLie

/-!
# The transfer of the multiplication by an element of `ω₀ᴴ`

Let `H` be a closed subgroup of a compact Lie group `G` and let `X` be a pointed `G`-space. The
transfer `ω₀ᴴ(X; X) → ω₀ᴳ(X; X)` of the orbit `G/H` sends the image of `a ∈ ω₀ᴴ` to the image of
`ẽ(a) ∈ ω₀ᴳ`, where `ẽ : ω₀ᴴ → ω₀ᴳ` is the extension homomorphism. For `a = 1` this is the element
of the orbit `G/H` in the Burnside ring.

* `TopComb.StableClassesOver.orbitTransferLie_stemHom`: the statement for `a ∈ ω₀ᴴ`.
* `TopComb.StableClassesOver.orbitTransferLie_one`: the transfer of the identity of `X` is the
  multiplication by `[G/H] ∈ A(G)`. This is the reason for the formula (10.2) of T. tom Dieck,
  *Transformation Groups*, de Gruyter, 1987, IV.10, p. 285, in the stable theories.
-/

@[expose] public section

noncomputable section

open Set Topology Module Manifold TauCeti

namespace TopComb

open AdmissibleReps StableClassesOver LieBurnsideRing

attribute [local instance] realSMulCommClass_of_complex

/-! ### The induced element of `1` -/

/-- `e_H^G(1) = [G/H]` for a closed subgroup `H` of a compact Lie group `G`. -/
theorem LieBurnsideRing.ind_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
    (H : SubgroupSpace G) : ind H 1 = orbit H :=
  ext_mark_finite fun K hK ↦ by
    have hfin := finite_fixedSubMulAction_quotient hG.out K hK H.isClosed_toSubgroup
    have : IsClosed (H.toSubgroup : Set G) := H.isClosed_toSubgroup
    have := Fintype.ofFinite (fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup))
    rw [mark_ind H K hK, mark_orbit, fixedEulerChar_eq_card, Nat.card_eq_fintype_card,
      finsum_eq_sum_of_fintype]
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-! ### Representatives -/

namespace OrbitTube

open OnePoint

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G} {L : Type*} [NormedAddCommGroup L]
  [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {s : LocalSection H L} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction H W]
  (T : OrbitTube s V W) [FiniteDimensional ℝ W] [ContinuousSMul G V] [SMulCommClass H ℝ W]
  [FiniteDimensional ℝ V] [CompactSpace H] {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [DistribMulAction G U] [ContinuousSMul G U]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- The map `S^V ∧ (S^U ∧ X) → S^V ∧ (S^U ∧ X)` of `f ∧ id_X` corresponds to `F ∧ id_X`, where
`F : S^{V ⊕ U} → S^{V ⊕ U}` is the induced map of `f : S^U → S^U`. -/
theorem assocMap_orbitMap_sphereSmashSpace (f : SphereSelfMap H U)
    (z : RepSuspension G V (suspBase U hx₀)) :
    (assocMap hx₀).1 ((T.orbitMap hx₀ hx₀ (sphereSmashSpace (resFix H hx₀) f)).1 z) =
      (sphereSmashSpace hx₀ (T.inducedSphereMap f)).1 ((assocMap hx₀).1 z) := by
  have hL := (T.orbitMap hx₀ hx₀ (sphereSmashSpace (resFix H hx₀) f)).2
  induction z using smash₂_induction with
  | h a u x =>
  rcases eq_or_ne u ∞ with rfl | hu
  · have h1 : (Smash.mk a (Smash.mk ∞ x) : RepSuspension G V (suspBase U hx₀)) = Smash.base :=
      (congrArg (Smash.mk a) (Smash.mk_left x)).trans (Smash.mk_right a)
    rw [h1, hL, (assocMap hx₀).2, (sphereSmashSpace hx₀ _).2]
  obtain ⟨u, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hu
  rcases T.tube_cases (B := X) a with ⟨g, w, hw, rfl⟩ | ⟨h, -⟩
  · have h1 : (T.orbitMap hx₀ hx₀ (sphereSmashSpace (resFix H hx₀) f)).1
        (Smash.mk ((g • T.slice w : V) : OnePoint V) (Smash.mk (u : OnePoint U) x)) =
          Smash.mk (g • sphereAdd T.sum (((0 : L) : OnePoint L), ballExpand w))
            (Smash.mk (g • f.1 ((g⁻¹ • u : U) : OnePoint U)) x) := by
      refine (T.orbitMap_mk hx₀ hx₀ _ g hw.le _).trans (congrArg (Smash.mk _) ?_)
      change g • (Smash.mk (f.1 ((g⁻¹ • u : U) : OnePoint U)) (g⁻¹ • x) :
        RepSuspension G U hx₀) = _
      rw [Smash.smul_mk, smul_inv_smul]
    refine (congrArg (assocMap hx₀).1 h1).trans ((sphereSumHomeomorph_mk hx₀
      (LinearEquiv.refl ℝ (V × U)) _ _ x).trans ?_)
    refine Eq.trans ?_ (congrArg (sphereSmashSpace hx₀ (T.inducedSphereMap f)).1
      (assocMap_mk hx₀ (g • T.slice w) u x)).symm
    exact congrArg (fun a ↦ (Smash.mk a x : RepSuspension G (V × U) hx₀))
      (T.inducedSphereMap_mk f g hw.le u).symm
  · refine (congrArg (assocMap hx₀).1 (T.orbitMap_of_forall_ne hx₀ hx₀ _ h _)).trans
      ((assocMap hx₀).2.trans ?_)
    rcases eq_or_ne a ∞ with rfl | ha
    · have h1 : (Smash.mk ∞ (Smash.mk (u : OnePoint U) x) :
          RepSuspension G V (suspBase U hx₀)) = Smash.base := Smash.mk_left _
      rw [h1, (assocMap hx₀).2, (sphereSmashSpace hx₀ _).2]
    · obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ha
      refine Eq.trans ?_ (congrArg (sphereSmashSpace hx₀ (T.inducedSphereMap f)).1
        (assocMap_mk hx₀ v u x)).symm
      refine Eq.trans ?_ (congrArg (fun a ↦ (Smash.mk a x : RepSuspension G (V × U) hx₀))
        (T.inducedSphereMap_of_forall_ne f h u)).symm
      exact (Smash.mk_left x).symm

end OrbitTube

/-! ### Stable maps -/

namespace StableClassesOver

open scoped ContDiff

section Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} [CompactSpace H]
  {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H} (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- **The transfer of the multiplication by an element of `ω₀ᴴ`**: the transfer
`ω₀ᴴ(X; X) → ω₀ᴳ(X; X)` of the orbit `G/H` sends the image of `a ∈ ω₀ᴴ` to the image of the
extension `ẽ(a) ∈ ω₀ᴳ`. -/
theorem orbitTransferLie_stemHom (a : StableStemOver (continuous H)) :
    (orbitTransferLie hL hθ (stemHom (continuous H) (resFix H hx₀) a) :
      StableClassesOver (continuous G) hx₀ hx₀) =
        stemHom (continuous G) hx₀ (stemInductionOver hL hθ a) := by
  induction a using stemClassOver_induction with | _ V' hV' f'
  obtain ⟨U, hU, A, ⟨e⟩⟩ := isCofinalAlong_continuous hH V' hV'
  obtain ⟨s, hs, ⟨V, hV, W, T⟩⟩ := exists_isTangentSection hL hθ
  have := T.smulCommClass
  have : ContinuousSMul G V := mem_continuous_iff.1 hV
  have : ContinuousSMul G U := mem_continuous_iff.1 hU
  have := V.smulCommClass_real
  have := U.smulCommClass_real
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ U := FiniteDimensional.complexToReal U
  have hU' : U.res H.subtype ∈ continuous H := mem_comap.1 (continuous_le_comap_subtype H hU)
  let f : SphereSelfMap H U := sphereSmash e.real e.map_smul (.id H _) f'
  have hf : stemClassOver hV' f' = stemClassOver (V := U.res H.subtype) hU' f :=
    (stemClassOver_id_smash hU' e f').symm
  rw [hf, stemInductionOver_stemClassOver hL hθ hs hV T hU f]
  refine (congrArg (orbitTransferLie hL hθ) (stemHom_stemClassOver (V := U.res H.subtype) hU'
    f)).trans ((orbitTransferLie_stableClassOver hL hθ hs hV T hU _).trans ?_)
  refine Eq.trans ?_ (stemHom_stemClassOver (V := V.prod U) (prod_mem hV hU) _).symm
  refine congrArg (fun F ↦ stableClassOver (V := V.prod U) (prod_mem hV hU)
    (PointedEquivariantHomotopyClasses.mk F)) (Subtype.ext (EquivariantMap.ext fun z ↦ ?_))
  refine (T.assocMap_orbitMap_sphereSmashSpace hx₀ f ((assocInv hx₀).1 z)).trans ?_
  exact congrArg (sphereSmashSpace hx₀ (T.inducedSphereMap f)).1 (assocMap_assocInv hx₀ z)

/-- The transfer of the identity of `X` is the image of the extension of `1 ∈ ω₀ᴴ`. -/
theorem orbitTransferLie_one_eq_stemHom :
    (orbitTransferLie hL hθ (one (continuous H) (resFix H hx₀)) :
      StableClassesOver (continuous G) hx₀ hx₀) =
        stemHom (continuous G) hx₀ (stemInductionOver hL hθ 1) := by
  rw [← orbitTransferLie_stemHom]
  exact congrArg (orbitTransferLie hL hθ) (map_one (stemHom (continuous H) (resFix H hx₀))).symm

end Data

/-! ### The orbit in the Burnside ring -/

section Burnside

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {H : SubgroupSpace G}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  [ChartedSpace M G] [LieGroup I ∞ G] {hH : IsClosed (H.toSubgroup : Set G)} {L : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [DistribMulAction H.toSubgroup L] [SMulCommClass H.toSubgroup ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H.toSubgroup}
  (hL : ∀ (h : H.toSubgroup) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H.toSubgroup) l, θ (h • l) = h • θ l)
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- **The transfer of the identity of `X` is the multiplication by `[G/H]`**: for a closed subgroup
`H` of a compact Lie group `G` and a pointed `G`-space `X` the transfer
`ω₀ᴴ(X; X) → ω₀ᴳ(X; X)` of the orbit `G/H` sends the identity to the image of the element
`[G/H] ∈ A(G)`. -/
theorem orbitTransferLie_one :
    (orbitTransferLie hL hθ (one (continuous H.toSubgroup) (resFix H.toSubgroup hx₀)) :
      StableClassesOver (continuous G) hx₀ hx₀) = burnsideClassHom hx₀ (orbit H) := by
  rw [orbitTransferLie_one_eq_stemHom, burnsideClassHom_apply, ← ind_one,
    ← stemInductionOver_burnsideStemEquivLie hL hθ,
    map_one (burnsideStemEquivLie H.toSubgroup)]

end Burnside

end StableClassesOver

end TopComb
