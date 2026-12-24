module

public import TomDieck.ChapterIV.Section2LieGroups
public import TomDieck.ChapterIV.Section2StableLie
public import TomDieck.ChapterIV.Section2StemMaps
public import TopComb.EquivariantHomotopy.WirthmullerLie.StemInductionLie

/-!
# Chapter IV, Section 2: the extension homomorphism `ω₀ᴴ → ω₀ᴳ` for compact Lie groups

T. tom Dieck, *Transformation Groups*, IV §2, p. 244: for a closed subgroup `H` of a compact Lie
group `G` the extension homomorphism `ẽ : ω₀ᴴ → ω₀ᴳ` is the composite of the isomorphism
`ω₀ᴴ ≅ ω₀ᴳ(G/H⁺; S⁰)` of II.(6.9) with the homomorphism which is induced by the transfer map
`S^V ∧ (S^U ∧ S⁰) → S^V ∧ (S^U ∧ G/H⁺)` of the orbit `G/H`. Display (2.15) states `I_G e = ẽ I_H`
for the homomorphism `e : A(H) → A(G)` of Proposition (2.14).

* `ω₀ᴳ`, `A(G)` and `I_G` are as in `TomDieck.ChapterIV.Section2StableLie`. The homomorphism `e` is
  `TopComb.LieBurnsideRing.ind H`, see `TomDieck.proposition_IV_2_14_lie`.
* The space `G/H⁺` is written `G₊ ∧_H S⁰`, and the isomorphism of II.(6.9) is
  `TomDieck.display_II_6_9_lie`. The transfer map `TopComb.OrbitTube.orbitTransferMap` is defined
  with a tubular neighbourhood of an orbit `G/H` in the representation `V`, as in
  `TomDieck.ChapterII.Section6WirthmullerLie`.

The case of a finite group is `TomDieck.display_IV_2_15`.
-/

@[expose] public section

noncomputable section

open Topology TauCeti TopComb TopComb.StableClassesOver TopComb.LieBurnsideRing Module Manifold

open scoped ContDiff

namespace TomDieck

/-- **The transfer map of the orbit `G/H`**, II p. 148 and IV p. 244, on the points: it sends
`g(v + w) ∧ (g u ∧ g x)`, for `u ∈ S^U` and `x ∈ X`, to
`g(w / (1 - ‖w‖)) ∧ (g u ∧ [g, x])` if `‖w‖ < 1`, and it sends `a ∧ z` to the base point if `a` does
not belong to the tube. -/
theorem transferMap_IV_2_15_lie {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {H : Subgroup G} [CompactSpace H] {L : Type*}
    [NormedAddCommGroup L] [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {s : LocalSection H L} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction G V] [ContinuousSMul G V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DistribMulAction H W] [SMulCommClass H ℝ W] (T : OrbitTube s V W)
    (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [DistribMulAction G U] [ContinuousSMul G U] {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) :
    (∀ (g : G) {w : W}, ‖w‖ < 1 → ∀ (u : OnePoint U) (x : X), (T.orbitTransferMap hx₀ U).1
      (Smash.mk ((g • (T.point + T.sum (0, w)) : V) : OnePoint V) (Smash.mk (g • u) (g • x))) =
        Smash.mk ((g • T.sum (0, (1 - ‖w‖)⁻¹ • w) : V) : OnePoint V)
          (Smash.mk (g • u) (PointedInduced.mk g x))) ∧
    ∀ {a : OnePoint V}, (∀ (g : G) (w : W), ‖w‖ < 1 →
      a ≠ ((g • (T.point + T.sum (0, w)) : V) : OnePoint V)) → ∀ z : RepSuspension G U hx₀,
        (T.orbitTransferMap hx₀ U).1 (Smash.mk a z) = Smash.base := by
  refine ⟨fun g w hw u x ↦ ?_, fun ha z ↦ T.orbitTransferMap_of_forall_ne hx₀ ha z⟩
  refine (T.orbitTransferMap_mk hx₀ g hw.le _ _).trans ?_
  rw [ballExpand_of_lt hw, inv_smul_smul]
  rfl

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [I.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [ChartedSpace M G] [LieGroup I ∞ G]

/-- **The definition of the extension homomorphism**, p. 244: a map `e : ω₀ᴴ → ω₀ᴳ` has this
property if for each tubular neighbourhood of an orbit `G/H` in a representation `V` of `G`, with
respect to the tangent representation `L` of `G/H`, and for each `G`-map
`F : S^U ∧ G/H⁺ → S^U ∧ S⁰` the following holds. If `z ∈ ω₀ᴴ` corresponds to the class of `F` under
the isomorphism `ω₀ᴳ(G/H⁺; S⁰) ≅ ω₀ᴴ` of II.(6.9), then `e z` is the class of the composite of the
transfer map `S^V ∧ (S^U ∧ S⁰) → S^V ∧ (S^U ∧ G/H⁺)` with `id ∧ F`. -/
def IsExtension_IV_2_15_lie (H : SubgroupSpace G)
    (e : StableStemOver (AdmissibleReps.continuous H.toSubgroup) →
      StableStemOver (AdmissibleReps.continuous G)) : Prop :=
  ∀ (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [DistribMulAction H.toSubgroup L] [SMulCommClass H.toSubgroup ℝ L]
    (θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H.toSubgroup),
    (letI := cosetIsotropyAction I H.isClosed_toSubgroup
      ∀ (h : H.toSubgroup) l, θ (h • l) = h • θ l) →
    ∀ s : LocalSection H.toSubgroup L, IsTangentSection I H.isClosed_toSubgroup θ s →
    ∀ (V : ComplexRep G) (hV : V ∈ AdmissibleReps.continuous G) [ContinuousSMul G V] (W : Type)
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      [DistribMulAction H.toSubgroup W] [SMulCommClass H.toSubgroup ℝ W] (T : OrbitTube s V W)
      (U : ComplexRep G) (hU : U ∈ AdmissibleReps.continuous G) [ContinuousSMul G U]
      (F : PointedEquivariantMap G (RepSuspension G U (PointedInduced.smul_base (H := H.toSubgroup)
        (x₀ := (OnePoint.infty : SphereZero G)))) (RepSuspension G U (smul_infty_sphereZero G))
          Smash.base Smash.base),
      e ((subgroupStemEquivOver H.toSubgroup _).symm
        (inducedEquivOfIsClosed H.isClosed_toSubgroup (stableClassOver hU (.mk F)))) =
          stableClassOver (V := V.prod U) (AdmissibleReps.prod_mem hV hU) (assocClasses
            (.mk ((repSmashMap (suspBase U PointedInduced.smul_base)
              (suspBase U (smul_infty_sphereZero G)) V F).comp
                (T.orbitTransferMap (smul_infty_sphereZero G) U))))

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **IV.(2.15)** (p. 244) for a closed subgroup `H` of a compact Lie group `G`. There is exactly
one map `ẽ : ω₀ᴴ → ω₀ᴳ` which is defined by the isomorphism of II.(6.9) and the transfer maps of the
orbit `G/H`, see `IsExtension_IV_2_15_lie`; it does not depend on the choice of the representations,
of the tubular neighbourhood and of the smooth structure `I`. It is a homomorphism of groups, it
satisfies `I_G(e(x)) = ẽ(I_H(x))` for `x ∈ A(H)`, and `d_K(ẽ z) = ∑ d_{g⁻¹Kg}(z)` for each closed
subgroup `K` with finite `NK/K`, the sum over the finite set of the cosets `gH` in `(G/H)^K`. -/
theorem display_IV_2_15_lie (H : SubgroupSpace G) :
    IsExtension_IV_2_15_lie I H (stemInductionLie H) ∧
    (∀ x : LieBurnsideRing H.toSubgroup, burnsideStemEquivLie G (ind H x) =
      stemInductionLie H (burnsideStemEquivLie H.toSubgroup x)) ∧
    (∀ K : SubgroupSpace G, Finite (NormalizerQuotient K.toSubgroup) →
      ∀ z : StableStemOver (AdmissibleReps.continuous H.toSubgroup),
        stemDegreeOver (AdmissibleReps.continuous G) K.toSubgroup (stemInductionLie H z) =
          ∑ᶠ q : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
            stemDegreeOver (AdmissibleReps.continuous H.toSubgroup)
              (H.restrict ((q : G ⧸ H.toSubgroup).out⁻¹ • K)).toSubgroup z) ∧
    ∀ e' : StableStemOver (AdmissibleReps.continuous H.toSubgroup) →
      StableStemOver (AdmissibleReps.continuous G),
        IsExtension_IV_2_15_lie I H e' → e' = stemInductionLie H := by
  have h1 : IsExtension_IV_2_15_lie I H (stemInductionLie H) := by
    intro L _ _ _ _ _ θ hθ s hs V hV _ W _ _ _ _ _ T U hU _ F
    rw [← stemInductionLie_eq (I := I) s.norm_smul hθ]
    exact stemInductionOver_inducedEquivOfIsClosed s.norm_smul hθ hs hV T hU F
  refine ⟨h1, fun x ↦ (stemInductionLie_burnsideStemEquivLie x).symm,
    fun K hK z ↦ stemDegreeOver_stemInductionLie K hK z, fun e' h ↦ funext fun z ↦ ?_⟩
  obtain ⟨L, _, _, _, _, _, θ, hL, hθ⟩ := exists_tangent_representation I H.isClosed_toSubgroup
  obtain ⟨s, hs, ⟨V, hV, W, T⟩⟩ := exists_isTangentSection hL hθ
  have := T.smulCommClass
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  obtain ⟨y, rfl⟩ := (subgroupStemEquivOver H.toSubgroup _).symm.surjective z
  obtain ⟨w, rfl⟩ := (inducedEquivOfIsClosed (H := H.toSubgroup)
    (hx₀ := resFix H.toSubgroup (smul_infty_sphereZero G)) (hy₀ := smul_infty_sphereZero G)
      H.isClosed_toSubgroup).surjective y
  induction w using stableClassOver_induction with | _ U hU c
  have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 hU
  induction c using Quotient.inductionOn with
  | h F => exact (h L θ hθ s hs V hV W T U hU F).trans (h1 L θ hθ s hs V hV W T U hU F).symm

/-- **The extension homomorphism on representatives**, p. 244: let `f : S^U → S^U` be a pointed
`H`-map, where `U` is a representation of `G`. Then `ẽ[f]` is the class of the pointed `G`-map
`Φ : S^{V ⊕ U} → S^{V ⊕ U}` with `Φ(g(v + w), u) = (g(w / (1 - ‖w‖)), g f(g⁻¹ u))` for `‖w‖ < 1`,
which is `∞` outside of the tube. -/
theorem representative_IV_2_15_lie {H : SubgroupSpace G} {L : Type} [NormedAddCommGroup L]
    [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H.toSubgroup L]
    [SMulCommClass H.toSubgroup ℝ L] {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H.toSubgroup}
    (hθ : letI := cosetIsotropyAction I H.isClosed_toSubgroup
      ∀ (h : H.toSubgroup) l, θ (h • l) = h • θ l) {s : LocalSection H.toSubgroup L}
    (hs : IsTangentSection I H.isClosed_toSubgroup θ s) {V : ComplexRep G}
    (hV : V ∈ AdmissibleReps.continuous G) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DistribMulAction H.toSubgroup W] [SMulCommClass H.toSubgroup ℝ W]
    (T : OrbitTube s V W) {U : ComplexRep G} (hU : U ∈ AdmissibleReps.continuous G)
    (f : SphereSelfMap H.toSubgroup U) :
    ∃ Φ : SphereSelfMap G (V × U),
      stemInductionLie H (stemClassOver (V := U.res H.toSubgroup.subtype)
        (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H.toSubgroup hU)) f) =
          stemClassOver (V := V.prod U) (AdmissibleReps.prod_mem hV hU) Φ ∧
      (∀ (g : G) {w : W}, ‖w‖ < 1 → ∀ u : U,
        Φ.1 (((g • (T.point + T.sum (0, w)), u) : V × U) : OnePoint (V × U)) =
          sphereAdd (LinearEquiv.refl ℝ (V × U)) (((g • T.sum (0, (1 - ‖w‖)⁻¹ • w) : V) :
            OnePoint V), g • f.1 ((g⁻¹ • u : U) : OnePoint U))) ∧
      ∀ x : V, (∀ (g : G) (w : W), ‖w‖ < 1 → x ≠ g • (T.point + T.sum (0, w))) → ∀ u : U,
        Φ.1 (((x, u) : V × U) : OnePoint (V × U)) = OnePoint.infty := by
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 hU
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ U := FiniteDimensional.complexToReal U
  refine ⟨T.inducedSphereMap f, ?_, fun g w hw u ↦ ?_, fun x hx u ↦ ?_⟩
  · rw [← stemInductionLie_eq (I := I) s.norm_smul hθ]
    exact stemInductionOver_stemClassOver s.norm_smul hθ hs hV T hU f
  · refine (T.inducedSphereMap_mk f g hw.le u).trans ?_
    rw [ballExpand_of_lt hw]
    rfl
  · exact T.inducedSphereMap_of_forall_ne f
      (fun g w hw h ↦ hx g w hw (OnePoint.coe_injective h)) u

omit I [ChartedSpace M G] in
/-- **The extension homomorphism and the index**, p. 244: `ẽ(I(X)) = I(G ×_H X)` for each compact
`H`-ENR `X`, and `d_K(ẽ(I(X))) = χ((G ×_H X)^K)` for each closed subgroup `K` of `G`. -/
theorem index_IV_2_15_lie {H : SubgroupSpace G} (X : CompactGENR H.toSubgroup) :
    stemInductionLie H (stemIndexLie X.isGENR) = stemIndexLie (X.ind H).isGENR ∧
    ∀ K : Subgroup G, stemDegreeOver (AdmissibleReps.continuous G) K
      (stemInductionLie H (stemIndexLie X.isGENR)) = fixedEulerChar K (X.ind H) :=
  ⟨stemInductionLie_stemIndexLie X, fun K ↦ by
    rw [stemInductionLie_stemIndexLie, stemDegreeOver_stemIndexLie]⟩

/-- **Subgroups with infinite `NH/H`**, p. 244: in this case `e = 0` by (2.14), and hence
`ẽ = 0`. -/
theorem vanishing_IV_2_15_lie {H : SubgroupSpace G}
    (hH : Infinite (NormalizerQuotient H.toSubgroup)) : stemInductionLie H = 0 :=
  stemInductionLie_eq_zero hH

/-- **The case of a finite group**: for a finite group `G` with the discrete topology, `ẽ` is the
extension homomorphism `TopComb.stemInduction H` of `TomDieck.display_IV_2_15`. -/
theorem finite_IV_2_15_lie [Finite G] [DiscreteTopology G] (H : SubgroupSpace G)
    (z : StableStemOver (AdmissibleReps.continuous H.toSubgroup)) :
    StableStemOver.discreteRingEquiv (stemInductionLie H z) =
      stemInduction H.toSubgroup (StableStemOver.discreteRingEquiv z) :=
  discreteRingEquiv_stemInductionLie z

end Extension

end TomDieck
