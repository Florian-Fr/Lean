module

public import TopComb.EquivariantHomotopy.StableSplittingLie.FixedPoints
public import TopComb.EquivariantHomotopy.StableSplittingLie.InducedFixedPoints
public import TopComb.TransformationGroups.SmoothBundles.TangentBundle

/-!
# Maps from stable groups of `WH` to stable groups of a compact Lie group `G`

Let `H` be a closed subgroup of the compact Lie group `G`, `N = NH` its normalizer, `W = N/H`, and
let `L` be the tangent representation of `G/N` with an invariant norm. Let `Q` be a pointed
`W`-space, `Y` a pointed `G`-space and `c : Q → Y` a pointed `N`-map. The composite

`ω₀ᵂ(T'; Q) → ω₀ᴺ(T; Q) → ω₀ᴺ(T; S^L ∧ Q) ≅ ω₀ᴳ(T; G₊ ∧_N Q) → ω₀ᴳ(T; Y)`

of inflation, the map induced by `S⁰ ⊂ S^L`, the Wirthmüller isomorphism (6.14) and the map induced
by `[g, q] ↦ g c(q)` is `TopComb.StableClassesOver.splittingLie hL hθ p c`; here `p : T → T'` is a
pointed `N`-map from a `G`-space to a `W`-space, in the applications the identity of a sphere with
trivial action. The maps `ζ_H` of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 153,
are of this form.

* `TopComb.StableClassesOver.mapHom_splittingLie` and
  `TopComb.StableClassesOver.splittingLie_mapHom`: naturality in `Y` and in `Q`.
* `TopComb.StableClassesOver.fixedPoints_splittingLie`: if `W` acts freely on `Q` outside the base
  point, then the passage to the `H`-fixed points maps `ζ z` to the image of `z` under the map
  `Q → Y^H` given by `c`.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold

universe v

namespace TopComb

/-- The normalizer `N` of `H`, the quotient `N/H` and continuous representations: inflation. -/
theorem AdmissibleReps.continuous_le_comap_weylProj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) : AdmissibleReps.continuous (NormalizerQuotient H) ≤
      (AdmissibleReps.continuous (Subgroup.normalizer (H : Set G))).comap (weylProj H) :=
  AdmissibleReps.continuous_le_comap _ (isOpenQuotientMap_weylProj H).continuous

namespace StableClassesOver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G}

set_option hygiene false in
local notation "𝒩" => Subgroup.normalizer (H : Set G)

variable [CompactSpace (Subgroup.normalizer (H : Set G))]
  {hN : IsClosed (Subgroup.normalizer (H : Set G) : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction 𝒩 L] [SMulCommClass 𝒩 ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I 𝒩}
  {T T' Q Q' Y Y' : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T] {t₀ : T}
  {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T']
  {t₀' : T'} {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  [TopologicalSpace Q] [MulAction (NormalizerQuotient H) Q]
  [ContinuousSMul (NormalizerQuotient H) Q] {q₀ : Q}
  {hq₀ : ∀ w : NormalizerQuotient H, w • q₀ = q₀}
  [TopologicalSpace Q'] [MulAction (NormalizerQuotient H) Q']
  [ContinuousSMul (NormalizerQuotient H) Q'] {q₀' : Q'}
  {hq₀' : ∀ w : NormalizerQuotient H, w • q₀' = q₀'}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}
  [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

variable (hL : ∀ (n : 𝒩) (l : L), ‖n • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hN; ∀ (n : 𝒩) l, θ (n • l) = n • θ l)

attribute [local instance] continuousSMul_inflated_weylProj

variable (L) in
/-- The homomorphism `ω₀ᵂ(T'; Q) → ω₀ᴺ(T; S^L ∧ Q)`: inflation, followed by the homomorphism
induced by `p : T → T'` and by the inclusion `Q → S^L ∧ Q`, `q ↦ 0 ∧ q`. -/
def inflOrigin (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀')) :
    StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀ →+
      StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀)
        (suspBase L (Inflated.fix (φ := weylProj H) hq₀)) :=
  (mapHom p (originMap L (Inflated.fix (φ := weylProj H) hq₀))).comp
    (inflHom (weylProj H) (AdmissibleReps.continuous_le_comap_weylProj H))

/-- **The map** `ω₀ᵂ(T'; Q) → ω₀ᴺ(T; S^L ∧ Q) ≅ ω₀ᴳ(T; G₊ ∧_N Q) → ω₀ᴳ(T; Y)` of a pointed `N`-map
`c : Q → Y`, for the normalizer `N` of a closed subgroup `H` of the compact Lie group `G`,
`W = N/H`, and the tangent representation `L` of `G/N` (compare T. tom Dieck, *Transformation
Groups*, p. 153). -/
def splittingLie (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀) :
    StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀ →+
      StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀ :=
  (mapHom (.id G t₀) (PointedInduced.extend hy₀ c)).comp
    ((wirthmullerCompactLie (hy₀ := Inflated.fix (φ := weylProj H) hq₀) (hx₀ := ht₀) hL
      hθ).toAddMonoidHom.comp (inflOrigin (ht₀ := ht₀) L p))

/-- The splitting map is the composite of the three steps of its definition. -/
theorem splittingLie_apply (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    (splittingLie hL hθ p c z : StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) =
      mapHom (.id G t₀) (PointedInduced.extend hy₀ c) (wirthmullerCompactLie hL hθ
        (inflOrigin (ht₀ := ht₀) L p z : StableClassesOver (AdmissibleReps.continuous 𝒩)
          (resFix 𝒩 ht₀) (suspBase L (Inflated.fix (φ := weylProj H) hq₀))) :
            StableClassesOver (AdmissibleReps.continuous G) ht₀ PointedInduced.smul_base) := rfl

/-- Naturality of the maps in the `G`-space `Y`. -/
theorem mapHom_splittingLie (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (γ : PointedEquivariantMap G Y Y' y₀ y₀')
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    mapHom (.id G t₀) γ (splittingLie hL hθ p c z :
      StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) =
        (splittingLie hL hθ p ((γ.res 𝒩).comp c) z :
          StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀') := by
  rw [splittingLie_apply, splittingLie_apply, mapHom_mapHom]
  refine congrArg (fun β ↦ mapHom _ β _) (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  induction x using Collapse.induction with
  | hmk x =>
    induction x using TwistedProduct.ind with
    | hp g q =>
      refine (congrArg γ.1 (PointedInduced.extend_apply hy₀ c g q)).trans ?_
      exact (γ.1.map_smul g _).trans
        (PointedInduced.extend_apply hy₀' ((γ.res 𝒩).comp c) g q).symm
  | hpt => exact γ.2

/-- Naturality of the maps in the `W`-space `Q`. -/
theorem splittingLie_mapHom (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q') Y (Inflated.of (weylProj H) q₀') y₀)
    (β : PointedEquivariantMap (NormalizerQuotient H) Q Q' q₀ q₀')
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    (splittingLie hL hθ p c (mapHom (.id _ t₀') β z :
      StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀') :
        StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) =
      splittingLie hL hθ p (c.comp (β.infl (weylProj H))) z := by
  rw [splittingLie_apply, splittingLie_apply]
  have h1 : (inflOrigin (ht₀ := ht₀) L p (mapHom (.id _ t₀') β z :
      StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀') :
        StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀)
          (suspBase L (Inflated.fix (φ := weylProj H) hq₀'))) =
      mapHom ((PointedEquivariantMap.id G t₀).res 𝒩) (repSmashMap
        (Inflated.fix (φ := weylProj H) hq₀) (Inflated.fix (φ := weylProj H) hq₀') L
          (β.infl (weylProj H))) (inflOrigin (ht₀ := ht₀) L p z :
            StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀)
              (suspBase L (Inflated.fix (φ := weylProj H) hq₀))) := by
    refine (congrArg _ (inflHom_mapHom (weylProj H) _ _ β z)).trans ?_
    refine (mapHom_mapHom _ _ _ _ _).trans (Eq.trans ?_ (mapHom_mapHom _ _ _ _ _).symm)
    rfl
  rw [h1, wirthmullerCompactLie_mapHom, mapHom_mapHom]
  refine congrArg (fun β ↦ mapHom _ β _) (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  induction x using Collapse.induction with
  | hmk x =>
    induction x using TwistedProduct.ind with
    | hp g q =>
      have h2 : (InducedSpace.inducedMap (G := G) (β.infl (weylProj H))).1
          (PointedInduced.mk g q) = PointedInduced.mk g ((β.infl (weylProj H)).1 q) := by
        refine (PointedInduced.extend_apply _ _ g q).trans ?_
        change g • PointedInduced.mk (1 : G) ((β.infl (weylProj H)).1 q) = _
        rw [PointedInduced.smul_mk, mul_one]
      refine (congrArg (PointedInduced.extend hy₀ c).1 h2).trans ?_
      exact (PointedInduced.extend_apply hy₀ c g _).trans
        (PointedInduced.extend_apply hy₀ (c.comp (β.infl (weylProj H))) g q).symm
  | hpt => rfl

variable {Y₀ : Type*} [TopologicalSpace Y₀] [MulAction (NormalizerQuotient H) Y₀] {y₁ : Y₀}
  {hy₁ : ∀ w : NormalizerQuotient H, w • y₁ = y₁}

include hθ in
omit [IsTopologicalGroup G] [CompactSpace 𝒩] [FiniteDimensional ℝ L] [SMulCommClass 𝒩 ℝ L] in
/-- **`L^H = {0}`** for the tangent representation `L` of `G/N` at `eN`, `N` the normalizer of the
closed subgroup `H` (T. tom Dieck, *Transformation Groups*, Exercise 5 of II.7, p. 155). -/
theorem eq_zero_of_fixed_tangent (hH : IsClosed (H : Set G)) (l : L)
    (hl : ∀ n : 𝒩, (n : G) ∈ H → n • l = l) : l = 0 := by
  refine θ.injective ((eq_zero_of_fixed_cosetIsotropy_normalizer I hH hN (θ l)
    fun n hn ↦ ?_).trans (map_zero θ).symm)
  exact (hθ n l).symm.trans (congrArg θ (hl n hn))

/-- **The `H`-fixed points of the maps** `ζ : ω₀ᵂ(T'; Q) → ω₀ᴳ(T; Y)`: if `W` acts freely on `Q`
outside the base point, then the fixed point map sends `ζ z` to the image of `z` under the map
`c₀ : Q → Y^H` given by `c`. -/
theorem fixedPoints_splittingLie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G))
    {p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀')}
    {c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀}
    (hq : IsClosed ({q₀} : Set Q))
    (hfree : ∀ (w : NormalizerQuotient H) (q : Q), w • q = q → w = 1 ∨ q = q₀)
    (j : FixedModel (weylProj H) t₀' t₀) (hj : ∀ t, p.1 (j.toMap t) = Inflated.of (weylProj H) t)
    (i : FixedModel (weylProj H) y₁ y₀)
    {c₀ : PointedEquivariantMap (NormalizerQuotient H) Q Y₀ q₀ y₁}
    (hc : ∀ q, i.toMap (c₀.1 q) = c.1 (Inflated.of (weylProj H) q))
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    fixedPoints (ℬ := AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hy₁
        (weylProj_surjective H)
        (AdmissibleReps.hasFixedReps_continuous (isOpenQuotientMap_weylProj H)) j i
        (resHomSubgroup 𝒩 (splittingLie hL hθ p c z :
          StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀)) =
      mapHom (.id _ t₀') c₀ z := by
  have hq' := Inflated.fix (φ := weylProj H) hq₀
  obtain ⟨s, hs, -⟩ := exists_isTangentSection hL hθ
  have h1 := projectHom_wirthmullerCompactLie (hx₀ := ht₀) hL hθ hs
    (inflOrigin (ht₀ := ht₀) L p z : StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀)
      (suspBase L hq'))
  have h2 : mapHom (.id 𝒩 t₀) (negSmash hq' L) (inflOrigin (ht₀ := ht₀) L p z :
      StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀) (suspBase L hq')) =
        (inflOrigin (ht₀ := ht₀) L p z : StableClassesOver (AdmissibleReps.continuous 𝒩)
          (resFix 𝒩 ht₀) (suspBase L hq')) := by
    refine (mapHom_mapHom _ _ _ _ _).trans ?_
    rw [negSmash_comp_originMap]
    rfl
  rw [h2] at h1
  rw [splittingLie_apply]
  revert h1
  generalize (wirthmullerCompactLie hL hθ (inflOrigin (ht₀ := ht₀) L p z : StableClassesOver
    (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀) (suspBase L hq')) :
      StableClassesOver (AdmissibleReps.continuous G) ht₀ PointedInduced.smul_base) = x
  intro h1
  let m := inducedModelLie hG hH hq₀ hq hfree
  let o := originModel (L := L) hq₀ hq (eq_zero_of_fixed_tangent hθ hH)
  have hf := AdmissibleReps.hasFixedReps_continuous (isOpenQuotientMap_weylProj H)
  have ht : IsClosed ({t₀'} : Set T') := j.isClosed_base'
  have hr : resHomSubgroup 𝒩 (mapHom (.id G t₀) (PointedInduced.extend hy₀ c) x :
      StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) =
        mapHom (.id 𝒩 t₀) ((PointedInduced.extend hy₀ c).res 𝒩) (resHomSubgroup 𝒩 x) :=
    resHom_mapHom _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ _ x
  rw [hr]
  refine (fixedPoints_mapHom (h𝒜 := hf) (hφ := weylProj_surjective H) (ht₀' := ht₀')
    (hy₀' := hq₀) j m j i _ _ (.id _ t₀') c₀ (fun _ ↦ rfl) (fun q ↦ ?_) _).trans (congrArg _ ?_)
  · refine (hc q).trans (Eq.trans ?_ (PointedInduced.extend_apply hy₀ c 1 q).symm)
    exact (one_smul G _).symm
  · have h2 := fixedPoints_mapHom (h𝒜 := hf) (hφ := weylProj_surjective H) (ht₀' := ht₀')
      (hy₀' := hq₀) (ht₁' := ht₀') (hy₁' := hq₀) (ht₁ := resFix 𝒩 ht₀) (hy₁ := suspBase L hq')
      j m j o (.id 𝒩 t₀) (s.project hq') (.id _ t₀') (.id _ q₀)
      (fun _ ↦ rfl) (fun q ↦ by
        have h3 := s.project_mk hq' (l := 0) (by simp) 1 (Inflated.of (weylProj H) q)
        rw [s.map_zero, Subgroup.coe_one, one_mul, one_smul, ballExpand_zero] at h3
        exact h3.symm) (resHomSubgroup 𝒩 x)
    rw [mapHom_id] at h2
    refine h2.symm.trans ?_
    have h3 := fixedPoints_mapHom (h𝒜 := hf) (hφ := weylProj_surjective H) (ht₀' := ht₀')
      (hy₀' := hq₀) (ht₁' := ht₀') (hy₁' := hq₀) (ht₁ := resFix 𝒩 ht₀) (hy₁ := suspBase L hq')
      (FixedModel.infl (weylProj H) ht) (FixedModel.infl (weylProj H) hq) j o p
      (originMap L hq') (.id _ t₀') (.id _ q₀)
      (fun t ↦ (hj t).symm) (fun _ ↦ rfl)
      (inflHom (weylProj H) (AdmissibleReps.continuous_le_comap_weylProj H) z)
    rw [mapHom_id, fixedPoints_inflHom_self] at h3
    exact (congrArg _ h1).trans h3

end StableClassesOver

end TopComb
