module

public import TopComb.EquivariantHomotopy.StableSplitting.GeometricFixedPoints
public import TopComb.EquivariantHomotopy.StableTheory.Wirthmuller
public import TopComb.GCW.Weyl

/-!
# Maps from stable homotopy groups of the group `WH` to stable homotopy groups of `G`

Let `H` be a subgroup of the finite group `G`, `N = NH` its normalizer and `W = WH = NH/H`. Let `Q`
be a pointed `W`-space, `Y` a pointed `G`-space and `c : Q → Y` a pointed `N`-map. The composite

`ω₀ᵂ(T'; Q) → ω₀ᴺ(T; Q) ≅ ω₀ᴳ(T; G₊ ∧_N Q) → ω₀ᴳ(T; Y)`

of inflation, the map `w` of Wirthmüller and the map induced by `[g, q] ↦ g c(q)` is
`TopComb.StableClasses.splitting p c`; here `p : T → T'` is a pointed `N`-map from a `G`-space to a
`W`-space, in the applications the identity of a sphere with trivial action. The maps `ζ_H` of
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 153, are of this form.

If `W` acts freely on `Q` outside the base point, then the `H`-fixed points of `G₊ ∧_N Q` are the
points `[e, q]` (`TopComb.inducedModel`). This gives the formula
`(ζ z)^H = (c^H)_* z` for the fixed point map (`TopComb.StableClasses.fixedPoints_splitting`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G] (H : Subgroup G)

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- The projection `NH → WH = NH/H`. -/
def weylProj : 𝒩 →* NormalizerQuotient H := QuotientGroup.mk' (H.subgroupOf 𝒩)

theorem weylProj_surjective : Function.Surjective (weylProj H) := QuotientGroup.mk'_surjective _

variable {H} in
theorem weylProj_eq_one_iff {n : 𝒩} : weylProj H n = 1 ↔ (n : G) ∈ H :=
  (QuotientGroup.eq_one_iff n).trans Subgroup.mem_subgroupOf

section Model

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] {Q : Type*} [TopologicalSpace Q]
  [MulAction (NormalizerQuotient H) Q] [ContinuousConstSMul (NormalizerQuotient H) Q] {q₀ : Q}

/-- **The fixed points of `G₊ ∧_N Q`.** If `W = NH/H` acts freely on `Q` outside the base point,
then `q ↦ [e, q]` identifies `Q` with the set of the `H`-fixed points of `G₊ ∧_N Q`. -/
def inducedModel (hq₀ : ∀ w : NormalizerQuotient H, w • q₀ = q₀) (hq : IsClosed ({q₀} : Set Q))
    (hfree : ∀ (w : NormalizerQuotient H) (q : Q), w • q = q → w = 1 ∨ q = q₀) :
    FixedModel (weylProj H) q₀ (PointedInduced.base :
      PointedInduced (H := 𝒩) (Inflated.of (weylProj H) q₀)) where
  toMap := (inducedUnit (H := 𝒩) (Inflated.of (weylProj H) q₀)).1.toContinuousMap
  map_base := PointedInduced.mk_basepoint 1
  isClosedEmbedding := by
    let p := inducedProjection (G := G) (H := 𝒩) (Inflated.fix (φ := weylProj H) hq₀)
    let u := inducedUnit (G := G) (H := 𝒩) (Inflated.of (weylProj H) q₀)
    have hpu : ∀ q, p.1 (u.1 q) = q := inducedProjection_inducedUnit _
    have hr : range u.1 = ⋂ g : {g : G // g ∉ 𝒩},
        (fun z ↦ p.1 (g.1⁻¹ • z)) ⁻¹' {Inflated.of (weylProj H) q₀} := by
      ext z
      rw [mem_iInter]
      constructor
      · rintro ⟨q, rfl⟩ g
        exact inducedProjection_smul_inducedUnit _ (fun h ↦ g.2 (inv_mem_iff.1 h)) q
      · intro h
        induction z using Collapse.induction with
        | hmk z =>
          induction z using TwistedProduct.ind with
          | hp g q =>
            by_cases hg : g ∈ 𝒩
            · exact ⟨(⟨g, hg⟩ : 𝒩) • q, (PointedInduced.mk_mul_smul 1 ⟨g, hg⟩ q).symm.trans
                (congrArg (PointedInduced.mk · q) (one_mul g))⟩
            · have h1 : p.1 (g⁻¹ • PointedInduced.mk g q) = Inflated.of (weylProj H) q₀ := h ⟨g, hg⟩
              have h2 : (PointedInduced.mk 1 q : PointedInduced (H := 𝒩)
                  (Inflated.of (weylProj H) q₀)) = g⁻¹ • PointedInduced.mk g q :=
                (congrArg (PointedInduced.mk · q) (inv_mul_cancel g).symm).trans
                  (PointedInduced.smul_mk _ _ _).symm
              have h3 : q = Inflated.of (weylProj H) q₀ :=
                ((hpu q).symm.trans (congrArg p.1 h2)).trans h1
              exact ⟨Inflated.of (weylProj H) q₀, u.2.trans
                ((congrArg (PointedInduced.mk g) h3).trans (PointedInduced.mk_basepoint g)).symm⟩
        | hpt => exact ⟨Inflated.of (weylProj H) q₀, u.2⟩
    have hc : IsClosed (range u.1) := by
      rw [hr]
      exact isClosed_iInter fun g ↦ hq.preimage (p.1.continuous.comp (continuous_const_smul _))
    exact ⟨Function.LeftInverse.isEmbedding hpu p.1.continuous u.1.continuous, hc⟩
  map_smul k q := (inducedUnit (H := 𝒩) (Inflated.of (weylProj H) q₀)).1.map_smul k q
  exists_eq z hz := by
    induction z using Collapse.induction with
    | hmk z =>
      induction z using TwistedProduct.ind with
      | hp g q =>
        let p := inducedProjection (G := G) (H := 𝒩) (Inflated.fix (φ := weylProj H) hq₀)
        have h1 : ∀ h ∈ H, p.1 (PointedInduced.mk (g⁻¹ * h * g) q) = q := fun h hh ↦ by
          have h2 : (PointedInduced.mk (h * g) q : PointedInduced (H := 𝒩)
              (Inflated.of (weylProj H) q₀)) = PointedInduced.mk g q :=
            (PointedInduced.smul_mk h g q).symm.trans
              (hz ⟨h, Subgroup.le_normalizer hh⟩ (weylProj_eq_one_iff.2 hh))
          have h3 := congrArg (fun z ↦ p.1 (g⁻¹ • z)) h2
          refine (congrArg (fun x ↦ p.1 (PointedInduced.mk x q)) (mul_assoc g⁻¹ h g)).trans ?_
          refine (congrArg p.1 (PointedInduced.smul_mk g⁻¹ (h * g) q).symm).trans (h3.trans ?_)
          refine (congrArg p.1 (PointedInduced.smul_mk g⁻¹ g q)).trans ?_
          exact (congrArg (fun x ↦ p.1 (PointedInduced.mk x q)) (inv_mul_cancel g)).trans
            (inducedProjection_inducedUnit _ q)
        by_cases hq' : q = Inflated.of (weylProj H) q₀
        · exact ⟨q₀, (PointedInduced.mk_basepoint 1).trans
            ((congrArg (PointedInduced.mk g) hq').trans (PointedInduced.mk_basepoint g)).symm⟩
        · have h4 : ∀ h ∈ H, g⁻¹ * h * g⁻¹⁻¹ ∈ H := fun h hh ↦ by
            rw [inv_inv]
            by_cases h5 : g⁻¹ * h * g ∈ 𝒩
            · have h6 := (inducedProjection_mk_of_mem _ ⟨_, h5⟩ q).symm.trans (h1 h hh)
              exact weylProj_eq_one_iff.1 ((hfree _ _ h6).resolve_right hq')
            · exact absurd ((h1 h hh).symm.trans (inducedProjection_mk_of_notMem _ h5 q)) hq'
          have h7 : g ∈ 𝒩 := inv_mem_iff.1 (Subgroup.mem_normalizer_fintype h4)
          exact ⟨((⟨g, h7⟩ : 𝒩) • q : Inflated (weylProj H) Q), (PointedInduced.mk_mul_smul 1
            ⟨g, h7⟩ q).symm.trans (congrArg (PointedInduced.mk · q) (one_mul g))⟩
    | hpt => exact ⟨q₀, PointedInduced.mk_basepoint 1⟩
  isClosed_base := by
    let p := inducedProjection (G := G) (H := 𝒩) (Inflated.fix (φ := weylProj H) hq₀)
    have h : ({PointedInduced.base} : Set (PointedInduced (H := 𝒩) (Inflated.of (weylProj H) q₀))) =
        ⋂ g : G, (fun z ↦ p.1 (g • z)) ⁻¹' {Inflated.of (weylProj H) q₀} := by
      ext z
      rw [mem_iInter]
      constructor
      · rintro rfl g
        exact (congrArg p.1 (PointedInduced.smul_base g)).trans p.2
      · intro h
        induction z using Collapse.induction with
        | hmk z =>
          induction z using TwistedProduct.ind with
          | hp g q =>
            have h1 : q = Inflated.of (weylProj H) q₀ :=
              ((inducedProjection_inducedUnit _ q).symm.trans (congrArg p.1
                ((congrArg (PointedInduced.mk · q) (inv_mul_cancel g).symm).trans
                  (PointedInduced.smul_mk _ _ _).symm))).trans (h g⁻¹)
            exact (congrArg (PointedInduced.mk g) h1).trans (PointedInduced.mk_basepoint g)
        | hpt => rfl
    rw [h]
    exact isClosed_iInter fun g ↦ hq.preimage (p.1.continuous.comp (continuous_const_smul _))

end Model

/-! ### The maps -/

namespace StableClasses

variable {H} [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {T T' Q Q' Y Y' : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousConstSMul G T] {t₀ : T}
  {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T']
  {t₀' : T'} {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  [TopologicalSpace Q] [MulAction (NormalizerQuotient H) Q]
  [ContinuousConstSMul (NormalizerQuotient H) Q] {q₀ : Q}
  {hq₀ : ∀ w : NormalizerQuotient H, w • q₀ = q₀}
  [TopologicalSpace Q'] [MulAction (NormalizerQuotient H) Q']
  [ContinuousConstSMul (NormalizerQuotient H) Q'] {q₀' : Q'}
  {hq₀' : ∀ w : NormalizerQuotient H, w • q₀' = q₀'}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}
  [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-- **The map** `ω₀ᵂ(T'; Q) → ω₀ᴺ(T; Q) → ω₀ᴳ(T; G₊ ∧_N Q) → ω₀ᴳ(T; Y)` of a pointed `N`-map
`c : Q → Y`, for `N = NH` and `W = NH/H`: inflation, followed by the map `w` of T. tom Dieck,
*Transformation Groups*, (6.13), and the map induced by `[g, q] ↦ g c(q)`. -/
def splitting (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀) :
    StableClasses ht₀' hq₀ →+ StableClasses ht₀ hy₀ :=
  (mapHom (.id G t₀) (PointedInduced.extend hy₀ c)).comp
    ((wirthmullerEquiv (H := 𝒩) (hx₀ := ht₀)
      (hy₀ := Inflated.fix (φ := weylProj H) hq₀)).toAddMonoidHom.comp
        ((mapHom p (.id 𝒩 _)).comp (inflHom (weylProj H))))

theorem splitting_apply (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (z : StableClasses ht₀' hq₀) : (splitting p c z : StableClasses ht₀ hy₀) =
      StableClasses.map (.id G t₀) (PointedInduced.extend hy₀ c)
        (wirthmuller 𝒩 (hx₀ := ht₀) (StableClasses.map p (.id 𝒩 _) (infl (weylProj H) z) :
          StableClasses (resFix 𝒩 ht₀) (Inflated.fix (φ := weylProj H) hq₀))) :=
  congrArg (StableClasses.map _ _) (wirthmullerEquiv_apply _)

/-- Naturality of the maps in the `G`-space `Y`. -/
theorem map_splitting (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (γ : PointedEquivariantMap G Y Y' y₀ y₀') (z : StableClasses ht₀' hq₀) :
    StableClasses.map (.id G t₀) γ (splitting p c z : StableClasses ht₀ hy₀) =
      (splitting p ((γ.res 𝒩).comp c) z : StableClasses ht₀ hy₀') := by
  rw [splitting_apply, splitting_apply, map_map]
  refine congrArg (StableClasses.map _ · _) (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  induction x using Collapse.induction with
  | hmk x =>
    induction x using TwistedProduct.ind with
    | hp g q =>
      refine (congrArg γ.1 (PointedInduced.extend_apply hy₀ c g q)).trans ?_
      exact (γ.1.map_smul g _).trans
        (PointedInduced.extend_apply hy₀' ((γ.res 𝒩).comp c) g q).symm
  | hpt => exact γ.2

/-- Naturality of the maps in the `W`-space `Q`. -/
theorem splitting_map (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q') Y (Inflated.of (weylProj H) q₀') y₀)
    (β : PointedEquivariantMap (NormalizerQuotient H) Q Q' q₀ q₀') (z : StableClasses ht₀' hq₀) :
    (splitting p c (StableClasses.map (.id _ t₀') β z : StableClasses ht₀' hq₀') :
      StableClasses ht₀ hy₀) = splitting p (c.comp (β.infl (weylProj H))) z := by
  rw [splitting_apply, splitting_apply, infl_map]
  have h1 : (StableClasses.map p (.id 𝒩 _) (StableClasses.map
      (PointedEquivariantMap.infl (weylProj H) (.id _ t₀')) (β.infl (weylProj H))
        (infl (weylProj H) z) : StableClasses (Inflated.fix (φ := weylProj H) ht₀')
          (Inflated.fix (φ := weylProj H) hq₀')) :
      StableClasses (resFix 𝒩 ht₀) (Inflated.fix (φ := weylProj H) hq₀')) =
        StableClasses.map ((PointedEquivariantMap.id G t₀).res 𝒩) (β.infl (weylProj H))
          (StableClasses.map p (.id 𝒩 _) (infl (weylProj H) z) :
            StableClasses (resFix 𝒩 ht₀) (Inflated.fix (φ := weylProj H) hq₀)) := by
    rw [map_map, map_map]
    rfl
  rw [h1, wirthmuller_map, map_map]
  refine congrArg (StableClasses.map _ · _) (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  induction x using Collapse.induction with
  | hmk x =>
    induction x using TwistedProduct.ind with
    | hp g q =>
      refine (congrArg (PointedInduced.extend hy₀ c).1 (inducedMap_mk _ g q)).trans ?_
      exact (PointedInduced.extend_apply hy₀ c g _).trans
        (PointedInduced.extend_apply hy₀ (c.comp (β.infl (weylProj H))) g q).symm
  | hpt => rfl

variable {Y₀ : Type*} [TopologicalSpace Y₀] [MulAction (NormalizerQuotient H) Y₀] {y₁ : Y₀}
  {hy₁ : ∀ w : NormalizerQuotient H, w • y₁ = y₁}

/-- **The `H`-fixed points of the maps** `ω₀ᵂ(T'; Q) → ω₀ᴳ(T; Y)`: if `W` acts freely on `Q` outside
the base point, then the fixed point map sends the image of `z` to the image of `z` under the map
`c₀ : Q → Y^H` given by `c`. -/
theorem fixedPoints_splitting {p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀')}
    {c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀}
    (hq : IsClosed ({q₀} : Set Q))
    (hfree : ∀ (w : NormalizerQuotient H) (q : Q), w • q = q → w = 1 ∨ q = q₀)
    (j : FixedModel (weylProj H) t₀' t₀) (hj : ∀ t, p.1 (j.toMap t) = Inflated.of (weylProj H) t)
    (i : FixedModel (weylProj H) y₁ y₀)
    {c₀ : PointedEquivariantMap (NormalizerQuotient H) Q Y₀ q₀ y₁}
    (hc : ∀ q, i.toMap (c₀.1 q) = c.1 (Inflated.of (weylProj H) q)) (z : StableClasses ht₀' hq₀) :
    fixedPoints ht₀' hy₁ (weylProj_surjective H) j i
        (res 𝒩 (splitting p c z : StableClasses ht₀ hy₀)) =
      StableClasses.map (.id _ t₀') c₀ z := by
  rw [splitting_apply, res_map]
  have h1 := projectedEquiv_wirthmuller (H := 𝒩) (hx₀ := ht₀)
    (hy₀ := Inflated.fix (φ := weylProj H) hq₀)
    (StableClasses.map p (.id 𝒩 _) (infl (weylProj H) z))
  revert h1
  generalize wirthmuller 𝒩 (hx₀ := ht₀) (StableClasses.map p (.id 𝒩 _) (infl (weylProj H) z) :
    StableClasses (resFix 𝒩 ht₀) (Inflated.fix (φ := weylProj H) hq₀)) = x
  intro h1
  let m := inducedModel H hq₀ hq hfree
  have ht : IsClosed ({t₀'} : Set T') := j.isClosed_base'
  refine (fixedPoints_map (ht₀' := ht₀') (hy₀' := hq₀) (weylProj_surjective H) j m j i _ _
    (.id _ t₀') c₀ (fun _ ↦ rfl) (fun q ↦ ?_) _).trans (congrArg _ ?_)
  · refine (hc q).trans (Eq.trans ?_ (PointedInduced.extend_apply hy₀ c 1 q).symm)
    exact (one_smul G _).symm
  · have h2 := fixedPoints_map (ht₀' := ht₀') (hy₀' := hq₀) (ht₁' := ht₀') (hy₁' := hq₀)
      (ht₁ := resFix 𝒩 ht₀) (hy₁ := Inflated.fix (φ := weylProj H) hq₀)
      (weylProj_surjective H) j m j (FixedModel.infl (weylProj H) hq) (.id 𝒩 t₀)
      (inducedProjection (G := G) (Inflated.fix (φ := weylProj H) hq₀)) (.id _ t₀') (.id _ q₀)
      (fun _ ↦ rfl) (fun q ↦ (inducedProjection_inducedUnit
        (Inflated.fix (φ := weylProj H) hq₀) (Inflated.of (weylProj H) q)).symm) (res 𝒩 x)
    rw [map_id] at h2
    refine h2.symm.trans ?_
    have h3 := fixedPoints_map (ht₀' := ht₀') (hy₀' := hq₀) (ht₁' := ht₀') (hy₁' := hq₀)
      (ht₁ := resFix 𝒩 ht₀) (hy₁ := Inflated.fix (φ := weylProj H) hq₀)
      (weylProj_surjective H) (FixedModel.infl (weylProj H) ht) (FixedModel.infl (weylProj H) hq) j
      (FixedModel.infl (weylProj H) hq) p (.id 𝒩 _) (.id _ t₀') (.id _ q₀)
      (fun t ↦ (hj t).symm) (fun _ ↦ rfl) (infl (weylProj H) z)
    rw [map_id, fixedPoints_infl] at h3
    refine Eq.trans (congrArg _ ?_) h3
    exact (projectedEquiv_apply x).symm.trans h1

end StableClasses

end TopComb
