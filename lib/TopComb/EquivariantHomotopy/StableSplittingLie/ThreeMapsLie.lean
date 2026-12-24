module

public import TopComb.EquivariantHomotopy.StableSplitting.ThreeMaps
public import TopComb.EquivariantHomotopy.StableSplittingLie.GradedWirthmullerLie
public import TopComb.EquivariantHomotopy.StableSplittingLie.WeylSplittingLie

/-!
# The splitting map of a compact Lie group as a composite of three maps

Let `H` be a closed subgroup of the compact Lie group `G`, `N = NH`, `W = NH/H`, let `EW` be a
`W`-space, `X` a pointed `G`-space and `L` the tangent representation of `G/N`. On p. 153 of T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, the map `ζ_H` is the composite

`ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴺ(S^L ∧ EW⁺ ∧ X) → ω_nᴳ((G ×_N EW)⁺ ∧ X) → ω_nᴳ(X)`

of the map given by the inclusion `X^H ⊆ X` and by `EW⁺ → S^L ∧ EW⁺`, `z ↦ (0, z)`
(`TopComb.weylInclusionLie`), the isomorphism (6.14) (`TopComb.weylTransferLie`) and the map induced
by the projection `(G ×_N EW)⁺ ∧ X → X` (`TopComb.weylProjectionLie`). The theorem
`TopComb.weylSplittingLie_eq_comp` identifies `TopComb.weylSplittingLie` with this composite.

The isomorphism (6.14) has values in `ω_nᴳ(G₊ ∧_N (EW⁺ ∧ X))`; the homeomorphism of
`G₊ ∧_K (E⁺ ∧ X)` and `(G ×_K E)⁺ ∧ X` for a subgroup `K` of a compact group is
`TopComb.InducedSpace.toHalfSmash`, with inverse `TopComb.InducedSpace.ofHalfSmash`.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold

namespace TopComb

universe u v

/-! ### The space `G₊ ∧_K (E⁺ ∧ X)` -/

namespace InducedSpace

section HalfSmash

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)
  (E : Type*) [TopologicalSpace E] [MulAction K E] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- The pointed `K`-map `E⁺ ∧ X → (G ×_K E)⁺ ∧ X`, `e ∧ x ↦ [1, e] ∧ x`. -/
def halfSmashUnit : PointedEquivariantMap K (HalfSmash E (resFix K hx₀))
    (HalfSmash (TwistedProduct K E) hx₀) Smash.base Smash.base :=
  ⟨⟨smashFun (resFix K hx₀) hx₀ ⟨Sum.map (fun e ↦ TwistedProduct.mk (1 : G) e) id,
      TwistedProduct.continuous_mk_one.sumMap continuous_id⟩ (.id X) rfl rfl, fun k z ↦ by
    induction z using Smash.mk_induction with
    | h e x =>
      rcases e with e | ⟨⟩
      · exact congrArg (fun e : TwistedProduct K E ↦
          (Smash.mk (Sum.inl e) ((k : G) • x) : HalfSmash (TwistedProduct K E) hx₀))
            (TwistedProduct.mk_one_smul k e)
      · rfl⟩, rfl⟩

/-- The map `(z, x) ↦ [g, e ∧ g⁻¹x]`, `z = [g, e]`. -/
def ofHalfSmashAux (z : AddBasepoint (TwistedProduct K E)) (x : X) :
    PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀)) :=
  z.elim (TwistedProduct.lift (fun g e ↦ PointedInduced.mk g (Smash.mk (Sum.inl e) (g⁻¹ • x)))
    (halfSmashInducedAux_wd K E hx₀ x)) fun _ ↦ PointedInduced.base

omit [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace X] [IsTopologicalGroup G] in
/-- The value at `[g, e]` and `x`. -/
theorem ofHalfSmashAux_mk (g : G) (e : E) (x : X) :
    ofHalfSmashAux K E hx₀ (Sum.inl (TwistedProduct.mk g e)) x =
      PointedInduced.mk g (Smash.mk (Sum.inl e) (g⁻¹ • x)) :=
  TwistedProduct.lift_mk (H := K) (A := E)
    (fun g e ↦ (PointedInduced.mk g (Smash.mk (Sum.inl e) (g⁻¹ • x)) :
      PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀))))
        (halfSmashInducedAux_wd K E hx₀ x) g e

variable [ContinuousSMul G X] [ContinuousConstSMul K E]

/-- The map `(G ×_K E)⁺ ∧ X → G₊ ∧_K (E⁺ ∧ X)`, `[g, e] ∧ x ↦ [g, e ∧ g⁻¹x]`. -/
def ofHalfSmash : PointedEquivariantMap G (HalfSmash (TwistedProduct K E) hx₀)
    (PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀))) Smash.base
      PointedInduced.base :=
  Smash.desc AddBasepoint.smul_base hx₀ PointedInduced.smul_base (ofHalfSmashAux K E hx₀)
    (by
      refine (Homeomorph.sumProdDistrib (X := TwistedProduct K E) (Y := Unit)
        (Z := X)).symm.isQuotientMap.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, continuous_const⟩)
      have h1 : Continuous fun p : X × (G × E) ↦ (Smash.mk (Sum.inl p.2.2) (p.2.1⁻¹ • p.1) :
          HalfSmash E (resFix K hx₀)) :=
        Collapse.continuous_mk.comp ((continuous_inl.comp (by fun_prop)).prodMk (by fun_prop))
      have h : Continuous fun p : X × (G × E) ↦ (PointedInduced.mk p.2.1 (Smash.mk (Sum.inl p.2.2)
          (p.2.1⁻¹ • p.1)) : PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀))) :=
        continuous_induced_mk₂.comp ((continuous_fst.comp continuous_snd).prodMk h1)
      have h' : Continuous fun p : X × TwistedProduct K E ↦
          ofHalfSmashAux K E hx₀ (Sum.inl p.2) p.1 :=
        TwistedProduct.continuous_prod_iff.2 (h.congr fun p ↦
          (ofHalfSmashAux_mk K E hx₀ p.2.1 p.2.2 p.1).symm)
      exact h'.comp continuous_swap)
    (fun g z x ↦ by
      rcases z with z | ⟨⟩
      · induction z using TwistedProduct.ind with
        | hp g' e =>
          refine (congrArg (fun z : TwistedProduct K E ↦ ofHalfSmashAux K E hx₀ (Sum.inl z)
            (g • x)) (TwistedProduct.smul_mk g g' e)).trans ?_
          rw [ofHalfSmashAux_mk, ofHalfSmashAux_mk, PointedInduced.smul_mk, mul_inv_rev,
            mul_smul, inv_smul_smul]
      · exact (PointedInduced.smul_base g).symm)
    (fun _ ↦ rfl) fun z ↦ by
      rcases z with z | ⟨⟩
      · induction z using TwistedProduct.ind with
        | hp g e =>
          rw [ofHalfSmashAux_mk, hx₀, Smash.mk_right]
          exact PointedInduced.mk_basepoint g
      · rfl

/-- The map sends `[g, e] ∧ x` to `[g, e ∧ g⁻¹x]`. -/
theorem ofHalfSmash_mk (g : G) (e : E) (x : X) :
    (ofHalfSmash K E hx₀).1 (Smash.mk (Sum.inl (TwistedProduct.mk g e)) x) =
      PointedInduced.mk g (Smash.mk (Sum.inl e) (g⁻¹ • x)) :=
  ofHalfSmashAux_mk K E hx₀ g e x

variable [CompactSpace G]

/-- The map `G₊ ∧_K (E⁺ ∧ X) → (G ×_K E)⁺ ∧ X`, `[g, e ∧ x] ↦ [g, e] ∧ gx`, for a compact
group `G`. -/
def toHalfSmash : PointedEquivariantMap G
    (PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀)))
      (HalfSmash (TwistedProduct K E) hx₀) PointedInduced.base Smash.base :=
  have := HalfSmash.continuousSMul_of_compactGroup hx₀ (TwistedProduct K E)
  PointedInduced.extend (HalfSmash.fix _ hx₀) (halfSmashUnit K E hx₀)

/-- The map sends `[g, e ∧ x]` to `[g, e] ∧ gx`. -/
theorem toHalfSmash_mk (g : G) (e : E) (x : X) :
    (toHalfSmash K E hx₀).1 (PointedInduced.mk g (Smash.mk (Sum.inl e) x)) =
      Smash.mk (Sum.inl (TwistedProduct.mk g e)) (g • x) := by
  have := HalfSmash.continuousSMul_of_compactGroup hx₀ (TwistedProduct K E)
  refine (PointedInduced.extend_apply (HalfSmash.fix _ hx₀) (halfSmashUnit K E hx₀) g _).trans ?_
  exact congrArg (fun e : TwistedProduct K E ↦
    (Smash.mk (Sum.inl e) (g • x) : HalfSmash (TwistedProduct K E) hx₀))
      ((TwistedProduct.smul_mk g 1 e).trans (by rw [mul_one]))

/-- The two maps are inverse to each other, on `G₊ ∧_K (E⁺ ∧ X)`. -/
theorem ofHalfSmash_toHalfSmash
    (z : PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀))) :
    (ofHalfSmash K E hx₀).1 ((toHalfSmash K E hx₀).1 z) = z := by
  have hb : (ofHalfSmash K E hx₀).1 ((toHalfSmash K E hx₀).1 PointedInduced.base) =
      PointedInduced.base :=
    (congrArg (ofHalfSmash K E hx₀).1 (toHalfSmash K E hx₀).2).trans (ofHalfSmash K E hx₀).2
  induction z using Collapse.induction with
  | hmk z =>
    induction z using TwistedProduct.ind with
    | hp g z =>
      induction z using Smash.mk_induction with
      | h e x =>
        rcases e with e | ⟨⟩
        · refine (congrArg (ofHalfSmash K E hx₀).1 (toHalfSmash_mk K E hx₀ g e x)).trans
            ((ofHalfSmash_mk K E hx₀ g e (g • x)).trans ?_)
          rw [inv_smul_smul]
        · have h1 : PointedInduced.mk g (Smash.mk (Sum.inr ()) x : HalfSmash E (resFix K hx₀)) =
              (PointedInduced.base : PointedInduced (H := K)
                (Smash.base : HalfSmash E (resFix K hx₀))) :=
            (congrArg (PointedInduced.mk g) (Smash.mk_left x)).trans
              (PointedInduced.mk_basepoint g)
          exact (congrArg (fun z ↦ (ofHalfSmash K E hx₀).1
            ((toHalfSmash K E hx₀).1 z)) h1).trans (hb.trans h1.symm)
  | hpt => exact hb

/-- The two maps are inverse to each other, on `(G ×_K E)⁺ ∧ X`. -/
theorem toHalfSmash_ofHalfSmash (z : HalfSmash (TwistedProduct K E) hx₀) :
    (toHalfSmash K E hx₀).1 ((ofHalfSmash K E hx₀).1 z) = z := by
  induction z using Smash.mk_induction with
  | h z x =>
    rcases z with z | ⟨⟩
    · induction z using TwistedProduct.ind with
      | hp g e =>
        refine (congrArg (toHalfSmash K E hx₀).1 (ofHalfSmash_mk K E hx₀ g e x)).trans
          ((toHalfSmash_mk K E hx₀ g e (g⁻¹ • x)).trans ?_)
        exact congrArg (Smash.mk _) (smul_inv_smul g x)
    · refine (congrArg (fun z ↦ (toHalfSmash K E hx₀).1 ((ofHalfSmash K E hx₀).1 z))
        (Smash.mk_left x)).trans (Eq.trans ?_ (Smash.mk_left x).symm)
      exact (congrArg (toHalfSmash K E hx₀).1 (ofHalfSmash K E hx₀).2).trans
        (toHalfSmash K E hx₀).2

end HalfSmash

end InducedSpace

/-! ### The Wirthmüller isomorphism and extended maps -/

section Lie

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} (A : NormalizerTangent I H)

set_option hygiene false in
local notation "𝒩" => Subgroup.normalizer (H : Set G)

attribute [local instance] continuousSMul_inflated_weylProj

section Factor

variable {T T' Q Q₁ Y : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T] {t₀ : T}
  {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T']
  {t₀' : T'} {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  [TopologicalSpace Q] [MulAction (NormalizerQuotient H) Q]
  [ContinuousSMul (NormalizerQuotient H) Q] {q₀ : Q}
  {hq₀ : ∀ w : NormalizerQuotient H, w • q₀ = q₀} [TopologicalSpace Q₁] [MulAction 𝒩 Q₁]
  [ContinuousSMul 𝒩 Q₁] {q₁ : Q₁} {hq₁ : ∀ k : 𝒩, k • q₁ = q₁}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- Let `ψ : Q → S^L ∧ Q₁` be the composite of an `N`-map `β : Q → Q₁` with `q ↦ 0 ∧ q` and let
`F : G₊ ∧_N Q₁ → Y` be a pointed `G`-map. The composite of the homomorphism of `ψ`, considered on
inflated classes, the isomorphism (6.14) of T. tom Dieck, *Transformation Groups*, and `F_*` is the
map of the `N`-map `q ↦ F [1, β q]`. -/
theorem NormalizerTangent.mapHom_wirthmuller_changeHom [CompactSpace 𝒩]
    {p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀')}
    {ψ : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) (RepSuspension 𝒩 A.L hq₁)
      (Inflated.of (weylProj H) q₀) Smash.base}
    (β : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Q₁ (Inflated.of (weylProj H) q₀) q₁)
    (F : PointedEquivariantMap G (PointedInduced (H := 𝒩) q₁) Y PointedInduced.base y₀)
    {c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀}
    (hψ : ∀ q : Q, ψ.1 (Inflated.of (weylProj H) q) =
      Smash.mk ((0 : A.L) : OnePoint A.L) (β.1 (Inflated.of (weylProj H) q)))
    (hc : ∀ q : Q, F.1 (PointedInduced.mk 1 (β.1 (Inflated.of (weylProj H) q))) =
      c.1 (Inflated.of (weylProj H) q))
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    StableClassesOver.mapHom (.id G t₀) F (StableClassesOver.wirthmullerCompactLie
      (hH := A.isClosed) A.norm_smul A.equiv_smul
        (StableClassesOver.changeHom (weylProj H) (AdmissibleReps.continuous_le_comap_weylProj H)
          p ψ z : StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀)
            (suspBase A.L hq₁)) : StableClassesOver (AdmissibleReps.continuous G) ht₀
              PointedInduced.smul_base) =
      (A.splitting p c z : StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) := by
  have h1 : (StableClassesOver.changeHom (weylProj H)
      (AdmissibleReps.continuous_le_comap_weylProj H) p ψ z : StableClassesOver
        (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀) (suspBase A.L hq₁)) =
      StableClassesOver.mapHom ((PointedEquivariantMap.id G t₀).res 𝒩)
        (repSmashMap (Inflated.fix (φ := weylProj H) hq₀) hq₁ A.L β)
          (StableClassesOver.inflOrigin (ht₀ := ht₀) A.L p z : StableClassesOver
            (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀)
              (suspBase A.L (Inflated.fix (φ := weylProj H) hq₀))) := by
    refine Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm
    exact congrArg (fun ψ ↦ StableClassesOver.mapHom p ψ _)
      (Subtype.ext (EquivariantMap.ext fun q ↦ hψ q))
  rw [h1, StableClassesOver.wirthmullerCompactLie_mapHom, StableClassesOver.mapHom_mapHom]
  refine congrArg (fun γ ↦ StableClassesOver.mapHom _ γ _)
    (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  induction x using Collapse.induction with
  | hmk x =>
    induction x using TwistedProduct.ind with
    | hp g q =>
      refine (congrArg F.1 (InducedSpace.inducedMap_mk β g q)).trans (Eq.trans ?_
        (PointedInduced.extend_apply hy₀ c g q).symm)
      refine (congrArg F.1 ?_).trans ((F.1.map_smul g (PointedInduced.mk 1 (β.1 q))).trans
        (congrArg (g • ·) (hc q)))
      exact ((PointedInduced.smul_mk g 1 (β.1 q)).trans
        (congrArg (PointedInduced.mk · (β.1 q)) (mul_one g))).symm
  | hpt => exact F.2

omit [T2Space G] [ContinuousSMul G Y] [ContinuousSMul 𝒩 Q₁] in
/-- The composite of the homeomorphism `G₊ ∧_N (Sᵇ ∧ Q₁) ≅ Sᵇ ∧ (G₊ ∧_N Q₁)` and of `Sᵇ ∧ F` on the
points `[1, s ∧ q]`. -/
theorem repSmashMap_inducedSmash_mk (F : PointedEquivariantMap G (PointedInduced (H := 𝒩) q₁) Y
      PointedInduced.base y₀) (b : ℕ) [ContinuousConstSMul 𝒩 Q₁] [ContinuousSMul G (TrivialRep G b)]
    (s : OnePoint (TrivialRep G b)) (q : Q₁) :
    ((repSmashMap (PointedInduced.smul_base (H := 𝒩)) hy₀ (TrivialRep G b) F).comp
      (InducedSpace.inducedSmash hq₁ (TrivialRep G b))).1 (PointedInduced.mk 1 (Smash.mk s q)) =
        Smash.mk s (F.1 (PointedInduced.mk 1 q)) := by
  have h1 := (InducedSpace.inducedSmash_mk hq₁ (TrivialRep G b) 1 (Smash.mk s q)).trans
    (one_smul G _)
  exact congrArg (repSmashMap (PointedInduced.smul_base (H := 𝒩)) hy₀ (TrivialRep G b) F).1 h1

omit [ContinuousSMul (NormalizerQuotient H) Q] [ContinuousSMul G Y] in
/-- The negative degrees: `ψ₀ : Q → S^L ∧ Q₁` is the composite of an `N`-map `β₀ : Q → Q₁` with
`q ↦ 0 ∧ q`, and `F₀ : G₊ ∧_N Q₁ → Y` is a pointed `G`-map. -/
theorem NormalizerTangent.mapHom_wirthmuller_changeHom_sphere [CompactSpace 𝒩] (b : ℕ)
    {p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀')}
    (β₀ : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Q₁ (Inflated.of (weylProj H) q₀) q₁)
    (F₀ : PointedEquivariantMap G (PointedInduced (H := 𝒩) q₁) Y PointedInduced.base y₀)
    {c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀}
    (hc : ∀ q : Q, F₀.1 (PointedInduced.mk 1 (β₀.1 (Inflated.of (weylProj H) q))) =
      c.1 (Inflated.of (weylProj H) q))
    [ContinuousSMul (NormalizerQuotient H) (RepSuspension _ (TrivialRep (NormalizerQuotient H) b)
      hq₀)] [ContinuousSMul G (RepSuspension G (TrivialRep G b) hy₀)]
    [ContinuousSMul 𝒩 (RepSuspension 𝒩 (TrivialRep G b) hq₁)]
    [ContinuousSMul G (TrivialRep G b)]
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀'
      (trivialBase b hq₀)) :
    StableClassesOver.mapHom (.id G t₀) (repSmashMap (PointedInduced.smul_base (H := 𝒩)) hy₀
        (TrivialRep G b) F₀) (GradedStableClassesOver.inducedSmashEquiv (hx₀ := ht₀) (hy₀ := hq₁) b
      (StableClassesOver.wirthmullerCompactLie (hH := A.isClosed) (hx₀ := ht₀)
        (hy₀ := suspBase (TrivialRep G b) hq₁) A.norm_smul A.equiv_smul
          (GradedStableClassesOver.swapEquiv (hx₀ := ht₀) (hy₀ := hq₁) b
            (StableClassesOver.changeHom (weylProj H)
              (AdmissibleReps.continuous_le_comap_weylProj H) p
                (GradedStableClassesOver.sphereTarget b ((originMap A.L hq₁).comp β₀)) z :
              StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀)
                (trivialBase b (suspBase A.L hq₁)))))) =
      (A.splitting p (sphereInflated hq₀ hy₀ b c) z :
        StableClassesOver (AdmissibleReps.continuous G) ht₀ (trivialBase b hy₀)) := by
  let β := (trivialSphereRes 𝒩 hq₁ b).comp (GradedStableClassesOver.sphereTarget
    (hy₀ := hq₀) (hy₀' := hq₁) b β₀)
  have hβ : ∀ s q, β.1 (Inflated.of (weylProj H) (Smash.mk s q)) = Smash.mk
      (show OnePoint (TrivialRep G b) from s) (β₀.1 (Inflated.of (weylProj H) q)) := fun s q ↦ by
    cases s <;> rfl
  refine Eq.trans ?_ (A.mapHom_wirthmuller_changeHom (hq₀ := trivialBase b hq₀) (p := p)
    (ψ := (GradedStableClassesOver.swapSphere A.L hq₁ b).comp
      (GradedStableClassesOver.sphereTarget b ((originMap A.L hq₁).comp β₀))) β
        ((repSmashMap (PointedInduced.smul_base (H := 𝒩)) hy₀ (TrivialRep G b) F₀).comp
          (InducedSpace.inducedSmash hq₁ (TrivialRep G b))) (fun q ↦ ?_) (fun q ↦ ?_) z)
  · refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans ?_
    refine congrArg (fun w ↦ StableClassesOver.mapHom _ _ (StableClassesOver.wirthmullerCompactLie
      (hH := A.isClosed) A.norm_smul A.equiv_smul w)) ?_
    exact StableClassesOver.mapHom_mapHom _ _ _ _ _
  · induction q using Smash.mk_induction with
    | h s q =>
      refine (GradedStableClassesOver.swapSphere_mk b _ _ _).trans ?_
      cases s <;> rfl
  · induction q using Smash.mk_induction with
    | h s q =>
      rw [hβ, repSmashMap_inducedSmash_mk, hc]
      rfl

end Factor

/-! ### The three maps -/

section Weyl

variable (EW : Type u) [TopologicalSpace EW] [MulAction (NormalizerQuotient H) EW]
  [ContinuousSMul (NormalizerQuotient H) EW] {X : Type v} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- **The first map** `ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴺ(S^L ∧ (EW⁺ ∧ X))` of T. tom Dieck, *Transformation
Groups*, p. 153: `W`-spaces are considered as `N`-spaces, and `w ∧ x` is mapped to
`0 ∧ (w ∧ x)`. -/
def weylInclusionLie (n : ℤ) :
    GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
        (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n →+
      GradedStableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 (ZeroSphere.fix.{u} G))
        (suspBase A.L (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀))) n :=
  GradedStableClassesOver.changeHom (weylProj H) (AdmissibleReps.continuous_le_comap_weylProj H)
    (zeroSphereInfl H) ((originMap A.L (HalfSmash.fix (Inflated (weylProj H) EW)
      (resFix 𝒩 hx₀))).comp (halfSmashInclusion H EW hx₀)) n

/-- The isomorphism of `ω_nᴳ(G₊ ∧_N (EW⁺ ∧ X))` and `ω_nᴳ((G ×_N EW)⁺ ∧ X)`. -/
def halfSmashEquivLie (n : ℤ) :
    GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G)
        (PointedInduced.smul_base (H := 𝒩)
          (x₀ := (Smash.base : HalfSmash (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)))) n ≃+
      GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G)
        (HalfSmash.fix (TwistedProduct 𝒩 (Inflated (weylProj H) EW)) hx₀) n where
  toFun := GradedStableClassesOver.mapHom (.id G _)
    (InducedSpace.toHalfSmash 𝒩 (Inflated (weylProj H) EW) hx₀) n
  invFun := GradedStableClassesOver.mapHom (.id G _)
    (InducedSpace.ofHalfSmash 𝒩 (Inflated (weylProj H) EW) hx₀) n
  left_inv z := by
    refine (DFunLike.congr_fun (GradedStableClassesOver.mapHom_comp (.id G _) _ (.id G _) _ n)
      z).trans ?_
    rw [show (InducedSpace.ofHalfSmash 𝒩 (Inflated (weylProj H) EW) hx₀).comp
      (InducedSpace.toHalfSmash 𝒩 (Inflated (weylProj H) EW) hx₀) = .id G _ from
        Subtype.ext (EquivariantMap.ext (InducedSpace.ofHalfSmash_toHalfSmash _ _ hx₀))]
    exact DFunLike.congr_fun (GradedStableClassesOver.mapHom_id n) z
  right_inv z := by
    refine (DFunLike.congr_fun (GradedStableClassesOver.mapHom_comp (.id G _) _ (.id G _) _ n)
      z).trans ?_
    rw [show (InducedSpace.toHalfSmash 𝒩 (Inflated (weylProj H) EW) hx₀).comp
      (InducedSpace.ofHalfSmash 𝒩 (Inflated (weylProj H) EW) hx₀) = .id G _ from
        Subtype.ext (EquivariantMap.ext (InducedSpace.toHalfSmash_ofHalfSmash _ _ hx₀))]
    exact DFunLike.congr_fun (GradedStableClassesOver.mapHom_id n) z
  map_add' := map_add _

/-- **The second map** `ω_nᴺ(S^L ∧ (EW⁺ ∧ X)) ≅ ω_nᴳ((G ×_N EW)⁺ ∧ X)` of T. tom Dieck,
*Transformation Groups*, p. 153: the isomorphism (6.14). -/
def weylTransferLie (n : ℤ) :
    GradedStableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 (ZeroSphere.fix.{u} G))
        (suspBase A.L (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀))) n ≃+
      GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G)
        (HalfSmash.fix (TwistedProduct 𝒩 (Inflated (weylProj H) EW)) hx₀) n :=
  have := A.compactSpace
  have := HalfSmash.continuousSMul_of_compactGroup (resFix 𝒩 hx₀) (Inflated (weylProj H) EW)
  have : ContinuousSMul G ZeroSphere.{u} :=
    ⟨continuous_snd.congr fun p ↦ (ZeroSphere.smul_eq p.1 p.2).symm⟩
  (GradedStableClassesOver.wirthmullerCompactLie (hK := A.isClosed) (hx₀ := ZeroSphere.fix.{u} G)
    (hy₀ := HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)) A.norm_smul A.equiv_smul
      n).trans (halfSmashEquivLie EW hx₀ n)

/-- **The third map** `ω_nᴳ((G ×_N EW)⁺ ∧ X) → ω_nᴳ(X)` of T. tom Dieck, *Transformation Groups*,
p. 153, given by the projection. -/
def weylProjectionLie (n : ℤ) :
    GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G)
        (HalfSmash.fix (TwistedProduct 𝒩 (Inflated (weylProj H) EW)) hx₀) n →+
      GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hx₀ n :=
  GradedStableClassesOver.mapHom (.id G _) (HalfSmash.proj hx₀ _) n

/-- **The splitting map is the composite of the three maps** of T. tom Dieck, *Transformation
Groups*, p. 153. -/
theorem weylSplittingLie_eq_comp (n : ℤ)
    (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    weylSplittingLie A EW hx₀ n z =
      weylProjectionLie EW hx₀ n (weylTransferLie A EW hx₀ n (weylInclusionLie A EW hx₀ n z)) := by
  have := A.compactSpace
  have := HalfSmash.continuousSMul_of_compactGroup (resFix 𝒩 hx₀) (Inflated (weylProj H) EW)
  have : ContinuousSMul G ZeroSphere.{u} :=
    ⟨continuous_snd.congr fun p ↦ (ZeroSphere.smul_eq p.1 p.2).symm⟩
  have := A.continuousSMul_halfSmash EW hx₀
  let F₀ := (HalfSmash.proj hx₀ _).comp
    (InducedSpace.toHalfSmash 𝒩 (Inflated (weylProj H) EW) hx₀)
  have hF₀ : ∀ q : HalfSmash EW (fixedBase_fix H hx₀), F₀.1 (PointedInduced.mk 1
      ((halfSmashInclusion H EW hx₀).1 (Inflated.of (weylProj H) q))) =
        (freeWeylMap H EW hx₀).1 (Inflated.of (weylProj H) q) := fun q ↦ by
    induction q using Smash.mk_induction with
    | h e x =>
      rcases e with e | ⟨⟩
      · refine (congrArg (HalfSmash.proj hx₀ _).1 (InducedSpace.toHalfSmash_mk _ _ hx₀ 1
          (Inflated.of (weylProj H) e) x.1)).trans ?_
        exact one_smul G x.1
      · refine (congrArg F₀.1 (((congrArg (PointedInduced.mk 1) (Smash.mk_left x.1)).trans
          (PointedInduced.mk_basepoint 1)))).trans F₀.2
  refine Eq.symm ((DFunLike.congr_fun (GradedStableClassesOver.mapHom_comp (.id G _) _ (.id G _) _
    n) _).trans ?_)
  match n with
  | .ofNat 0 =>
    exact A.mapHom_wirthmuller_changeHom (halfSmashInclusion H EW hx₀) F₀ (fun _ ↦ rfl) hF₀ z
  | .ofNat (n + 1) =>
    have := continuousSMul_trivialSuspension_of_compactGroup (ZeroSphere.fix.{u} G) (n + 1)
    let s := (SourceModel.zeroSphere.{u} H).sphere (n + 1) (ZeroSphere.fix _) (ZeroSphere.fix G)
    have h1 := A.mapHom_wirthmuller_changeHom (ht₀ := trivialBase (n + 1) (ZeroSphere.fix.{u} G))
      (hy₀ := hx₀)
      (ht₀' := trivialBase (n + 1) (ZeroSphere.fix.{u} (NormalizerQuotient H))) (p := s.proj)
        (ψ := (originMap A.L (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀))).comp
          (halfSmashInclusion H EW hx₀)) (halfSmashInclusion H EW hx₀) F₀ (fun _ ↦ rfl) hF₀ z
    refine Eq.trans ?_ h1
    refine (congrArg (fun α ↦ StableClassesOver.mapHom (hx₀' := trivialBase (n + 1)
      (ZeroSphere.fix G)) (hy₀' := hx₀) α F₀ _) (repSmashMap_id (V := TrivialRep G (n + 1))
        (hx₀ := ZeroSphere.fix.{u} G))).trans ?_
    refine congrArg (fun w ↦ StableClassesOver.mapHom _ F₀ (StableClassesOver.wirthmullerCompactLie
      (hH := A.isClosed) A.norm_smul A.equiv_smul w)) ?_
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans ?_
    refine congrArg (fun α ↦ StableClassesOver.mapHom α _ _) (Subtype.ext (EquivariantMap.ext
      fun t ↦ ?_))
    induction t using Smash.mk_induction with
    | h s t => cases s <;> rfl
  | .negSucc n =>
    have := continuousSMul_trivialSuspension_of_compactGroup hx₀ (n + 1)
    have := A.continuousSMul_sphereHalfSmash EW hx₀ (n + 1)
    have : ContinuousSMul G (TrivialRep G (n + 1)) := ⟨continuous_snd⟩
    have : ContinuousSMul 𝒩 (TrivialRep G (n + 1)) := ⟨continuous_snd⟩
    have := StableOver.continuousSMul_repSuspension_of_compactGroup (TrivialRep G (n + 1))
      (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀))
    exact A.mapHom_wirthmuller_changeHom_sphere (n + 1) (halfSmashInclusion H EW hx₀) F₀ hF₀ z

end Weyl

end Lie

end TopComb
