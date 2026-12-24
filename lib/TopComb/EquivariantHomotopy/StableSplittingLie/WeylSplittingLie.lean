module

public import TopComb.EquivariantHomotopy.AdmissibleStable.GradedGroups
public import TopComb.EquivariantHomotopy.StableSplitting.Splitting
public import TopComb.EquivariantHomotopy.StableSplittingLie.FamilyUnion

/-!
# The splitting of the equivariant stable homotopy groups of a compact Lie group

Let `G` be a compact Lie group, `H` a closed subgroup, `W = NH/H`, let `EW` be a `W`-space and `X` a
pointed Hausdorff `G`-space. The stable groups are formed over the continuous representations.

* `TopComb.weylSplittingLie`: the map `ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)`, `n ∈ ℤ`, of T. tom Dieck,
  *Transformation Groups*, de Gruyter, 1987, p. 153. It is natural in `X`
  (`TopComb.mapHom_weylSplittingLie`).
* `TopComb.bijective_toAddMonoid_of_bijective`: a remark on homomorphisms from direct sums.

The sum of these maps over the conjugacy classes of closed subgroups is studied in
`TopComb.bijective_weylSplittingSumLie`.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold DirectSum

namespace TopComb

universe u v w

/-! ### Direct sums -/

/-- Let `f_j : A_j → B` and `g_j : A'_j → B'` be families of homomorphisms which correspond under
isomorphisms `A_j ≅ A'_j` and `B ≅ B'`. If the sum of the `f_j` is an isomorphism, then so is the
sum of the `g_j`. -/
theorem bijective_toAddMonoid_of_bijective {J : Type*} [DecidableEq J] {A A' : J → Type*}
    [∀ j, AddCommMonoid (A j)] [∀ j, AddCommMonoid (A' j)] {B B' : Type*} [AddCommMonoid B]
    [AddCommMonoid B'] {f : ∀ j, A j →+ B} {g : ∀ j, A' j →+ B'} (e : ∀ j, A j →+ A' j)
    (he : ∀ j, Function.Bijective (e j)) (k : B →+ B') (hk : Function.Bijective k)
    (h : ∀ j z, g j (e j z) = k (f j z)) (hf : Function.Bijective (DirectSum.toAddMonoid f)) :
    Function.Bijective (DirectSum.toAddMonoid g) := by
  have h1 : Function.Bijective (DirectSum.map e) :=
    ⟨(DirectSum.map_injective e).2 fun j ↦ (he j).1,
      (DirectSum.map_surjective e).2 fun j ↦ (he j).2⟩
  refine (Function.Bijective.of_comp_iff _ h1).1 ((congrArg Function.Bijective
    (funext fun a ↦ ?_)).mpr (hk.comp hf))
  induction a using DirectSum.induction_on with
  | zero => simp only [Function.comp_apply, map_zero]
  | of j z =>
    simp only [Function.comp_apply, DirectSum.map_of, DirectSum.toAddMonoid_of]
    exact h j z
  | add a a' h h' =>
    simp only [Function.comp_apply, map_add] at h h' ⊢
    rw [h, h']

/-! ### Continuity of actions -/

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- The action of a compact group on `E⁺ ∧ X` is continuous. -/
theorem HalfSmash.continuousSMul_of_compactGroup (E : Type*) [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] : ContinuousSMul G (HalfSmash E hx₀) := by
  have : ContinuousSMul G (AddBasepoint E) := AddBasepoint.continuousSMul
  have : ContinuousSMul G (AddBasepoint E × X) := inferInstance
  infer_instance

/-- The action of a compact group on `Sᵇ ∧ X` is continuous. -/
theorem continuousSMul_trivialSuspension_of_compactGroup (b : ℕ) :
    ContinuousSMul G (RepSuspension G (TrivialRep G b) hx₀) :=
  have : ContinuousSMul G (TrivialRep G b) := ⟨continuous_snd⟩
  StableOver.continuousSMul_repSuspension_of_compactGroup (TrivialRep G b) hx₀

end Continuity

/-! ### The maps for a pair of spaces -/

section Splitting

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G]

local notation "𝒩" H => Subgroup.normalizer (SetLike.coe H)

namespace NormalizerTangent

variable {H : Subgroup G} (A : NormalizerTangent I H) {T T' Q Q' Y Y' : Type*}
  [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀}
  [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T'] {t₀' : T'}
  {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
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

/-- The map `ω₀ᵂ(T'; Q) → ω₀ᴳ(T; Y)` of a pointed `N`-map `c : Q → Y`, for the tangent
representation `A` of `G/N`. -/
def splitting (p : PointedEquivariantMap (𝒩 H) T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap (𝒩 H) (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀) :
    StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀ →+
      StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀ :=
  have := A.compactSpace
  StableClassesOver.splittingLie (hN := A.isClosed) A.norm_smul A.equiv_smul p c

/-- **Naturality**: for a pointed `W`-map `β : Q → Q'` and a pointed `G`-map `γ : Y → Y'` with
`γ c = c' β` the maps of `c` and `c'` correspond. -/
theorem splitting_mapHom {p : PointedEquivariantMap (𝒩 H) T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀')}
    {c : PointedEquivariantMap (𝒩 H) (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀}
    {c' : PointedEquivariantMap (𝒩 H) (Inflated (weylProj H) Q') Y'
      (Inflated.of (weylProj H) q₀') y₀'}
    (β : PointedEquivariantMap (NormalizerQuotient H) Q Q' q₀ q₀')
    (γ : PointedEquivariantMap G Y Y' y₀ y₀')
    (h : ∀ q : Q, γ.1 (c.1 (Inflated.of (weylProj H) q)) = c'.1 (Inflated.of (weylProj H) (β.1 q)))
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    (A.splitting p c' (StableClassesOver.mapHom (.id _ t₀') β z : StableClassesOver
      (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀') :
        StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀') =
      StableClassesOver.mapHom (.id G t₀) γ (A.splitting p c z :
        StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) := by
  have := A.compactSpace
  refine (StableClassesOver.splittingLie_mapHom (hN := A.isClosed) A.norm_smul A.equiv_smul p c'
    β z).trans (Eq.trans ?_ (StableClassesOver.mapHom_splittingLie (hN := A.isClosed) A.norm_smul
      A.equiv_smul p c γ z).symm)
  exact congrArg (fun c ↦ StableClassesOver.splittingLie (hN := A.isClosed) A.norm_smul
    A.equiv_smul p c z) (Subtype.ext (EquivariantMap.ext fun q ↦ (h q).symm))

end NormalizerTangent

/-! ### The map `ζ_H` -/

section Weyl

variable {H : Subgroup G} (A : NormalizerTangent I H) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

omit [T2Space G] in
include A in
/-- The action of `W` on `EW⁺ ∧ X^H` is continuous. -/
theorem NormalizerTangent.continuousSMul_halfSmash :
    ContinuousSMul (NormalizerQuotient H) (HalfSmash EW (fixedBase_fix H hx₀)) :=
  have := A.compactSpace_quotient
  have := continuousSMul_weyl_fixedPoints H X
  HalfSmash.continuousSMul_of_compactGroup (fixedBase_fix H hx₀) EW

omit [T2Space G] in
include A in
/-- The action of `W` on `Sᵇ ∧ (EW⁺ ∧ X^H)` is continuous. -/
theorem NormalizerTangent.continuousSMul_sphereHalfSmash (b : ℕ) :
    ContinuousSMul (NormalizerQuotient H) (RepSuspension _ (TrivialRep (NormalizerQuotient H) b)
      (HalfSmash.fix EW (fixedBase_fix H hx₀))) :=
  have := A.compactSpace_quotient
  have := A.continuousSMul_halfSmash EW hx₀
  continuousSMul_trivialSuspension_of_compactGroup _ b

section Source

variable {T T' : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T] {t₀ : T}
  (ht₀ : ∀ g : G, g • t₀ = t₀) [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T']
  {t₀' : T'} (ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀') (s : SourceModel H t₀' t₀)

/-- The map `ω₀ᵂ(T'; EW⁺ ∧ X^H) → ω₀ᴳ(T; X)`. -/
def sourceWeylSplittingLie :
    StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀'
        (HalfSmash.fix EW (fixedBase_fix H hx₀)) →+
      StableClassesOver (AdmissibleReps.continuous G) ht₀ hx₀ :=
  have := A.continuousSMul_halfSmash EW hx₀
  A.splitting s.proj (freeWeylMap H EW hx₀)

/-- The map `ω₀ᵂ(T'; Sᵇ ∧ (EW⁺ ∧ X^H)) → ω₀ᴳ(T; Sᵇ ∧ X)`. -/
def sphereWeylSplittingLie (b : ℕ) :
    StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀'
        (trivialBase b (HalfSmash.fix EW (fixedBase_fix H hx₀))) →+
      StableClassesOver (AdmissibleReps.continuous G) ht₀ (trivialBase b hx₀) :=
  have := A.continuousSMul_sphereHalfSmash EW hx₀ b
  have := continuousSMul_trivialSuspension_of_compactGroup hx₀ b
  A.splitting s.proj (sphereInflated (HalfSmash.fix EW (fixedBase_fix H hx₀)) hx₀ b
    (freeWeylMap H EW hx₀))

end Source

/-- **The splitting map** `ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)`, `W = NH/H`, for a closed subgroup `H`
of the compact Lie group `G` (T. tom Dieck, *Transformation Groups*, p. 153): inflation, the map
induced by `S⁰ ⊂ S^L`, the isomorphism (6.14) for `N ⊂ G`, and the map induced by the `N`-map
`EW⁺ ∧ X^H → X`. -/
def weylSplittingLie : ∀ n : ℤ,
    GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
        (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n →+
      GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hx₀ n :=
  have : ContinuousSMul G ZeroSphere.{u} :=
    ⟨continuous_snd.congr fun p ↦ (ZeroSphere.smul_eq p.1 p.2).symm⟩
  fun
  | .ofNat 0 => sourceWeylSplittingLie A EW hx₀ _ _ (SourceModel.zeroSphere.{u} H)
  | .ofNat (n + 1) =>
    have := continuousSMul_trivialSuspension_of_compactGroup (ZeroSphere.fix.{u} G) (n + 1)
    sourceWeylSplittingLie A EW hx₀ (trivialBase (n + 1) (ZeroSphere.fix.{u} G))
      (trivialBase (n + 1) (ZeroSphere.fix.{u} (NormalizerQuotient H)))
        ((SourceModel.zeroSphere.{u} H).sphere (n + 1) (ZeroSphere.fix _) (ZeroSphere.fix G))
  | .negSucc n => sphereWeylSplittingLie A EW hx₀ _ _ (SourceModel.zeroSphere.{u} H) (n + 1)

variable {X' : Type v} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X'] {x₀' : X'}
  {hx₀} (hx₀' : ∀ g : G, g • x₀' = x₀')

/-- **Naturality of the splitting maps** in the pointed `G`-space `X`. -/
theorem mapHom_weylSplittingLie (γ : PointedEquivariantMap G X X' x₀ x₀') (n : ℤ)
    (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    (GradedStableClassesOver.mapHom (.id G _) γ n (weylSplittingLie A EW hx₀ n z) :
      GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hx₀' n) =
      weylSplittingLie A EW hx₀' n (GradedStableClassesOver.mapHom (.id _ _)
        (freeWeylFunctor H EW hx₀' γ) n z) := by
  have h0 : ContinuousSMul G ZeroSphere.{u} :=
    ⟨continuous_snd.congr fun p ↦ (ZeroSphere.smul_eq p.1 p.2).symm⟩
  have h1 := A.continuousSMul_halfSmash EW hx₀
  have h1' := A.continuousSMul_halfSmash EW hx₀'
  have hc : ∀ q : HalfSmash EW (fixedBase_fix H hx₀),
      γ.1 ((freeWeylMap H EW hx₀).1 (Inflated.of (weylProj H) q)) =
        (freeWeylMap H EW hx₀').1 (Inflated.of (weylProj H) ((freeWeylFunctor H EW hx₀' γ).1 q)) :=
    fun q ↦ by
      induction q using Smash.mk_induction with
      | h e x =>
        rcases e with e | ⟨⟩
        · rfl
        · exact γ.2
  match n with
  | .ofNat 0 => exact (A.splitting_mapHom _ γ hc z).symm
  | .ofNat (n + 1) =>
    have := continuousSMul_trivialSuspension_of_compactGroup (ZeroSphere.fix.{u} G) (n + 1)
    have h2 := congrArg (fun α ↦ StableClassesOver.mapHom
      (hx₀' := trivialBase (n + 1) (ZeroSphere.fix G)) (hy₀' := hx₀') α γ
        (weylSplittingLie A EW hx₀ (.ofNat (n + 1)) z))
      (repSmashMap_id (V := TrivialRep G (n + 1)) (hx₀ := ZeroSphere.fix.{u} G))
    have h3 := congrArg (fun α ↦ weylSplittingLie A EW hx₀' (.ofNat (n + 1))
      (StableClassesOver.mapHom
        (hx₀' := trivialBase (n + 1) (ZeroSphere.fix (NormalizerQuotient H)))
        (hy₀' := HalfSmash.fix EW (fixedBase_fix H hx₀')) α (freeWeylFunctor H EW hx₀' γ) z))
      (repSmashMap_id (V := TrivialRep (NormalizerQuotient H) (n + 1))
        (hx₀ := ZeroSphere.fix.{u} (NormalizerQuotient H)))
    exact h2.trans ((A.splitting_mapHom _ γ hc z).symm.trans h3.symm)
  | .negSucc n =>
    have := continuousSMul_trivialSuspension_of_compactGroup hx₀ (n + 1)
    have := continuousSMul_trivialSuspension_of_compactGroup hx₀' (n + 1)
    have := A.continuousSMul_sphereHalfSmash EW hx₀ (n + 1)
    have := A.continuousSMul_sphereHalfSmash EW hx₀' (n + 1)
    refine (A.splitting_mapHom (repSmashMap _ _ (TrivialRep (NormalizerQuotient H) (n + 1))
      (freeWeylFunctor H EW hx₀' γ)) (repSmashMap hx₀ hx₀' (TrivialRep G (n + 1)) γ)
        (fun q ↦ ?_) z).symm
    induction q using Smash.mk_induction with
    | h s q => exact congrArg (fun y ↦ (Smash.mk (show OnePoint (TrivialRep G (n + 1)) from s) y :
        RepSuspension G (TrivialRep G (n + 1)) hx₀')) (hc q)

end Weyl

end Splitting

end TopComb
