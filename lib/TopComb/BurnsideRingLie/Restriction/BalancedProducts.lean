module

public import TopComb.BurnsideRingLie.Restriction.Powers
public import TopComb.BurnsideRingLie.Restriction.QuotientClasses
public import TopComb.Mackey.GlobalBurnside

/-!
# Balanced products of compact equivariant retracts

Let `G`, `H`, `K` be compact Lie groups. A space with a left action of `G` and a commuting right
action of `H` is a `(G × H)`-space, where `(g, h)` acts by `x ↦ g x h⁻¹`. For a compact
`(G × H)`-ENR `X` and a compact `(H × K)`-ENR `Y` the space `X ×_H Y` is a compact `(G × K)`-ENR
(T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), IV.(8.14), Exercise 5 (p. 278)). We show
that its class in the group `U'(G × K)` of compact equivariant retracts depends only on the classes
of `X` and `Y`:

* `CompactGENR.balanced`: the compact `(G × K)`-ENR `X ×_H Y`;
* `LieMackey.balancedHom`: the biadditive map `U'(G × H) × U'(H × K) → U'(G × K)` with
  `([X], [Y]) ↦ [X ×_H Y]` (`balancedHom_of`);
* `LieMackey.balancedHom_assoc`, `balancedHom_one_left`, `balancedHom_one_right`: it is associative,
  and the class of `G` with left and right translation is a unit.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

open BurnsideRing GlobalMackey

/-! ### Equivariant homeomorphisms -/

/-- The classes of two compact `G`-ENRs agree if there is a continuous equivariant bijection. -/
theorem EulerClassGroup.of_eq_of_gSetEquiv {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : CompactGENR G} (e : GSetEquiv G X Y) (he : Continuous e) :
    of X = of Y := by
  have := Y.isGENR.isENR.metrizableSpace
  exact of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K
    (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) he) e.map_smul

/-! ### The topology of the balanced product -/

namespace GlobalMackey

namespace Balanced

variable {G H K : Type*} [Group G] [Group H] [Group K] {X Y : Type*} [MulAction (G × H) X]
  [MulAction (H × K) Y] [TopologicalSpace X] [TopologicalSpace Y]

instance : TopologicalSpace (Balanced (G := G) (K := K) H X Y) :=
  inferInstanceAs (TopologicalSpace (Quotient (balancedSetoid (G := G) (K := K) H X Y)))

/-- The projection `X × Y → X ×_H Y`. -/
def proj (G H K : Type*) [Group G] [Group H] [Group K] (X Y : Type*) [MulAction (G × H) X]
    [MulAction (H × K) Y] (p : X × Y) : Balanced (G := G) (K := K) H X Y := mk p.1 p.2

theorem isQuotientMap_proj : IsQuotientMap (proj G H K X Y) :=
  isQuotientMap_quotient_mk' (s := balancedSetoid (G := G) (K := K) H X Y)

/-- The projection `X × Y → X ×_H Y` is open. -/
theorem isOpenQuotientMap_proj [ContinuousConstSMul (G × H) X] [ContinuousConstSMul (H × K) Y] :
    IsOpenQuotientMap (proj G H K X Y) := by
  refine ⟨isQuotientMap_proj.surjective, isQuotientMap_proj.continuous, fun U hU => ?_⟩
  refine isQuotientMap_proj.isOpen_preimage.1 ?_
  have : proj G H K X Y ⁻¹' (proj G H K X Y '' U) =
      ⋃ h : H, (fun p : X × Y => (((1 : G), h) • p.1, (h, (1 : K)) • p.2)) ⁻¹' U := by
    ext p
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨p', hp', h⟩
      obtain ⟨h, h₁, h₂⟩ := mk_eq_iff.1 h.symm
      exact ⟨h, by rw [← h₁, ← h₂]; exact hp'⟩
    · rintro ⟨h, hp⟩
      exact ⟨_, hp, mk_smul h p.1 p.2⟩
  rw [this]
  exact isOpen_iUnion fun h => hU.preimage
    ((continuous_fst.const_smul _).prodMk (continuous_snd.const_smul _))

/-- A map on `X ×_H Y` is continuous if the map on `X × Y` is continuous. -/
theorem continuous_map {Z : Type*} [TopologicalSpace Z] {f : X → Y → Z}
    {hf : ∀ (h : H) x y, f (((1 : G), h) • x) ((h, (1 : K)) • y) = f x y}
    (hc : Continuous fun p : X × Y => f p.1 p.2) : Continuous (map (G := G) (K := K) f hf) :=
  isQuotientMap_proj.continuous_iff.2 hc

theorem continuous_mk :
    Continuous fun p : X × Y => (mk p.1 p.2 : Balanced (G := G) (K := K) H X Y) :=
  isQuotientMap_proj.continuous

instance [CompactSpace X] [CompactSpace Y] :
    CompactSpace (Balanced (G := G) (K := K) H X Y) :=
  ⟨by
    rw [← (isQuotientMap_proj (G := G) (H := H) (K := K) (X := X) (Y := Y)).surjective.range_eq]
    exact isCompact_range isQuotientMap_proj.continuous⟩

end Balanced

end GlobalMackey

/-! ### The balanced product of retracts -/

section Groups

variable {G H K L : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [Group H] [TopologicalSpace H]
  [CompactSpace H] [hH : Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)] [Group K]
  [TopologicalSpace K] [CompactSpace K] [hK : Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)]
  [Group L] [TopologicalSpace L] [CompactSpace L]
  [hL : Fact (TopologicalGroup.IsFiniteDimRealLieGroup L)]

variable (G H K) in
/-- The projection `G × (H × K) → G × H`. -/
def projLeft : G × (H × K) →* G × H :=
  (MonoidHom.id G).prodMap (MonoidHom.fst H K)

variable (G H K) in
/-- The projection `G × (H × K) → G × K`. -/
def projOuter : G × (H × K) →* G × K :=
  (MonoidHom.id G).prodMap (MonoidHom.snd H K)

omit [CompactSpace G] hG [CompactSpace H] hH [CompactSpace K] hK in
theorem continuous_projLeft : Continuous (projLeft G H K) :=
  continuous_fst.prodMk (continuous_fst.comp continuous_snd)

omit [CompactSpace G] hG [CompactSpace H] hH [CompactSpace K] hK in
theorem continuous_projOuter : Continuous (projOuter G H K) :=
  continuous_fst.prodMk (continuous_snd.comp continuous_snd)

omit [TopologicalSpace G] [CompactSpace G] hG [TopologicalSpace H] [CompactSpace H] hH
  [TopologicalSpace K] [CompactSpace K] hK in
theorem projLeft_surjective : Function.Surjective (projLeft G H K) := fun p =>
  ⟨(p.1, (p.2, 1)), rfl⟩

omit [TopologicalSpace G] [CompactSpace G] hG [TopologicalSpace H] [CompactSpace H] hH
  [TopologicalSpace K] [CompactSpace K] hK in
theorem projOuter_surjective : Function.Surjective (projOuter G H K) := fun p =>
  ⟨(p.1, (1, p.2)), rfl⟩

/-- The space `X × Y` with the action `(g, h, k) (x, y) = (g x h⁻¹, h y k⁻¹)`. -/
def CompactGENR.balancedCover (X : CompactGENR (G × H)) (Y : CompactGENR (H × K)) :
    CompactGENR (G × (H × K)) :=
  (X.restrictAlong (projLeft G H K) continuous_projLeft).prod
    (isFiniteDimRealLieGroup_prod hG.out (isFiniteDimRealLieGroup_prod hH.out hK.out))
    (Y.restrictAlong (MonoidHom.snd G (H × K)) continuous_snd)

omit [CompactSpace G] hG [CompactSpace H] hH [CompactSpace K] hK in
theorem isOpenQuotientMap_balancedProj (X : CompactGENR (G × H)) (Y : CompactGENR (H × K)) :
    IsOpenQuotientMap (Balanced.proj G H K X Y) := by
  have := X.isGENR.continuousSMul
  have := Y.isGENR.continuousSMul
  exact Balanced.isOpenQuotientMap_proj

omit [TopologicalSpace G] [CompactSpace G] hG [TopologicalSpace H] [CompactSpace H] hH
  [TopologicalSpace K] [CompactSpace K] hK in
/-- The projection `X × Y → X ×_H Y` is equivariant. -/
theorem balanced_mk_smul {X Y : Type*} [MulAction (G × H) X] [MulAction (H × K) Y]
    (a : G × (H × K)) (x : X) (y : Y) :
    (Balanced.mk ((a.1, a.2.1) • x) (a.2 • y) : Balanced (G := G) (K := K) H X Y) =
      (a.1, a.2.2) • Balanced.mk x y := by
  rw [Balanced.smul_mk]
  refine Balanced.mk_eq_iff.2 ⟨a.2.1⁻¹, ?_, ?_⟩
  · simp [smul_smul]
  · rw [smul_smul]
    exact congrArg (· • y) (Prod.ext (inv_mul_cancel _).symm (one_mul _).symm)

/-- **The balanced product `X ×_H Y`** of a compact `(G × H)`-ENR `X` and a compact `(H × K)`-ENR
`Y`, a compact `(G × K)`-ENR. -/
def CompactGENR.balanced (X : CompactGENR (G × H)) (Y : CompactGENR (H × K)) :
    CompactGENR (G × K) :=
  let _ : MulAction (G × (H × K)) (X × Y) := inferInstanceAs (MulAction _ (X.balancedCover Y))
  have h : IsGENR (G × (H × K)) (X × Y) := (X.balancedCover Y).isGENR
  ⟨Balanced (G := G) (K := K) H X Y,
    h.of_quotientMap (φ := projOuter G H K) (q := Balanced.proj G H K X Y)
      (isFiniteDimRealLieGroup_prod hG.out (isFiniteDimRealLieGroup_prod hH.out hK.out))
      (isFiniteDimRealLieGroup_prod hG.out hK.out) continuous_projOuter projOuter_surjective
      Balanced.isQuotientMap_proj (fun a p => balanced_mk_smul a p.1 p.2) fun p p' h => by
        obtain ⟨h, h₁, h₂⟩ := Balanced.mk_eq_iff.1 h
        exact ⟨(1, (h, 1)), rfl, Prod.ext h₁.symm h₂.symm⟩⟩

/-- The class of the balanced product, as the image of a product under the homomorphism `[W] ↦
[W/H]`. -/
theorem of_balanced [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
    [T2Space G] [T2Space K] (X : CompactGENR (G × H)) (Y : CompactGENR (H × K)) :
    EulerClassGroup.quotientHom (projOuter G H K) continuous_projOuter
      (.of (X.balancedCover Y)) = .of (X.balanced Y) :=
  EulerClassGroup.quotientHom_of continuous_projOuter projOuter_surjective _ _
    (isOpenQuotientMap_balancedProj X Y) (fun a p => balanced_mk_smul (X := X) (Y := Y) a p.1 p.2)
    fun p p' h => by
      obtain ⟨h, h₁, h₂⟩ := Balanced.mk_eq_iff.1 h
      exact ⟨(1, (h, 1)), rfl, Prod.ext h₁.symm h₂.symm⟩

namespace LieMackey

open EulerClassGroup

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K] [T2Space G]
  [T2Space K] [IsTopologicalGroup L] [T2Space L]

/-- **The composition by balanced products**: the biadditive map
`U'(G × H) × U'(H × K) → U'(G × K)` with `([X], [Y]) ↦ [X ×_H Y]`, see `balancedHom_of`. -/
def balancedHom : EulerClassGroup (G × H) →+ EulerClassGroup (H × K) →+ EulerClassGroup (G × K) :=
  ((AddMonoidHom.compHom (quotientHom (projOuter G H K) continuous_projOuter)).comp
    ((AddMonoidHom.compHom.flip
      (inflate (φ := MonoidHom.snd G (H × K)) continuous_snd
        Prod.snd_surjective).toAddMonoidHom).comp
        (AddMonoidHom.mul.comp
          (inflate (φ := projLeft G H K) continuous_projLeft projLeft_surjective).toAddMonoidHom)))

theorem balancedHom_apply (x : EulerClassGroup (G × H)) (y : EulerClassGroup (H × K)) :
    balancedHom x y = quotientHom (projOuter G H K) continuous_projOuter
      (inflate (φ := projLeft G H K) continuous_projLeft projLeft_surjective x *
        inflate (φ := MonoidHom.snd G (H × K)) continuous_snd Prod.snd_surjective y) := rfl

/-- **`([X], [Y]) ↦ [X ×_H Y]`** for all compact `(G × H)`-ENRs `X` and compact `(H × K)`-ENRs `Y`:
the class of the balanced product depends only on the classes of the factors. -/
theorem balancedHom_of (X : CompactGENR (G × H)) (Y : CompactGENR (H × K)) :
    balancedHom (of X) (of Y) = of (X.balanced Y) := by
  have h₁ := inflate_of (φ := projLeft G H K) continuous_projLeft projLeft_surjective X
  have h₂ := inflate_of (φ := MonoidHom.snd G (H × K)) continuous_snd Prod.snd_surjective Y
  rw [balancedHom_apply, h₁, h₂]
  exact of_balanced X Y

/-- **The composition is associative.** -/
theorem balancedHom_assoc [T2Space H] (x : EulerClassGroup (G × H)) (y : EulerClassGroup (H × K))
    (z : EulerClassGroup (K × L)) :
    balancedHom (balancedHom x y) z = balancedHom x (balancedHom y z) := by
  obtain ⟨X, rfl⟩ := of_surjective x
  obtain ⟨Y, rfl⟩ := of_surjective y
  obtain ⟨Z, rfl⟩ := of_surjective z
  rw [balancedHom_of, balancedHom_of, balancedHom_of, balancedHom_of]
  refine of_eq_of_gSetEquiv (X := (X.balanced Y).balanced Z) (Y := X.balanced (Y.balanced Z))
    Balanced.assoc ?_
  refine Balanced.isQuotientMap_proj.continuous_iff.2 ?_
  refine ((isOpenQuotientMap_balancedProj X Y).prodMap
    (IsOpenQuotientMap.id (X := Z))).isQuotientMap.continuous_iff.2 ?_
  exact Balanced.continuous_mk.comp ((continuous_fst.comp continuous_fst).prodMk
    (Balanced.continuous_mk.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

end LieMackey

/-! ### The unit -/

namespace GlobalMackey.Translation

instance {G : Type*} [TopologicalSpace G] : TopologicalSpace (Translation G) :=
  .induced Translation.val inferInstance

/-- The space of `Translation G` is the space of `G`. -/
def homeomorph (G : Type*) [TopologicalSpace G] : Translation G ≃ₜ G where
  toFun := Translation.val
  invFun := Translation.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

instance {G : Type*} [TopologicalSpace G] [CompactSpace G] : CompactSpace (Translation G) :=
  (homeomorph G).symm.compactSpace

instance {G : Type*} [TopologicalSpace G] [T2Space G] : T2Space (Translation G) :=
  (homeomorph G).symm.t2Space

instance {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ContinuousSMul (G × G) (Translation G) :=
  ⟨continuous_induced_rng.2 (((continuous_fst.comp continuous_fst).mul
    ((homeomorph G).continuous.comp continuous_snd)).mul
      (continuous_snd.comp continuous_fst).inv)⟩

instance {G : Type*} [Group G] : IsPretransitive (G × G) (Translation G) :=
  ⟨fun u v => ⟨(v.val, u.val), Translation.ext (by
    change v.val * u.val * u.val⁻¹ = v.val
    rw [mul_inv_cancel_right])⟩⟩

end GlobalMackey.Translation

variable (G) in
/-- The group `G` with left and right translation as a compact `(G × G)`-ENR. -/
def CompactGENR.translation : CompactGENR (G × G) :=
  have := hG.out.isTopologicalGroup
  have := hG.out.t2Space
  ⟨Translation G, isGENR_of_isPretransitive (isFiniteDimRealLieGroup_prod hG.out hG.out)⟩

namespace LieMackey

open EulerClassGroup

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]

/-- **The class of `G` with left and right translation is a left unit.** -/
theorem balancedHom_one_left (x : EulerClassGroup (G × H)) :
    balancedHom (of (.translation G)) x = x := by
  obtain ⟨X, rfl⟩ := of_surjective x
  have := X.isGENR.continuousSMul
  rw [balancedHom_of]
  refine of_eq_of_gSetEquiv (X := (CompactGENR.translation G).balanced X) (Y := X)
    Translation.leftUnit (Balanced.isQuotientMap_proj.continuous_iff.2 ?_)
  exact (((Translation.homeomorph G).continuous.comp continuous_fst).prodMk
    continuous_const).smul continuous_snd

/-- **The class of `H` with left and right translation is a right unit.** -/
theorem balancedHom_one_right (x : EulerClassGroup (G × H)) :
    balancedHom x (of (.translation H)) = x := by
  obtain ⟨X, rfl⟩ := of_surjective x
  have := X.isGENR.continuousSMul
  rw [balancedHom_of]
  refine of_eq_of_gSetEquiv (X := X.balanced (CompactGENR.translation H)) (Y := X)
    Translation.rightUnit (Balanced.isQuotientMap_proj.continuous_iff.2 ?_)
  exact (continuous_const.prodMk
    ((Translation.homeomorph H).continuous.comp continuous_snd).inv).smul continuous_fst

end LieMackey

end Groups

end TopComb
