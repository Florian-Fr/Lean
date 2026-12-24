module

public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import TopComb.EquivariantHomotopy.HomotopyRep.HomotopyTypes
public import TopComb.TransformationGroups.SubgroupSpace.Classes

/-!
# Homotopy representation groups

The Grothendieck groups of the monoids of G-homotopy types of homotopy representations, with the
dimension homomorphism and the orientation homomorphisms: tom Dieck, *Transformation Groups*,
II(10.7)–(10.11), pp. 170–171.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb.HomotopyRep

open GHType HomotopySphere

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The homotopy representation group `J(G, 𝔄)`: the Grothendieck group of the monoid `J⁺(G, 𝔄)`
of G-homotopy types. -/
abbrev RepGroup (A : AddSubmonoid (GHType G)) : Type (u + 1) := Algebra.GrothendieckAddGroup A

/-- The homomorphism of groups given by an inclusion of categories. -/
def RepGroup.map {A B : AddSubmonoid (GHType G)} (h : A ≤ B) : RepGroup A →+ RepGroup B :=
  Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of).comp
    (AddSubmonoid.inclusion h))

/-- The class of a G-homotopy type. -/
def RepGroup.of {A : AddSubmonoid (GHType G)} : A →+ RepGroup A := Algebra.GrothendieckAddGroup.of

theorem RepGroup.lift_of {A : AddSubmonoid (GHType G)} {M : Type*} [AddCommGroup M] (f : A →+ M)
    (a : A) : Algebra.GrothendieckAddGroup.lift f (RepGroup.of a) = f a :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) a

theorem RepGroup.map_of {A B : AddSubmonoid (GHType G)} (h : A ≤ B) (a : A) :
    RepGroup.map h (RepGroup.of a) = RepGroup.of (AddSubmonoid.inclusion h a) :=
  RepGroup.lift_of _ _

theorem RepGroup.hom_ext {A : AddSubmonoid (GHType G)} {M : Type*} [AddCommGroup M]
    {f g : RepGroup A →+ M} (h : ∀ a, f (RepGroup.of a) = g (RepGroup.of a)) : f = g :=
  Algebra.GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext h)

/-- The homomorphisms of categories compose, so that the squares of (10.8) commute. -/
theorem RepGroup.map_comp {A B C : AddSubmonoid (GHType G)} (h : A ≤ B) (h' : B ≤ C) :
    (RepGroup.map h').comp (RepGroup.map h) = RepGroup.map (h.trans h') :=
  RepGroup.hom_ext fun a => by
    rw [AddMonoidHom.comp_apply, map_of, map_of, map_of]
    rfl

/-! ### Dimensions -/

/-- The number `n(H)` of a G-homotopy type for which `X^H` is a homotopy `(n(H) - 1)`-sphere. -/
def index (a : GHType G) (H : Subgroup G) : ℕ :=
  open Classical in
  if h : ∃ n, HasIndex (fixedPoints H (Quotient.out a : GSpaceCat G)) n then h.choose else 0

theorem index_mk {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {d : Subgroup G → ℕ} (h : HasDimensions X d) {H : Subgroup G} (hc : IsClosed (H : Set G)) :
    index (mk X) H = d H := by
  have he : GHomotopyEquivalent G (Quotient.out (mk (G := G) X) : GSpaceCat G) X :=
    mk_eq_mk.mp (Quotient.out_eq _)
  have hd := he.hasDimensions h H hc
  have hn : ∃ n, HasIndex (fixedPoints H (Quotient.out (mk (G := G) X) : GSpaceCat G)) n := ⟨_, hd⟩
  rw [index, dite_eq_left hn]
  exact hn.choose_spec.unique hd

variable [IsTopologicalGroup G]

/-- The dimension function of a type, on conjugacy classes of closed subgroups (II(10.3)). -/
def dimension (a : sphereTypes G) (c : SubgroupClassSpace G) : ℤ :=
  Quotient.liftOn c (fun H => (index a.1 H.toSubgroup : ℤ)) fun H K h => by
    obtain ⟨g, rfl⟩ := orbitRel_apply.mp h
    obtain ⟨_, X, d, rfl, hd⟩ := a
    have h₁ := index_mk hd (g • K).isClosed
    have h₂ := index_mk hd K.isClosed
    change ((index _ (g • K).toSubgroup : ℕ) : ℤ) = (index _ K.toSubgroup : ℕ)
    refine congrArg _ (h₁.trans (Eq.trans ?_ h₂.symm))
    have hK := SubgroupSpace.toSubgroup_smul g K
    have hc : IsClosed ((K.toSubgroup.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
      rw [← hK]
      exact (g • K).isClosed
    exact (congrArg d hK).trans (hd.conjugate K.toSubgroup g K.isClosed hc).symm

theorem dimension_mk {X : GSpaceCat G} {d : Subgroup G → ℕ} (hX : mk (G := G) X ∈ sphereTypes G)
    (h : HasDimensions X d) (H : SubgroupSpace G) :
    dimension ⟨mk X, hX⟩ (.mk H) = d H.toSubgroup :=
  congrArg _ (index_mk h H.isClosed)

variable (G) in
/-- The dimension homomorphism on types. -/
def dimensionHom : sphereTypes G →+ (SubgroupClassSpace G → ℤ) where
  toFun := dimension
  map_zero' := by
    funext c
    induction c using SubgroupClassSpace.ind with | h H =>
    have h₀ : HasDimensions (G := G) PEmpty.{u + 1} 0 := fun _ _ => ⟨by
      have := HomotopySphere.empty_model
      exact Homeomorph.empty.toHomotopyEquiv⟩
    exact dimension_mk (X := ⟨PEmpty⟩) (sphereTypes G).zero_mem h₀ H
  map_add' := by
    rintro ⟨_, X, d, rfl, hX⟩ ⟨_, Y, d', rfl, hY⟩
    funext c
    induction c using SubgroupClassSpace.ind with | h H =>
    have h₁ : mk (G := G) X ∈ sphereTypes G := ⟨X, d, rfl, hX⟩
    have h₂ : mk (G := G) Y ∈ sphereTypes G := ⟨Y, d', rfl, hY⟩
    refine (dimension_mk (X := ⟨PairJoin X Y⟩) ((sphereTypes G).add_mem h₁ h₂)
      (hX.join hY) H).trans ?_
    change _ = dimension ⟨mk X, h₁⟩ _ + dimension ⟨mk Y, h₂⟩ _
    rw [dimension_mk h₁ hX, dimension_mk h₂ hY]
    exact Nat.cast_add _ _

/-- **The dimension homomorphism** (10.9) on the homotopy representation group of a category. -/
def Dim {A : AddSubmonoid (GHType G)} (hA : A ≤ sphereTypes G) :
    RepGroup A →+ (SubgroupClassSpace G → ℤ) :=
  Algebra.GrothendieckAddGroup.lift ((dimensionHom G).comp (AddSubmonoid.inclusion hA))

theorem Dim_of {A : AddSubmonoid (GHType G)} (hA : A ≤ sphereTypes G) {X : GSpaceCat G}
    (hX : mk (G := G) X ∈ A) {d : Subgroup G → ℕ} (hd : HasDimensions X d) (H : SubgroupSpace G) :
    Dim hA (RepGroup.of ⟨mk X, hX⟩) (.mk H) = d H.toSubgroup :=
  (congrFun (RepGroup.lift_of _ _) _).trans (dimension_mk (hA hX) hd H)

theorem Dim_map {A B : AddSubmonoid (GHType G)} (h : A ≤ B) (hB : B ≤ sphereTypes G) :
    (Dim hB).comp (RepGroup.map h) = Dim (h.trans hB) :=
  RepGroup.hom_ext fun a => by
    rw [AddMonoidHom.comp_apply, RepGroup.map_of, Dim, Dim, RepGroup.lift_of, RepGroup.lift_of]
    rfl

section Continuous

variable [CompactSpace G] [T2Space G] [Finite G]

instance : DiscreteTopology (SubgroupClassSpace G) := by
  have : Finite (SubgroupSpace G) := Finite.of_injective _ SubgroupSpace.toSubgroup_injective
  have : Finite (SubgroupClassSpace G) := Finite.of_surjective _ SubgroupClassSpace.mk_surjective
  infer_instance

/-- **The dimension homomorphism** (10.9) of a finite group, with values in the group
`C(ψ(G), ℤ)` of continuous functions. -/
def continuousDim {A : AddSubmonoid (GHType G)} (hA : A ≤ sphereTypes G) :
    RepGroup A →+ C(SubgroupClassSpace G, ℤ) where
  toFun x := ⟨Dim hA x, continuous_of_discreteTopology⟩
  map_zero' := ContinuousMap.ext fun c => congrFun (map_zero (Dim hA)) c
  map_add' x y := ContinuousMap.ext fun c => congrFun (map_add (Dim hA) x y) c

theorem ker_continuousDim {A : AddSubmonoid (GHType G)} (hA : A ≤ sphereTypes G) :
    (continuousDim hA).ker = (Dim hA).ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  exact ⟨fun h => funext fun c => DFunLike.congr_fun h c,
    fun h => ContinuousMap.ext fun c => congrFun h c⟩

end Continuous

/-! ### Orientation behaviour -/

/-- The orientation behaviour of a G-homotopy type at `H`. -/
def orientation (H : Subgroup G) (a : GHType G) : NormalizerQuotient H →* ℤˣ :=
  orientationBehaviour (Quotient.out a : GSpaceCat G) H (index a H)

omit [IsTopologicalGroup G] in
theorem orientation_mk {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {d : Subgroup G → ℕ} (h : HasDimensions X d) {H : Subgroup G} (hc : IsClosed (H : Set G)) :
    orientation H (mk X) = orientationBehaviour X H (d H) := by
  rw [orientation, index_mk h hc]
  exact orientationBehaviour_congr (mk_eq_mk.mp (Quotient.out_eq _)) H _

/-- The orientation homomorphism on types. -/
def orientationHom (H : Subgroup G) (hc : IsClosed (H : Set G)) :
    sphereTypes G →+ Additive (NormalizerQuotient H →* ℤˣ) where
  toFun a := .ofMul (orientation H a.1)
  map_zero' := by
    have h₀ : HasDimensions (G := G) PEmpty.{u + 1} 0 := fun _ _ => ⟨by
      have := HomotopySphere.empty_model
      exact Homeomorph.empty.toHomotopyEquiv⟩
    exact congrArg _ ((orientation_mk h₀ hc).trans (orientationBehaviour_of_isEmpty _))
  map_add' := by
    rintro ⟨_, X, d, rfl, hX⟩ ⟨_, Y, d', rfl, hY⟩
    refine congrArg Additive.ofMul ((orientation_mk (hX.join hY) hc).trans ?_)
    change _ = orientation H (mk X) * orientation H (mk Y)
    rw [orientation_mk hX hc, orientation_mk hY hc]
    exact orientationBehaviour_join (hX H hc) (hY H hc)

/-- **The orientation homomorphism** `e_H` (10.11), written additively in the source. -/
def orientationMap {A : AddSubmonoid (GHType G)} (hA : A ≤ sphereTypes G) (H : Subgroup G)
    (hc : IsClosed (H : Set G)) : RepGroup A →+ Additive (NormalizerQuotient H →* ℤˣ) :=
  Algebra.GrothendieckAddGroup.lift ((orientationHom H hc).comp (AddSubmonoid.inclusion hA))

omit [IsTopologicalGroup G] in
theorem orientationMap_of {A : AddSubmonoid (GHType G)} (hA : A ≤ sphereTypes G) {X : GSpaceCat G}
    (hX : mk (G := G) X ∈ A) {d : Subgroup G → ℕ} (hd : HasDimensions X d) (H : Subgroup G)
    (hc : IsClosed (H : Set G)) : (orientationMap hA H hc (RepGroup.of ⟨mk X, hX⟩)).toMul =
      orientationBehaviour X H (d H) :=
  (congrArg Additive.toMul (RepGroup.lift_of _ _)).trans (orientation_mk hd hc)

end TopComb.HomotopyRep
