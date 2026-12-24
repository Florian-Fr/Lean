module

public import TopComb.BurnsideRingLie.Restriction.PowerOperation
public import Mathlib.Topology.Separation.Connected

/-!
# Reduction to finite groups

Let `G` be a compact Lie group. For a closed subgroup `H` with identity component `H₀` the group
`H/H₀` is finite, and `χ(X^H) = χ((X^{H₀})^{H/H₀})`. Thus the elements of the Burnside ring `A(G)`
are determined by their images under the ring homomorphisms `A(G) → A(H/H₀)`, `[X] ↦ [X^{H₀}]`.
These homomorphisms are compatible with the operations `(M, X) ↦ (M × X^ι)/K` of T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), (2.19) (p. 246), so that identities between such
operations follow from the case of finite groups.

* `LieBurnsideRing.res_powerOperation`: `α^*(a · b) = a · α^*(b)`;
* `LieBurnsideRing.weylFixed_powerOperation`: `φ̃_H(a · b) = a · φ̃_H(b)` for a connected closed
  subgroup `H`;
* `LieBurnsideRing.componentHom H : A(G) → A(H/H₀)`, with `mark_top_componentHom` and
  `ext_componentHom`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Equiv

namespace TopComb

open Cech

namespace LieBurnsideRing

variable {K G ι : Type} [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
  [Finite ι] (ρ : K →* Perm ι) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The operation is natural for restriction** along a homomorphism `α : G' → G`:
`α^*(a · b) = a · α^*(b)`. -/
theorem res_powerOperation {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G'] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G')]
    (α : G' →* G) (hα : Continuous α) (a : LieBurnsideRing K) (b : LieBurnsideRing G) :
    res α hα (powerOperation ρ b a) = powerOperation ρ (res α hα b) a := by
  obtain ⟨M, rfl⟩ := ofGENR_surjective a
  obtain ⟨X, rfl⟩ := ofGENR_surjective b
  rw [res_ofGENR, powerOperation_ofGENR, powerOperation_ofGENR, res_ofGENR]
  refine ofGENR_eq_iff.2 fun H _ => fixedEulerChar_congr H
    (Homeomorph.refl (PowerQuotient ρ M X)) fun g y => ?_
  obtain ⟨m, z, rfl⟩ := PowerQuotient.mk_surjective y
  rfl

/-- **The operation is natural for fixed point sets of connected groups**: for a connected closed
subgroup `H`, `φ̃_H(a · b) = a · φ̃_H(b)`. In terms of spaces,
`((M × X^ι)/K)^H = (M × (X^H)^ι)/K`. -/
theorem weylFixed_powerOperation (H : SubgroupSpace G) (hH : IsPreconnected (H : Set G))
    (a : LieBurnsideRing K) (b : LieBurnsideRing G) :
    weylFixed H (powerOperation ρ b a) = powerOperation ρ (weylFixed H b) a := by
  obtain ⟨M, rfl⟩ := ofGENR_surjective a
  obtain ⟨X, rfl⟩ := ofGENR_surjective b
  rw [weylFixed_ofGENR, powerOperation_ofGENR, powerOperation_ofGENR, weylFixed_ofGENR]
  have := X.isGENR.continuousSMul
  have := X.isGENR.isENR.metrizableSpace
  let Z := M.powerQuotient ρ X
  let Y := X.weylFixed H
  have := (Z.weylFixed H).isGENR.isENR.metrizableSpace
  -- a point `[m, z]` is fixed by `H` only if all `z i` are
  have hfix : ∀ (m : M) (z : ι → X), (∀ h ∈ H.toSubgroup, h • (PowerQuotient.mk m z :
      PowerQuotient ρ M X) = PowerQuotient.mk m z) → ∀ i, ∀ h ∈ H.toSubgroup, h • z i = z i := by
    intro m z hz i h hh
    have himage : IsPreconnected ((fun g : G => g • z i) '' (H : Set G)) :=
      hH.image _ (continuous_id.smul continuous_const).continuousOn
    have hfin : ((fun g : G => g • z i) '' (H : Set G)).Finite := by
      refine (finite_range fun k : K => z (ρ k i)).subset ?_
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨k, -, hk⟩ := PowerQuotient.mk_eq_mk.1 (hz g hg)
      exact ⟨k, hk i⟩
    by_contra hne
    exact himage.infinite_of_nontrivial ⟨_, ⟨h, hh, rfl⟩, _, ⟨1, H.toSubgroup.one_mem, rfl⟩, by
      dsimp only
      rwa [one_smul]⟩ hfin
  let V := fixedSubMulAction H.toSubgroup X
  let j : M × (ι → V) → M × (ι → X) := fun p => (p.1, fun i => (p.2 i : X))
  have hj : Continuous j := continuous_fst.prodMk (continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  let q : M × (ι → V) → fixedSubMulAction H.toSubgroup (PowerQuotient ρ M X) := fun p =>
    ⟨PowerQuotient.mk (j p).1 (j p).2, fun h hh =>
      congrArg (PowerQuotient.mk p.1) (funext fun i => (p.2 i).2 h hh)⟩
  have hq : Continuous q := ((PowerQuotient.isQuotientMap_mk (ρ := ρ) (M := M)
    (X := X)).continuous.comp hj).subtype_mk _
  have hqs : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨m, z, rfl⟩ := PowerQuotient.mk_surjective y
    exact ⟨(m, fun i => ⟨z i, hfix m z hy i⟩), rfl⟩
  have : CompactSpace V := Y.compact
  have : T2Space (fixedSubMulAction H.toSubgroup (PowerQuotient ρ M X)) :=
    inferInstanceAs (T2Space (Z.weylFixed H))
  obtain ⟨e, he⟩ := (hq.isClosedMap.isQuotientMap hq hqs).exists_homeomorph
    (PowerQuotient.isQuotientMap_mk (ρ := ρ) (M := M) (X := V)) fun p p' => by
      refine Subtype.ext_iff.trans (PowerQuotient.mk_eq_mk.trans (Iff.trans ?_
        PowerQuotient.mk_eq_mk.symm))
      exact exists_congr fun k => and_congr Iff.rfl (forall_congr' fun i => Subtype.ext_iff.symm)
  refine ofGENR_eq_iff.2 fun L _ => fixedEulerChar_congr L (X := Z.weylFixed H)
    (Y := M.powerQuotient ρ Y) e fun w y => ?_
  obtain ⟨p, rfl⟩ := hqs y
  induction w using QuotientGroup.induction_on with | H n => ?_
  exact (he (p.1, fun i => n • p.2 i)).trans
    (congrArg (fun y : M.powerQuotient ρ Y => (n : NormalizerQuotient H.toSubgroup) • y)
      (he p).symm)

/-! ### The groups `H/H₀` -/

/-- The identity component of a closed subgroup `H` of `G`, as a closed subgroup of `H`. -/
def identityComponent (H : SubgroupSpace G) : SubgroupSpace H.toSubgroup :=
  .mk (Subgroup.connectedComponentOfOne H.toSubgroup) isClosed_connectedComponent

/-- **The group `H/H₀`** of components of a closed subgroup `H`. It is defined as the Weyl group of
`H₀` in `H`. -/
abbrev ComponentGroup (H : SubgroupSpace G) : Type :=
  NormalizerQuotient (identityComponent H).toSubgroup

/-- The group `H/H₀` is finite. -/
instance finite_componentGroup (H : SubgroupSpace G) : Finite (ComponentGroup H) := by
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup
    (fact_isFiniteDimRealLieGroup_subgroupSpace H).out
  have h : Finite (H.toSubgroup ⧸ (identityComponent H).toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ isOpen_connectedComponent
  have : (identityComponent H).toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact inferInstanceAs (Finite (Subgroup.normalizer _ ⧸ Subgroup.subgroupOf _ _))

/-- The group `H/H₀` is discrete. -/
instance discreteTopology_componentGroup (H : SubgroupSpace G) :
    DiscreteTopology (ComponentGroup H) := Finite.instDiscreteTopology

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- The inclusion of a subgroup is continuous. -/
theorem continuous_subgroup_subtype (H : Subgroup G) : Continuous H.subtype :=
  continuous_subtype_val

/-- **The ring homomorphism `A(G) → A(H/H₀)`, `[X] ↦ [X^{H₀}]`.** -/
def componentHom (H : SubgroupSpace G) : LieBurnsideRing G →+* LieBurnsideRing (ComponentGroup H) :=
  (weylFixed (identityComponent H)).comp (res H.toSubgroup.subtype (continuous_subgroup_subtype _))

/-- `χ((X^{H₀})^{H/H₀}) = χ(X^H)`. -/
theorem mark_top_componentHom (H : SubgroupSpace G) (x : LieBurnsideRing G) :
    mark ⊤ (componentHom H x) = mark H x := by
  rw [componentHom, RingHom.comp_apply, mark_weylFixed, mark_res]
  refine congrArg (fun L => mark L x) (SubgroupSpace.toSubgroup_injective ?_)
  ext g
  constructor
  · rintro ⟨h, -, rfl⟩
    exact h.2
  · intro hg
    have hN : (identityComponent H).toSubgroup.Normal :=
      inferInstanceAs (Subgroup.connectedComponentOfOne H.toSubgroup).Normal
    refine ⟨⟨g, hg⟩, ?_, rfl⟩
    exact ⟨⟨⟨g, hg⟩, by rw [Subgroup.normalizer_eq_top]; trivial⟩, Subgroup.mem_top _, rfl⟩

/-- **The elements of `A(G)` are determined by their images in the Burnside rings of the finite
groups `H/H₀`**, for all closed subgroups `H` of `G`. -/
theorem ext_componentHom {x y : LieBurnsideRing G} (h : ∀ H, componentHom H x = componentHom H y) :
    x = y :=
  ext_mark fun H => by rw [← mark_top_componentHom, h, mark_top_componentHom]

/-- The homomorphisms `A(G) → A(H/H₀)` are compatible with the operations. -/
theorem componentHom_powerOperation (H : SubgroupSpace G) (a : LieBurnsideRing K)
    (b : LieBurnsideRing G) :
    componentHom H (powerOperation ρ b a) = powerOperation ρ (componentHom H b) a := by
  rw [componentHom, RingHom.comp_apply, RingHom.comp_apply, res_powerOperation,
    weylFixed_powerOperation]
  exact isPreconnected_connectedComponent

end LieBurnsideRing

end TopComb
