module

public import TopComb.BurnsideRingLie.GhostBasis
public import TopComb.BurnsideRing.Basic

/-!
# Comparison with the Burnside ring of a finite group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), p. 241: for a finite group `G` the ring
`A(G)` of Section IV.2, defined by finite `G`-complexes, is isomorphic to the ring of I.(2.18),
defined by finite `G`-sets.

* `LieBurnsideRing.finiteEquiv`: the ring isomorphism from `BurnsideRing G` to `LieBurnsideRing G`;
  it is compatible with the homomorphisms `φ_H` (`mark_finiteEquiv`) and maps `[G/H]` to `[G/H]`
  (`finiteEquiv_classOf_quotient`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Manifold

open scoped ContDiff

namespace TopComb

/-- A finite discrete group is a compact Lie group of dimension `0`. -/
theorem isFiniteDimRealLieGroup_of_finite {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : TopologicalGroup.IsFiniteDimRealLieGroup G := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ G := IsManifold.of_discreteTopology _
  have : LieGroup (𝓡 0) ∞ G :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  exact isFiniteDimRealLieGroup_of_lieGroup (𝓡 0) G

namespace LieBurnsideRing

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

omit hG in
/-- The space `ψ(G)` of a finite group is discrete. -/
theorem discreteTopology_subgroupClassSpace : DiscreteTopology (SubgroupClassSpace G) := by
  have := Finite.of_injective _ (SubgroupClassSpace.toOrbitType_injective (G := G))
  infer_instance

variable (G) in
/-- The marks of the elements of the Burnside ring of the finite group `G`, as functions on
`ψ(G)`. -/
def finiteMarks : BurnsideRing G →+* LocallyConstant (SubgroupClassSpace G) ℤ :=
  have := discreteTopology_subgroupClassSpace (G := G)
  { toFun := fun x => 
      ⟨fun c => BurnsideRing.ghostHom x c.toOrbitType, IsLocallyConstant.of_discrete _⟩
    map_one' := LocallyConstant.ext fun c => by
      change BurnsideRing.ghostHom (1 : BurnsideRing G) c.toOrbitType = 1
      rw [map_one, Pi.one_apply]
    map_mul' := fun x y => LocallyConstant.ext fun c => by
      change BurnsideRing.ghostHom (x * y) _ = _
      rw [map_mul, Pi.mul_apply]
      rfl
    map_zero' := LocallyConstant.ext fun c => by
      change BurnsideRing.ghostHom (0 : BurnsideRing G) c.toOrbitType = 0
      rw [map_zero, Pi.zero_apply]
    map_add' := fun x y => LocallyConstant.ext fun c => by
      change BurnsideRing.ghostHom (x + y) _ = _
      rw [map_add, Pi.add_apply]
      rfl }

omit hG in
/-- The value of `finiteMarks G x` at `(H)` is `φ_H(x)`. -/
theorem finiteMarks_apply (x : BurnsideRing G) (H : SubgroupSpace G) :
    finiteMarks G x (.mk H) = BurnsideRing.mark H.toSubgroup x :=
  BurnsideRing.ghostHom_apply_mk x H.toSubgroup

omit hG in
/-- An element of the Burnside ring of a finite group is determined by its marks. -/
theorem finiteMarks_injective : Function.Injective (finiteMarks G) := fun x y h =>
  BurnsideRing.ext_mark fun H => by
    let K : SubgroupSpace G := SubgroupSpace.mk H (isClosed_discrete _)
    have h₁ := LocallyConstant.congr_fun h (SubgroupClassSpace.mk K)
    rw [finiteMarks_apply, finiteMarks_apply] at h₁
    exact h₁

/-- The finite `G`-set `G/H` and the finite `G`-complex `G/H` have the same marks. -/
theorem finiteMarks_classOf_quotient (H : SubgroupSpace G) :
    finiteMarks G (BurnsideRing.classOf (G ⧸ H.toSubgroup)) = (orbit H).1 := by
  refine LocallyConstant.ext fun c => ?_
  have hcl : IsClosed (H.toSubgroup : Set G) := H.isClosed_toSubgroup
  have h₁ : fixedEulerChar c.rep.toSubgroup (G ⧸ H.toSubgroup) =
      Nat.card (fixedPointsSet c.rep.toSubgroup (G ⧸ H.toSubgroup)) :=
    fixedEulerChar_eq_card _
  have h₂ := (finiteMarks_apply (BurnsideRing.classOf (G ⧸ H.toSubgroup)) c.rep).trans
    (BurnsideRing.mark_classOf _ _)
  rw [c.mk_rep] at h₂
  rw [h₂, ← h₁, ← mark_orbit, mark_apply, c.mk_rep]

/-- The marks of the elements of the Burnside ring of a finite group belong to `A(G)`. -/
theorem finiteMarks_mem (x : BurnsideRing G) : finiteMarks G x ∈ burnsideSubring G := by
  have h : x ∈ Submodule.span ℤ (range (BurnsideRing.basis (G := G))) :=
    BurnsideRing.basis.mem_span x
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨o, rfl⟩ := hx
    rw [← OrbitType.mk_out o, BurnsideRing.basis_apply_mk]
    exact finiteMarks_classOf_quotient (SubgroupSpace.mk o.out (isClosed_discrete _)) ▸
      (orbit _).2
  | zero => exact map_zero (finiteMarks G) ▸ zero_mem _
  | add x y _ _ hx hy => exact map_add (finiteMarks G) x y ▸ add_mem hx hy
  | smul n x _ hx => exact map_zsmul (finiteMarks G) n x ▸ zsmul_mem hx n

/-- The functions given by the marks of finite `G`-sets are exactly the elements of `A(G)`. -/
theorem range_finiteMarks : (finiteMarks G).range = burnsideSubring G := by
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨x, rfl⟩
    exact finiteMarks_mem x
  · suffices h : ∀ y : LieBurnsideRing G, y.1 ∈ (finiteMarks G).range from h ⟨z, hz⟩
    intro y
    have h : y ∈ Submodule.span ℤ (range (basis G)) := (basis G).mem_span y
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, rfl⟩ := hy
      rw [basis_apply, ← finiteMarks_classOf_quotient]
      exact RingHom.mem_range_self _ _
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul n x _ hx => exact zsmul_mem hx n

variable (G) in
/-- **The two definitions of the Burnside ring of a finite group** (tom Dieck, *Transformation
Groups*, p. 241): the ring of the classes of finite `G`-sets is isomorphic to the ring of the
classes of finite `G`-complexes. -/
def finiteEquiv : BurnsideRing G ≃+* LieBurnsideRing G :=
  .ofBijective ((finiteMarks G).codRestrict (burnsideSubring G) finiteMarks_mem)
    ⟨fun _ _ h => finiteMarks_injective (congrArg Subtype.val h), fun ⟨z, hz⟩ => by
      rw [← range_finiteMarks] at hz
      obtain ⟨x, rfl⟩ := hz
      exact ⟨x, rfl⟩⟩

/-- The isomorphism `finiteEquiv G` is compatible with the homomorphisms `φ_H`. -/
theorem mark_finiteEquiv (H : SubgroupSpace G) (x : BurnsideRing G) :
    mark H (finiteEquiv G x) = BurnsideRing.mark H.toSubgroup x := finiteMarks_apply x H

/-- The isomorphism `finiteEquiv G` maps `[G/H]` to `[G/H]`. -/
theorem finiteEquiv_classOf_quotient (H : SubgroupSpace G) :
    finiteEquiv G (BurnsideRing.classOf (G ⧸ H.toSubgroup)) = orbit H :=
  Subtype.ext (finiteMarks_classOf_quotient H)

end LieBurnsideRing

end TopComb
