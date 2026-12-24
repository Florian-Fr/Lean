module

public import TopComb.TransformationGroups.BorelConnecting.Connecting
public import TopComb.TransformationGroups.FundamentalOrbitSequence

/-!
# The first square of the comparison with the homotopy sequence of the Borel fibration

Let `x` be an object of the fundamental category of a `G`-space, `W` the group of automorphisms of
its orbit which preserve the component of `x`, and `X(x)` the space of equivariant maps. The group
`W` acts on `X(x)` from the right. T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 76,
compares the exact sequence I.(10.10) with the homotopy sequence of `X(x) → E W ×_W X(x) → B W`.
Here the first square

`π₁(W) → π₁(X(x))`, `π₂(B W) → π₁(X(x))`

is considered. With the connecting isomorphism `∂ : π₂(B W) ≅ π₁(W)` of `W → E W → B W`, the
connecting homomorphism of the Borel fibration is `a ↦ ev (∂ a)⁻¹`, where `ev` is the first map of
(10.10). So the square commutes for the isomorphism `w ↦ ∂⁻¹(w⁻¹)`.

* `TopComb.FundamentalOrbit.borelConnecting`: the connecting homomorphism `π₂(B W) → π₁(X(x))`;
* `TopComb.FundamentalOrbit.groupConnecting`: the isomorphism `∂ : π₂(B W) ≅ π₁(W)`;
* `TopComb.FundamentalOrbit.borelConnecting_eq`: the comparison with its sign;
* `TopComb.FundamentalOrbit.exact_borelConnecting`, `TopComb.FundamentalOrbit.exact_includeFibre`,
  `TopComb.FundamentalOrbit.surjective_map_bundle`: exactness of the sequence of the fibration.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti
open scoped unitInterval Topology.Homotopy

universe u

namespace TopComb.FundamentalOrbit

open OrbitLoops

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (x : FundamentalOrbit G X)

/-- The second homotopy group of the base of the Borel fibration. -/
abbrev BasePi2 := π_ 2 (MilnorJoin.Base x.W) (proj x.W (vertex x.W))

/-- The connecting homomorphism `π₂(B W) → π₁(X(x))` of the Borel fibration (10.11). -/
def borelConnecting : x.BasePi2 →* x.Loops := connecting x.W x.point.map

/-- The group of component automorphisms and its opposite have the same fundamental group. -/
def unopLoops : FundamentalGroup x.W 1 ≃* FundamentalGroup x.ComponentAut 1 :=
  HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans
    ((HomotopyGroup.homeomorphMulEquivOfEq MulOpposite.opHomeomorph.symm rfl).trans
      HomotopyGroup.pi1MulEquivFundamentalGroup)

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
theorem unopLoops_apply (r : FundamentalGroup x.W 1) : x.unopLoops r = FundamentalGroup.mapOfEq
    (⟨MulOpposite.unop, MulOpposite.continuous_unop⟩ : C(x.W, x.ComponentAut)) rfl r :=
  (pi1MulEquiv_map _ _ _).trans (congrArg _ (MulEquiv.apply_symm_apply _ r))

/-- The connecting isomorphism `∂ : π₂(B W) ≅ π₁(W)` of the universal bundle `W → E W → B W`. -/
def groupConnecting : x.BasePi2 ≃* FundamentalGroup x.ComponentAut 1 :=
  (OrbitLoops.groupConnecting x.W).trans x.unopLoops

omit [ContinuousSMul G X] in
/-- **Description of `∂` by squares**: if `Λ` is a square in `E W` which is constant for `s = 0`,
`t = 0` and `t = 1`, and `Λ(1, t) = v γ(t)` for a loop `γ` in `W`, then the class of the image of
`Λ` in `B W` goes to the class of `γ`. -/
theorem groupConnecting_mk (γ : Path (1 : x.ComponentAut) 1) (Λ : C(I × I, MilnorJoin x.W))
    (h₀ : ∀ t, Λ (0, t) = vertex x.W) (hl : ∀ s, Λ (s, 0) = vertex x.W)
    (hr : ∀ s, Λ (s, 1) = vertex x.W) (h₁ : ∀ t, Λ (1, t) = MulOpposite.op (γ t) • vertex x.W)
    (c : Ω^ (Fin 2) (MilnorJoin.Base x.W) (proj x.W (vertex x.W)))
    (hc : ∀ t, c t = proj x.W (Λ (t 0, t 1))) :
    x.groupConnecting ⟦c⟧ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  let γ' : Path (1 : x.W) 1 := γ.map MulOpposite.continuous_op
  refine (congrArg x.unopLoops (OrbitLoops.groupConnecting_mk γ' Λ h₀ hl hr h₁ c hc)).trans ?_
  rw [unopLoops_apply, FundamentalGroup.mapOfEq_apply]
  rfl

omit [ContinuousSMul G X] in
/-- **The first square of I.(10.12), with its sign**: the connecting homomorphism of the Borel
fibration is `a ↦ ev (∂ a)⁻¹`. -/
theorem borelConnecting_eq (a : x.BasePi2) :
    x.borelConnecting a = x.evaluateHom (x.groupConnecting a)⁻¹ := by
  let q := OrbitLoops.groupConnecting x.W a
  have h1 (r : FundamentalGroup x.W 1) : x.evaluateHom (x.unopLoops r) =
      FundamentalGroup.mapOfEq (orbitMap x.W x.point.map) (orbitMap_one _) r := by
    obtain ⟨r, rfl⟩ := HomotopyGroup.pi1MulEquivFundamentalGroup.surjective r
    let u : C(x.W, x.ComponentAut) := ⟨MulOpposite.unop, MulOpposite.continuous_unop⟩
    have h2 : x.unopLoops (HomotopyGroup.pi1MulEquivFundamentalGroup r) =
        HomotopyGroup.pi1MulEquivFundamentalGroup (HomotopyGroup.map u rfl r) :=
      congrArg (fun s ↦ HomotopyGroup.pi1MulEquivFundamentalGroup (HomotopyGroup.map u rfl s))
        (MulEquiv.symm_apply_apply _ r)
    have h3 (s : FundamentalGroup x.ComponentAut 1) : x.evaluateHom s =
        FundamentalGroup.mapOfEq x.evaluate (rfl : x.evaluate 1 = x.point.map) s := by
      rw [FundamentalGroup.mapOfEq_apply]
      exact End.ext (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
    rw [h2, h3, ← pi1MulEquiv_map, ← pi1MulEquiv_map, HomotopyGroup.map_comp_apply]
    rfl
  exact (connecting_eq x.point.map a).trans ((h1 q⁻¹).symm.trans
    (congrArg x.evaluateHom (map_inv x.unopLoops q)))

/-- The isomorphism `β₁ : π₁(W) ≅ π₂(B W)`, `w ↦ ∂⁻¹(w⁻¹)`. -/
def pi2Equiv : FundamentalGroup x.ComponentAut 1 ≃* x.BasePi2 :=
  x.groupConnecting.symm.trans (MulEquiv.inv x.BasePi2)

omit [ContinuousSMul G X] in
theorem groupConnecting_pi2Equiv (w : FundamentalGroup x.ComponentAut 1) :
    x.groupConnecting (x.pi2Equiv w) = w⁻¹ := by
  change x.groupConnecting (x.groupConnecting.symm w)⁻¹ = _
  rw [map_inv x.groupConnecting, MulEquiv.apply_symm_apply]

omit [ContinuousSMul G X] in
/-- **The first square commutes** for `β₁(w) = ∂⁻¹(w⁻¹)`. -/
theorem compare_connecting (w : FundamentalGroup x.ComponentAut 1) :
    x.borelConnecting (x.pi2Equiv w) = x.evaluateHom w := by
  rw [borelConnecting_eq, groupConnecting_pi2Equiv, inv_inv]

/-- **Exactness of the sequence of the Borel fibration at `π₁(X(x))`.** -/
theorem exact_borelConnecting : Function.MulExact x.borelConnecting
    (FundamentalGroup.map (includeFibre x.W x.Space) x.point.map) := by
  intro p
  rw [compare_inclusion]
  refine (map_eq_one_iff x.borelEquiv x.borelEquiv.injective).trans
    ((x.exact_evaluate p).trans ⟨?_, ?_⟩)
  · rintro ⟨w, rfl⟩
    exact ⟨_, x.compare_connecting w⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (x.borelConnecting_eq a).symm⟩

/-- **Exactness of the sequence of the Borel fibration at `π₁(E W ×_W X(x))`.** -/
theorem exact_includeFibre : Function.MulExact
    (FundamentalGroup.map (includeFibre x.W x.Space) x.point.map)
    (FundamentalGroup.map (bundle x.W x.Space) x.borelPoint) := by
  intro q
  obtain ⟨a, rfl⟩ := x.borelEquiv.surjective q
  rw [compare_projection]
  refine (map_eq_one_iff x.baseEquiv x.baseEquiv.injective).trans
    ((x.discrete_exact.2.1 a).trans ⟨?_, ?_⟩)
  · rintro ⟨p, rfl⟩
    exact ⟨p, x.compare_inclusion p⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, x.borelEquiv.injective ((x.compare_inclusion p).symm.trans hp)⟩

/-- The projection of the Borel fibration is surjective on fundamental groups. -/
theorem surjective_map_bundle :
    Function.Surjective (FundamentalGroup.map (bundle x.W x.Space) x.borelPoint) := by
  intro q
  obtain ⟨b, rfl⟩ := x.baseEquiv.surjective q
  obtain ⟨a, rfl⟩ := x.discrete_exact.2.2 b
  exact ⟨x.borelEquiv a, x.compare_projection a⟩

end TopComb.FundamentalOrbit
