module

public import TopComb.EquivariantHomotopy.StableTheories.SetSmash
public import TopComb.EquivariantHomotopy.StableCohomotopy.UnitSphere
public import TopComb.KTheory.EquivariantStable.StableTheory

/-!
# The class of the pointed compact Hausdorff `G`-spaces

Let `G` be a finite group. The class `TopComb.EquivariantStable.compactT2` of all pointed compact
Hausdorff `G`-spaces contains the one-point spaces and is closed under suspensions with complex
representations and with the line, mapping cones, smash products `S⁺ ∧ X` with finite `G`-sets `S`,
smash products `(E₁/E₂) ∧ X` with compact pairs and closed invariant subspaces. Hence the
constructions for stable equivariant cohomology theories which use only these spaces, such as the
module structure over the stable stem and the multiplication by Euler classes, apply to the
equivariant K-theory of compact spaces `TopComb.EquivariantStable.stableK`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (6.8), pp. 144–145, and IV,
Section 10, p. 291.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology

namespace TopComb.EquivariantStable

open EquivariantThom PointedGSpace

universe u v

section Class

variable (G : Type u) [Group G]

/-- The class of the pointed compact Hausdorff `G`-spaces on which each element of `G` acts
continuously. -/
def compactT2 : ObjectProperty (PointedGSpace.{v} G) := fun X ↦ IsCompactT2 X

variable {G}

theorem compactT2_iff {X : PointedGSpace.{v} G} : compactT2 G X ↔ IsCompactT2 X := Iff.rfl

theorem isSuspensionStable_compactT2 :
    IsSuspensionStable (compactT2.{u, v} G) := fun V _ hX ↦ isCompactT2_complexSuspension V hX

theorem containsPoints_compactT2 : ContainsPoints (compactT2.{u, v} G) := fun _ hX ↦
  { compactSpace := inferInstance
    t2Space := inferInstance
    continuousConstSMul := ⟨fun _ ↦ continuous_of_const fun _ _ ↦ hX.elim _ _⟩ }

/-- A closed invariant subspace of a compact Hausdorff `G`-space which contains the base point. -/
theorem isCompactT2_sub {X : PointedGSpace.{v} G} (hX : IsCompactT2 X) (A : SubMulAction G X)
    (hA : X.pt ∈ A) (hc : IsClosed (A : Set X)) : IsCompactT2 (X.sub A hA) :=
  have := hX.compactSpace
  have := hX.t2Space
  have := hX.continuousConstSMul
  { compactSpace := isCompact_iff_compactSpace.1 hc.isCompact
    t2Space := inferInstanceAs (T2Space A)
    continuousConstSMul := ⟨fun g ↦
      ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩ }

/-- The space `Y⁺`, a compact Hausdorff `G`-space `Y` with an additional base point. -/
theorem compactT2_addBasepoint (Y : Type v) [TopologicalSpace Y] [MulAction G Y] [CompactSpace Y]
    [T2Space Y] [ContinuousConstSMul G Y] : compactT2 G (addBasepoint Y) :=
  BurnsideRing.isCompactT2_withBasepoint G Y

end Class

section Smash

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The smash product `(E₁/E₂) ∧ X` of a compact Hausdorff pair and a pointed compact Hausdorff
`G`-space. -/
theorem isCompactT2_relSmash (E : GTopPair G) [CompactSpace E.carrier] [T2Space E.carrier]
    [ContinuousConstSMul G E.carrier] (hE : IsClosed (E.sub : Set E.carrier))
    {X : PointedGSpace.{u} G} (hX : IsCompactT2 X) : IsCompactT2 (relSmash E X) := by
  have := hX.compactSpace
  have := hX.t2Space
  have := hX.continuousConstSMul
  have hcl : IsClosed (relSmashSub E X : Set (E.carrier × X)) :=
    (hE.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)
  refine ⟨⟨?_⟩, AdjunctionSpace.t2Space hcl continuous_const, ⟨fun g ↦ ?_⟩⟩
  · have h : Set.range (Sum.elim (Collapse.mk (relSmashSub E X))
        (fun _ : Unit ↦ Collapse.pt (relSmashSub E X))) = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ by
        rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
        exacts [⟨.inl x, rfl⟩, ⟨.inr (), rfl⟩]
    exact h ▸ isCompact_range (Collapse.continuous_mk.sumElim continuous_const)
  · have h : Continuous fun p : Unit × relSmash E X ↦ g • p.2 :=
      AdjunctionSpace.continuous_prod_iff.2 ⟨Collapse.continuous_mk.comp
        ((continuous_const_smul g).comp continuous_snd),
          (continuous_const : Continuous fun _ : Unit × PUnit ↦ Collapse.pt (relSmashSub E X))⟩
    exact h.comp (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))

variable [Finite G] [DiscreteTopology G]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The unit sphere of a complex representation is a compact Hausdorff space. -/
theorem compactSpace_sphere (V : ComplexRep G) : CompactSpace V.Sphere := by
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (Homeomorph.ulift.isCompact_preimage.2 (V.isCompact_gauge_le 1))
      (isClosed_eq (V.continuous_gauge.comp continuous_uliftDown) continuous_const) ?_)
  exact fun p hp ↦ le_of_eq hp

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The unit sphere of a complex representation is a Hausdorff space. -/
theorem t2Space_sphere (V : ComplexRep G) : T2Space V.Sphere :=
  inferInstanceAs (T2Space {p : ULift.{u} V // V.gauge p.down = 1})

/-- The space `S(V)⁺ ∧ X` for the unit sphere `S(V)` of a complex representation. -/
theorem isCompactT2_sphereSmash (V : ComplexRep G) {X : PointedGSpace.{u} G} (hX : IsCompactT2 X) :
    IsCompactT2 (relSmash (GTopPair.ofSpace V.Sphere) X) :=
  have : CompactSpace (GTopPair.ofSpace V.Sphere : GTopPair G).carrier :=
    compactSpace_sphere V
  have : T2Space (GTopPair.ofSpace V.Sphere : GTopPair G).carrier :=
    t2Space_sphere V
  isCompactT2_relSmash _ isClosed_empty hX

omit [Finite G] in
/-- **The class of the pointed compact Hausdorff `G`-spaces has transfer maps**: it is closed under
suspensions, smash products with finite `G`-sets and mapping cones. -/
theorem isTransferStable_compactT2 : IsTransferStable (compactT2.{u, u} G) where
  suspension := isSuspensionStable_compactT2
  line _ hX := hX.suspension 1
  smash S _ _ _ hX :=
    have : CompactSpace (GTopPair.ofSpace (DiscreteSet S) : GTopPair G).carrier :=
      inferInstanceAs (CompactSpace (DiscreteSet S))
    have : T2Space (GTopPair.ofSpace (DiscreteSet S) : GTopPair G).carrier :=
      inferInstanceAs (T2Space (DiscreteSet S))
    isCompactT2_relSmash _ isClosed_empty hX
  cone f hX hY := hX.cone hY f
  point := containsPoints_compactT2

end Smash

/-! ### The theory on all compact spaces -/

variable (G : Type u) [Group G] [Finite G]

/-- **The equivariant K-theory of all pointed compact Hausdorff `G`-spaces**, as a stable
equivariant cohomology theory with the degrees in `R(G) × ℤ`. -/
abbrev compactK : StableCohomologyTheory.{v, u, max 1 u v} (compactT2.{u, v} G)
    (repRing ℂ G × ℤ) := stableK _ fun _ h ↦ h

end TopComb.EquivariantStable
