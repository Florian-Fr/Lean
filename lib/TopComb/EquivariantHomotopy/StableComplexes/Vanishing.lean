module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.EquivariantExcision
public import TopComb.EquivariantHomotopy.StableStemSplitting.GSetClasses

/-!
# Vanishing of stable maps into spaces with path connected fixed point sets

Let `G` be a finite group and `C` a pointed Hausdorff `G`-space such that the fixed point sets `C^H`
are path connected and well pointed. Then `(S^V ∧ C)^H` has trivial homotopy groups up to the
dimension of `V^H`, by the suspension theorem. Hence each pointed `G`-map `S^V → S^V ∧ C` is
null-homotopic (`TopComb.pointedHomotopic_const_of_piVanishBelow`), and the group `ω₀ᴳ(S⁰; C)`
vanishes (`TopComb.StableClasses.eq_zero_of_pathConnected`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti unitInterval

namespace TopComb

universe v

/-- A space with one point has trivial homotopy groups. -/
theorem piVanishBelow_of_subsingleton (n : ℕ) (X : Type*) [TopologicalSpace X] [Nonempty X]
    [Subsingleton X] : PiVanishBelow n X := by
  refine ⟨inferInstance, fun k _ x ↦ ⟨fun a b ↦ ?_⟩⟩
  induction a using Quotient.inductionOn with | _ p => ?_
  induction b using Quotient.inductionOn with | _ p' => ?_
  exact congrArg _ (GenLoop.ext _ _ fun _ ↦ Subsingleton.elim _ _)

variable {G : Type v} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

section Maps

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousConstSMul G V]

/-- **Maps on a representation sphere**: if the homotopy groups of `Z^H` vanish in the dimensions
`≤ dim V^H`, for each subgroup `H`, then each pointed `G`-map `S^V → Z` is null-homotopic. -/
theorem pointedHomotopic_const_of_piVanishBelow {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] {z₀ : Z} (hz₀ : ∀ g : G, g • z₀ = z₀)
    (hZ : ∀ H : Subgroup G,
      PiVanishBelow (finrank ℝ (repFixed V H) + 1) (MulAction.fixedPoints H Z))
    (f : PointedEquivariantMap G (OnePoint V) Z ∞ z₀) :
    PointedEquivariantHomotopic f (.const ∞ hz₀) := by
  have hV : ContinuousSMul G (OnePoint V) := continuousSMul_of_discreteTopology G _
  obtain ⟨K, hK⟩ := RepSphere.exists_pointedGCWComplex_onePoint G V
  let p : PointedEquivariantMap G Z PUnit.{1} z₀ PUnit.unit :=
    ⟨⟨⟨fun _ ↦ PUnit.unit, continuous_const⟩, fun _ _ ↦ rfl⟩, rfl⟩
  have hdim : K.DimLT fun H ↦ ((finrank ℝ (repFixed V H) + 1 : ℕ) : ℕ∞) := fun n x hx hx' ↦
    Nat.cast_lt.2 (Nat.lt_succ_of_le (Nat.cast_le.1 (K.dimLE_finrank_repFixed hK n x hx hx')))
  have hp : IsNuEquivalence p.1.toContinuousMap p.1.map_smul
      fun H ↦ ((finrank ℝ (repFixed V H) + 1 : ℕ) : ℕ∞) := fun H _ m hm ↦ by
    have : Nonempty (MulAction.fixedPoints H PUnit.{1}) := ⟨⟨PUnit.unit, fun _ ↦ rfl⟩⟩
    exact USusp.isNConnected_of_piVanishBelow ((hZ H).mono (Nat.cast_le.1 hm))
      (piVanishBelow_of_subsingleton _ _) _
  exact Quotient.exact ((K.bijective_pointedPostcomp hdim p hz₀ hp).1
    (a₁ := .mk f) (a₂ := .mk (.const ∞ hz₀)) rfl)

end Maps

namespace StableClasses

variable {C : Type*} [TopologicalSpace C] [T2Space C] [MulAction G C] [ContinuousSMul G C] {c₀ : C}

/-- **Vanishing of** `ω₀ᴳ(S⁰; C)` for a pointed Hausdorff `G`-space `C` whose fixed point sets `C^H`
are path connected and well pointed. -/
theorem eq_zero_of_pathConnected (hc₀ : ∀ g : G, g • c₀ = c₀)
    (h : ∀ H : Subgroup G, HasHomotopyExtensionProperty
      ({fixedBase H hc₀} : Set (MulAction.fixedPoints H C)))
    (hC : ∀ H : Subgroup G, PathConnectedSpace (MulAction.fixedPoints H C))
    (z : StableClasses (ZeroSphere.fix.{0} G) hc₀) : z = 0 := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  induction c using Quotient.inductionOn with
  | h f =>
  have : SMulCommClass G ℝ M.Space := ⟨fun g r v ↦ by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]⟩
  have : ContinuousConstSMul G M.Space :=
    ⟨fun g ↦ (DistribSMul.toLinearMap ℂ M.Space g).continuous_of_finiteDimensional⟩
  have : ContinuousSMul G (RepSuspension G M.Space hc₀) := inferInstance
  let e := smashZeroSphere.{0} G M.Space
  have he : ∀ (g : G) v, e (g • v) = g • e v := fun _ _ ↦ rfl
  have he0 : e ∞ = Smash.base := Smash.mk_left _
  let f' : PointedEquivariantMap G (OnePoint M.Space) (RepSuspension G M.Space hc₀) ∞ Smash.base :=
    ⟨⟨⟨fun v ↦ f.1 (e v), f.1.continuous.comp e.continuous⟩, fun g v ↦ by
      change f.1 (e (g • v)) = g • f.1 (e v)
      rw [he, f.1.map_smul]⟩, (congrArg f.1 he0).trans f.2⟩
  obtain ⟨K, hK⟩ := pointedHomotopic_const_of_piVanishBelow M.Space Smash.smul_base (fun H ↦ by
    have := piVanishBelow_repSuspension (V := M.Space) hc₀ H (m := 1) (h H)
      (piVanishBelow_of_basepoint (fixedBase H hc₀) fun k hk ↦ by omega)
    rwa [add_comm] at this) f'
  have he' : ∀ (g : G) z, e.symm (g • z) = g • e.symm z := fun g z ↦ by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  have hf : PointedEquivariantHomotopic f (.const Smash.base Smash.smul_base) := ⟨{
    toFun := fun p ↦ K (p.1, e.symm p.2)
    continuous_toFun := K.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
    map_zero_left := fun z ↦ (K.apply_zero _).trans (congrArg f.1 (e.apply_symm_apply z))
    map_one_left := fun z ↦ K.apply_one _
    prop' := fun t g z ↦ by
      change K (t, e.symm (g • z)) = g • K (t, e.symm z)
      rw [he']
      exact K.map_smul t g _ }, fun t ↦ by
    change K (t, e.symm Smash.base) = _
    rw [← he0, e.symm_apply_apply]
    exact hK t⟩
  exact (congrArg stableClass (Quotient.sound hf)).trans stableClass_zeroClass

end StableClasses

/-! ### The groups `ω₀ᴳ(X⁺)` -/

section Plus

variable (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X]

/-- **The group** `ω₀ᴳ(X⁺) = ω₀ᴳ(S⁰; X⁺)` of a `G`-space `X`. -/
abbrev PlusClasses : Type _ :=
  StableClasses (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := X))

variable {G X} {X' : Type*} [TopologicalSpace X'] [MulAction G X']

/-- The homomorphism `ω₀ᴳ(X⁺) → ω₀ᴳ(X'⁺)` of a `G`-map `X → X'`. -/
def plusHom (φ : EquivariantMap G X X') : PlusClasses G X →+ PlusClasses G X' :=
  StableClasses.mapHom (.id G _) (AddBasepoint.map φ)

theorem plusHom_apply (φ : EquivariantMap G X X') (z : PlusClasses G X) :
    plusHom φ z = StableClasses.map (.id G _) (AddBasepoint.map φ) z := rfl

/-- The elements `x(f)` are natural. -/
theorem plusHom_pointClass [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (φ : EquivariantMap G X X') (K : Subgroup G) (x : X) (hx : ∀ k ∈ K, k • x = x) :
    plusHom φ (pointClass.{0} K x hx) = pointClass K (φ x) fun k hk ↦
      (φ.map_smul k x).symm.trans (congrArg φ (hx k hk)) :=
  map_pointClass K x hx φ

end Plus

end TopComb
