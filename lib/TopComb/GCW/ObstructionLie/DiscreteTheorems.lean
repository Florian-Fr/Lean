module

public import TopComb.GCW.ObstructionLie.Classification
public import TopComb.GCW.ObstructionLie.Discrete
public import TopComb.GCW.RealizationImage

/-!
# The theorems of obstruction theory for a discrete group as corollaries

T. tom Dieck, *Transformation Groups*, II(3.10), (3.16) and (3.17). For a discrete group `G` the
trivial subgroup is path connected and has a discrete quotient. The theorems about the cohomology
over the component group then give the theorems about the equivariant cellular cohomology
`H^*(Hom_G(C_*(X, A), M))` of the discrete group, by the comparison of the classes in
`TopComb.GCW.ObstructionLie.Discrete`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval

namespace TopComb.RelGCWComplex

open SkeletonGMap

/-- The trivial subgroup is path connected. -/
theorem pathConnectedSpace_bot {G : Type} [Group G] [TopologicalSpace G] :
    PathConnectedSpace (⊥ : Subgroup G) :=
  (Homeomorph.homeomorphOfUnique PUnit.{1} (⊥ : Subgroup G)).surjective.pathConnectedSpace
    (Homeomorph.homeomorphOfUnique PUnit.{1} (⊥ : Subgroup G)).continuous

/-- A quotient of a discrete group is discrete. -/
theorem discreteTopology_quotient {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (N : Subgroup G) : DiscreteTopology (G ⧸ N) :=
  discreteTopology_iff_forall_isOpen.2 fun _ ↦ isOpen_coinduced.2 (isOpen_discrete _)

attribute [local instance] pathConnectedSpace_bot discreteTopology_quotient

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y]

/-- **II(3.10) for a discrete group, homology coefficients.** The case `n = 1` for a path connected
`Y` with commutative fundamental group is included. -/
theorem obstructionClass_eq_zero_iff_of_hurewiczTarget [Nonempty Y] {n : ℕ}
    (hY : HurewiczTarget Y n) (hs : ∀ j, K.isotropy (n + 1) j = ⊥)
    (hn : ∀ j, K.isotropy n j = ⊥) (a : SkeletonGMap K (Y := Y) n) :
    K.obstructionClass ℤ a = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (n + 1), a.EqOnBelow b.restrictSucc := by
  rw [← K.discreteCohomologyIso_obstructionClass (⊥ : Subgroup G) hY a,
    ← (hY.obstructionTheory (⊥ : Subgroup G)).obstructionClass_eq_zero_iff hs hn a]
  exact map_eq_zero_iff _ (K.discreteCohomologyIso ℤ _ _).toLinearEquiv.injective

/-- **II(3.10) for a discrete group, homotopy coefficients.** -/
theorem simpleObstructionClass_eq_zero_iff_restrictSucc [PathConnectedSpace Y] {d : ℕ}
    (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y) (hs : ∀ j, K.isotropy (d + 3) j = ⊥)
    (hn : ∀ j, K.isotropy (d + 2) j = ⊥) (a : SkeletonGMap K (Y := Y) (d + 2)) :
    K.simpleObstructionClass hY y₀ a = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (d + 3), a.EqOnBelow b.restrictSucc := by
  rw [← K.discreteCohomologyIso_simpleObstructionClass (⊥ : Subgroup G) hY y₀ a,
    ← (SimpleTarget.obstructionTheory (⊥ : Subgroup G) hY y₀).obstructionClass_eq_zero_iff hs hn a]
  exact map_eq_zero_iff _ (K.discreteCohomologyIso ℤ _ _).toLinearEquiv.injective

/-- **II(3.16)(iv) for a discrete group.** -/
theorem exists_gammaExtended_eq [Nonempty Y] {n : ℕ} (hY : HurewiczTarget Y n)
    {a b : SkeletonGMap K (Y := Y) n} (hn : ∀ j, K.isotropy n j = ⊥)
    (hs : ∀ j, K.isotropy (n + 1) j = ⊥) (k : a.BelowHomotopy b) (ha : a.Extendable)
    (v : K.cellularCohomology ℤ (homologyRep G ℤ Y n) n) :
    ∃ b' : SkeletonGMap K (Y := Y) n, b'.EqOnBelow b ∧
      ∃ (k' : a.BelowHomotopy b') (hb' : b'.Extendable),
        (∀ z, k'.homotopy z = k.homotopy z) ∧ k'.gammaExtended ha hb' = v := by
  let e := K.discreteCohomologyIso ℤ (homologyCoefficients (⊥ : Subgroup G) Y n) n
  obtain ⟨b', h, k', hb', hk, hv⟩ := (hY.obstructionTheory (⊥ : Subgroup G)).exists_gamma_eq
    hn hs k ha (e.toLinearEquiv.symm v)
  refine ⟨b', h, k', hb', hk, ?_⟩
  rw [← K.discreteCohomologyIso_gamma (⊥ : Subgroup G) hY k' ha hb', hv]
  exact e.toLinearEquiv.apply_symm_apply v

section Free

variable [Nonempty Y] {m : ℕ} (hY : HurewiczTarget Y (m + 1))
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  {a b : SkeletonGMap K (Y := Y) (m + 1)}

include hY hfree

/-- **II(3.16) for a discrete group, vanishing.** -/
theorem gammaExtended_eq_zero_iff (k : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) :
    k.gammaExtended ha hb = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
      ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = k.atBase t x := by
  rw [← K.discreteCohomologyIso_gamma (⊥ : Subgroup G) hY k ha hb,
    ← (hY.obstructionTheory (⊥ : Subgroup G)).gamma_eq_zero_iff hfree hY.connected k ha hb]
  exact map_eq_zero_iff _ (K.discreteCohomologyIso ℤ _ _).toLinearEquiv.injective

/-- **II(3.17) for a discrete group.** The class of the difference against a fixed extendable map
gives a bijection onto equivariant cellular cohomology. -/
theorem exists_discrete_classification (ha : a.Extendable) :
    ∃ Φ : a.ExtendableClasses ≃ K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 1)) (m + 1),
      ∀ (b : {b : SkeletonGMap K (Y := Y) (m + 1) // b.baseMap = a.baseMap ∧ b.Extendable})
        (k : a.BelowHomotopy b.1), (∀ t x, k.atBase t x = a.baseMap x) →
        Φ (Quotient.mk a.extendableSetoid b) = k.gammaExtended ha b.2.2 := by
  let T := hY.obstructionTheory (⊥ : Subgroup G)
  obtain ⟨Φ, hΦ⟩ := T.exists_classification hfree hY.connected ha
  let e := K.discreteCohomologyIso ℤ (homologyCoefficients (⊥ : Subgroup G) Y (m + 1)) (m + 1)
  refine ⟨Φ.trans e.toLinearEquiv.toEquiv, fun b k hk ↦ ?_⟩
  refine (congrArg e.hom ((hΦ b).trans
    (T.relativeGamma_eq hfree hY.connected ha b.2.2 b.2.1.symm k hk))).trans ?_
  exact K.discreteCohomologyIso_gamma (⊥ : Subgroup G) hY k ha b.2.2

end Free

end TopComb.RelGCWComplex
