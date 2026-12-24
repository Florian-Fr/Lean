module

public import TopComb.EquivariantHomotopy.AdmissibleStable.GradedGroups
public import TopComb.EquivariantHomotopy.StableSplitting.ExactInjective

/-!
# Injectivity from the exact sequence of a mapping cone, for a class of representations

Let `𝒜` be a class of complex representations of a group `G`, `f : X → Y` a pointed `G`-map with
mapping cone `C(f)` and `A` a pointed `G`-space. If `ω₀ᴳ(S¹ ∧ A; Y) → ω₀ᴳ(S¹ ∧ A; C(f))` is
surjective, then `ω₀ᴳ(A; X) → ω₀ᴳ(A; Y)` is injective
(`TopComb.StableClassesOver.mapHom_injective_of_surjective`). For the class of all representations
this is `TopComb.StableClasses.mapHom_injective_of_surjective`. It is used for compact Lie groups
and the class of the continuous representations.

* `TopComb.MappingCone.continuousSMul`: a locally compact group acts continuously on the mapping
  cone of a map between spaces with a continuous action.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti

namespace TopComb

open MappingCone

universe v

variable {G : Type v} [Group G] {A X Y : Type*} [TopologicalSpace A] [MulAction G A] {a₀ : A}
  {ha₀ : ∀ g : G, g • a₀ = a₀} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} (f : PointedEquivariantMap G X Y x₀ y₀)

/-- The action of a locally compact group on a mapping cone is continuous. -/
theorem MappingCone.continuousSMul [TopologicalSpace G] [LocallyCompactSpace G]
    [ContinuousSMul G X] [ContinuousSMul G Y] : ContinuousSMul G (MappingCone hx₀ f) :=
  have : ContinuousSMul G (ConeCylinder X) := ⟨by
    refine Continuous.prodMk (f := fun p : G × (X × I) ↦ p.1 • p.2.1) (g := fun p ↦ p.2.2) ?_ ?_
    · exact continuous_fst.smul (continuous_fst.comp continuous_snd)
    · exact continuous_snd.comp continuous_snd⟩
  AdjunctionSpace.continuousSMul (ConeCylinder.isEquivariantGluing f hx₀)

variable {hx₀}

/-- **Injectivity from the exact sequence**: if `ω₀ᴳ(S¹ ∧ A; Y) → ω₀ᴳ(S¹ ∧ A; C(f))` is surjective,
then `ω₀ᴳ(A; X) → ω₀ᴳ(A; Y)` is injective. The groups are formed with a class of representations. -/
theorem StableClassesOver.mapHom_injective_of_surjective {𝒜 : AdmissibleReps G}
    (hs : Function.Surjective (mapHom (.id G Smash.base) (incl hx₀ f) :
      StableClassesOver 𝒜 (suspBase (TrivialRep G 1) ha₀) hy₀ →+
        StableClassesOver 𝒜 (suspBase (TrivialRep G 1) ha₀) (smul_base hx₀ f))) :
    Function.Injective
      (mapHom (.id G a₀) f : StableClassesOver 𝒜 ha₀ hx₀ →+ StableClassesOver 𝒜 ha₀ hy₀) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  induction z using stableClassOver_induction with | _ V hV c
  rw [mapHom_stableClassOver] at hz
  obtain ⟨U, W, hW, e, he⟩ := exists_stab_eq_zeroClass hz
  rw [← stableClassOver_stab hW e c]
  have hU' : repClassesMap W (.id G a₀) f (stab e.toEquiv e.map_smul c) =
        zeroClass Smash.base Smash.smul_base :=
    (stabClasses_repClassesMap _ e.map_smul _ _ c).symm.trans he
  generalize stab e.toEquiv e.map_smul c = d at hU' ⊢
  induction d using Quotient.inductionOn with
  | h h =>
    have hh : PointedEquivariantHomotopic ((repSmashMap hx₀ hy₀ _ f).comp h)
        (.const Smash.base Smash.smul_base) := by
      have := Quotient.exact hU'
      rwa [repSmashMap_id] at this
    obtain ⟨k, hk⟩ := exists_smashCollapse_homotopic f h hh
    refine injective_suspendHom (A := TrivialRep G 1) (AdmissibleReps.memReal_trivialRep 1) ?_
    obtain ⟨y, hy⟩ := hs (stableClassOver hW (.mk k))
    have h1 : mapHom (.id G Smash.base) (coneCollapse hx₀ f)
        (stableClassOver hW (.mk k) :
          StableClassesOver 𝒜 (suspBase (TrivialRep G 1) ha₀) (smul_base hx₀ f)) =
          (0 : StableClassesOver 𝒜 (suspBase (TrivialRep G 1) ha₀)
            (suspBase (TrivialRep G 1) hx₀)) := by
      have h2 : (coneCollapse hx₀ f).comp (incl hx₀ f) = .const y₀ Smash.smul_base :=
        Subtype.ext (EquivariantMap.ext (coneCollapse_incl hx₀ f))
      rw [← hy, mapHom_mapHom, h2, mapHom_const_right]
      rfl
    have h3 : mapHom (.id G Smash.base) (coneCollapse hx₀ f)
        (stableClassOver hW (.mk k) :
          StableClassesOver 𝒜 (suspBase (TrivialRep G 1) ha₀) (smul_base hx₀ f)) =
          suspendHom (TrivialRep G 1) (stableClassOver hW (.mk h) :
            StableClassesOver 𝒜 ha₀ hx₀) := by
      refine ((mapHom_stableClassOver _ _ _ _).trans (congrArg (stableClassOver hW) ?_)).trans
        (suspendHom_stableClassOver (TrivialRep G 1) hW
          (PointedEquivariantHomotopyClasses.mk h)).symm
      refine Eq.trans ?_ (Quotient.sound hk)
      rw [repClassesMap_mk, repSmashMap_id]
      rfl
    exact (h3.symm.trans h1).trans (map_zero (suspendHom (TrivialRep G 1))).symm

end TopComb
