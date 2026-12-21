module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Localization commutes with direct limits

For a commutative ring `R`, a submonoid `S ⊆ R` and a directed system of `R`-modules `Gᵢ`, the
canonical map `lim S⁻¹Gᵢ → S⁻¹(lim Gᵢ)`, induced by the localizations of the maps
`Gᵢ → lim Gᵢ`, is bijective (`TopComb.bijective_localizedModuleDirectLimitMap`).

This is part (iii) of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), III.(3.1),
p. 190, used there for the localization of Borel cohomology at `S ⊆ H*(BG)`.
-/

@[expose] public section

noncomputable section

namespace TopComb

variable {R : Type*} [CommRing R] (S : Submonoid R) {ι : Type*} [Preorder ι] [DecidableEq ι]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  (f : ∀ i j, i ≤ j → G i →ₗ[R] G j)

/-- The localization `S⁻¹M → S⁻¹N` of a linear map `M → N`. -/
def localizedMap {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) : LocalizedModule S M →ₗ[R] LocalizedModule S N :=
  IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap S N) g

theorem localizedMap_mk {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) (m : M) (s : S) :
    localizedMap S g (LocalizedModule.mk m s) = LocalizedModule.mk (g m) s :=
  IsLocalizedModule.map_LocalizedModules S g m s

/-- The maps `S⁻¹Gᵢ → S⁻¹Gⱼ` of the localized directed system. -/
def localizedTransition (i j : ι) (h : i ≤ j) :
    LocalizedModule S (G i) →ₗ[R] LocalizedModule S (G j) :=
  localizedMap S (f i j h)

/-- The canonical map `lim S⁻¹Gᵢ → S⁻¹(lim Gᵢ)`. -/
def localizedModuleDirectLimitMap :
    Module.DirectLimit (fun i => LocalizedModule S (G i)) (localizedTransition S f) →ₗ[R]
      LocalizedModule S (Module.DirectLimit G f) :=
  Module.DirectLimit.lift R ι _ _
    (fun i => localizedMap S (Module.DirectLimit.of R ι G f i))
    fun i j h x => by
      induction x using LocalizedModule.induction_on with
      | h g s =>
        rw [localizedTransition, localizedMap_mk, localizedMap_mk, localizedMap_mk,
          Module.DirectLimit.of_f]

theorem localizedModuleDirectLimitMap_of_mk (i : ι) (g : G i) (s : S) :
    localizedModuleDirectLimitMap S f
        (Module.DirectLimit.of R ι (fun i => LocalizedModule S (G i)) (localizedTransition S f) i
          (LocalizedModule.mk g s)) =
      LocalizedModule.mk (Module.DirectLimit.of R ι G f i g) s := by
  rw [localizedModuleDirectLimitMap, Module.DirectLimit.lift_of, localizedMap_mk]

variable [IsDirectedOrder ι] [Nonempty ι] [DirectedSystem G (f · · ·)]

/-- **Localization commutes with direct limits**: `lim S⁻¹Gᵢ → S⁻¹(lim Gᵢ)` is bijective. -/
theorem bijective_localizedModuleDirectLimitMap :
    Function.Bijective (localizedModuleDirectLimitMap S f) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨i, z, rfl⟩ := Module.DirectLimit.exists_of x
    induction z using LocalizedModule.induction_on with
    | h g s =>
      rw [localizedModuleDirectLimitMap_of_mk, ← LocalizedModule.zero_mk s,
        LocalizedModule.mk_eq] at hx
      obtain ⟨u, hu⟩ := hx
      simp only [smul_zero] at hu
      have h0 : Module.DirectLimit.of R ι G f i ((u : R) • (s : R) • g) = 0 := by
        rw [map_smul, map_smul]
        simpa [Submonoid.smul_def] using hu
      obtain ⟨j, hij, hj⟩ := Module.DirectLimit.of.zero_exact h0
      rw [← Module.DirectLimit.of_f (G := fun i => LocalizedModule S (G i)) (hij := hij)]
      have : localizedTransition S f i j hij (LocalizedModule.mk g s) = 0 := by
        rw [localizedTransition, localizedMap_mk, ← LocalizedModule.zero_mk s,
          LocalizedModule.mk_eq]
        refine ⟨u, ?_⟩
        simp only [smul_zero, Submonoid.smul_def]
        rw [← map_smul, ← map_smul]
        exact hj
      rw [this, map_zero]
  · intro y
    induction y using LocalizedModule.induction_on with
    | h m s =>
      obtain ⟨i, g, rfl⟩ := Module.DirectLimit.exists_of m
      exact ⟨_, localizedModuleDirectLimitMap_of_mk S f i g s⟩

end TopComb
