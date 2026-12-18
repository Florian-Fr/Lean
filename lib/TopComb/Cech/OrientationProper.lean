module

public import TopComb.Cech.OrientationCovering
public import TopComb.Cech.OrientationCoeff

/-!
# Top classes detected through proper maps

Bredon, *Introduction to Compact Transformation Groups*, p. 184 (the proof of Proposition
IV.3.9): let `ψ : W → C` be a proper map from a connected `R`-orientable space `W` that is locally
Euclidean of dimension `k` into a locally compact Hausdorff space `C`, and `V ⊆ W` an open
`k`-cell on which `ψ` is an open embedding with `ψ⁻¹(ψ(V)) = V`. In the square

```
Ȟᵏ(C⁺, C⁺ − ψ(V)) → Ȟᵏ(W⁺, W⁺ − V)
        ↓                    ↓
  Ȟᵏ(C⁺, ∞)      →      Ȟᵏ(W⁺, ∞)
```

the top map is bijective (both groups are `Ȟᵏ(V⁺, ∞)` through the collapses) and the right map is
injective (`W` is orientable and connected), so `Ȟᵏ(C⁺, ∞; R) ≠ 0`
(`TopComb.Cech.nontrivial_cohomology_of_isProperMap`). Over `𝔽₂` every such `W` is orientable
(`TopComb.Cech.nontrivial_cohomology_zmod_two_of_isProperMap`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter
open scoped OnePoint

namespace TopComb.Cech

universe u v

variable {W C : Type u} [TopologicalSpace W] [TopologicalSpace C]

/-- **Proper maps extend to the one-point compactifications.** -/
theorem continuous_onePointMap_of_isProperMap {ψ : W → C} (hψ : IsProperMap ψ) :
    Continuous (OnePoint.map ψ) :=
  OnePoint.continuous_map hψ.continuous <|
    (hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).2 fun K hK =>
      ⟨ψ ⁻¹' K, ⟨hK.1.preimage hψ.continuous, hψ.isCompact_preimage hK.2⟩, fun _ hw => hw⟩

omit [TopologicalSpace W] [TopologicalSpace C] in
/-- For `ψ⁻¹(ψ(V)) = V`, the extension `W⁺ → C⁺` pulls `C⁺ − ψ(V)` back to `W⁺ − V`. -/
theorem preimage_onePointMap_onePointCompl {ψ : W → C} {V : Set W}
    (hpre : ψ ⁻¹' (ψ '' V) = V) :
    OnePoint.map ψ ⁻¹' onePointCompl (ψ '' V) = onePointCompl V := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact ⟨fun _ => infty_mem_onePointCompl V, fun _ => infty_mem_onePointCompl _⟩
  | coe w =>
    change ((ψ w : C) : OnePoint C) ∉ (↑) '' (ψ '' V) ↔ (w : OnePoint W) ∉ (↑) '' V
    rw [OnePoint.coe_injective.mem_set_image, OnePoint.coe_injective.mem_set_image, ← mem_preimage,
      hpre]

variable [T2Space W] [T2Space C] [LocallyCompactSpace C]

omit [TopologicalSpace W] [TopologicalSpace C] [T2Space W] [T2Space C] [LocallyCompactSpace C] in
/-- **The square of collapses**: for `ψ⁻¹(ψ(V)) = V`, the collapse `C⁺ → V⁺` along `ψ|V` after
`W⁺ → C⁺` is the collapse `W⁺ → V⁺`. -/
theorem openCollapse_onePointMap {ψ : W → C} {V : Set W}
    (hinj : Function.Injective (V.domRestrict ψ)) (hpre : ψ ⁻¹' (ψ '' V) = V) (z : OnePoint W) :
    openCollapse ((↑) ∘ V.domRestrict ψ : V → OnePoint C) (OnePoint.map ψ z) =
      openCollapse ((↑) ∘ (Subtype.val : V → W)) z := by
  induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.map_infty, openCollapse_of_notMem fun ⟨_, h⟩ => OnePoint.coe_ne_infty _ h,
      openCollapse_of_notMem fun ⟨_, h⟩ => OnePoint.coe_ne_infty _ h]
  | coe w =>
    by_cases hw : w ∈ V
    · rw [OnePoint.map_some]
      have h1 := openCollapse_apply (OnePoint.coe_injective.comp hinj) ⟨w, hw⟩
      have h2 := openCollapse_apply (OnePoint.coe_injective.comp Subtype.val_injective) ⟨w, hw⟩
      exact h1.trans h2.symm
    · rw [OnePoint.map_some, openCollapse_of_notMem, openCollapse_of_notMem]
      · rintro ⟨a, ha⟩
        exact hw (OnePoint.coe_injective ha ▸ a.2)
      · rintro ⟨a, ha⟩
        have : ψ a = ψ w := OnePoint.coe_injective ha
        have hwV : w ∈ ψ ⁻¹' (ψ '' V) := ⟨a, a.2, this⟩
        rw [hpre] at hwV
        exact hw hwV

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (k : ℕ)

/-- **Proper maps and the groups of cells**: for a proper map `ψ : W → C` and an open set `V ⊆ W`
on which `ψ` is an open embedding with `ψ⁻¹(ψ(V)) = V`, the map
`Ȟᵏ(C⁺, C⁺ − ψ(V); M) → Ȟᵏ(W⁺, W⁺ − V; M)` is bijective. -/
theorem bijective_cohomologyMap_onePointMap [LocallyCompactSpace W] {ψ : W → C}
    (hψ : IsProperMap ψ) {V : Set W} (hVo : IsOpen V) (hψV : IsOpenEmbedding (V.domRestrict ψ))
    (hpre : ψ ⁻¹' (ψ '' V) = V) :
    Function.Bijective (cohomologyMap .rel M k (continuous_onePointMap_of_isProperMap hψ)
      (punit_equivariant _) (preimage_onePointMap_onePointCompl hpre).ge).hom := by
  have := hVo.locallyCompactSpace
  have hZ := bijective_cohomologyMap_openCollapse M k hψV univ
    (preimage_openCollapse_restrict hψV.injective rfl)
  have hW := bijective_cohomologyMap_openCollapse M k hVo.isOpenEmbedding_subtypeVal univ
    (preimage_openCollapse_val V)
  have hcomp := fun a => cohomologyMap_cohomologyMap_apply M k
    (continuous_onePointMap_of_isProperMap hψ)
    (continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hψV))
    (continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hVo.isOpenEmbedding_subtypeVal))
    (openCollapse_onePointMap hψV.injective hpre)
    (preimage_onePointMap_onePointCompl hpre).ge
    (preimage_openCollapse_restrict hψV.injective rfl).ge (preimage_openCollapse_val V).ge a
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := hZ.2 x
    obtain ⟨b, rfl⟩ := hZ.2 y
    rw [hcomp, hcomp] at hxy
    rw [hW.1 hxy]
  · obtain ⟨a, rfl⟩ := hW.2 z
    exact ⟨_, hcomp a⟩

/-- **Top classes detected through proper maps** (Bredon, *Introduction to Compact Transformation
Groups*, p. 184, the proof of Proposition IV.3.9): let `ψ : W → C` be a proper map from an
`R`-orientable Hausdorff, second countable space `W` that is locally Euclidean of dimension `k`
into a locally compact Hausdorff space `C`, with `R` nontrivial, and let `V ⊆ W` be an open
`k`-cell on which `ψ` is an open embedding with `ψ⁻¹(ψ(V)) = V`. Then `Ȟᵏ(C⁺, ∞; R) ≠ 0`: the
generator of `Ȟᵏ(C⁺, C⁺ − ψ(V); R)` has a nonzero image. -/
theorem nontrivial_cohomology_of_isProperMap [SecondCountableTopology W] [Nontrivial R]
    (hW : IsLocallyEuclidean k W) (hWo : IsOrientable R k W) {ψ : W → C} (hψ : IsProperMap ψ)
    {V : Set W} (hV : IsOpenCell k V) (hψV : IsOpenEmbedding (V.domRestrict ψ))
    (hpre : ψ ⁻¹' (ψ '' V) = V) :
    Nontrivial (cohomology PUnit.{1} (OnePoint C) {∞} (Smith.fieldCoeff.{v, u} R) k) := by
  have := hW.locallyCompactSpace
  set F := Smith.fieldCoeff.{v, u} R
  obtain ⟨ε, hε⟩ := hWo
  have hne : ε V hV ≠ 0 := by
    intro h
    have := (hε.bijective V hV).1
      (show (1 : R) • ε V hV = (0 : R) • ε V hV by rw [h, smul_zero, zero_smul])
    exact one_ne_zero this
  have hc := continuous_onePointMap_of_isProperMap hψ
  obtain ⟨z, hz⟩ := (bijective_cohomologyMap_onePointMap F k hψ hV.isOpen hψV hpre).2 (ε V hV)
  have hsing : ({∞} : Set (OnePoint W)) ⊆ OnePoint.map ψ ⁻¹' {∞} := fun w hw => by
    rw [mem_singleton_iff.1 hw]
    rfl
  have hA : ({∞} : Set (OnePoint W)) ⊆ OnePoint.map ψ ⁻¹' onePointCompl (ψ '' V) :=
    (singleton_infty_subset_onePointCompl V).trans (preimage_onePointMap_onePointCompl hpre).ge
  have key : (toInftyMap F k V).hom (ε V hV) = (cohomologyMap .rel F k hc (punit_equivariant _)
      hsing).hom ((toInftyMap F k (ψ '' V)).hom z) := by
    rw [← hz, toInftyMap, toInftyMap, restrictMap_cohomologyMap_apply F k hc
      (singleton_infty_subset_onePointCompl V) (preimage_onePointMap_onePointCompl hpre).ge hA,
      cohomologyMap_restrictMap_apply F k hc (singleton_infty_subset_onePointCompl _) hsing hA]
  refine ⟨⟨(toInftyMap F k (ψ '' V)).hom z, 0, fun h => hne ?_⟩⟩
  refine hε.injective_toInftyMap hW hV ?_
  rw [key, h, map_zero, map_zero]

/-- **Top classes mod `2` detected through proper maps** (Bredon, *Introduction to Compact
Transformation Groups*, p. 184, the proof of Proposition IV.3.9): let `ψ : W → C` be a proper map
from a Hausdorff, second countable space `W` that is locally Euclidean of dimension `k` into a
locally compact Hausdorff space `C`, and `V ⊆ W` an open `k`-cell on which `ψ` is an open
embedding with `ψ⁻¹(ψ(V)) = V`. Then `Ȟᵏ(C⁺, ∞; 𝔽₂) ≠ 0`. -/
theorem nontrivial_cohomology_zmod_two_of_isProperMap [SecondCountableTopology W]
    (hW : IsLocallyEuclidean k W) {ψ : W → C} (hψ : IsProperMap ψ) {V : Set W}
    (hV : IsOpenCell k V) (hψV : IsOpenEmbedding (V.domRestrict ψ))
    (hpre : ψ ⁻¹' (ψ '' V) = V) :
    Nontrivial (cohomology PUnit.{1} (OnePoint C) {∞} (Smith.fieldCoeff.{0, u} (ZMod 2)) k) :=
  nontrivial_cohomology_of_isProperMap k hW (isOrientable_zmod_two hW) hψ hV hψV hpre

end TopComb.Cech
