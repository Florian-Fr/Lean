module

public import TopComb.Homotopy.Freudenthal.Basic
public import TopComb.Homotopy.Backport.StableStem

@[expose] public section

/-!
# The stable stems are attained: `πₖˢ ≅ πₖ₊ⱼ₊₂(Sʲ⁺²)` for `j ≥ k`

Tau Ceti defines the `k`-th stable stem `πₖˢ` as the colimit of the sequence of suspension
homomorphisms `πₖ₊₂(S²) → πₖ₊₃(S³) → ⋯` (`TauCeti.stableStem`, backported in
`TopComb.Homotopy.Backport.StableStem`), without using Freudenthal. By the Freudenthal suspension
theorem (`TopComb.Freudenthal.sphereSuspensionHom_injective`, `…_surjective`), the step
`πₖ₊ⱼ₊₂(Sʲ⁺²) → πₖ₊ⱼ₊₃(Sʲ⁺³)` is bijective as soon as `k ≤ j`, so the sequence is constant from
there on and every structure map `ιⱼ : πₖ₊ⱼ₊₂(Sʲ⁺²) → πₖˢ` with `k ≤ j` is bijective
(`TopComb.Freudenthal.stableStem_ι_bijective`).
-/

open CategoryTheory TauCeti
open scoped Topology Topology.Homotopy

namespace TopComb.Freudenthal

/-- For `k ≤ j`, the step `πₖ₊ⱼ₊₂(Sʲ⁺²) → πₖ₊ⱼ₊₃(Sʲ⁺³)` of the stable-stem sequence is
bijective. -/
theorem bijective_sphereSuspensionHom_stableRange {k j : ℕ} (hj : k ≤ j) :
    Function.Bijective (sphereSuspensionHom (j + 2) (k + j + 1)) :=
  ⟨sphereSuspensionHom_injective (by omega) (by omega),
    sphereSuspensionHom_surjective (by omega) (by omega)⟩

/-- For `k ≤ j ≤ l`, the map `πₖ₊ⱼ₊₂(Sʲ⁺²) → πₖ₊ₗ₊₂(Sˡ⁺²)` of the stable-stem sequence is
bijective. -/
theorem bijective_stableStemSequence_map {k j l : ℕ} (hj : k ≤ j) (h : j ≤ l) :
    Function.Bijective ((stableStemSequence k).map (homOfLE h)) := by
  induction l, h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl j) = 𝟙 j from rfl, CategoryTheory.Functor.map_id]
    exact Function.bijective_id
  | succ l hl ih =>
    rw [← homOfLE_comp hl (l.le_add_right 1), Functor.map_comp, stableStemSequence_map_succ]
    have hE : Function.Bijective (MonoidHom.toAdditive (sphereSuspensionHom (l + 2) (k + l + 1))) :=
      (Additive.ofMul.bijective.comp
        (bijective_sphereSuspensionHom_stableRange (by omega : k ≤ l))).comp
          Additive.toMul.bijective
    exact hE.comp ih

/-- The structure maps of the stable stem are compatible with the maps of the sequence:
`ιₗ ∘ (πₖ₊ⱼ₊₂(Sʲ⁺²) → πₖ₊ₗ₊₂(Sˡ⁺²)) = ιⱼ` for `j ≤ l`. -/
theorem stableStemSequence_map_comp_ι (k : ℕ) {j l : ℕ} (h : j ≤ l) :
    (stableStemSequence k).map (homOfLE h) ≫ stableStem.ι k l = stableStem.ι k j := by
  induction l, h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl j) = 𝟙 j from rfl, CategoryTheory.Functor.map_id,
      Category.id_comp]
  | succ l hl ih =>
    have step : (stableStemSequence k).map (homOfLE (l.le_add_right 1)) ≫ stableStem.ι k (l + 1) =
        stableStem.ι k l := by
      rw [stableStemSequence_map_succ]
      exact stableStem.sphereSuspensionHom_comp_ι k l
    rw [← homOfLE_comp hl (l.le_add_right 1), Functor.map_comp, Category.assoc, step, ih]

/-- **The stable stems are attained.** For `k ≤ j` the structure map
`ιⱼ : πₖ₊ⱼ₊₂(Sʲ⁺²) → πₖˢ` is bijective. -/
theorem stableStem_ι_bijective {k j : ℕ} (hj : k ≤ j) :
    Function.Bijective (stableStem.ι k j) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨l, hl, h⟩ := (stableStem.ι_eq_zero_iff k a).1 ha
    exact (bijective_stableStemSequence_map hj hl).1 (h.trans (map_zero _).symm)
  · intro x
    obtain ⟨j', a, rfl⟩ := stableStem.exists_ι_eq k x
    rcases le_total j' j with h | h
    · refine ⟨(stableStemSequence k).map (homOfLE h) a, ?_⟩
      exact ConcreteCategory.congr_hom (stableStemSequence_map_comp_ι k h) a
    · obtain ⟨b, rfl⟩ := (bijective_stableStemSequence_map hj h).2 a
      exact ⟨b, (ConcreteCategory.congr_hom (stableStemSequence_map_comp_ι k h) b).symm⟩

end TopComb.Freudenthal
