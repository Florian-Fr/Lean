module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
import Mathlib.Data.Finset.Preimage

/-!
# Numbering the support of a complex

A finite table needs distinct indices only for labels that occur in the complex.
Passing to this subtype gives an injective relabelling in both directions.
-/

@[expose] public section

namespace NeuralCodes.Cook

open PreAbstractSimplicialComplex Finset

variable {A B : Type*} [DecidableEq B]

/-- Relabelling is allowed to identify unused labels with other labels. -/
theorem collapsible_map_of_support (K : PreAbstractSimplicialComplex A) (f : A → B)
    (hf : Set.InjOn f {a | {a} ∈ K}) : Collapsible (K.map f) ↔ Collapsible K := by
  classical
  let V := {a : A // {a} ∈ K}
  let e : V → A := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have hfe : Function.Injective (f ∘ e) :=
    fun a b h => Subtype.ext (hf a.property b.property h)
  have hs : (K.comap e).map e = K := by
    refine SetLike.ext fun σ => ?_
    rw [mem_map_iff]
    constructor
    · rintro ⟨τ, ht, rfl⟩
      exact mem_comap.mp ht
    intro hσ
    have hb : Set.BijOn e (e ⁻¹' (σ : Set A)) (σ : Set A) := by
      refine ⟨fun _ h => h, he.injOn, ?_⟩
      intro v hv
      have hvK : {v} ∈ K :=
        (K.isRelLowerSet_faces hσ).2 (singleton_subset_iff.mpr hv) (singleton_nonempty v)
      exact ⟨⟨v, hvK⟩, hv, rfl⟩
    have hi := image_preimage_of_bij e σ hb
    exact ⟨_, mem_comap.mpr (hi.symm ▸ hσ), hi⟩
  rw [← hs, PreAbstractSimplicialComplex.map_map, Collapsible.map_iff_of_injective _ hfe,
    Collapsible.map_iff_of_injective _ he]

/-- The image of a nonvoid complex is nonvoid. -/
theorem map_ne_bot_of_ne_bot {K : PreAbstractSimplicialComplex A} (f : A → B)
    (h : K ≠ ⊥) : K.map f ≠ ⊥ := by
  intro he
  apply h
  refine le_bot_iff.mp fun σ hs => ?_
  have ht : σ.image f ∈ K.map f := mem_map_iff.mpr ⟨σ, hs, rfl⟩
  rw [he] at ht
  exact (show False from ht).elim

/-- A bound of four vertices per face passes to every image. -/
theorem map_dim_four {K : PreAbstractSimplicialComplex A} (f : A → B)
    (h : ∀ σ ∈ K, σ.card ≤ 4) : ∀ τ ∈ K.map f, τ.card ≤ 4 := by
  intro τ ht
  obtain ⟨σ, hs, rfl⟩ := mem_map_iff.mp ht
  exact card_image_le.trans (h σ hs)

end NeuralCodes.Cook
