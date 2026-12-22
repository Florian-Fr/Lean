module

public import TopComb.TransformationGroups.NumerableRefinement
public import TopComb.TransformationGroups.NumerableFamilies

/-!
# Chapter I, Section 8: Dold's lemma on the subdivision of a cylinder

T. tom Dieck, *Transformation Groups*, I(8.14), p. 59. The mesh is `1 / (m + 1)` and
the index `k` ranges from `0` to `m`. The segment `[k/(m+1), (k+1)/(m+1)]` can be
enlarged by any prescribed number `L` of mesh lengths in each direction, intersecting
with `[0,1]`. This covers both closed subdivisions and subdivisions with overlap.
The input partition need only sum to one pointwise, by I(6.9).
-/

@[expose] public section

open Set Function TopComb unitInterval

universe v u

namespace TomDieck

variable {B : Type u} [TopologicalSpace B] {ι : Type v} (U : ι → Set (B × I))
  (π : ι → C(B × I, ℝ)) (hπ₀ : ∀ i p, 0 ≤ π i p) (hπ₁ : ∀ p, HasSum (fun i ↦ π i p) 1)
  (hU : ∀ i, support (π i) ⊆ U i)

include hπ₀ hπ₁ hU

/-- **Lemma I.(8.14)** (Dold, p. 59). A numerable cover of `B × [0,1]` admits a refinement
by slabs above a numerable open cover of `B`, each member with its own uniform subdivision. -/
theorem lemma_I_8_14 (L : ℕ) :
    ∃ (J : Type v) (V : J → Set B) (ν : PartitionOfUnity J B) (m : J → ℕ)
      (a : ∀ j, Fin (m j + 1) → ι),
      (∀ j, IsOpen (V j)) ∧ LocallyFinite V ∧ (⋃ j, V j) = univ ∧ ν.IsSubordinate V ∧
      ∀ j (k : Fin (m j + 1)) x, x ∈ V j → ∀ t : I,
        ((k : ℝ) - L) / (m j + 1 : ℝ) ≤ t →
        (t : ℝ) ≤ ((k : ℝ) + 1 + L) / (m j + 1 : ℝ) → (x, t) ∈ U (a j k) := by
  let : SMul Unit B := ⟨fun _ x ↦ x⟩
  obtain ⟨J, V, ν, m, a, ho, hf, hc, hν, -, -, hs⟩ :=
    exists_invariant_numerable_tube_refinement (Γ := Unit) (doldPartition hπ₀ hπ₁) U
      (fun i _ hi ↦ hU i (doldPartition_ne_zero hπ₀ hπ₁ hi)) (fun _ _ _ _ ↦ rfl) L
  exact ⟨J, V, ν, m, a, ho, hf, hc, hν, fun j k _ hx _ ht ht' ↦ hs j k ⟨hx, ht, ht'⟩⟩

/-- **Lemma I.(8.14), invariant form.** If the given functions are invariant in the base
variable, both the refining open sets and the new partition functions can be taken invariant. -/
theorem lemma_I_8_14_invariant {Γ : Type*} [SMul Γ B]
    (hinv : ∀ i (g : Γ) b t, π i (g • b, t) = π i (b, t)) (L : ℕ) :
    ∃ (J : Type v) (V : J → Set B) (ν : PartitionOfUnity J B) (m : J → ℕ)
      (a : ∀ j, Fin (m j + 1) → ι),
      (∀ j, IsOpen (V j)) ∧ LocallyFinite V ∧ (⋃ j, V j) = univ ∧ ν.IsSubordinate V ∧
      (∀ j (g : Γ) x, g • x ∈ V j ↔ x ∈ V j) ∧ (∀ j (g : Γ) x, ν j (g • x) = ν j x) ∧
      ∀ j (k : Fin (m j + 1)), V j ×ˢ DoldRefinement.segment L (m j) k ⊆ U (a j k) :=
  exists_invariant_numerable_tube_refinement (doldPartition hπ₀ hπ₁) U
    (fun i _ hi ↦ hU i (doldPartition_ne_zero hπ₀ hπ₁ hi))
    (fun i g b t ↦ doldPartition_apply_eq hπ₀ hπ₁ (fun j ↦ hinv j g b t) i) L

end TomDieck
