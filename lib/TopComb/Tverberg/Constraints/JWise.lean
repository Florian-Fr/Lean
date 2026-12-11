module

public import TopComb.Tverberg.Constraints.Affine
public import TopComb.Tverberg.Constraints.Projection
public import TopComb.Tverberg.Constraints.Dimensions

@[expose] public section

/-!
# Tverberg partitions with j-wise disjoint faces

Apply a disjoint-face theorem on the join of `j - 1` copies of the original
simplex, and project back to the original vertices. The projection preserves
coincidence and cannot increase face cardinality.
-/

noncomputable section

open Set Finset

namespace TopComb

/-- The topological Tverberg theorem with `j`-wise disjoint faces. -/
theorem exists_jwise_tverberg {r d N j : ℕ} (hpp : IsPrimePow r) (hj : 2 ≤ j)
    (hN : (r - 1) * (d + 1) < (N + 1) * (j - 1))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, (σ i).Nonempty) ∧ JWise j σ ∧ ImagesMeet f σ := by
  let q := joinVertex N (j - 1) (by omega)
  obtain ⟨σ, hσ⟩ := exists_tvPartition hpp (N := (N + 1) * (j - 1) - 1)
    (by omega) (f ∘ mapVertices q)
    (hf.comp (continuous_mapVertices q).continuousOn (fun _ hx => mapVertices_mem_Simplex q hx))
  exact ⟨fun i => (σ i).image q, fun i => (hσ.1 i).image q,
    jWise_join_image hj hσ.2.1, hσ.2.2.mapVertices q⟩

/-- Affine `j`-wise Tverberg for every positive number of parts. -/
theorem exists_jwise_affine_tverberg {r d N j : ℕ} (hr : 1 ≤ r) (hj : 2 ≤ j)
    (hN : (r - 1) * (d + 1) < (N + 1) * (j - 1))
    (p : Fin (N + 1) → Fin d → ℝ) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, (σ i).Nonempty) ∧ JWise j σ ∧ ImagesMeet (affMap p) σ := by
  let q := joinVertex N (j - 1) (by omega)
  obtain ⟨σ, hσ⟩ := affine_tverberg hr (N := (N + 1) * (j - 1) - 1)
    (by omega) (p ∘ q)
  have hm : ImagesMeet (affMap p ∘ mapVertices q) σ := by
    simpa only [Function.comp_def, affMap_mapVertices] using hσ.2.2
  exact ⟨fun i => (σ i).image q, fun i => (hσ.1 i).image q,
    jWise_join_image hj hσ.2.1, hm.mapVertices q⟩

/-- The sharp generalized van Kampen–Flores theorem with `j`-wise disjoint
faces. The upper bound `k ≤ N` in the paper is unnecessary. -/
theorem exists_jwise_dimension_bound {r d N j k : ℕ} (hpp : IsPrimePow r)
    (hj : 2 ≤ j) (hk : (r - 1) * d ≤ r * k)
    (hN : (r - 1) * (d + 2) < (N + 1) * (j - 1))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, (σ i).Nonempty) ∧ JWise j σ ∧
      (∀ i, (σ i).card ≤ k + 1) ∧ ImagesMeet f σ := by
  let q := joinVertex N (j - 1) (by omega)
  obtain ⟨σ, hσ, hm⟩ := topPrescribableAt_dimension_bound hpp hk
    (N := (N + 1) * (j - 1) - 1) (by omega) (f ∘ mapVertices q)
    (hf.comp (continuous_mapVertices q).continuousOn (fun _ hx => mapVertices_mem_Simplex q hx))
  exact ⟨fun i => (σ i).image q, fun i => ((hσ.1 i).1).image q,
    jWise_join_image hj hσ.2,
    fun i => Finset.card_image_le.trans (hσ.1 i).2, hm.mapVertices q⟩

/-- The two inequalities in the older Sarkaria–Volovikov formulation imply
the sharp dimension and vertex bounds, eliminating the auxiliary integer. -/
theorem dimension_bounds_of_sarkaria_volovikov {r d N j k m : ℕ} (hr : 2 ≤ r)
    (hupper : (N + 1) * (j - 1) ≤ (r - 1) * (m + 1) + r * (k + 1))
    (hlower : (r - 1) * (m + d + 2) < (N + 1) * (j - 1)) :
    (r - 1) * d ≤ r * k ∧ (r - 1) * (d + 2) < (N + 1) * (j - 1) := by
  have hrs : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  constructor <;> nlinarith

end TopComb
