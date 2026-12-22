module

public import TopComb.Nerve.Dowker
public import VietorisThickening.Basic

/-!
# Rips complexes as nerves

Theorem 3.9 of Ž. Virk, *Rips complexes as nerves and a functorial Dowker–nerve
diagram* (arXiv:1906.04028). The relation between points and cover indices is
membership. Its Dowker complexes are the Vietoris complex and the nerve.
The diameter criterion identifies the Vietoris complex with the open or closed
Rips complex.
-/

@[expose] public section

noncomputable section

open TopComb AbstractSimplicialComplex Set Metric
open scoped ContinuousMap

namespace VietorisThickening

variable {X ι : Type*}

private theorem nerve_equiv_of_faces (K : AbstractSimplicialComplex X)
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)
    (hK : ∀ σ : Finset X, σ ∈ K ↔ σ.Nonempty ∧ ∃ i, (σ : Set X) ⊆ U i) :
    Nonempty (K.Realization ≃ₕ (nerve U hU).Realization) := by
  apply TopComb.Nerve.nonempty_homotopyEquiv_dowker (fun x i => x ∈ U i)
  · intro σ
    rw [hK]
    exact and_congr_right fun _ => exists_congr fun _ =>
      ⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩
  · intro τ
    rw [mem_nerve_iff]
    exact and_congr_right fun _ => exists_congr fun _ => mem_iInter₂

/-- The Vietoris complex of an indexed cover by nonempty sets has the homotopy
type of its nerve. There is no restriction on the cardinality of the cover. -/
theorem vietoris_nerve (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)
    (hcov : ⋃ i, U i = univ) :
    Nonempty ((vietorisComplex U hcov).Realization ≃ₕ (nerve U hU).Realization) :=
  nerve_equiv_of_faces _ U hU (fun _ => mem_vietorisComplex)

/-- The vertex type of the nerve ignores empty members of the family and
keeps separate indices for repeated nonempty members. -/
def nerveOnSupport (U : ι → Set X) : AbstractSimplicialComplex {i // (U i).Nonempty} :=
  nerve (fun i => U i.val) (fun i => i.property)

private theorem restrict_criterion (U : ι → Set X) {P : Finset X → Prop}
    (h : ∀ σ : Finset X, σ.Nonempty → ((∃ i, (σ : Set X) ⊆ U i) ↔ P σ))
    (σ : Finset X) (hσ : σ.Nonempty) :
    (∃ i : {i // (U i).Nonempty}, (σ : Set X) ⊆ U i.val) ↔ P σ := by
  rw [← h σ hσ]
  refine ⟨fun ⟨i, hi⟩ => ⟨i.val, hi⟩, fun ⟨i, hi⟩ => ?_⟩
  obtain ⟨x, hx⟩ := hσ
  exact ⟨⟨i, x, hi hx⟩, hi⟩

variable [MetricSpace X] {r : ℝ}

private theorem pairwise_lt_iff_diam_lt {σ : Finset X} (hσ : σ.Nonempty) :
    (∀ x ∈ σ, ∀ y ∈ σ, dist x y < r) ↔ diam (σ : Set X) < r := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hxy, hmax⟩ := Finset.exists_max_image (σ ×ˢ σ)
      (fun z => dist z.1 z.2) (hσ.product hσ)
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    refine lt_of_le_of_lt (diam_le_of_forall_dist_le dist_nonneg ?_) (h x hx y hy)
    exact fun u hu v hv => hmax (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)
  · exact fun h _ hx _ hy =>
      (dist_le_diam_of_mem σ.finite_toSet.isBounded hx hy).trans_lt h

/-- Theorem 3.9 of arXiv:1906.04028 for the strict Rips complex. -/
theorem virk_theorem_3_9_lt (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) (hr : 0 < r)
    (h : ∀ σ : Finset X, σ.Nonempty → ((∃ i, (σ : Set X) ⊆ U i) ↔ diam (σ : Set X) < r)) :
    Nonempty ((vietorisRipsLtComplex X hr).Realization ≃ₕ (nerve U hU).Realization) := by
  refine nerve_equiv_of_faces _ U hU (fun σ => ?_)
  rw [mem_vietorisRipsLtComplex, mem_vietorisRipsLt]
  exact and_congr_right fun hσ => (pairwise_lt_iff_diam_lt hσ).trans (h σ hσ).symm

/-- Theorem 3.9 of arXiv:1906.04028 for the closed Rips complex, also at scale zero. -/
theorem virk_theorem_3_9_le (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) (hr : 0 ≤ r)
    (h : ∀ σ : Finset X, σ.Nonempty → ((∃ i, (σ : Set X) ⊆ U i) ↔ diam (σ : Set X) ≤ r)) :
    Nonempty ((vietorisRipsLeComplex X hr).Realization ≃ₕ (nerve U hU).Realization) := by
  refine nerve_equiv_of_faces _ U hU (fun σ => ?_)
  rw [mem_vietorisRipsLeComplex, mem_vietorisRipsLe]
  refine and_congr_right fun hσ => ?_
  rw [h σ hσ]
  exact ⟨diam_le_of_forall_dist_le hr, fun h _ hx _ hy =>
    (dist_le_diam_of_mem σ.finite_toSet.isBounded hx hy).trans h⟩

/-- The strict version for an arbitrary indexed family, allowing empty members. -/
theorem virk_theorem_3_9_lt_support (U : ι → Set X) (hr : 0 < r)
    (h : ∀ σ : Finset X, σ.Nonempty → ((∃ i, (σ : Set X) ⊆ U i) ↔ diam (σ : Set X) < r)) :
    Nonempty ((vietorisRipsLtComplex X hr).Realization ≃ₕ (nerveOnSupport U).Realization) :=
  virk_theorem_3_9_lt (fun i : {i // (U i).Nonempty} => U i.val)
    (fun i => i.property) hr (restrict_criterion U h)

/-- The closed version for an arbitrary indexed family, allowing empty members. -/
theorem virk_theorem_3_9_le_support (U : ι → Set X) (hr : 0 ≤ r)
    (h : ∀ σ : Finset X, σ.Nonempty → ((∃ i, (σ : Set X) ⊆ U i) ↔ diam (σ : Set X) ≤ r)) :
    Nonempty ((vietorisRipsLeComplex X hr).Realization ≃ₕ (nerveOnSupport U).Realization) :=
  virk_theorem_3_9_le (fun i : {i // (U i).Nonempty} => U i.val)
    (fun i => i.property) hr (restrict_criterion U h)

end VietorisThickening
