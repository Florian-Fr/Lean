module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.SignCell.Basic
public import TopComb.Arrangement.Zaslavsky.GeneralPosition
public import TopComb.Arrangement.Zaslavsky.Topology
public import TopComb.Polytopes.ZonotopeFaces

/-!
# Chapter 6: Arrangements of hyperplanes

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.1, pp. 125–129.

An arrangement in `ℝ^d` is given by finitely many affine forms `f_i`. The hyperplanes are the sets
`{x | f i x = 0}`. The faces of the arrangement are the nonempty sets `faceSet f σ` of the points at
which the forms have the signs `σ`, the set `regions f` consists of the sign vectors of the cells,
and `IsGeneralPosition f` says that the arrangement is simple.
-/

public section

open Finset Module TopComb.AffineArrangement

namespace LecturesOnDiscreteGeometry

variable {n d : ℕ}

/-- **Sign vectors** (p. 126). A face of an arrangement is determined by its sign vector: it is the
intersection of the hyperplanes `f_i = 0` with `σ_i = 0` and of the open half-spaces `f_i > 0` with
`σ_i = 1` and `f_i < 0` with `σ_i = -1`. Every point lies in exactly one face. The closure of a face
is given by the corresponding weak inequalities. -/
theorem page_126_sign_vectors (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    (∀ σ : Fin n → SignType, faceSet f σ = (⋂ i ∈ {i | σ i = 0}, {x | f i x = 0}) ∩
      (⋂ i ∈ {i | σ i = 1}, {x | 0 < f i x}) ∩ ⋂ i ∈ {i | σ i = -1}, {x | f i x < 0}) ∧
    (∀ x, ∃! σ, x ∈ faceSet f σ) ∧
    ∀ σ : Fin n → SignType, (faceSet f σ).Nonempty → closure (faceSet f σ) =
      (⋂ i ∈ {i | σ i = 0}, {x | f i x = 0}) ∩ (⋂ i ∈ {i | σ i = 1}, {x | 0 ≤ f i x}) ∩
        ⋂ i ∈ {i | σ i = -1}, {x | f i x ≤ 0} := by
  refine ⟨fun σ => ?_, fun x => ⟨signVector f x, rfl, fun _ h => h.symm⟩, fun σ hσ => ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨⟨fun i => sign_eq_zero_iff.1, fun i => sign_eq_one_iff.1⟩,
        fun i => sign_eq_neg_one_iff.1⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      funext i
      change SignType.sign (f i x) = σ i
      rcases h : σ i with _ | _ | _
      · exact sign_eq_zero_iff.2 (h0 i h)
      · exact sign_eq_neg_one_iff.2 (h2 i h)
      · exact sign_eq_one_iff.2 (h1 i h)
  · let g : Fin n → (EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ) := fun i =>
      ⟨f i, (f i).continuous_of_finiteDimensional⟩
    have hg : TauCeti.Convex.signCell g σ = faceSet f σ := by
      ext x
      exact TauCeti.Convex.mem_signCell.trans funext_iff.symm
    rw [← hg] at hσ ⊢
    rw [TauCeti.Convex.closure_signCell hσ]
    ext x
    simp only [TauCeti.Convex.mem_weakSignCell, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨fun i => (h i).1, fun i => (h i).2.2⟩, fun i => (h i).2.1⟩,
      fun h i => ⟨h.1.1 i, h.2 i, h.1.2 i⟩⟩

/-- **Proposition 6.1.1** (p. 127). An arrangement of `n` hyperplanes in `ℝ^d` is simple if any `k ≤
d` of the hyperplanes meet in a flat of dimension `d - k` and more than `d` of them have no common
point. A simple arrangement of `n` hyperplanes in `ℝ^d` has `Φ_d(n) = ∑ i ≤ d, C(n, i)` cells, that
is, components of the complement of the hyperplanes. -/
theorem proposition_6_1_1 (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (h : ∀ t : Finset (Fin n), (#t ≤ d → (⋂ i ∈ t, {x | f i x = 0}).Nonempty ∧
      finrank ℝ (vectorSpan ℝ (⋂ i ∈ t, {x | f i x = 0})) + #t = d) ∧
        (d < #t → ⋂ i ∈ t, {x | f i x = 0} = ∅)) :
    Nat.card (ConnectedComponents ↥{x | ∀ i, f i x ≠ 0}) = ∑ i ∈ range (d + 1), n.choose i := by
  have hflat : ∀ t : Finset (Fin n),
      (flat f ⊤ t : Set (EuclideanSpace ℝ (Fin d))) = ⋂ i ∈ t, {x | f i x = 0} := fun t => by
    ext x
    simp
  have hf : IsGeneralPosition f := by
    intro t
    rw [finrank_euclideanSpace_fin, hflat t]
    refine ⟨fun ht => ⟨((h t).1 ht).1, ?_⟩, fun ht => ?_⟩
    · have := ((h t).1 ht).2
      rwa [← hflat t] at this
    · rw [(h t).2 ht]
      exact Set.not_nonempty_empty
  have h1 := hf.ncard_regions
  rw [finrank_euclideanSpace_fin, Fintype.card_fin] at h1
  rw [← h1]
  exact natCard_connectedComponents_eq_ncard_regions

/-- **The recurrence** (p. 128). The set `regionsOn f E s` consists of the sign vectors of the cells
that the hyperplanes with indices in `s` form in the flat `E`. If a hyperplane that does not contain
`E` is added, then the number of the cells in `E` increases by the number of the cells in the
intersection of `E` with this hyperplane. Accordingly `Φ_d(n) = Φ_d(n - 1) + Φ_{d-1}(n - 1)`. -/
theorem page_128_recurrence :
    (∀ (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
      (E : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (s : Finset (Fin n)) (i : Fin n), i ∉ s →
      ¬ E ≤ hyperplane (f i) → (regionsOn f E (insert i s)).ncard =
        (regionsOn f E s).ncard + (regionsOn f (E ⊓ hyperplane (f i)) s).ncard) ∧
    ∑ i ∈ range (d + 2), (n + 1).choose i =
      ∑ i ∈ range (d + 2), n.choose i + ∑ i ∈ range (d + 1), n.choose i := by
  refine ⟨fun f E s i hi hE => ncard_regionsOn_insert hi hE, ?_⟩
  rw [sum_range_succ' _ (d + 1), sum_range_succ' (fun i => n.choose i) (d + 1)]
  simp only [Nat.choose_succ_succ, sum_add_distrib, Nat.choose_zero_right]
  ring

/-- **Zonotopes** (pp. 125, 129). Let `v_1, …, v_n` be vectors in `ℝ^d`. The nonempty faces of the
zonotope `{∑ i, c_i v_i | 0 ≤ c_i ≤ 1}` correspond to the faces of the arrangement of the forms
`φ ↦ φ (v_i)`, and the inclusion is reversed: the face of `σ` is contained in the face of `τ` if and
only if `τ` arises from `σ` by replacing some signs by `0`. -/
theorem page_129_zonotopes (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ e : faces (TopComb.Polytopes.dualForms v) ≃ {F : Set (EuclideanSpace ℝ (Fin d)) //
        IsExposed ℝ {x | ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i • v i = x} F ∧
          F.Nonempty},
      ∀ σ τ, (e σ).1 ⊆ (e τ).1 ↔ ∀ i, τ.1 i ≠ 0 → σ.1 i = τ.1 i := by
  have hZ : Convex.zonotope Finset.univ v =
      {x | ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i • v i = x} := by
    ext x
    simp [Convex.zonotope]
  rw [← hZ]
  exact ⟨TopComb.Polytopes.zonotopeFaceEquiv v, fun σ τ =>
    (TopComb.Polytopes.zonotopeFaceEquiv_subset_iff σ τ).trans
      (forall₂_congr fun _ _ => eq_comm)⟩

end LecturesOnDiscreteGeometry
