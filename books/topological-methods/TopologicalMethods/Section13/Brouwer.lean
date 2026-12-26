module

public import DifferentialGeometry.Topology.FixedPoint.NoRetraction
public import TopComb.BorsukUlamBrouwer
public import TopComb.FixedPointTheorems.Overview

/-!
# Section 13: Brouwer's theorem and Sperner's lemma

A. Björner, *Topological methods*, Theorem 13.1 and the text after it, p. 1862.

The ball `Bᵈ` and the sphere `Sᵈ⁻¹` are the closed unit ball and the unit sphere in `ℝᵈ`. All values
`d ≥ 0` are admitted; `S⁻¹` is empty. A space is `(d - 1)`-connected if it is nonempty and its
homotopy groups in the degrees below `d` are trivial: `IsConnBelow d`.
-/

public section

open Metric Module TauCeti

namespace TopologicalMethods

/-- **Theorem 13.1 (i)** (Brouwer, p. 1862): every map `Bᵈ → Bᵈ` has a fixed point. -/
theorem theorem_13_1_i {d : ℕ} {f : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 →
    closedBall (0 : EuclideanSpace ℝ (Fin d)) 1} (hf : Continuous f) : ∃ x, f x = x :=
  TopComb.BorsukUlam.exists_fixedPoint_closedBall hf

/-- **Theorem 13.1 (ii)** (p. 1862): the sphere `Sᵈ⁻¹` is not a retract of the ball `Bᵈ`. -/
theorem theorem_13_1_ii (d : ℕ) :
    ¬ ∃ r : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Continuous r ∧ ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        r ⟨x.1, sphere_subset_closedBall x.2⟩ = x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rintro ⟨r, -⟩
    have h := mem_sphere_zero_iff_norm.1 (r ⟨0, by simp⟩).2
    rw [Subsingleton.elim (r ⟨0, by simp⟩).1 0, norm_zero] at h
    exact zero_ne_one h
  · exact DifferentialGeometry.Topology.FixedPoint.not_exists_retraction_closedBall_sphere
      (by rwa [finrank_euclideanSpace_fin])

/-- **Theorem 13.1 (iii)** (p. 1862): the sphere `Sᵈ⁻¹` is not `(d - 1)`-connected. -/
theorem theorem_13_1_iii (d : ℕ) :
    ¬ TopologicalSpace.IsConnBelow d (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  intro h
  rcases d with _ | _ | n
  · obtain ⟨x⟩ := h.1
    have h := mem_sphere_zero_iff_norm.1 x.2
    rw [Subsingleton.elim x.1 0, norm_zero] at h
    exact zero_ne_one h
  · refine TopologicalSpace.not_isNConnected_zero_sphere_zero ?_
    rw [TopologicalSpace.isNConnected_def]
    exact ⟨h.1, fun k hk x => h.2 x k (Nat.lt_succ_of_le hk)⟩
  · refine TopologicalSpace.not_isNConnected_succ_sphere n ?_
    rw [TopologicalSpace.isNConnected_def]
    exact ⟨h.1, fun k hk x => h.2 x k (Nat.lt_succ_of_le hk)⟩

/-- **Theorem 13.1 (iv)** (p. 1862): the sphere `Sᵈ⁻¹` is not contractible. -/
theorem theorem_13_1_iv (d : ℕ) :
    ¬ ContractibleSpace (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := fun _ =>
  theorem_13_1_iii d (.of_contractibleSpace d)

/-- **Section 13, Sperner's lemma** (p. 1862): if the vertices of a triangulation of the sphere
`Sᵈ⁻¹`, `d ≥ 1`, are colored with `d` colors, then there is not exactly one `(d - 1)`-dimensional
face whose vertices have all `d` colors. The number of these faces is even. -/
theorem section_13_sperner {d : ℕ} (hd : d ≠ 0) {V : Type*} {K : AbstractSimplicialComplex V}
    (h : K.Realization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (c : V → Fin d) :
    Even {σ : Finset V | σ ∈ K ∧ σ.card = d ∧ σ.image c = Finset.univ}.ncard ∧
      ¬ ∃! σ : Finset V, σ ∈ K ∧ σ.card = d ∧ σ.image c = Finset.univ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hE := TopComb.even_ncard_rainbowFacets_of_homeomorph_sphere h c
  refine ⟨hE, fun ⟨σ, hσ, hu⟩ => ?_⟩
  rw [show {σ : Finset V | σ ∈ K ∧ σ.card = m + 1 ∧ σ.image c = Finset.univ} = {σ} from
    Set.eq_singleton_iff_unique_mem.2 ⟨hσ, hu⟩, Set.ncard_singleton] at hE
  exact Nat.not_even_one hE

end TopologicalMethods
