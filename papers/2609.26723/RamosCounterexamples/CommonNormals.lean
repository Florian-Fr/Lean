module

public import TopComb.MassPartition.Compression
public import TopComb.MassPartition.GaussCriterion

/-!
# The Gaussian family and phase retrieval equivalence

Proposition 3.1 of arXiv:2609.26723.
-/

@[expose] public section

noncomputable section

namespace RamosCounterexamples

open TopComb.MassPartition TopComb.PhaseRetrieval

open ProbabilityTheory Matrix

variable {m d : ℕ}

/-- **Proposition 3.1, bilinear form.** Common equipartitions are precisely
nonzero common covariance-orthogonal pairs in the common normal space. This
formulation also covers the zero-dimensional normal space, when both sides fail. -/
theorem commonEquipartition_iff_normal_pair
    (c : Fin m → E d) (S : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ i, (S i).PosDef) (i₀ : Fin m) :
    CommonEquipartition (fun i => multivariateGaussian (c i) (S i)) ↔
      ∃ u v : normalSpace c i₀, u ≠ 0 ∧ v ≠ 0 ∧
        ∀ i, (u : E d).ofLp ⬝ᵥ S i *ᵥ (v : E d).ofLp = 0 := by
  constructor
  · rintro ⟨u, a, v, b, h⟩
    have hu := (h i₀).normal_left_ne_zero
    have hv := (h i₀).normal_right_ne_zero
    have hc i := (isEquipartition_multivariateGaussian_iff (hS i) hu hv).mp (h i)
    have hum : u ∈ normalSpace c i₀ := (mem_normalSpace_iff c i₀ u).mpr
      (fun i => (hc i).1.symm.trans (hc i₀).1)
    have hvm : v ∈ normalSpace c i₀ := (mem_normalSpace_iff c i₀ v).mpr
      (fun i => (hc i).2.1.symm.trans (hc i₀).2.1)
    refine ⟨⟨u, hum⟩, ⟨v, hvm⟩, ?_, ?_, fun i => (hc i).2.2⟩
    · intro hzero
      exact hu (congrArg Subtype.val hzero)
    · intro hzero
      exact hv (congrArg Subtype.val hzero)
  · rintro ⟨u, v, hu, hv, huv⟩
    have hu' : (u : E d) ≠ 0 := fun h => hu (Subtype.ext h)
    have hv' : (v : E d) ≠ 0 := fun h => hv (Subtype.ext h)
    refine ⟨u, inner ℝ (u : E d) (c i₀), v, inner ℝ (v : E d) (c i₀), ?_⟩
    intro i
    apply (isEquipartition_multivariateGaussian_iff (hS i) hu' hv').mpr
    exact ⟨((mem_normalSpace_iff c i₀ u).mp u.property i).symm,
      ((mem_normalSpace_iff c i₀ v).mp v.property i).symm, huv i⟩

/-- **Proposition 3.1.** A Gaussian family has a common equipartition if and only
if its compressed covariance forms fail phase retrieval. The construction of
the compressed forms in `Compression.lean` records the covariance pairing. -/
theorem commonEquipartition_iff_not_doesPR_compressed
    (c : Fin m → E d) (S : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ i, (S i).PosDef) (i₀ : Fin m) :
    CommonEquipartition (fun i => multivariateGaussian (c i) (S i)) ↔
      ¬ TopComb.PhaseRetrieval.DoesPR (fun i => compressedMatrix (normalSpace c i₀) (S i)) := by
  rw [commonEquipartition_iff_normal_pair c S hS i₀,
    not_doesPR_compressed_iff (normalSpace c i₀) S hS]

end RamosCounterexamples
