import TopComb.Embedding.HurwitzRadon

/-!
# Lemma 3.1(b), (c), (d), (g)

Lemma 3.1(b), (c), (d), and (g) of arXiv:2010.11996, from the Hurwitz--Radon theorem.
-/

noncomputable section

open TopComb.Embedding

namespace SpacesOfEmbeddings

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Lemma 3.1(b) of arXiv:2010.11996. -/
theorem lemma_3_1_b (k : ℕ) :
    ∃ B : E 2 →ₗ[ℝ] E (2*k) →ₗ[ℝ] E (2*k), Nonsingular B :=
  exists_nonsingular_complex_multiple k

/-- Lemma 3.1(c) of arXiv:2010.11996. -/
theorem lemma_3_1_c (k : ℕ) :
    ∃ B : E 4 →ₗ[ℝ] E (4*k) →ₗ[ℝ] E (4*k), Nonsingular B :=
  exists_nonsingular_quaternion_multiple k

/-- Lemma 3.1(d) of arXiv:2010.11996. -/
theorem lemma_3_1_d (k : ℕ) :
    ∃ B : E 8 →ₗ[ℝ] E (8*k) →ₗ[ℝ] E (8*k), Nonsingular B :=
  exists_nonsingular_octonion_multiple k

/-- Lemma 3.1(g) of arXiv:2010.11996: `ρ(16) = 9` gives the dimensions `(9,16,16)`. -/
theorem lemma_3_1_g : ∃ B : E 9 →ₗ[ℝ] E 16 →ₗ[ℝ] E 16, Nonsingular B :=
  exists_nonsingular_radonHurwitz (by norm_num) (by norm_num)
    (by rw [TauCeti.radonHurwitz_sixteen])

end SpacesOfEmbeddings
