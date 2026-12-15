import SpacesOfEmbeddings.Chirality
import SpacesOfEmbeddings.Basic
import SpacesOfEmbeddings.DivisionAlgebra
import TopComb.Embedding.HemiIcosahedron
import TopComb.Embedding.ProjectivePlaneSeven

/-!
# Corollary 1.1

The coindex formulas of Corollary 1.1 of arXiv:2010.11996 for the spaces of almost-embeddings of
the six-vertex complex `rp2Six` and the nine-vertex complex `cp2Nine`, with the antipodal action
(`ℓ = d`). The upper bounds are Theorem 1.5 with a one-coloring of the nonface Kneser graph. The
lower bounds compose an almost-embedding (the stretched moment curve in `ℝ⁴` or `ℝ⁷`, or the
simplex coordinates in `ℝ⁸`) with a nonsingular bilinear map of Lemma 3.1(c), (d) or (e). Both
are carried to every `d` by monotonicity in `d`.

For the manifold `ℝP²` (Tau Ceti's `RealProjectiveSpace 2`) the same formula holds. The upper
bound restricts embeddings of `ℝP²` to the continuous injection `|Σ_{ℝP²}| → ℝP²` of
`TopComb.Embedding.HemiIcosahedron`, and the lower bound composes the embedding `ℝP² → ℝ⁴` with
the bilinear map of Lemma 3.1(c). For the manifold `ℂP²` (`ComplexProjectiveSpace 2`) the lower
bound `8⌊d/8⌋ - 1` follows in the same way from the embedding `ℂP² → ℝ⁸`, `[z] ↦ z z*`, and
Lemma 3.1(d). At `d = 8k + 7` the lower bound `8k` composes the embedding `ℂP² → ℝ⁷`
(`cp2Embedding7`, a stereographic projection of `[z] ↦ z z*`) with Lemma 3.1(e). The upper
bounds restrict embeddings of `ℂP²` along the continuous map `kuehnelBanchoffMap : |Σ_{ℂP²}| → ℂP²`
of `TopComb.Embedding.KuehnelBanchoff`, which sends points with disjoint supports to different
points.
-/

noncomputable section

open TopComb TopComb.Embedding

namespace SpacesOfEmbeddings

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

private theorem rp2Six_upper (k : ℕ) :
    ¬ CoindexGE (aembFlip rp2Six (4*k+3) (4*k+3)) (4*k) :=
  theorem_1_5_coloring rp2Six rp2Six_nonfaces_colorable_one le_rfl (by omega) (by omega) (by
    rw [show 4*k+3 - 4*k = 3 by omega]
    exact (disjointBits_of_lt_pow_dvd (k := 2) (by norm_num) ⟨k, by ring⟩).symm)

private theorem disjointBits_eight_mul_six (k : ℕ) : DisjointBits (8*k) 6 :=
  (disjointBits_of_lt_pow_dvd (k := 3) (by norm_num) ⟨k, by ring⟩).symm

private theorem cp2Nine_upper (k : ℕ) :
    ¬ CoindexGE (aembFlip cp2Nine (8*k+6) (8*k+6)) (8*k) :=
  theorem_1_5_coloring cp2Nine cp2Nine_nonfaces_colorable_one le_rfl (by omega) (by omega) (by
    rw [show 8*k+6 - 8*k = 6 by omega]
    exact disjointBits_eight_mul_six k)

private theorem cp2Nine_upper_seven (k : ℕ) :
    ¬ CoindexGE (aembFlip cp2Nine (8*k+7) (8*k+7)) (8*k+1) :=
  theorem_1_5_coloring cp2Nine cp2Nine_nonfaces_colorable_one le_rfl (by omega) (by omega) (by
    rw [show 8*k+7 - (8*k+1) = 6 by omega]
    exact (disjointBits_eight_mul_six k).add_left
      (disjointBits_of_lt_pow_dvd (k := 1) (by norm_num) ⟨3, by norm_num⟩)
      (disjointBits_of_lt_pow_dvd (k := 3) (by norm_num) ⟨k, by ring⟩).symm)

/-- Corollary 1.1 of arXiv:2010.11996 for the six-vertex complex:
`coind AEmb_d(Σ_{ℝP²}, ℝ^d) = 4⌊d/4⌋ - 1`. -/
theorem corollary_1_1_rp2 (d q : ℕ) :
    CoindexGE (aembFlip rp2Six d d) q ↔ q + 1 ≤ 4 * (d / 4) := by
  constructor
  · intro h
    by_contra hn
    exact rp2Six_upper (d / 4) ((coindexGE_aemb_mono rp2Six (by omega) h).of_le (by omega))
  · intro hq
    obtain ⟨k, hk⟩ : ∃ k, d / 4 = k + 1 := ⟨d / 4 - 1, by omega⟩
    have hB : ∃ B : E 4 →ₗ[ℝ] E (4*k+3+1) →ₗ[ℝ] E (4*(k+1)), Nonsingular B := by
      rw [show 4*k+3+1 = 4*(k+1) by ring]
      exact lemma_3_1_c (k+1)
    obtain ⟨B, hB⟩ := hB
    exact (coindexGE_aemb_mono rp2Six (by omega)
      (coindexGE_aemb_of_bilinear rp2Six rp2Six_momentCurve_mem B hB)).of_le (by omega)

/-- Corollary 1.1 of arXiv:2010.11996 for the nine-vertex complex:
`coind AEmb_d(Σ_{ℂP²}, ℝ^d)` is `8k` for `d = 8k+7` and `8⌊d/8⌋ - 1` otherwise. -/
theorem corollary_1_1_cp2 (d q : ℕ) :
    CoindexGE (aembFlip cp2Nine d d) q ↔
      q + 1 ≤ if d % 8 = 7 then 8 * (d / 8) + 1 else 8 * (d / 8) := by
  split_ifs with hd
  · obtain ⟨k, rfl⟩ : ∃ k, d = 8*k+7 := ⟨d / 8, by omega⟩
    rw [show (8*k+7) / 8 = k by omega]
    constructor
    · intro h
      by_contra hn
      exact cp2Nine_upper_seven k (h.of_le (by omega))
    · intro hq
      have hB : ∃ B : E 7 →ₗ[ℝ] E (8*k+1) →ₗ[ℝ] E (8*k+7), Nonsingular B := by
        rw [show 8*k+7 = 6+8*k+1 by ring]
        exact lemma_3_1_e 6 (8*k)
      obtain ⟨B, hB⟩ := hB
      exact (coindexGE_aemb_of_bilinear cp2Nine cp2Nine_momentCurve_mem B hB).of_le (by omega)
  · constructor
    · intro h
      by_contra hn
      exact cp2Nine_upper (d / 8) ((coindexGE_aemb_mono cp2Nine (by omega) h).of_le (by omega))
    · intro hq
      obtain ⟨k, hk⟩ : ∃ k, d / 8 = k + 1 := ⟨d / 8 - 1, by omega⟩
      have hB : ∃ B : E 8 →ₗ[ℝ] E (8*k+7+1) →ₗ[ℝ] E (8*(k+1)), Nonsingular B := by
        rw [show 8*k+7+1 = 8*(k+1) by ring]
        exact lemma_3_1_d (k+1)
      obtain ⟨B, hB⟩ := hB
      have hι := (embToAemb cp2Nine 8
        ⟨simplexSpaceEmbedding cp2Nine, simplexSpaceEmbedding_isEmbedding cp2Nine⟩).property
      exact (coindexGE_aemb_mono cp2Nine (by omega)
        (coindexGE_aemb_of_bilinear cp2Nine hι B hB)).of_le (by omega)

/-- Corollary 1.1 of arXiv:2010.11996 for the manifold `ℝP²`:
`coind Emb_d(ℝP², ℝ^d) = 4⌊d/4⌋ - 1`. -/
theorem corollary_1_1_rp2_manifold (d q : ℕ) :
    CoindexGE (embFlip (TauCeti.RealProjectiveSpace 2) d d) q ↔ q + 1 ≤ 4 * (d / 4) := by
  constructor
  · intro h
    exact (corollary_1_1_rp2 d q).mp (coindexGE_aemb_of_injective rp2Six hemiIcosahedronMap
      hemiIcosahedronMap_injective h)
  · intro hq
    obtain ⟨k, hk⟩ : ∃ k, d / 4 = k + 1 := ⟨d / 4 - 1, by omega⟩
    have hB : ∃ B : E 4 →ₗ[ℝ] E (4*k+3+1) →ₗ[ℝ] E (4*(k+1)), Nonsingular B := by
      rw [show 4*k+3+1 = 4*(k+1) by ring]
      exact lemma_3_1_c (k+1)
    obtain ⟨B, hB⟩ := hB
    exact (coindexGE_emb_mono (by omega)
      (coindexGE_emb_of_bilinear rp2Embedding rp2Embedding_isEmbedding B hB)).of_le (by omega)

/-- The lower bound of Corollary 1.1 of arXiv:2010.11996 for the manifold `ℂP²`:
`coind Emb_d(ℂP², ℝ^d) ≥ 8⌊d/8⌋ - 1`. -/
theorem corollary_1_1_cp2_manifold_lower (d q : ℕ) (hq : q + 1 ≤ 8 * (d / 8)) :
    CoindexGE (embFlip (TauCeti.ComplexProjectiveSpace 2) d d) q := by
  obtain ⟨k, hk⟩ : ∃ k, d / 8 = k + 1 := ⟨d / 8 - 1, by omega⟩
  have hB : ∃ B : E 8 →ₗ[ℝ] E (8*k+7+1) →ₗ[ℝ] E (8*(k+1)), Nonsingular B := by
    rw [show 8*k+7+1 = 8*(k+1) by ring]
    exact lemma_3_1_d (k+1)
  obtain ⟨B, hB⟩ := hB
  exact (coindexGE_emb_mono (by omega)
    (coindexGE_emb_of_bilinear cp2Embedding cp2Embedding_isEmbedding B hB)).of_le (by omega)

/-- Corollary 1.1 of arXiv:2010.11996 for the manifold `ℂP²`, lower bound:
`coind Emb_d(ℂP², ℝ^d) ≥ 8k` for `d = 8k+7` and `≥ 8⌊d/8⌋ - 1` otherwise. -/
theorem corollary_1_1_cp2_manifold_lower_full (d q : ℕ)
    (hq : q + 1 ≤ if d % 8 = 7 then 8 * (d / 8) + 1 else 8 * (d / 8)) :
    CoindexGE (embFlip (TauCeti.ComplexProjectiveSpace 2) d d) q := by
  split_ifs at hq with hd
  · obtain ⟨k, rfl⟩ : ∃ k, d = 8*k+7 := ⟨d / 8, by omega⟩
    rw [show (8*k+7) / 8 = k by omega] at hq
    have hB : ∃ B : E 7 →ₗ[ℝ] E (8*k+1) →ₗ[ℝ] E (8*k+7), Nonsingular B := by
      rw [show 8*k+7 = 6+8*k+1 by ring]
      exact lemma_3_1_e 6 (8*k)
    obtain ⟨B, hB⟩ := hB
    exact (coindexGE_emb_of_bilinear cp2Embedding7 cp2Embedding7_isEmbedding B hB).of_le
      (by omega)
  · exact corollary_1_1_cp2_manifold_lower d q hq

/-- Corollary 1.1 of arXiv:2010.11996 for the manifold `ℂP²`:
`coind Emb_d(ℂP², ℝ^d)` is `8k` for `d = 8k+7` and `8⌊d/8⌋ - 1` otherwise. -/
theorem corollary_1_1_cp2_manifold (d q : ℕ) :
    CoindexGE (embFlip (TauCeti.ComplexProjectiveSpace 2) d d) q ↔
      q + 1 ≤ if d % 8 = 7 then 8 * (d / 8) + 1 else 8 * (d / 8) := by
  constructor
  · intro h
    exact (corollary_1_1_cp2 d q).mp (coindexGE_aemb_of_disjoint cp2Nine
      KuehnelBanchoff.kuehnelBanchoffMap KuehnelBanchoff.kuehnelBanchoffMap_ne h)
  · exact corollary_1_1_cp2_manifold_lower_full d q

end SpacesOfEmbeddings
