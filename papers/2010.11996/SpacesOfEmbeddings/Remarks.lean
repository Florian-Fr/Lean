import SpacesOfEmbeddings.Basic
import SpacesOfEmbeddings.Main
import TopComb.Embedding.BilinearSum
import TopComb.Embedding.Schlegel

/-!
# Remark 6.1

Remark 6.1 of arXiv:2010.11996 computes `coind Emb_d(Σ, ℝ^d) = d - 13` for `d ≡ 12, 13, 14, 15
(mod 16)` and every triangulation `Σ` of an `8`-manifold other than `S⁸` on `15` vertices. The
argument uses two properties of `Σ`: no two nonfaces are disjoint (Arnoux and Marin), and `Σ`
has dimension at most `12`, so that it embeds into `ℝ^{13}`. We prove the formula for every
complex on `15` vertices with these two properties. The upper bound is Theorem 1.5 with a
one-coloring and `m = d - 12`; the lower bound is Lemma 5.1 with the bilinear map of
Lemma 3.1(e) for `p = 12`.
-/

noncomputable section

open Topology TopComb TopComb.Embedding

namespace SpacesOfEmbeddings

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Remark 6.1 of arXiv:2010.11996, for every complex `K` on `15` vertices whose nonfaces
pairwise intersect and whose faces have at most `13` vertices:
`coind Emb_d(K, ℝ^d) = d - 13` for `d ≡ 12, 13, 14, 15 (mod 16)`. -/
theorem remark_6_1 (K : Cx 14) (hK : (kneserGraph K.nonfaces).Colorable 1)
    (hdim : ∀ σ ∈ K.faces, σ.card ≤ 13) {d : ℕ} (hd : d % 16 ∈ ({12, 13, 14, 15} : Finset ℕ))
    (q : ℕ) : CoindexGE (embFlip K.space d d) q ↔ q + 13 ≤ d := by
  have hd12 : 12 ≤ d % 16 := by simp at hd; omega
  constructor
  · intro h
    by_contra hn
    have hbits : DisjointBits (d - 12) (d - (d - 12)) := by
      rw [show d - (d - 12) = 12 by omega, show d - 12 = d % 16 - 12 + 2^4 * (d / 16) by omega]
      have h1 : DisjointBits (d % 16 - 12) 12 :=
        disjointBits_of_lt_pow_dvd (k := 2) (by omega) ⟨3, rfl⟩
      have h2 : DisjointBits (2^4 * (d / 16)) 12 :=
        (disjointBits_of_lt_pow_dvd (by norm_num) (Dvd.intro _ rfl)).symm
      have h3 : DisjointBits (d % 16 - 12) (2^4 * (d / 16)) :=
        disjointBits_of_lt_pow_dvd (by omega) (Dvd.intro _ rfl)
      exact h1.add_left h2 h3
    exact theorem_1_5_coloring (c := 1) (m := d - 12) K hK le_rfl (by omega) (by omega) hbits
      ((coindexGE_aemb_of_emb K h).of_le (by omega))
  · intro hq
    obtain ⟨ι, hι⟩ := exists_isEmbedding_of_card_le K hdim
    obtain ⟨B, hB⟩ : ∃ B : E 13 →ₗ[ℝ] E (d - 13 + 1) →ₗ[ℝ] E d, Nonsingular B :=
      exists_nonsingular_mono le_rfl le_rfl (by omega) (lemma_3_1_e 12 (d - 13))
    exact (coindexGE_emb_of_bilinear ι hι B hB).of_le (by omega)

end SpacesOfEmbeddings
