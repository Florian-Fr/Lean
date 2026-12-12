import SpacesOfEmbeddings.Basic
import SpacesOfEmbeddings.Bounds
import SpacesOfEmbeddings.DivisionAlgebra
import TopComb.Embedding.BilinearSum

/-!
# Figure 1

The rows `p = 1, …, 8` of Figure 1 of arXiv:2010.11996, the coindex of the space of
almost-embeddings `∂Δ_{p+1} → ℝ^d` with the antipodal action, for every `d`. Row `p` is
`rowLevel p d - 1`, where `rowLevel p d` is periodic in `d` up to a shift, with period
`2, 4, 4, 8, 8, 8, 8, 16`. The value `rowLevel p d = 0` means coindex `-1`: no `q` at all,
the space of almost-embeddings being empty; these are the blank entries `d ≤ p` of the figure.

Every entry is an upper bound from Corollary 1.4 in a dimension `d' ≥ d`, carried to `d` by
monotonicity, and a matching lower bound from a nonsingular bilinear map
`ℝ^{p+1} × ℝ^{rowLevel p d} → ℝ^d` built from Lemma 3.1 by restriction and direct sums.
`figure_1` checks the printed `8 × 25` table against `rowLevel`.
-/

noncomputable section

open Topology TopComb TopComb.Embedding

namespace SpacesOfEmbeddings

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The coindex plus one of the almost-embedding space of `∂Δ_{p+1}` in `ℝ^d`, for
`p = 1, …, 8`, as read off Figure 1 of arXiv:2010.11996. -/
def rowLevel : ℕ → ℕ → ℕ
  | 1, d => 2 * (d / 2)
  | 2, d => if d % 4 = 3 then 4 * (d / 4) + 1 else 4 * (d / 4)
  | 3, d => 4 * (d / 4)
  | 4, d => if 5 ≤ d % 8 then 8 * (d / 8) + d % 8 - 4 else 8 * (d / 8)
  | 5, d => if 6 ≤ d % 8 then 8 * (d / 8) + 2 else 8 * (d / 8)
  | 6, d => if d % 8 = 7 then 8 * (d / 8) + 1 else 8 * (d / 8)
  | 7, d => 8 * (d / 8)
  | 8, d => if 8 ≤ d % 16 then 16 * (d / 16) + d % 16 - 8 else 16 * (d / 16)
  | _, _ => 0

/-- An upper bound from Corollary 1.4 in dimension `L + p ≥ d` and a nonsingular bilinear map
`ℝ^{p+1} × ℝ^L → ℝ^d` (if `L > 0`) determine the coindex: it is `L - 1`. -/
theorem coindex_boundarySimplex_of {p d L : ℕ} (hbits : DisjointBits p L) (hd : d ≤ L + p)
    (hlow : L = 0 ∨ ∃ B : E (p+1) →ₗ[ℝ] E L →ₗ[ℝ] E d, Nonsingular B) (q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex p) d d) q ↔ q + 1 ≤ L := by
  constructor
  · intro h
    have h' := coindexGE_aemb_mono (boundarySimplex p) hd h
    rw [corollary_1_4 (by omega) (by rwa [Nat.add_sub_cancel])] at h'
    omega
  · intro hq
    rcases hlow with hL | ⟨B, hB⟩
    · omega
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    have hι := (embToAemb (boundarySimplex p) (p+1) ⟨simplexSpaceEmbedding (boundarySimplex p),
      simplexSpaceEmbedding_isEmbedding (boundarySimplex p)⟩).property
    exact (coindexGE_aemb_of_bilinear (boundarySimplex p) hι B hB).of_le (by omega)

private theorem disjointBits_iff_land (a b : ℕ) : DisjointBits a b ↔ a &&& b = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simpa [Nat.testBit_land] using h i
  · intro h i ⟨ha, hb⟩
    have := congrArg (fun n => n.testBit i) h
    simp [ha, hb] at this

/-- `p` and `P k + r` have disjoint binary digits for a power of two `P > p, r` when `p` and
`r` do. -/
private theorem disjointBits_mul_add {p P L : ℕ} (k r : ℕ) (hP : ∃ m, P = 2^m) (hp : p < P)
    (hr : r < P) (hpr : DisjointBits p r) (hL : L = P * k + r) : DisjointBits p L := by
  obtain ⟨m, rfl⟩ := hP
  subst hL
  have h1 : DisjointBits (2^m * k) p :=
    (disjointBits_of_lt_pow_dvd hp (Dvd.intro k rfl)).symm
  have h3 : DisjointBits (2^m * k) r := (disjointBits_of_lt_pow_dvd hr (Dvd.intro k rfl)).symm
  exact (h1.add_left hpr.symm h3).symm

private theorem disjointBits_of_land {a b : ℕ} (h : a &&& b = 0) : DisjointBits a b :=
  (disjointBits_iff_land a b).mpr h

private theorem row_1 (d q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex 1) d d) q ↔ q + 1 ≤ 2 * (d / 2) :=
  coindex_boundarySimplex_of
    (disjointBits_mul_add (d / 2) 0 ⟨1, rfl⟩ (by norm_num) (by norm_num)
      (disjointBits_of_land (by decide)) (by ring))
    (by omega) (Or.inr (exists_nonsingular_mono le_rfl le_rfl (by omega) (lemma_3_1_b (d / 2))))
    q

private theorem row_2 (d q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex 2) d d) q ↔
      q + 1 ≤ if d % 4 = 3 then 4 * (d / 4) + 1 else 4 * (d / 4) := by
  split_ifs with hd
  · exact coindex_boundarySimplex_of
      (disjointBits_mul_add (d / 4) 1 ⟨2, rfl⟩ (by norm_num) (by norm_num)
        (disjointBits_of_land (by decide)) rfl)
      (by omega) (Or.inr (exists_nonsingular_mono le_rfl le_rfl (by omega)
        (lemma_3_1_e 2 (4 * (d / 4))))) q
  · exact coindex_boundarySimplex_of
      (disjointBits_mul_add (d / 4) 0 ⟨2, rfl⟩ (by norm_num) (by norm_num)
        (disjointBits_of_land (by decide)) rfl)
      (by omega) (Or.inr (exists_nonsingular_mono (by norm_num) le_rfl (by omega)
        (lemma_3_1_c (d / 4)))) q

private theorem row_3 (d q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex 3) d d) q ↔ q + 1 ≤ 4 * (d / 4) :=
  coindex_boundarySimplex_of
    (disjointBits_mul_add (d / 4) 0 ⟨2, rfl⟩ (by norm_num) (by norm_num)
      (disjointBits_of_land (by decide)) rfl)
    (by omega) (Or.inr (exists_nonsingular_mono le_rfl le_rfl (by omega) (lemma_3_1_c (d / 4))))
    q

private theorem row_4 (d q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex 4) d d) q ↔
      q + 1 ≤ if 5 ≤ d % 8 then 8 * (d / 8) + d % 8 - 4 else 8 * (d / 8) := by
  split_ifs with hd
  · exact coindex_boundarySimplex_of
      (disjointBits_mul_add (d / 8) (d % 8 - 4) ⟨3, rfl⟩ (by norm_num) (by omega)
        (disjointBits_of_lt_pow_dvd (k := 2) (by omega) (dvd_refl 4)).symm (by omega))
      (by omega) (Or.inr (exists_nonsingular_mono le_rfl (by omega) (by omega)
        (lemma_3_1_e 4 (8 * (d / 8) + d % 8 - 5)))) q
  · exact coindex_boundarySimplex_of
      (disjointBits_mul_add (d / 8) 0 ⟨3, rfl⟩ (by norm_num) (by norm_num)
        (disjointBits_of_land (by decide)) rfl)
      (by omega) (Or.inr (exists_nonsingular_mono (by norm_num) le_rfl (by omega)
        (lemma_3_1_d (d / 8)))) q

private theorem row_5 (d q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex 5) d d) q ↔
      q + 1 ≤ if 6 ≤ d % 8 then 8 * (d / 8) + 2 else 8 * (d / 8) := by
  split_ifs with hd
  · exact coindex_boundarySimplex_of
      (disjointBits_mul_add (d / 8) 2 ⟨3, rfl⟩ (by norm_num) (by norm_num)
        (disjointBits_of_land (by decide)) rfl)
      (by omega) (Or.inr (exists_nonsingular_mono le_rfl le_rfl (by omega)
        (exists_nonsingular_sum
          (exists_nonsingular_mono (by norm_num) le_rfl le_rfl (lemma_3_1_d (d / 8)))
          (exists_nonsingular_flip (lemma_3_1_b 3))))) q
  · exact coindex_boundarySimplex_of
      (disjointBits_mul_add (d / 8) 0 ⟨3, rfl⟩ (by norm_num) (by norm_num)
        (disjointBits_of_land (by decide)) rfl)
      (by omega) (Or.inr (exists_nonsingular_mono (by norm_num) le_rfl (by omega)
        (lemma_3_1_d (d / 8)))) q

private theorem row_6 (d q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex 6) d d) q ↔
      q + 1 ≤ if d % 8 = 7 then 8 * (d / 8) + 1 else 8 * (d / 8) := by
  split_ifs with hd
  · exact coindex_boundarySimplex_of
      (disjointBits_mul_add (d / 8) 1 ⟨3, rfl⟩ (by norm_num) (by norm_num)
        (disjointBits_of_land (by decide)) rfl)
      (by omega) (Or.inr (exists_nonsingular_mono le_rfl le_rfl (by omega)
        (lemma_3_1_e 6 (8 * (d / 8))))) q
  · exact coindex_boundarySimplex_of
      (disjointBits_mul_add (d / 8) 0 ⟨3, rfl⟩ (by norm_num) (by norm_num)
        (disjointBits_of_land (by decide)) rfl)
      (by omega) (Or.inr (exists_nonsingular_mono (by norm_num) le_rfl (by omega)
        (lemma_3_1_d (d / 8)))) q

private theorem row_7 (d q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex 7) d d) q ↔ q + 1 ≤ 8 * (d / 8) :=
  coindex_boundarySimplex_of
    (disjointBits_mul_add (d / 8) 0 ⟨3, rfl⟩ (by norm_num) (by norm_num)
      (disjointBits_of_land (by decide)) rfl)
    (by omega) (Or.inr (exists_nonsingular_mono le_rfl le_rfl (by omega) (lemma_3_1_d (d / 8))))
    q

private theorem row_8 (d q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex 8) d d) q ↔
      q + 1 ≤ if 8 ≤ d % 16 then 16 * (d / 16) + d % 16 - 8 else 16 * (d / 16) := by
  split_ifs with hd
  · refine coindex_boundarySimplex_of
      (disjointBits_mul_add (d / 16) (d % 16 - 8) ⟨4, rfl⟩ (by norm_num) (by omega)
        (disjointBits_of_lt_pow_dvd (k := 3) (by omega) (dvd_refl 8)).symm (by omega))
      (by omega) ?_ q
    by_cases hL : 16 * (d / 16) + d % 16 - 8 = 0
    · exact Or.inl hL
    · exact Or.inr (exists_nonsingular_mono le_rfl (by omega) (by omega)
        (lemma_3_1_e 8 (16 * (d / 16) + d % 16 - 9)))
  · exact coindex_boundarySimplex_of
      (disjointBits_mul_add (d / 16) 0 ⟨4, rfl⟩ (by norm_num) (by norm_num)
        (disjointBits_of_land (by decide)) rfl)
      (by omega) (Or.inr (exists_nonsingular_mono le_rfl (by omega) (by omega)
        (exists_nonsingular_mul lemma_3_1_g (d / 16)))) q

/-- The rows `p = 1, …, 8` of Figure 1 of arXiv:2010.11996, for every `d`:
`coind AEmb_d(∂Δ_{p+1}, ℝ^d) = rowLevel p d - 1`. -/
theorem figure_1_row (p : Fin 8) (d q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex (p+1)) d d) q ↔ q + 1 ≤ rowLevel (p+1) d := by
  fin_cases p
  · exact row_1 d q
  · exact row_2 d q
  · exact row_3 d q
  · exact row_4 d q
  · exact row_5 d q
  · exact row_6 d q
  · exact row_7 d q
  · exact row_8 d q

/-- The printed entries of Figure 1 of arXiv:2010.11996, rows `p = 1, …, 8` and columns
`d = 1, …, 25`, with `-1` for the blank entries. -/
def figure1Table : Fin 8 → Fin 25 → ℤ :=
  ![![-1, 1, 1, 3, 3, 5, 5, 7, 7, 9, 9, 11, 11, 13, 13, 15, 15, 17, 17, 19, 19, 21, 21, 23, 23],
    ![-1, -1, 0, 3, 3, 3, 4, 7, 7, 7, 8, 11, 11, 11, 12, 15, 15, 15, 16, 19, 19, 19, 20, 23, 23],
    ![-1, -1, -1, 3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15, 19, 19, 19, 19, 23, 23],
    ![-1, -1, -1, -1, 0, 1, 2, 7, 7, 7, 7, 7, 8, 9, 10, 15, 15, 15, 15, 15, 16, 17, 18, 23, 23],
    ![-1, -1, -1, -1, -1, 1, 1, 7, 7, 7, 7, 7, 7, 9, 9, 15, 15, 15, 15, 15, 15, 17, 17, 23, 23],
    ![-1, -1, -1, -1, -1, -1, 0, 7, 7, 7, 7, 7, 7, 7, 8, 15, 15, 15, 15, 15, 15, 15, 16, 23, 23],
    ![-1, -1, -1, -1, -1, -1, -1, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 15, 15, 15, 15, 15, 23, 23],
    ![-1, -1, -1, -1, -1, -1, -1, -1, 0, 1, 2, 3, 4, 5, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16]]

/-- `rowLevel` reproduces the printed table. -/
theorem rowLevel_eq_figure1Table :
    ∀ p : Fin 8, ∀ d : Fin 25, (rowLevel (p+1) (d+1) : ℤ) - 1 = figure1Table p d := by
  decide

/-- Figure 1 of arXiv:2010.11996 as printed: the entry in row `p` and column `d` is the
coindex of `AEmb_d(∂Δ_{p+1}, ℝ^d)`, a blank entry meaning that the space is empty. -/
theorem figure_1 (p : Fin 8) (d : Fin 25) (q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex (p+1)) (d+1) (d+1)) q ↔ (q : ℤ) ≤ figure1Table p d := by
  rw [figure_1_row, ← rowLevel_eq_figure1Table]
  omega

end SpacesOfEmbeddings
