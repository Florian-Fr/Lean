module

public import TopComb.FairDivision.Sperner

@[expose] public section

/-!
# Prescribed multiplicities in Sperner labelings

The two assertions of Meunier–Su, Theorem 2.1 of arXiv:1801.02044, follow by
putting a transport plan with prescribed marginals on the incidences between
labelings and labels on a single face.
-/

noncomputable section

-- The triangulation API uses the set of barycentric coordinates.
set_option linter.deprecated false

open Geometry Finset

namespace TopComb.FairDivision

variable {d m : ℕ} {T : SimplicialComplex ℝ (Fin (d + 1) → ℝ)}

/-- There is a face on which the labeling incidences support a nonnegative
matrix with prescribed probability vectors as row and column sums. -/
theorem exists_label_transport (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (d + 1)))
    (ℓ : Fin m → (Fin (d + 1) → ℝ) → Fin (d + 1))
    (hℓ : ∀ i, IsSpernerLabeling T (ℓ i))
    {a : Fin m → ℝ} (ha : a ∈ stdSimplex ℝ (Fin m))
    {b : Fin (d + 1) → ℝ} (hb : b ∈ stdSimplex ℝ (Fin (d + 1))) :
    ∃ s ∈ T.faces, ∃ w : Fin m → Fin (d + 1) → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = a i) ∧ (∀ j, ∑ i, w i j = b j) ∧
      ∀ i j, j ∉ s.image (ℓ i) → w i j = 0 := by
  obtain ⟨x, hx, heq⟩ := weighted_labelingMap_surjective hfin hspace ℓ hℓ a ha.1 ha.2 hb
  obtain ⟨s, hs, hxs⟩ := T.mem_space_iff.mp (hspace ▸ hx)
  refine ⟨s, hs, fun i j => a i * labelingMap T hfin (ℓ i) x j, ?_, ?_, ?_, ?_⟩
  · exact fun i j => mul_nonneg (ha.1 i) ((labelingMap_mem hfin hspace (ℓ i) hx).1 j)
  · intro i
    rw [← mul_sum, (labelingMap_mem hfin hspace (ℓ i) hx).2, mul_one]
  · intro j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun heq j
  · intro i j hj
    dsimp only
    rw [labelingMap_zero_of_not_mem_image hfin (ℓ i) hs hxs hj, mul_zero]

private theorem uniform_mem {n : ℕ} (hn : 0 < n) :
    (fun _ : Fin n => (1 : ℝ) / n) ∈ stdSimplex ℝ (Fin n) := by
  refine ⟨fun _ => by positivity, ?_⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem quota_mem {n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : Fin m → ℕ)
    (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = m + n - 1) :
    (fun i => ((k i : ℝ) - 1 + 1 / m) / n) ∈ stdSimplex ℝ (Fin m) := by
  refine ⟨fun i => div_nonneg (add_nonneg ?_ (by positivity)) (by positivity), ?_⟩
  · exact sub_nonneg.mpr (by exact_mod_cast hk i)
  · have hsum : ∑ i, (k i : ℝ) + 1 = (m : ℝ) + n := by
      exact_mod_cast (show ∑ i, k i + 1 = m + n by omega)
    rw [← sum_div, sum_add_distrib, sum_sub_distrib, (uniform_mem hm).2,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_eq_iff (by positivity)]
    linarith

private theorem quota_le {n k : ℕ} (hm : 0 < m) (hn : 0 < n)
    (w : Fin n → ℝ) (hw : ∑ j, w j = ((k : ℝ) - 1 + 1 / m) / n)
    (hb : ∀ j, w j ≤ 1 / n) (s : Finset (Fin n)) (hs : ∀ j, j ∉ s → w j = 0) :
    k ≤ s.card := by
  have hle := sum_le_sum (s := s) (fun j _ => hb j)
  rw [sum_subset (subset_univ s) (fun j _ hj => hs j hj), hw, sum_const, nsmul_eq_mul,
    ← mul_div_assoc, mul_one, div_le_div_iff_of_pos_right (by positivity)] at hle
  by_contra! h
  have h' : (s.card : ℝ) + 1 ≤ k := by exact_mod_cast h
  linarith [show 0 < (1 : ℝ) / m by positivity]

/-- Meunier–Su, Theorem 2.1(1). One face attains all the prescribed
multiplicities of distinct labels, and every label occurs. -/
theorem multilabeled_sperner_rows (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (d + 1)))
    (ℓ : Fin m → (Fin (d + 1) → ℝ) → Fin (d + 1))
    (hℓ : ∀ i, IsSpernerLabeling T (ℓ i))
    (hm : 0 < m) (k : Fin m → ℕ) (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = m + d) :
    ∃ s ∈ T.faces, (∀ i, k i ≤ (s.image (ℓ i)).card) ∧ ∀ j, ∃ i, j ∈ s.image (ℓ i) := by
  obtain ⟨s, hsf, w, hw, hr, hc, hzero⟩ := exists_label_transport hfin hspace ℓ hℓ
    (quota_mem hm (Nat.succ_pos d) k hk (by omega)) (uniform_mem (Nat.succ_pos d))
  refine ⟨s, hsf, fun i => quota_le hm (Nat.succ_pos d) (w i) (hr i) ?_ _ (hzero i), ?_⟩
  · intro j
    rw [← hc j]
    exact single_le_sum (fun l _ => hw l j) (mem_univ i)
  · intro j
    by_contra! h
    have he := hc j
    rw [sum_eq_zero (fun i _ => hzero i j (h i))] at he
    exact (ne_of_gt (by positivity)) he.symm

/-- Meunier–Su, Theorem 2.1(2). Each label occurs on the chosen face
under at least the specified number of different labelings. -/
theorem multilabeled_sperner_columns (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (d + 1)))
    (ℓ : Fin m → (Fin (d + 1) → ℝ) → Fin (d + 1))
    (hℓ : ∀ i, IsSpernerLabeling T (ℓ i))
    (hm : 0 < m) (k : Fin (d + 1) → ℕ) (hk : ∀ j, 0 < k j) (hs : ∑ j, k j = m + d) :
    ∃ s ∈ T.faces, ∀ j, k j ≤ #{i | j ∈ s.image (ℓ i)} := by
  obtain ⟨s, hsf, w, hw, hr, hc, hzero⟩ := exists_label_transport hfin hspace ℓ hℓ
    (uniform_mem hm) (quota_mem (Nat.succ_pos d) hm k hk (hs.trans (by omega)))
  refine ⟨s, hsf, fun j => quota_le (Nat.succ_pos d) hm (fun i => w i j) (hc j) ?_ _ ?_⟩
  · intro i
    rw [← hr i]
    exact single_le_sum (fun l _ => hw i l) (mem_univ j)
  · intro i hi
    exact hzero i j (fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩))

end TopComb.FairDivision
