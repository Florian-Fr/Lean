module

public import TopComb.Arrangement.Levels.CellVertices
public import TopComb.Arrangement.ManyCells.DoubledLines
public import TopComb.Incidences.GridIncidences

/-!
# Incidences of points and lines, and the complexity of many cells

Let `I(m, n)` be the largest number of incidences between `m` points and `n` lines in the plane, and
let `K(m, n)` be the largest number of vertices of `m` cells in an arrangement of `n` lines. If each
of the `n` lines is replaced by two parallel lines close to it, then a point on `k ≥ 2` of the lines
lies in a cell with at least `2 k` vertices. This gives `I(m, n) ≤ K(m, 2 n) / 2`, as long as there
are sufficiently many cells: a point on only one line may share its cell with other points, and has
to be replaced by another cell. The precise condition is `n ≥ 2` and `m ≤ n (7 n - 3) / 2`, apart
from the trivial cases `m = 0` and `n = 0`. For larger `m` the arrangements of `2 n` lines do not
have enough cells with vertices, while the number of incidences increases with `m`. The inequality
`I(m, n) ≤ K(m, 2 n) / 2 + m` holds without conditions.

## Main results

* `AffineArrangement.two_mul_maxIncidences_le_add`: `2 I(m, n) ≤ K(m, 2 n) + 2 m`.
* `AffineArrangement.two_mul_maxIncidences_le`: `2 I(m, n) ≤ K(m, 2 n)` for `n ≥ 2` and
  `2 m ≤ n (7 n - 3)`.
* `AffineArrangement.two_mul_maxIncidences_le_iff`: **the precise condition** for this inequality.
* `AffineArrangement.rpow_mul_rpow_add_le_maxCellFaces`: **the lower bound** of the order
  `m^(2/3) n^(2/3) + m + n` for `K(m, n)`, if `n ≥ 2` and `1 ≤ m ≤ n^2`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.1.
-/

@[expose] public section

open Module TopComb.Incidences
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

/-- The euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem finrank_plane : finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

/-- If the sum of the weights is at least `2 #A + c` for `A` and at least `2 #R + c` for a larger
set `R`, then there are sets of every size between them with this property. -/
private theorem exists_subset_sum_ge {α : Type*} (w : α → ℕ) {A R : Finset α} (hAR : A ⊆ R)
    {c m : ℕ} (hA : 2 * A.card + c ≤ ∑ x ∈ A, w x) (hR : 2 * R.card + c ≤ ∑ x ∈ R, w x)
    (h1 : A.card ≤ m) (h2 : m ≤ R.card) :
    ∃ B ⊆ R, B.card = m ∧ 2 * m + c ≤ ∑ x ∈ B, w x := by
  classical
  set T := A ∪ R.filter fun x => 2 ≤ w x with hT
  have hTR : T ⊆ R := Finset.union_subset hAR (Finset.filter_subset _ _)
  rcases le_total m T.card with h3 | h3
  · obtain ⟨B, hAB, hBT, hB⟩ := Finset.exists_subsuperset_card_eq Finset.subset_union_left h1 h3
    refine ⟨B, hBT.trans hTR, hB, ?_⟩
    have h4 : (B \ A).card • 2 ≤ ∑ x ∈ B \ A, w x := Finset.card_nsmul_le_sum _ _ _ fun x hx => by
      obtain ⟨hx, hxA⟩ := Finset.mem_sdiff.1 hx
      exact (Finset.mem_filter.1 ((Finset.mem_union.1 (hBT hx)).resolve_left hxA)).2
    have h5 := Finset.sum_sdiff (f := w) hAB
    have h6 := Finset.card_sdiff_add_card_eq_card hAB
    rw [smul_eq_mul] at h4
    omega
  · obtain ⟨B, hTB, hBR, hB⟩ := Finset.exists_subsuperset_card_eq hTR h3 h2
    refine ⟨B, hBR, hB, ?_⟩
    have h4 : ∑ x ∈ R \ B, w x ≤ (R \ B).card • 1 := Finset.sum_le_card_nsmul _ _ _ fun x hx => by
      obtain ⟨hx, hxB⟩ := Finset.mem_sdiff.1 hx
      by_contra! h
      exact hxB (hTB (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)))
    have h5 := Finset.sum_sdiff (f := w) hBR
    have h6 := Finset.card_sdiff_add_card_eq_card hBR
    rw [smul_eq_mul] at h4
    omega

variable {m n : ℕ}

variable (m n) in
/-- The cells for the points on at least two lines, in an arrangement in general position. Here `s`
is the number of these points, and `s + c` the number of their incidences. -/
private theorem exists_cells_of_maxIncidences : ∃ (s c : ℕ) (ι : Type) (_ : Fintype ι)
    (f : ι → ℝ² →ᵃ[ℝ] ℝ) (A : Finset (ι → SignType)), Fintype.card ι = 2 * n ∧
      IsGeneralPosition f ∧ (A : Set (ι → SignType)) ⊆ regions f ∧ A.card = s ∧ s ≤ m ∧
        maxIncidences m n ≤ m + c ∧ c ≤ n.choose 2 ∧
          2 * s + 2 * c ≤ ∑ τ ∈ A, (cellFaces f 0 τ).ncard := by
  classical
  obtain ⟨P, L, hP, hL, hline, hI⟩ := exists_card_eq_maxIncidences m n
  choose f a b h1 hl hf using fun ℓ : L => exists_normalized_form ℓ.1 (hline ℓ ℓ.2)
  have hhyp : ∀ ℓ, hyperplane (f ℓ) = ℓ.1 := fun ℓ => by
    ext x
    rw [mem_hyperplane, hf]
  have hinj : Function.Injective fun ℓ => hyperplane (f ℓ) := fun ℓ ℓ' h =>
    Subtype.ext ((hhyp ℓ).symm.trans (Eq.trans h (hhyp ℓ')))
  have hk : ∀ p, (zeroIndices f p).card = (L.filter fun ℓ => p ∈ ℓ).card := fun p => by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext ℓ
    simp only [Finset.mem_map, mem_zeroIndices, Finset.mem_filter]
    constructor
    · rintro ⟨ℓ, h, rfl⟩
      exact ⟨ℓ.2, (hf ℓ p).2 h⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨ℓ, h⟩, (hf ⟨ℓ, h⟩ p).1 h', rfl⟩
  set P₂ := P.filter fun p => 2 ≤ (zeroIndices f p).card with hP₂
  obtain ⟨F, c, hc, hcF, hcv⟩ := exists_cells_of_points h1 hl hinj P₂
    fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨G, hG, hFG, hv⟩ := exists_simple_cells (by rw [finrank_plane]; omega) F
  refine ⟨P₂.card, ∑ p ∈ P₂, ((zeroIndices f p).card - 1), L × Bool, inferInstance, G,
    P₂.image c, ?_, hG, ?_, Finset.card_image_of_injOn hc,
    hP ▸ Finset.card_le_card (Finset.filter_subset _ _), ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_coe, hL, Fintype.card_bool, mul_comm]
  · intro σ hσ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hσ)
    exact hFG (hcF p hp)
  · -- the number of incidences
    have h2 : maxIncidences m n = ∑ p ∈ P, (zeroIndices f p).card := by
      rw [← hI, Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun p _ => by rw [hk, Finset.card_filter]
    rw [h2, ← hP, ← Finset.sum_filter_add_sum_filter_not P
      fun p => 2 ≤ (zeroIndices f p).card, ← hP₂]
    have h3 : ∑ p ∈ P₂, (zeroIndices f p).card = P₂.card +
        ∑ p ∈ P₂, ((zeroIndices f p).card - 1) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := (Finset.mem_filter.1 hp).2
      omega
    have h4 : ∑ p ∈ P.filter fun p => ¬2 ≤ (zeroIndices f p).card, (zeroIndices f p).card ≤
        (P.filter fun p => ¬2 ≤ (zeroIndices f p).card).card • 1 :=
      Finset.sum_le_card_nsmul _ _ _ fun p hp => by
        have := (Finset.mem_filter.1 hp).2
        omega
    have h5 := Finset.card_filter_add_card_filter_not (s := P)
      fun p => 2 ≤ (zeroIndices f p).card
    rw [← hP₂] at h5
    rw [smul_eq_mul] at h4
    omega
  · -- pairs of lines
    have h2 := (rectangleFree_mem_line P hline).swap.sum_choose_le
    rw [hL] at h2
    refine le_trans ?_ (h2.trans (by omega))
    refine le_trans (Finset.sum_le_sum fun p hp => ?_)
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    rw [← hk]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Finset.mem_filter.1 hp).2
    rw [hk, show k + 2 = (k + 1) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    omega
  · rw [Finset.sum_image hc, Finset.card_eq_sum_ones, ← mul_add, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => le_trans ?_ ((hcv p hp).trans (hv _ (hcF p hp) 0))
    have := (Finset.mem_filter.1 hp).2
    omega

variable (m n) in
/-- **Incidences and cells, without conditions**: `I(m, n) ≤ K(m, 2 n) / 2 + m`. -/
theorem two_mul_maxIncidences_le_add :
    2 * maxIncidences m n ≤ maxCellFaces 0 m (2 * n) + 2 * m := by
  obtain ⟨s, c, ι, _, f, A, hι, -, hA, hAs, hsm, h1, -, h2⟩ := exists_cells_of_maxIncidences m n
  have h3 := sum_ncard_cellFaces_le_maxCellFaces f hA (hAs.trans_le hsm) 0
  rw [hι] at h3
  omega

/-- **Incidences and cells** (J. Matoušek, *Lectures on Discrete Geometry*, Section 4.1):
`I(m, n) ≤ K(m, 2 n) / 2` for `n ≥ 2` and `m ≤ n (7 n - 3) / 2`. -/
theorem two_mul_maxIncidences_le (hn : 2 ≤ n) (hm : 2 * m + 3 * n ≤ 7 * n ^ 2) :
    2 * maxIncidences m n ≤ maxCellFaces 0 m (2 * n) := by
  classical
  obtain ⟨s, c, ι, _, f, A, hι, hf, hA, hAs, hsm, h1, hc, h2⟩ := exists_cells_of_maxIncidences m n
  obtain ⟨R, hR⟩ := (Set.toFinite (regions f)).exists_finset_coe
  have h3 := hf.sum_ncard_cellFaces_zero finrank_plane hR
  have h4 : R.card = (2 * n).choose 2 + 2 * n + 1 := by
    rw [← Set.ncard_coe_finset, hR, ncard_regions_of_finrank_eq_two finrank_plane hf, hι]
  rw [hι] at h3
  have h5 := two_mul_choose_two n
  have h6 := two_mul_choose_two (2 * n)
  rcases le_total m R.card with h7 | h7
  · obtain ⟨B, hBR, hB, h8⟩ := exists_subset_sum_ge (fun τ => (cellFaces f 0 τ).ncard)
      (Finset.coe_subset.1 (hR ▸ hA)) (c := 2 * c) (by rw [hAs]; exact h2)
      (by rw [h3, h4]; nlinarith) (hAs.trans_le hsm) h7
    have h9 := sum_ncard_cellFaces_le_maxCellFaces f (hR ▸ Finset.coe_subset.2 hBR) hB.le 0
    rw [hι] at h9
    omega
  · have h9 := sum_ncard_cellFaces_le_maxCellFaces f hR.subset h7 0
    rw [hι, h3] at h9
    nlinarith

/-- A lower bound for the number of incidences: `I(m, n) ≥ m + C(n, 2)` for `m ≥ C(n, 2)` and
`n ≥ 1`. The points are the vertices of a simple arrangement and further points on one of its
lines. -/
theorem add_choose_two_le_maxIncidences (hn : 1 ≤ n) (hm : n.choose 2 ≤ m) :
    m + n.choose 2 ≤ maxIncidences m n := by
  classical
  have hd := finrank_plane
  obtain ⟨f, hf⟩ := exists_isGeneralPosition (Fin n) ℝ ℝ²
  have hlin := hf.linear_ne_zero (by omega)
  have hinj := hf.injective_hyperplane (by omega)
  -- the vertices
  obtain ⟨P₀, hP₀⟩ := hf.finite_vertices.exists_finset_coe
  have hmP₀ : ∀ p, p ∈ P₀ ↔ (zeroIndices f p).card = 2 := fun p => by
    rw [← Finset.mem_coe, hP₀, hd]
    rfl
  have h1 : P₀.card = n.choose 2 := by
    have h2 := hf.ncard_vertices
    rw [hd, Fintype.card_fin] at h2
    rw [← h2, ← Set.ncard_coe_finset]
    have hz : ∀ x, (zeroIndices f x).card = (Finset.univ.filter
        fun i => signVector f x i = 0).card := fun x => by
      congr 1
      ext i
      simp [signVector_eq_zero_iff]
    refine Set.ncard_congr (fun p _ => signVector f p) (fun p hp => ⟨⟨p, rfl⟩, ?_⟩)
      (fun p q hp hq h => ?_) fun σ hσ => ?_
    · have h3 := hf.faceDim_add_card (σ := signVector f p) ⟨p, rfl⟩
      rw [← hz, (hmP₀ p).1 (Finset.mem_coe.1 hp), hd] at h3
      omega
    · refine hf.eq_of_zeroIndices ((hmP₀ p).1 (Finset.mem_coe.1 hp) |>.trans hd.symm) fun i hi => ?_
      exact signVector_eq_zero_iff.1 ((congrFun h i).symm.trans (signVector_eq_zero_iff.2 hi))
    · obtain ⟨⟨p, rfl⟩, h3⟩ := hσ
      have h4 := hf.faceDim_add_card (σ := signVector f p) ⟨p, rfl⟩
      rw [← hz, h3, hd, zero_add] at h4
      exact ⟨p, Finset.mem_coe.2 ((hmP₀ p).2 h4), rfl⟩
  -- further points on the first line
  let i₀ : Fin n := ⟨0, hn⟩
  have hinf : (hyperplane (f i₀) : Set ℝ²).Infinite := by
    obtain ⟨p, hp⟩ := ((hf {i₀}).1 (by rw [Finset.card_singleton]; omega)).1
    have hp : f i₀ p = 0 := (mem_flat.1 hp).2 i₀ (by simp)
    have h2 := finrank_direction_hyperplane hd (hlin i₀)
    obtain ⟨⟨v, hv⟩, hv0, -⟩ := finrank_eq_one_iff'.1 h2
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => p + t • v) (fun s t hst => ?_)
      fun t => add_smul_mem (mem_hyperplane.2 hp) hv t
    exact smul_left_injective ℝ (fun h => hv0 (Subtype.ext h)) (add_left_cancel hst)
  obtain ⟨Q, hQ, hQc⟩ := (hinf.sdiff P₀.finite_toSet).exists_subset_card_eq (m - n.choose 2)
  have hdisj : Disjoint P₀ Q := Finset.disjoint_left.2 fun p hp hq =>
    (hQ (Finset.mem_coe.2 hq)).2 (Finset.mem_coe.2 hp)
  let L : Finset (AffineSubspace ℝ ℝ²) := Finset.univ.image fun i => hyperplane (f i)
  have hL : L.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hLp : ∀ p, (L.filter fun ℓ => p ∈ ℓ).card = (zeroIndices f p).card := fun p => by
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext ℓ
    simp only [L, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_zeroIndices]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, mem_hyperplane.1 h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, rfl⟩, mem_hyperplane.2 h⟩
  have h2 := card_le_maxIncidences (P := P₀ ∪ Q) (L := L) (m := m) (n := n)
    (by rw [Finset.card_union_of_disjoint hdisj, h1, hQc]; omega) hL.le fun ℓ hℓ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hℓ
      exact finrank_direction_hyperplane hd (hlin i)
  refine le_trans ?_ h2
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_union hdisj]
  simp only [← Finset.card_filter, hLp]
  have h3 : ∑ p ∈ P₀, (zeroIndices f p).card = P₀.card * 2 := by
    rw [Finset.sum_congr rfl fun p hp => (hmP₀ p).1 hp, Finset.sum_const, smul_eq_mul]
  have h4 : Q.card • 1 ≤ ∑ p ∈ Q, (zeroIndices f p).card :=
    Finset.card_nsmul_le_sum _ _ _ fun p hp => Finset.card_pos.2
      ⟨i₀, mem_zeroIndices.2 (mem_hyperplane.1 (hQ (Finset.mem_coe.2 hp)).1)⟩
  rw [smul_eq_mul] at h4
  omega

/-- **Incidences and cells, the precise condition**: the inequality `I(m, n) ≤ K(m, 2 n) / 2` of
J. Matoušek, *Lectures on Discrete Geometry*, Section 4.1, holds if and only if `m = 0`, or `n = 0`,
or `n ≥ 2` and `m ≤ n (7 n - 3) / 2`. -/
theorem two_mul_maxIncidences_le_iff : 2 * maxIncidences m n ≤ maxCellFaces 0 m (2 * n) ↔
    m = 0 ∨ n = 0 ∨ 2 ≤ n ∧ 2 * m + 3 * n ≤ 7 * n ^ 2 := by
  constructor
  · intro h
    by_contra! hcon
    obtain ⟨hm, hn, h1⟩ := hcon
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · have h2 := maxCellFaces_zero_le_mul m 2
      rw [maxIncidences_one_right] at h
      rw [Nat.choose_self, mul_one] at h2
      change 2 * m ≤ maxCellFaces 0 m 2 at h
      omega
    · have h2 := h1 hn2
      have h3 := maxCellFaces_zero_le m (2 * n)
      have h5 := two_mul_choose_two n
      have h6 := two_mul_choose_two (2 * n)
      have h4 := add_choose_two_le_maxIncidences (m := m) (n := n) (by omega) (by nlinarith)
      nlinarith
  · rintro (rfl | rfl | ⟨hn, hm⟩)
    · have := maxIncidences_le_mul 0 n
      omega
    · have := maxIncidences_le_mul m 0
      omega
    · exact two_mul_maxIncidences_le hn hm

/-! ### The lower bound for the complexity of `m` cells -/

private theorem one_le_maxCellFaces : 1 ≤ maxCellFaces 0 1 2 := by
  obtain ⟨f, -, C, hC, -, h⟩ := exists_sum_eq_maxCellFaces 0 4 2
  rw [maxCellFaces_zero_eq (by simp)] at h
  obtain ⟨τ, hτ, h1⟩ : ∃ τ ∈ C, 1 ≤ (cellFaces f 0 τ).ncard := by
    by_contra! h1
    rw [Finset.sum_eq_zero fun τ hτ => Nat.lt_one_iff.1 (h1 τ hτ)] at h
    simp at h
  have h2 := sum_ncard_cellFaces_le_maxCellFaces (m := 1) f (C := {τ})
    (by simpa using hC hτ) (by simp) 0
  rw [Finset.sum_singleton, Fintype.card_fin] at h2
  exact h1.trans h2

/-- **The complexity of `m` cells has the same order of magnitude as the number of incidences**, if
`m` is at most of the order of the number of all cells: `m^(2/3) n^(2/3) + m + n ≤ 90 K(m, n)` for
`n ≥ 2` and `1 ≤ m ≤ n^2`, where `K(m, n)` is the largest number of vertices of `m` cells. -/
theorem rpow_mul_rpow_add_le_maxCellFaces (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n ^ 2) :
    (m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + m + n ≤ 90 * maxCellFaces 0 m n := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set X : ℝ := (m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) with hX
  have h27 : (27 : ℝ) ^ (2 / 3 : ℝ) = 9 := by
    rw [show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  -- the term `m`
  have h1 : (m : ℝ) ≤ X := by
    have h2 : (m : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [show (2 / 3 : ℝ) = (2 : ℕ) * (1 / 3 : ℝ) by norm_num, Real.rpow_mul hn0,
        Real.rpow_natCast]
      exact Real.rpow_le_rpow hm0 (by exact_mod_cast hmn) (by norm_num)
    have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
    calc (m : ℝ) = (m : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hm1]
          norm_num
      _ ≤ X := mul_le_mul_of_nonneg_left h2 (by positivity)
  suffices h2 : X + n ≤ 45 * maxCellFaces 0 m n by linarith
  rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with h3 | h3
  · have h4 : X ≤ 9 := by
      rw [hX, ← Real.mul_rpow hm0 hn0, ← h27]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h5 : m * n ≤ 27 := (Nat.mul_le_mul (hmn.trans (Nat.pow_le_pow_left h3 2)) h3)
      exact_mod_cast h5
    have h5 : (1 : ℝ) ≤ maxCellFaces 0 m n := by
      exact_mod_cast one_le_maxCellFaces.trans (maxCellFaces_mono hm hn)
    have h6 : (n : ℝ) ≤ 3 := by exact_mod_cast h3
    linarith
  · obtain ⟨N, hN⟩ : ∃ N, N = n / 2 := ⟨_, rfl⟩
    have hN2 : 2 ≤ N := by omega
    have hnN : n ≤ 3 * N := by omega
    set M := min m (N ^ 2) with hM
    have hM1 : 1 ≤ M := le_min hm (Nat.one_le_pow _ _ (by omega))
    have hmM : m ≤ 9 * M := by
      rcases le_total m (N ^ 2) with h | h
      · rw [hM, min_eq_left h]
        omega
      · rw [hM, min_eq_right h]
        calc m ≤ n ^ 2 := hmn
          _ ≤ (3 * N) ^ 2 := Nat.pow_le_pow_left hnN 2
          _ = 9 * N ^ 2 := by ring
    have h4 : 2 * maxIncidences M N ≤ maxCellFaces 0 m n :=
      (two_mul_maxIncidences_le hN2 (by
        have : M ≤ N ^ 2 := min_le_right _ _
        nlinarith)).trans (maxCellFaces_mono (min_le_left _ _) (by omega))
    have h4 : 2 * (maxIncidences M N : ℝ) ≤ maxCellFaces 0 m n := by exact_mod_cast h4
    have h5 := add_le_ten_mul_maxIncidences hM1 (show 1 ≤ N by omega)
    have h6 : X ≤ 9 * ((M : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) := by
      rw [hX, ← Real.mul_rpow hm0 hn0, ← h27, ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h7 : m * n ≤ 9 * M * (3 * N) := Nat.mul_le_mul hmM hnN
      have h8 : ((m * n : ℕ) : ℝ) ≤ ((9 * M * (3 * N) : ℕ) : ℝ) := Nat.cast_le.2 h7
      push_cast at h8
      linarith
    have h7 : (n : ℝ) ≤ 3 * N := by exact_mod_cast hnN
    have h8 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h9 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith

end TopComb.AffineArrangement
