module

public import TopComb.KSets.SelectionBound
public import TopComb.KSets.SensitiveBounds
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Chapter 11: Halving facets and k-facets in higher dimension

J. Matoušek, *Lectures on Discrete Geometry*, Theorems 11.1.1 and 11.3.3, pp. 267–270 and 279–280.

The number `KFAC_d(n, k)` is `maxKFacets d n k`, the largest number of `k`-facets, and `HFAC_d(n)`
is `maxHalvingFacets d n`, the largest number of halving facets, of `n` points in general position
in `ℝ^d = EuclideanSpace ℝ (Fin d)`. The number of halving facets is zero if `n - d` is odd or
negative.
-/

public section

open Finset Module EuclideanSpace TopComb.KSets Filter Asymptotics

namespace LecturesOnDiscreteGeometry

private theorem maxHalvingFacets_zero (d : ℕ) : maxHalvingFacets d 0 = 0 := by
  refine Nat.le_zero.1 (maxHalvingFacets_le fun p _ => ?_)
  refine ((Set.ncard_eq_zero (Set.toFinite _)).2
    (Set.eq_empty_iff_forall_notMem.2 fun T hT => ?_)).le
  obtain ⟨h1, f, hf, -⟩ := hT
  have h2 := card_le_univ T
  rw [h1, finrank_euclideanSpace_fin, Fintype.card_fin, Nat.le_zero] at h2
  subst h2
  exact hf (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero])

private theorem exponent_eq (d : ℕ) (c : ℝ) :
    (d : ℝ) - c - (d / 2 : ℕ) = ((d + 1) / 2 : ℕ) - c := by
  have h : d / 2 + (d + 1) / 2 = d := by omega
  have h1 : ((d / 2 : ℕ) : ℝ) + ((d + 1) / 2 : ℕ) = d := by exact_mod_cast h
  linarith

/-- **Theorem 11.1.1** (p. 267), Agarwal, Aronov, Chan and Sharir. If `HFAC_d(n) = O(n^(d - c))` for
some constant `c > 0`, then `KFAC_d(n, k) = O(n^⌊d/2⌋ (k + 1)^(⌈d/2⌉ - c))`. The bound holds for all
`n` and `k`, in particular for `k ≤ (n - d) / 2`. -/
theorem theorem_11_1_1 {d : ℕ} {c : ℝ} (hc : 0 < c)
    (h : (fun n : ℕ => (maxHalvingFacets d n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ((d : ℝ) - c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, (maxKFacets d n k : ℝ) ≤
      C * (n : ℝ) ^ (d / 2) * ((k : ℝ) + 1) ^ ((((d + 1) / 2 : ℕ) : ℝ) - c) := by
  obtain ⟨B, hB⟩ := (isBigO_nat_atTop_iff fun n hn => by
    rcases n.eq_zero_or_pos with rfl | hn0
    · rw [maxHalvingFacets_zero, Nat.cast_zero]
    · exact absurd hn (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn0) _).ne').1 h
  have hB' (n : ℕ) : (maxHalvingFacets d n : ℝ) ≤ (|B| + 1) * (n : ℝ) ^ ((d : ℝ) - c) := by
    have h1 := hB n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [le_abs_self B]
  refine ⟨sensitiveConstant d * (|B| + 1), mul_pos (sensitiveConstant_pos d) (by positivity),
    fun n k => ?_⟩
  rw [← exponent_eq]
  exact maxKFacets_le_of_forall_maxHalvingFacets_le (by linarith) hB' n k

/-- **The constant in Theorem 11.1.1** (p. 269). The constant depends linearly on the constant of
the assumption, with a factor `C` that depends only on `d`, not on the exponent. -/
theorem page_269_constant (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ c B : ℝ, 0 ≤ c →
    (∀ n : ℕ, (maxHalvingFacets d n : ℝ) ≤ B * (n : ℝ) ^ ((d : ℝ) - c)) →
    ∀ n k : ℕ, (maxKFacets d n k : ℝ) ≤
      C * B * (n : ℝ) ^ (d / 2) * ((k : ℝ) + 1) ^ ((((d + 1) / 2 : ℕ) : ℝ) - c) := by
  refine ⟨sensitiveConstant d, sensitiveConstant_pos d, fun c B hc hB n k => ?_⟩
  rw [← exponent_eq]
  exact maxKFacets_le_of_forall_maxHalvingFacets_le (by linarith) hB n k

/-- **Theorem 11.3.3** (p. 279). Let `d ≥ 2`, and let `s > 0` be an exponent for which the second
selection lemma, Theorem 9.2.1, holds in dimension `d - 1`: for some constant `c > 0`, for every
finite set `X ⊆ ℝ^(d - 1)` of `n` points and every family `F` of `α C(n, d)` of the `X`-simplices
some point lies in at least `c α^s C(n, d)` simplices of `F`. Then
`HFAC_d(n) = O(n^(d - 1 / s))`. For the plane see `theorem_11_3_3_plane`. -/
theorem theorem_11_3_3 {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ (X : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
      ∀ F ⊆ X.powersetCard (d - 1 + 1), ∀ α : ℝ, 0 ≤ α →
        (#F : ℝ) = α * (#X).choose (d - 1 + 1) →
        ∃ a : EuclideanSpace ℝ (Fin (d - 1)), c * α ^ s * (#X).choose (d - 1 + 1) ≤
          {S | S ∈ F ∧ a ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (d - 1))))}.ncard) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (maxHalvingFacets d n : ℝ) ≤ C * (n : ℝ) ^ ((d : ℝ) - 1 / s) := by
  classical
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨c, hc, h⟩ := h
  simp only [show e + 2 - 1 = e + 1 from rfl] at h
  refine ⟨selectionBoundConstant (e + 1) c ^ (1 / s), Real.rpow_pos_of_pos (by
    rw [selectionBoundConstant]; positivity) _, fun n => ?_⟩
  have key := maxHalvingFacets_le_of_selection (d := e + 1) hs hc
    (fun n p hp F hF α hα hcard => ?_) n
  · rwa [show ((e + 1 : ℕ) : ℝ) + 1 = ((e + 2 : ℕ) : ℝ) by push_cast; ring] at key
  -- a family of points in general position consists of different points
  have hinj : Function.Injective p := hp.injective (Nat.succ_pos e)
  let P : Finset (Fin n) ↪ Finset (EuclideanSpace ℝ (Fin (e + 1))) :=
    ⟨fun S => S.map ⟨p, hinj⟩, map_injective _⟩
  have hX : #(univ.map ⟨p, hinj⟩) = n := by rw [card_map, card_fin]
  obtain ⟨a, ha⟩ := h (univ.map ⟨p, hinj⟩) (F.map P) (fun S hS => by
    obtain ⟨T, hT, rfl⟩ := mem_map.1 hS
    exact mem_powersetCard.2 ⟨map_subset_map.2 (subset_univ T), (card_map _).trans (hF T hT)⟩)
    α hα (by rw [card_map, hX, hcard])
  rw [hX] at ha
  refine ⟨a, ha.trans (Nat.cast_le.2 ?_)⟩
  refine le_trans (Set.ncard_le_ncard (t := P '' {S | S ∈ F ∧
    a ∈ convexHull ℝ (p '' (S : Set (Fin n)))}) ?_ (Set.toFinite _))
    (Set.ncard_image_le (Set.toFinite _))
  rintro S ⟨hS, haS⟩
  obtain ⟨T, hT, rfl⟩ := mem_map.1 hS
  refine ⟨T, ⟨hT, ?_⟩, rfl⟩
  have h1 : ((P T : Finset _) : Set (EuclideanSpace ℝ (Fin (e + 1)))) = p '' (T : Set (Fin n)) :=
    coe_map _ _
  rwa [h1] at haS

/-- **Nontrivial bounds in every dimension** (p. 270), Alon, Bárány, Füredi and Kleitman. For every
`d ≥ 1` there is `c > 0` with `HFAC_d(n) = O(n^(d - c))`, by Theorems 9.2.1 and 11.3.3, and so
`KFAC_d(n, k) = O(n^⌊d/2⌋ (k + 1)^(⌈d/2⌉ - c))` by Theorem 11.1.1. One can take `c = 1 / s` with a
natural number `s ≤ (2 d - 1)^d`. -/
theorem page_270_every_dimension {d : ℕ} (hd : 0 < d) : ∃ s : ℕ, 0 < s ∧ s ≤ (2 * d - 1) ^ d ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, (maxHalvingFacets d n : ℝ) ≤ C * (n : ℝ) ^ ((d : ℝ) - 1 / s)) ∧
      ∀ n k : ℕ, (maxKFacets d n k : ℝ) ≤
        C * (n : ℝ) ^ (d / 2) * ((k : ℝ) + 1) ^ ((((d + 1) / 2 : ℕ) : ℝ) - 1 / s) := by
  obtain ⟨s, hs, hs', B, hB, h⟩ := exists_maxHalvingFacets_le hd
  have hC := sensitiveConstant_pos d
  refine ⟨s, hs, hs', max B (sensitiveConstant d * B), lt_max_of_lt_left hB, fun n => ?_,
    fun n k => ?_⟩
  · exact (h n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [← exponent_eq]
    refine (maxKFacets_le_of_forall_maxHalvingFacets_le (sub_le_self _ (by positivity)) h n
      k).trans ?_
    gcongr
    exact le_max_right _ _

end LecturesOnDiscreteGeometry
