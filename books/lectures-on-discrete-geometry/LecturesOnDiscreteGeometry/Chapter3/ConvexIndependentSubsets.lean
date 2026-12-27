module

public import LecturesOnDiscreteGeometry.Chapter3.CupsAndCaps
public import LecturesOnDiscreteGeometry.Chapter3.ErdosSzekeres
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TopComb.ConvexPosition.DistanceRatios
import TopComb.ConvexPosition.RelativeCups

/-!
# Chapter 3: Bounds for convex independent subsets

J. Matoušek, *Lectures on Discrete Geometry*, Section 3.1, pp. 30–34.

General position of a set of points in the plane means that no three of the points lie on a line.
For cups and caps, no two of the points have the same first coordinate.
-/

public section

open Finset TopComb.Incidences TopComb.ConvexPosition

namespace LecturesOnDiscreteGeometry

variable {X : Finset (EuclideanSpace ℝ (Fin 2))}

/-- **Proposition 3.1.2** (p. 30). Among any five points in general position in the plane there are
four that are convex independent. -/
theorem proposition_3_1_2
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (h : #X = 5) : ∃ Y ⊆ X, #Y = 4 ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) :=
  exists_four_convexIndependent hX h.ge

/-- **The Erdős–Szekeres theorem by Ramsey's theorem** (p. 30, first proof). Let `N` be a number as
in Ramsey's theorem for sets of four points and two colors: every coloring of the four-element
subsets of an `N`-element set has a set of `max k 5` elements all of whose four-element subsets have
the same color. Then every set of `N` points in general position in the plane contains a convex
independent set of `k` points. Such numbers `N` exist by `page_29_ramsey`. -/
theorem page_30_ramsey_proof {k N : ℕ}
    (hN : ∀ c : {T : Finset (Fin N) // #T = 4} → Fin 2, ∃ Y : Finset (Fin N), #Y = max k 5 ∧
      ∃ i : Fin 2, ∀ T : {T : Finset (Fin N) // #T = 4}, T.1 ⊆ Y → c T = i)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (h : #X = N) :
    ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) := by
  classical
  let e : Fin N ↪ EuclideanSpace ℝ (Fin 2) :=
    (X.equivFinOfCardEq h).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have heX (i) : e i ∈ X := ((X.equivFinOfCardEq h).symm i).2
  -- the sets of four convex independent points have the first color
  obtain ⟨Y, hY, i, hi⟩ := hN fun T =>
    if ConvexIndependent ℝ ((↑) : ↥(T.1.map e) → EuclideanSpace ℝ (Fin 2)) then 0 else 1
  have hYX : Y.map e ⊆ X := map_subset_iff_subset_preimage.2 fun i _ => mem_preimage.2 (heX i)
  obtain ⟨Z, hZ, hZ5⟩ := exists_subset_card_eq (s := Y.map e) (n := 5) (by
    rw [card_map, hY]
    exact le_max_right _ _)
  obtain ⟨W, hW, hW4, hWc⟩ := proposition_3_1_2 (fun x hx y hy z hz =>
    hX x (hYX (hZ hx)) y (hYX (hZ hy)) z (hYX (hZ hz))) hZ5
  obtain ⟨T, hT, rfl⟩ := subset_map_iff.1 (hW.trans hZ)
  rw [card_map] at hW4
  have hi0 : i = 0 := by
    rw [← hi ⟨T, hW4⟩ hT, ite_eq_left hWc]
  have hYc : ConvexIndependent ℝ ((↑) : ↥(Y.map e) → EuclideanSpace ℝ (Fin 2)) := by
    refine page_30_four_points (by rw [card_map, hY]; omega) fun S hS hS4 => ?_
    obtain ⟨T, hT, rfl⟩ := subset_map_iff.1 hS
    rw [card_map] at hS4
    by_contra hc
    have := hi ⟨T, hS4⟩ hT
    rw [ite_eq_right hc, hi0] at this
    exact one_ne_zero this
  obtain ⟨S, hS, hSk⟩ := exists_subset_card_eq (s := Y.map e) (n := k) (by
    rw [card_map, hY]
    exact le_max_left _ _)
  exact ⟨S, hS.trans hYX, hSk, ConvexIndependent.mono
    (s := (S : Set (EuclideanSpace ℝ (Fin 2)))) (t := (Y.map e : Set (EuclideanSpace ℝ (Fin 2))))
    hYc (coe_subset.2 hS)⟩

/-- **Sets without large cups and caps** (p. 31). For `k, l ≥ 2` there is a set of
`C(k + l - 4, k - 2)` points in general position in the plane that contains no cup of `k` points and
no cap of `l` points. -/
theorem page_31_no_cup_no_cap {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin 2)), #X = (k + l - 4).choose (k - 2) ∧
      Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0) X ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
      ¬ (∃ Y ⊆ X, #Y = k ∧ IsCup Y) ∧ ¬ ∃ Y ⊆ X, #Y = l ∧ IsCap Y := by
  obtain ⟨X, h1, h2, h3, h4⟩ := exists_no_cup_no_cap (k - 2) (l - 2)
  refine ⟨X, by rw [h2]; congr 1; omega, h1.injOn,
    fun x hx y hy z hz => h1.not_collinear hx hy hz, ?_, ?_⟩
  · rintro ⟨Y, hY, rfl, h⟩
    have := h3 Y hY h
    omega
  · rintro ⟨Y, hY, rfl, h⟩
    have := h4 Y hY h
    omega

/-- **The exact number for cups and caps** (p. 31). For `k, l ≥ 2` the number
`f(k, l) = C(k + l - 4, k - 2) + 1` is the smallest `N` such that every set of `N` points in general
position in the plane contains a cup of `k` points or a cap of `l` points. -/
theorem page_31_cup_cap_number {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    IsLeast {N : ℕ | ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), #X = N →
      Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0) X →
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) →
      (∃ Y ⊆ X, #Y = k ∧ IsCup Y) ∨ ∃ Y ⊆ X, #Y = l ∧ IsCap Y}
      ((k + l - 4).choose (k - 2) + 1) := by
  refine ⟨fun X hN h0 hX => formula_3_1 hk hl h0 hX hN.ge, fun N hN => ?_⟩
  by_contra! h
  obtain ⟨X, h1, h2, h3, h4, h5⟩ := page_31_no_cup_no_cap hk hl
  obtain ⟨Z, hZ, hZN⟩ := exists_subset_card_eq (s := X) (n := N) (by omega)
  rcases hN Z hZN (h2.mono (coe_subset.2 hZ)) fun x hx y hy z hz =>
    h3 x (hZ hx) y (hZ hy) z (hZ hz) with ⟨Y, hY, hY'⟩ | ⟨Y, hY, hY'⟩
  · exact h4 ⟨Y, hY.trans hZ, hY'⟩
  · exact h5 ⟨Y, hY.trans hZ, hY'⟩

/-- **Convex independent subsets of logarithmic size** (p. 31). For every `n ≥ 1` there is a set of
`n` points in general position in the plane such that every convex independent subset has at most
`log₂ n + 2` points. -/
theorem page_31_logarithmic {n : ℕ} (hn : 1 ≤ n) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin 2)), #X = n ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
      ∀ Y ⊆ X, ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) →
        (#Y : ℝ) ≤ Real.logb 2 n + 2 := by
  obtain ⟨P, h1, h2, h3⟩ := exists_card_eq_two_pow_forall_card_lt (n := Nat.clog 2 n + 2) (by omega)
  rw [Nat.add_sub_cancel] at h1
  obtain ⟨X, hX, hXn⟩ := exists_subset_card_eq (s := P) (n := n)
    (h1 ▸ Nat.le_pow_clog one_lt_two n)
  refine ⟨X, hXn, fun x hx y hy z hz => h2 x (hX hx) y (hX hy) z (hX hz), fun Y hY hc => ?_⟩
  have h4 : #Y ≤ Nat.clog 2 n + 1 := Nat.lt_succ_iff.1 (h3 Y (hY.trans hX) hc)
  have h5 : (Nat.clog 2 n : ℝ) < Real.logb 2 n + 1 := by
    have h6 := Nat.ceil_lt_add_one
      (Real.logb_nonneg one_lt_two (by exact_mod_cast hn : (1 : ℝ) ≤ n))
    have h7 := Real.natCeil_logb_natCast 2 n
    rw [Nat.cast_ofNat] at h7
    rwa [h7] at h6
  have h8 : (#Y : ℝ) ≤ Nat.clog 2 n + 1 := by exact_mod_cast h4
  linarith

/-- **The upper bound for `n(k)`** (p. 32). For `k ≥ 3` every set of at least
`C(2k - 5, k - 2) + 2` points in general position in the plane contains a convex independent set of
`k` points. -/
theorem page_32_upper_bound {k : ℕ} (hk : 3 ≤ k)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (h : (2 * k - 5).choose (k - 2) + 2 ≤ #X) :
    ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) :=
  exists_convexIndependent_of_choose_le hk hX h

/-- **Exercise 3.1.5** (p. 34). Let `k, l ≥ 2`, let `X` be a set of
`f(k, l) + 1 = C(k + l - 4, k - 2) + 2` points in general position in the plane, and let `t` be the
unique topmost point of `X`. Then `X \ {t}` contains a set `Y` of `k` points such that `Y ∪ {t}` is
convex independent, or a set `Y` of `l` points such that `{x, y, z, t}` is not convex independent
for any three points `x, y, z ∈ Y`. -/
theorem exercise_3_1_5 {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    {t : EuclideanSpace ℝ (Fin 2)} (ht : t ∈ X) (htop : ∀ x ∈ X, x ≠ t → x 1 < t 1)
    (h : (k + l - 4).choose (k - 2) + 2 = #X) :
    (∃ Y ⊆ X, t ∉ Y ∧ #Y = k ∧
      ConvexIndependent ℝ ((↑) : ↥(insert t Y) → EuclideanSpace ℝ (Fin 2))) ∨
    ∃ Y ⊆ X, t ∉ Y ∧ #Y = l ∧ ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x ≠ y → x ≠ z → y ≠ z →
      ¬ ConvexIndependent ℝ ((↑) : ↥({x, y, z, t} : Finset (EuclideanSpace ℝ (Fin 2))) →
        EuclideanSpace ℝ (Fin 2)) := by
  have h1 : k - 2 + (l - 2) = k + l - 4 := by omega
  rcases exists_cup_or_cap_relative (a := 0) (b := -1) hX ht
    (fun x hx hxt => by linarith [htop x hx hxt]) (k - 2) (l - 2) (by rw [h1]; omega) with
    ⟨Y, hY, htY, hYk, hc⟩ | ⟨Y, hY, htY, hYl, -, hc⟩
  · exact Or.inl ⟨Y, hY, htY, by omega, hc⟩
  · exact Or.inr ⟨Y, hY, htY, by omega, hc⟩

/-- **The ratio of the distances** (p. 33). Let the distances of any two different points of a
finite set `X` in the plane be at least `δ > 0` and at most `D`. Then `X` has at most
`(1 + 2 D / δ)^2` points. For a set of `n ≥ 2` points the ratio of the largest distance, the
diameter, and the smallest distance is at least `√n / 3`. -/
theorem page_33_distances :
    (∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (δ D : ℝ), 0 < δ → 0 ≤ D →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) → (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) →
        (#X : ℝ) ≤ (1 + 2 * D / δ) ^ 2) ∧
    ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ #X →
      √(#X : ℝ) / 3 ≤ Metric.diam (X : Set (EuclideanSpace ℝ (Fin 2))) /
        Set.infsep (X : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨fun X δ D hδ hD h1 h2 => ?_, fun X hX => sqrt_card_div_three_le hX⟩
  have h := card_le_one_add_div_pow hδ hD h1 h2
  rwa [finrank_euclideanSpace_fin] at h

end LecturesOnDiscreteGeometry
