module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Riemannian.Jung.Euclidean

/-!
# Jung's sharp enclosing disk in the plane

A bounded nonempty planar set of diameter `D` lies in a closed disk of radius `D / √3`.
For positive diameter this is optimal exactly when the closure contains the vertices of
an equilateral triangle of side `D`. The proof uses the convex hull of the farthest points
from a circumcenter. At equality each of the at most three Carathéodory weights is at most
one third, so all three occur and every pair realizes the diameter.

## Reference

H. W. E. Jung, *Über den kleinsten Kreis, der eine ebene Figur einschließt*,
J. Reine Angew. Math. 137 (1910), 310–313.
-/

@[expose] public section

open Bornology Metric Set Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace TopComb

section Closure

variable {X : Type*} [PseudoMetricSpace X] {A : Set X}

/-- Taking the closure leaves the supremal distance to a given center unchanged. -/
theorem radiusAt_closure (hA : IsBounded A) (c : X) :
    radiusAt (closure A) c = radiusAt A c := by
  refine le_antisymm (radiusAt_le (radiusAt_nonneg _ _) ?_)
    (radiusAt_le (radiusAt_nonneg _ _) fun _ ha ↦ dist_le_radiusAt hA.closure (subset_closure ha) c)
  have h : A ⊆ closedBall c (radiusAt A c) := fun _ ha ↦ dist_le_radiusAt hA ha c
  exact fun _ ha ↦ closure_minimal h isClosed_closedBall ha

/-- A bounded set and its closure have the same circumradius. -/
theorem circumradius_closure (hA : IsBounded A) :
    circumradius (closure A) = circumradius A := by
  simp only [circumradius, radiusAt_closure hA]

end Closure

namespace Jung

local notation "P" => EuclideanSpace ℝ (Fin 2)

variable {A : Set P}

/-- Jung's bound on the circumradius of a bounded planar set. -/
theorem planar_jung (hA : IsBounded A) : circumradius A ≤ diam A / Real.sqrt 3 := by
  have h := euclidean_jung P hA.isCompact_closure
  norm_num [diam_closure, circumradius_closure hA, finrank_euclideanSpace_fin] at h
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt 3)).2
  refine le_of_sq_le_sq ?_ diam_nonneg
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- A bounded nonempty set of diameter `D` in the plane fits inside a closed disk
of radius `D / √3`, including when `D = 0`. -/
theorem exists_enclosing_disk (hA : IsBounded A) (hne : A.Nonempty) :
    ∃ c, ∀ x ∈ A, dist x c ≤ diam A / Real.sqrt 3 := by
  obtain ⟨c, hc⟩ := exists_isCircumcenter_of_proper hA hne
  exact ⟨c, fun _ hx ↦ ((dist_le_radiusAt hA hx c).trans_eq hc).trans (planar_jung hA)⟩

/-- At the sharp ratio, a set of vectors of norm `R` and pairwise distances at most `D`
whose convex hull contains zero contains an equilateral triple of side `D`. -/
private theorem equilateral_of_balanced {s : Set P} {R D : ℝ}
    (hR : 0 < R) (hD : 0 < D) (he : D ^ 2 = 3 * R ^ 2)
    (hn : ∀ x ∈ s, ‖x‖ = R) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (h0 : (0 : P) ∈ convexHull ℝ s) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, dist a b = D ∧ dist a c = D ∧ dist b c = D := by
  classical
  obtain ⟨ι, _, z, w, hzs, hai, hwpos, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hz (i : ι) : z i ∈ s := hzs (mem_range_self i)
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (range z)) ≤ Module.finrank ℝ P :=
      Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at h2
    exact h1.trans (Nat.succ_le_succ h2)
  -- Each row of the weighted squared distance deficits sums to R².
  let f (i j : ι) := w j * (D ^ 2 - dist (z i) (z j) ^ 2)
  have hnonneg (i j : ι) : 0 ≤ f i j :=
    mul_nonneg (hwpos j).le (sub_nonneg.mpr
      (pow_le_pow_left₀ dist_nonneg (hd _ (hz i) _ (hz j)) 2))
  have hrow (i : ι) : ∑ j, f i j = R ^ 2 := by
    have hi : ∑ j, w j * ⟪z i, z j⟫ = 0 := by
      have := congrArg (fun x ↦ ⟪z i, x⟫) hsum
      simpa [inner_sum, inner_smul_right] using this
    calc
      ∑ j, f i j = R ^ 2 * ∑ j, w j + 2 * ∑ j, w j * ⟪z i, z j⟫ := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        unfold f
        rw [dist_eq_norm, norm_sub_sq_real, hn _ (hz i), hn _ (hz j), he]
        ring
      _ = R ^ 2 := by rw [hi, hw1]; ring
  -- The diagonal term 3wᵢR² alone forces wᵢ ≤ 1/3.
  have hwle (i : ι) : w i ≤ 1 / 3 := by
    have hi : f i i ≤ R ^ 2 :=
      (single_le_sum (f := f i) (fun j _ ↦ hnonneg i j) (mem_univ i)).trans_eq (hrow i)
    simp [f, he] at hi
    apply le_of_mul_le_mul_right _ (show 0 < R ^ 2 by positivity)
    linarith
  have hthree : Fintype.card ι = 3 := by
    have h := Finset.sum_le_sum (s := univ) fun i _ ↦ hwle i
    rw [hw1, sum_const, card_univ, nsmul_eq_mul] at h
    have h' : (3 : ℝ) ≤ Fintype.card ι := by linarith
    exact hcard.antisymm (by exact_mod_cast h')
  have hw (i : ι) : w i = 1 / 3 := by
    apply (Finset.sum_eq_sum_iff_of_le (s := univ) fun j _ ↦ hwle j).mp _ i (mem_univ i)
    norm_num [hw1, sum_const, hthree]
  -- Each diagonal exhausts the row, so every off-diagonal distance is D.
  have hdist (i j : ι) (hij : i ≠ j) : dist (z i) (z j) = D := by
    have hdiag : f i i = R ^ 2 := by simp [f, hw, he]
    have h := hrow i
    rw [← add_sum_erase _ _ (mem_univ i), hdiag, add_eq_left] at h
    have hij0 : f i j = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun k _ ↦ hnonneg i k)).mp h j
        (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
    exact (sq_eq_sq₀ dist_nonneg hD.le).mp
      (sub_eq_zero.mp ((mul_eq_zero.mp hij0).resolve_left (hwpos j).ne')).symm
  let e := (Fintype.equivFinOfCardEq hthree).symm
  exact ⟨z (e 0), hz _, z (e 1), hz _, z (e 2), hz _,
    hdist _ _ (e.injective.ne (by decide)), hdist _ _ (e.injective.ne (by decide)),
    hdist _ _ (e.injective.ne (by decide))⟩

/-- At equality, a set of positive diameter has an equilateral triangle of full diameter
in its closure. The three vertices are taken from the farthest points of the closure. -/
theorem equality_implies_triangle_in_closure (hA : IsBounded A) (hD : 0 < diam A)
    (h : circumradius A = diam A / Real.sqrt 3) :
    ∃ a ∈ closure A, ∃ b ∈ closure A, ∃ c ∈ closure A,
      dist a b = diam A ∧ dist a c = diam A ∧ dist b c = diam A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp at hD
  obtain ⟨m, hm⟩ := exists_isCircumcenter_of_proper hA.closure hne.closure
  have h0 := zero_mem_convexHull_sub_of_isCircumcenter hA.isCompact_closure hne.closure hm
  have hR : radiusAt (closure A) m = diam A / Real.sqrt 3 := by
    rw [hm, circumradius_closure hA, h]
  have hpos : 0 < radiusAt (closure A) m := by rw [hR]; positivity
  have he : diam A ^ 2 = 3 * radiusAt (closure A) m ^ 2 := by
    rw [hR, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, ht⟩ :=
    equilateral_of_balanced hpos hD he
      (by rintro _ ⟨x, hx, rfl⟩; rw [← dist_eq_norm]; exact hx.2)
      (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [dist_sub_right, ← diam_closure A]
        exact dist_le_diam_of_mem hA.closure hx.1 hy.1) h0
  refine ⟨a, ha.1, b, hb.1, c, hc.1, ?_⟩
  simpa only [dist_sub_right] using ht

/-- A disk enclosing the vertices of an equilateral triangle of side `D` has
radius at least `D / √3`. The estimate holds in every real inner product space. -/
theorem equilateral_radius_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c m : E} {D r : ℝ} (hab : dist a b = D) (hac : dist a c = D)
    (hbc : dist b c = D) (ha : dist a m ≤ r) (hb : dist b m ≤ r) (hc : dist c m ≤ r) :
    D / Real.sqrt 3 ≤ r := by
  have hsq (u v w : E) :
      dist u v ^ 2 + dist u w ^ 2 + dist v w ^ 2 =
        3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) - ‖u + v + w‖ ^ 2 := by
    simp only [dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, inner_add_left]
    ring
  have h := hsq (a - m) (b - m) (c - m)
  simp only [dist_sub_right, hab, hac, hbc, ← dist_eq_norm] at h
  have hr := dist_nonneg.trans ha
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 3)).2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith [pow_le_pow_left₀ dist_nonneg ha 2, pow_le_pow_left₀ dist_nonneg hb 2,
    pow_le_pow_left₀ dist_nonneg hc 2, sq_nonneg ‖a - m + (b - m) + (c - m)‖]

/-- A bounded planar set of positive diameter attains Jung's bound exactly when its closure
contains an equilateral triangle whose side equals the diameter. -/
theorem planar_jung_eq_iff (hA : IsBounded A) (hD : 0 < diam A) :
    circumradius A = diam A / Real.sqrt 3 ↔
      ∃ a ∈ closure A, ∃ b ∈ closure A, ∃ c ∈ closure A,
        dist a b = diam A ∧ dist a c = diam A ∧ dist b c = diam A := by
  refine ⟨equality_implies_triangle_in_closure hA hD, ?_⟩
  rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  obtain ⟨m, hm⟩ := exists_isCircumcenter_of_proper hA.closure ⟨a, ha⟩
  refine (planar_jung hA).antisymm ?_
  rw [← circumradius_closure hA, ← hm]
  exact equilateral_radius_le hab hac hbc (dist_le_radiusAt hA.closure ha m)
    (dist_le_radiusAt hA.closure hb m) (dist_le_radiusAt hA.closure hc m)

/-- A compact planar set of positive diameter attains Jung's bound exactly when it
contains an equilateral triangle whose side equals the diameter. -/
theorem planar_jung_eq_iff_of_isCompact (hA : IsCompact A) (hD : 0 < diam A) :
    circumradius A = diam A / Real.sqrt 3 ↔
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
        dist a b = diam A ∧ dist a c = diam A ∧ dist b c = diam A := by
  simpa only [hA.isClosed.closure_eq] using planar_jung_eq_iff hA.isBounded hD

/-- The vertices of an equilateral triangle of side `√3` give a sharp finite example.
Every center has distance at least one from some vertex. -/
theorem equilateral_sharp :
    ∃ a b c : P, dist a b = Real.sqrt 3 ∧ dist a c = Real.sqrt 3 ∧ dist b c = Real.sqrt 3 ∧
      diam ({a, b, c} : Set P) = Real.sqrt 3 ∧ circumradius ({a, b, c} : Set P) = 1 ∧
      ∀ m : P, ∃ x ∈ ({a, b, c} : Set P), 1 ≤ dist x m := by
  let a : P := !₂[1, 0]
  let b : P := !₂[-1 / 2, Real.sqrt 3 / 2]
  let c : P := !₂[-1 / 2, -Real.sqrt 3 / 2]
  have hs : 0 < Real.sqrt 3 := by positivity
  have h : dist a b = Real.sqrt 3 ∧ dist a c = Real.sqrt 3 ∧ dist b c = Real.sqrt 3 := by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      apply (sq_eq_sq₀ dist_nonneg hs.le).mp
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      norm_num [a, b, c, Real.sq_sqrt]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hd : diam ({a, b, c} : Set P) = Real.sqrt 3 := by
    rw [diam_triple, h.1, h.2.1, h.2.2, max_self, max_self]
  have hK : IsCompact ({a, b, c} : Set P) :=
    (((finite_singleton c).insert b).insert a).isCompact
  have hr : circumradius ({a, b, c} : Set P) = 1 := by
    have hiff := planar_jung_eq_iff_of_isCompact hK (hd.symm ▸ hs)
    rw [hd, div_self hs.ne'] at hiff
    exact hiff.mpr ⟨a, by simp, b, by simp, c, by simp, h⟩
  refine ⟨a, b, c, h.1, h.2.1, h.2.2, hd, hr, fun m ↦ ?_⟩
  obtain ⟨x, hx, hxmax⟩ := exists_dist_eq_radiusAt hK ⟨a, by simp⟩ m
  exact ⟨x, hx, by rw [hxmax, ← hr]; exact circumradius_le_radiusAt _ _⟩

end Jung

end TopComb
