module

public import TopComb.LengthSpaces.UpperBounds
public import TopComb.Convex.CATZero
public import TopComb.Riemannian.Jung.Circumradius
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Hadamard spaces

A Hadamard space is a complete CAT(0) space, `[CompleteSpace X] [IsCATZeroSpace X]`. This file
contains the consequences of the strong convexity of the squared distance.

* `existsUnique_isMinOn_of_midpoint`: a lower semicontinuous function that is bounded below and
  strongly convex at midpoints has a unique minimum on a complete set.
* `exists_projection`: the nearest point projection onto a complete geodesically convex set exists,
  does not increase distances, and `d(x, Px)² + d(Px, y)² ≤ d(x, y)²` for `y` in the set.
* `existsUnique_isCircumcenter`: a bounded nonempty set has a unique circumcenter, and it lies in
  every complete geodesically convex set that contains the set
  (`IsCircumcenter.mem_of_isGeodConvex`).
* `exists_mem_fixedPoints_of_isBounded_orbit`: the fixed point theorem of F. Bruhat and J. Tits
  (*Groupes réductifs sur un corps local I*, 1972): a group of isometries with a bounded orbit has a
  fixed point.
* `convexOn_dist_apply`: the distance between two geodesic segments, both parametrized
  proportionally to arc length, is a convex function; `convexOn_infDist_apply`: so is the distance
  from a geodesically convex set.

Projections, circumcenters and the fixed point theorem are in M. Bridson, A. Haefliger, *Metric
Spaces of Non-Positive Curvature* (1999), Chapter II.2; see also Section 9.1 of D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Set Filter Metric TauCeti
open scoped Topology

namespace TopComb.LengthSpaces

variable {X : Type*} [MetricSpace X]

/-! ### Minima of strongly convex functions -/

section Minimizers

variable {C : Set X} {f : X → ℝ} {c : ℝ}

/-- Strong convexity at midpoints: near-minimal points are close to each other. -/
theorem dist_sq_le_of_midpoint
    (hmid : ∀ x ∈ C, ∀ y ∈ C, ∃ m ∈ C, f m + c * dist x y ^ 2 ≤ (f x + f y) / 2) {a : ℝ}
    (ha : ∀ x ∈ C, a ≤ f x) {x y : X} (hx : x ∈ C) (hy : y ∈ C) {ε : ℝ} (hfx : f x ≤ a + ε)
    (hfy : f y ≤ a + ε) : c * dist x y ^ 2 ≤ ε := by
  obtain ⟨m, hm, h⟩ := hmid x hx y hy
  linarith [ha m hm]

/-- **Strongly convex functions have a unique minimum.** Let `f` be lower semicontinuous and bounded
below on the complete nonempty set `C`, and for `x`, `y` in `C` let there be a point `m` of `C` with
`f m + c * d(x, y)² ≤ (f x + f y) / 2`, where `c > 0` does not depend on `x`, `y`. Then `f` has
exactly one minimum on `C`. -/
theorem existsUnique_isMinOn_of_midpoint (hc : 0 < c) (hC : IsComplete C) (hne : C.Nonempty)
    (hf : LowerSemicontinuousOn f C) (hbdd : BddBelow (f '' C))
    (hmid : ∀ x ∈ C, ∀ y ∈ C, ∃ m ∈ C, f m + c * dist x y ^ 2 ≤ (f x + f y) / 2) :
    ∃! x, x ∈ C ∧ IsMinOn f C x := by
  set a := sInf (f '' C)
  have ha : ∀ x ∈ C, a ≤ f x := fun x hx => csInf_le hbdd (mem_image_of_mem f hx)
  have hex (n : ℕ) : ∃ x ∈ C, f x < a + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hne.image f)
      (lt_add_of_pos_right a (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨x, hx, h⟩
  choose u hu hfu using hex
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcau : CauchySeq u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := ((tendsto_order.1 hlim).2 (c * ε ^ 2) (by positivity)).exists
    refine ⟨N, fun n hn => ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have h2 := dist_sq_le_of_midpoint hmid ha (hu n) (hu N) ((hfu n).le.trans (by linarith))
      (hfu N).le
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left (h2.trans_lt hN) hc.le)
  obtain ⟨x, hx, hux⟩ := cauchySeq_tendsto_of_isComplete hC hu hcau
  have hfx : f x ≤ a := by
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨b', hb1, hb2⟩ := exists_between hb
    have h1 := (tendsto_nhdsWithin_iff.2 ⟨hux, .of_forall hu⟩).eventually (hf x hx b' hb2)
    have h2 : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
      simpa using hlim.const_add a
    exact hb1.trans_le (ge_of_tendsto h2 (h1.mono fun n hn => (hn.trans (hfu n)).le))
  refine ⟨x, ⟨hx, fun y hy => hfx.trans (ha y hy)⟩, fun y ⟨hy, hymin⟩ => ?_⟩
  have h1 := dist_sq_le_of_midpoint hmid ha hy hx (ε := 0)
    (by linarith [isMinOn_iff.1 hymin x hx]) (by linarith)
  have h2 : dist y x ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))

/-- If `a ≤ (1 - t) a + t b - t (1 - t) k` for all `t` in `(0, 1)`, then `a + k ≤ b`. This gives the
growth of a strongly convex function away from its minimum. -/
theorem add_le_of_forall_convex {a b k : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, a ≤ (1 - t) * a + t * b - t * (1 - t) * k) : a + k ≤ b := by
  have h1 : Tendsto (fun t : ℝ => a + (1 - t) * k) (𝓝[>] 0) (𝓝 (a + k)) := by
    have : Continuous fun t : ℝ => a + (1 - t) * k := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have := h t ht
  refine le_of_mul_le_mul_left ?_ ht.1
  linarith

end Minimizers

variable [IsCATZeroSpace X]

/-- The strong convexity of the squared distance at midpoints. -/
theorem exists_between_dist_sq_le (x y : X) : ∃ m, dist x m + dist m y = dist x y ∧
    ∀ z, dist m z ^ 2 + 1 / 4 * dist x y ^ 2 ≤ (dist x z ^ 2 + dist y z ^ 2) / 2 := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  have ht : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨γ 2⁻¹, hγ.dist_add_dist ht, fun z => ?_⟩
  have := hγ.dist_sq_le z ht
  rw [dist_comm (γ _), dist_comm x z, dist_comm y z]
  linarith

/-- The growth of the squared distance to `x` along a geodesically convex set from a nearest point.
-/
theorem dist_sq_add_dist_sq_le_of_isMinOn {C : Set X} (hC : IsGeodConvex C) {x p y : X} (hp : p ∈ C)
    (hmin : IsMinOn (dist x) C p) (hy : y ∈ C) : dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p y
  refine add_le_of_forall_convex fun t ht => ?_
  have ht' := Ioo_subset_Icc_self ht
  exact (pow_le_pow_left₀ dist_nonneg (hmin (hC.apply_mem hγ hp hy ht')) 2).trans
    (hγ.dist_sq_le x ht')

/-! ### Projection onto convex sets -/

/-- **Nearest points in convex sets**: every point has exactly one nearest point in a complete
geodesically convex set. -/
theorem existsUnique_isMinOn_dist {C : Set X} (hC : IsGeodConvex C) (hcomp : IsComplete C)
    (hne : C.Nonempty) (x : X) : ∃! p, p ∈ C ∧ IsMinOn (dist x) C p := by
  have h := existsUnique_isMinOn_of_midpoint (f := fun p => dist x p ^ 2) (c := 1 / 4) (by norm_num)
    hcomp hne ((by fun_prop : Continuous fun p =>
    dist x p ^ 2).lowerSemicontinuous.lowerSemicontinuousOn _)
    ⟨0, by rintro _ ⟨p, -, rfl⟩; positivity⟩ fun p hp q hq => by
      obtain ⟨m, hm, h⟩ := exists_between_dist_sq_le p q
      refine ⟨m, hC hp hq hm, ?_⟩
      simpa only [dist_comm x] using h x
  have hiff (p : X) : IsMinOn (fun p => dist x p ^ 2) C p ↔ IsMinOn (dist x) C p := by
    simp only [isMinOn_iff]
    exact forall₂_congr fun q _ => pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero
  simpa only [hiff] using h

/-- **The nearest point projection onto a convex set.** For a complete geodesically convex set
`C ≠ ∅` in a CAT(0) space there is a map `P` to `C` such that `P x` is the point of `C` nearest to
`x`, `P` is the identity on `C`, `P` does not increase distances, and
`d(x, Px)² + d(Px, y)² ≤ d(x, y)²` for `y` in `C`. -/
theorem exists_projection {C : Set X} (hC : IsGeodConvex C) (hcomp : IsComplete C)
    (hne : C.Nonempty) :
    ∃ P : X → X, (∀ x, P x ∈ C) ∧ (∀ x ∈ C, P x = x) ∧ (∀ x, dist x (P x) = infDist x C) ∧
      (∀ x, ∀ y ∈ C, dist x (P x) ^ 2 + dist (P x) y ^ 2 ≤ dist x y ^ 2) ∧ LipschitzWith 1 P := by
  choose P hP hmin using fun x => (existsUnique_isMinOn_dist hC hcomp hne x).exists
  have hvar (x : X) : ∀ y ∈ C, dist x (P x) ^ 2 + dist (P x) y ^ 2 ≤ dist x y ^ 2 :=
    fun y hy => dist_sq_add_dist_sq_le_of_isMinOn hC (hP x) (hmin x) hy
  refine ⟨P, hP, fun x hx => ?_, fun x => ?_, hvar, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · have := isMinOn_iff.1 (hmin x) x hx
    rw [dist_self] at this
    exact (dist_le_zero.1 this).symm
  · exact le_antisymm ((le_infDist hne).2 fun _ hy => hmin x hy) (infDist_le_dist_of_mem (hP x))
  · rw [NNReal.coe_one, one_mul]
    have h1 := hvar x _ (hP y)
    have h2 := hvar y _ (hP x)
    have h3 := catZero_quadrilateral_inequality x y (P x) (P y)
    rw [dist_comm (P y) (P x)] at h2
    by_contra! h
    nlinarith [dist_nonneg (x := x) (y := y)]

/-! ### Circumcenters -/

section Circumcenter

variable {A : Set X}

/-- The strong convexity of the squared radius of a bounded set. -/
theorem radiusAt_sq_add_le (hA : Bornology.IsBounded A) {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hne : A.Nonempty) :
    radiusAt A (γ t) ^ 2 ≤ (1 - t) * radiusAt A x ^ 2 + t * radiusAt A y ^ 2 -
      t * (1 - t) * dist x y ^ 2 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have key : ∀ a ∈ A, dist a (γ t) ^ 2 ≤ (1 - t) * radiusAt A x ^ 2 + t * radiusAt A y ^ 2 -
      t * (1 - t) * dist x y ^ 2 := fun a ha => by
    have h1 := pow_le_pow_left₀ dist_nonneg (dist_le_radiusAt hA ha x) 2
    have h2 := pow_le_pow_left₀ dist_nonneg (dist_le_radiusAt hA ha y) 2
    linarith [hγ.dist_sq_le a ht, mul_le_mul_of_nonneg_left h1 h1t,
      mul_le_mul_of_nonneg_left h2 ht.1]
  obtain ⟨a, ha⟩ := hne
  have h0 := (sq_nonneg _).trans (key a ha)
  rw [← Real.sq_sqrt h0]
  exact pow_le_pow_left₀ (radiusAt_nonneg _ _) (radiusAt_le (Real.sqrt_nonneg _) fun a ha =>
    Real.le_sqrt_of_sq_le (key a ha)) 2

/-- The growth of the squared radius away from a circumcenter. -/
theorem _root_.TopComb.IsCircumcenter.radiusAt_sq_add_dist_sq_le (hA : Bornology.IsBounded A)
    (hne : A.Nonempty) {c : X} (hc : IsCircumcenter A c) (x : X) :
    radiusAt A c ^ 2 + dist c x ^ 2 ≤ radiusAt A x ^ 2 := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment c x
  exact add_le_of_forall_convex fun t ht =>
    (pow_le_pow_left₀ (radiusAt_nonneg _ _) (hc.radiusAt_le (γ t)) 2).trans
      (radiusAt_sq_add_le hA hγ (Ioo_subset_Icc_self ht) hne)

/-- **Circumcenters in Hadamard spaces**: a bounded nonempty set in a complete CAT(0) space has
exactly one circumcenter. -/
theorem existsUnique_isCircumcenter [CompleteSpace X] (hA : Bornology.IsBounded A)
    (hne : A.Nonempty) :
    ∃! c, IsCircumcenter A c := by
  have : Nonempty X := ⟨hne.some⟩
  obtain ⟨c, ⟨-, hc⟩, -⟩ := existsUnique_isMinOn_of_midpoint (f := fun m => radiusAt A m ^ 2)
    (c := 1 / 4) (by norm_num) isComplete_univ univ_nonempty
    (((continuous_radiusAt hA).pow 2 : Continuous fun m => radiusAt A m ^ 2).lowerSemicontinuous
      |>.lowerSemicontinuousOn _)
    ⟨0, by rintro _ ⟨p, -, rfl⟩; positivity⟩ fun p _ q _ => by
      obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p q
      refine ⟨γ 2⁻¹, mem_univ _, ?_⟩
      have := radiusAt_sq_add_le hA hγ (t := 2⁻¹) (by constructor <;> norm_num) hne
      linarith
  refine ⟨c, .of_isMinOn fun m => ?_, fun c' hc' => ?_⟩
  · exact (pow_le_pow_iff_left₀ (radiusAt_nonneg _ _) (radiusAt_nonneg _ _) two_ne_zero).1
      (hc (mem_univ m))
  · have h1 := hc'.radiusAt_sq_add_dist_sq_le hA hne c
    have h2 : radiusAt A c ^ 2 ≤ radiusAt A c' ^ 2 := hc (mem_univ c')
    have h3 : dist c' c ^ 2 ≤ 0 := by linarith
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

/-- The circumcenter of a bounded set lies in every complete geodesically convex set that contains
the set. -/
theorem _root_.TopComb.IsCircumcenter.mem_of_isGeodConvex (hA : Bornology.IsBounded A)
    (hne : A.Nonempty) {c : X} (hc : IsCircumcenter A c) {C : Set X} (hC : IsGeodConvex C)
    (hcomp : IsComplete C) (hAC : A ⊆ C) : c ∈ C := by
  obtain ⟨P, hP, hPid, -, -, hlip⟩ := exists_projection hC hcomp (hne.mono hAC)
  have h1 : radiusAt A (P c) ≤ radiusAt A c := radiusAt_le (radiusAt_nonneg _ _) fun a ha => by
    have := hlip.dist_le_mul a c
    rw [hPid a (hAC ha), NNReal.coe_one, one_mul] at this
    exact this.trans (dist_le_radiusAt hA ha c)
  have h2 := hc.radiusAt_sq_add_dist_sq_le hA hne (P c)
  have h3 := pow_le_pow_left₀ (radiusAt_nonneg _ _) h1 2
  have h4 : dist c (P c) ^ 2 ≤ 0 := by linarith
  have h5 := dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
  rw [h5]; exact hP c

end Circumcenter

/-! ### The fixed point theorem -/

section FixedPoint

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

/-- The circumcenter of an invariant bounded set is a fixed point. -/
theorem smul_eq_of_isCircumcenter {A : Set X} (hA : Bornology.IsBounded A) (hne : A.Nonempty)
    {c : X}
    (hc : IsCircumcenter A c) {g : G} (hg : ∀ a ∈ A, g⁻¹ • a ∈ A) : g • c = c := by
  have h1 : radiusAt A (g • c) ≤ radiusAt A c := radiusAt_le (radiusAt_nonneg _ _) fun a ha => by
    rw [← dist_smul g⁻¹, inv_smul_smul]
    exact dist_le_radiusAt hA (hg a ha) c
  have h2 := hc.radiusAt_sq_add_dist_sq_le hA hne (g • c)
  have h3 := pow_le_pow_left₀ (radiusAt_nonneg _ _) h1 2
  have h4 : dist c (g • c) ^ 2 ≤ 0 := by linarith
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))).symm

/-- **The fixed point theorem of Bruhat and Tits** (*Groupes réductifs sur un corps local I*, 1972):
a group of isometries of a complete CAT(0) space with a bounded orbit has a fixed point. The fixed
point lies in every complete geodesically convex set that contains the orbit. -/
theorem exists_mem_fixedPoints_of_isBounded_orbit [CompleteSpace X] {x : X}
    (h : Bornology.IsBounded (MulAction.orbit G x)) : ∃ c ∈ MulAction.fixedPoints G X,
      ∀ C : Set X, IsGeodConvex C → IsComplete C → MulAction.orbit G x ⊆ C → c ∈ C := by
  obtain ⟨c, hc, -⟩ := existsUnique_isCircumcenter h (MulAction.nonempty_orbit x)
  exact ⟨c, fun g => smul_eq_of_isCircumcenter h (MulAction.nonempty_orbit x) hc fun a ha =>
    MulAction.mem_orbit_of_mem_orbit _ ha, fun C hC hcomp hsub =>
      hc.mem_of_isGeodConvex h (MulAction.nonempty_orbit x) hC hcomp hsub⟩

/-- **Finite groups of isometries of a complete CAT(0) space have fixed points.** -/
theorem nonempty_fixedPoints_of_finite [CompleteSpace X] [Nonempty X] [Finite G] :
    (MulAction.fixedPoints G X).Nonempty := by
  obtain ⟨c, hc, -⟩ := exists_mem_fixedPoints_of_isBounded_orbit (G := G)
    (x := Classical.arbitrary X)
    (Set.finite_range _).isBounded
  exact ⟨c, hc⟩

variable (G X) in
/-- The set of fixed points of a group of isometries of a CAT(0) space is geodesically convex. -/
theorem isGeodConvex_fixedPoints : IsGeodConvex (MulAction.fixedPoints G X) := by
  intro x hx y hy m hm g
  have h1 : dist x (g • m) = dist x m := by rw [← hx g, dist_smul, hx g]
  have h2 : dist (g • m) y = dist m y := by rw [← hy g, dist_smul, hy g]
  exact dist_eq_zero.1 ((IsCATSpace.isCATOn (κ := 0) univ).dist_eq_zero_of_between (mem_univ x)
    (mem_univ y) (mem_univ (g • m)) (by simp [Real.pi_pos]) hm (by rw [h1, h2, hm]) h1.symm)

end FixedPoint

/-! ### Convexity of the distance -/

/-- The distance between points with the same parameter on two geodesic segments. -/
theorem dist_apply_apply_le {x y x' y' : X} {γ η : ℝ → X} (hγ : IsGeodesicSegment γ x y)
    (hη : IsGeodesicSegment η x' y') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ t) (η t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  obtain ⟨ζ, hζ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y'
  have h1 := catZero_dist_geodesicSegments_le hγ hζ ht
  have h2 := catZero_dist_geodesicSegments_le hζ.reverse hη.reverse (t := 1 - t)
    ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
  simp only [sub_sub_cancel] at h2
  linarith [dist_triangle (γ t) (ζ t) (η t)]

/-- **Convexity of the distance**: for geodesic segments `γ`, `η` in a CAT(0) space, both
parametrized proportionally to arc length, `t ↦ d(γ t, η t)` is convex on `[0, 1]`. -/
theorem convexOn_dist_apply {x y x' y' : X} {γ η : ℝ → X} (hγ : IsGeodesicSegment γ x y)
    (hη : IsGeodesicSegment η x' y') : ConvexOn ℝ (Icc 0 1) fun t => dist (γ t) (η t) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab => ?_⟩
  have h := dist_apply_apply_le (hγ.comp_lineMap hs ht) (hη.comp_lineMap hs ht) (t := b)
    ⟨hb, by linarith⟩
  obtain rfl : a = 1 - b := by linarith
  have e : AffineMap.lineMap s t b = (1 - b) * s + b * t := by
    rw [AffineMap.lineMap_apply_ring']; ring
  simpa only [smul_eq_mul, e] using h

/-- **Convexity of the distance from a convex set**: for a geodesic segment `γ` and a geodesically
convex set `C` in a CAT(0) space, `t ↦ d(γ t, C)` is convex on `[0, 1]`. -/
theorem convexOn_infDist_apply {x y : X} {γ : ℝ → X} (hγ : IsGeodesicSegment γ x y) {C : Set X}
    (hC : IsGeodConvex C) : ConvexOn ℝ (Icc 0 1) fun t => infDist (γ t) C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simpa only [infDist_empty] using convexOn_const (0 : ℝ) (convex_Icc 0 1)
  refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨p, hp, hp'⟩ := (infDist_lt_iff (x := γ s) hne).1 (lt_add_of_pos_right _ hε)
  obtain ⟨q, hq, hq'⟩ := (infDist_lt_iff (x := γ t) hne).1 (lt_add_of_pos_right _ hε)
  obtain ⟨η, hη⟩ := IsGeodesicSpace.exists_isGeodesicSegment p q
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have h := dist_apply_apply_le (hγ.comp_lineMap hs ht) hη hb'
  obtain rfl : a = 1 - b := by linarith
  have e : AffineMap.lineMap s t b = (1 - b) * s + b * t := by
    rw [AffineMap.lineMap_apply_ring']; ring
  simp only [smul_eq_mul, e] at h ⊢
  refine ((infDist_le_dist_of_mem (hC.apply_mem hη hp hq hb')).trans h).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hp'.le ha, mul_le_mul_of_nonneg_left hq'.le hb]

end TopComb.LengthSpaces
