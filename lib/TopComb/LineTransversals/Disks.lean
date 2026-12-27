module

public import TopComb.LineTransversals.Regions
public import TopComb.LineTransversals.Compactness
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Lines through a given point outside a convex set

A compact convex set `K` in the plane and a point `q` outside `K` are separated by a circle through
`q` whose open disk contains `K`. If the circle is divided starting at `q`, the first of the `m`
lines of a point of the simplex contains `q`. In this way one of the piercing lines can be
prescribed to contain `q`, as in the remark after Theorem 1.1 of arXiv:2103.05565.

## Main results

* `exists_subset_ball_of_notMem`: the circle through `q`.
* `exists_piercedByLinesThrough_or_regions`: the alternative of `exists_lines_or_regions` for
  families of compact connected subsets of `K`.
* `PiercedByLinesThrough.of_convexHull_inter`: lines that pierce the convex hulls of `S ∩ T` also
  pierce the connected sets `S`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace TopComb.LineTransversals

open TopComb.FairDivision

/-- Every unit vector of the plane has an angle. -/
theorem exists_circlePoint_eq {v : Plane} (hv : ‖v‖ = 1) : ∃ φ, circlePoint φ = v := by
  have h : ‖(⟨v 0, v 1⟩ : ℂ)‖ = 1 := by
    rw [← hv, EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [Fin.sum_univ_two]
  refine ⟨Complex.arg ⟨v 0, v 1⟩, ?_⟩
  have h0 := Complex.norm_mul_cos_arg ⟨v 0, v 1⟩
  have h1 := Complex.norm_mul_sin_arg ⟨v 0, v 1⟩
  rw [h, one_mul] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A compact convex set and a point `q` outside it are separated by a circle through `q`. -/
theorem exists_subset_ball_of_notMem {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    {q : Plane} (hq : q ∉ K) :
    ∃ (c : Plane) (r φ : ℝ), c + r • circlePoint φ = q ∧ K ⊆ ball c r := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨q, 0, 0, by simp, empty_subset _⟩
  obtain ⟨f, s, hfK, hfq⟩ := geometric_hahn_banach_closed_point hconv hK.isClosed hq
  set w : Plane := (InnerProductSpace.toDual ℝ Plane).symm f with hw
  have hwf : ∀ p, ⟪w, p⟫ = f p := fun p => InnerProductSpace.toDual_symm_apply
  have hw0 : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 := hwf q
    have h2 := hwf p₀
    rw [h0, inner_zero_left] at h1 h2
    linarith [hfK p₀ hp₀]
  obtain ⟨φ, hφ⟩ := exists_circlePoint_eq (v := ‖w‖⁻¹ • w) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne'])
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg p₀).trans (hM p₀ hp₀)
  set δ := ‖w‖⁻¹ * (f q - s) with hδ
  have hδ0 : 0 < δ := mul_pos (inv_pos.2 hw0) (sub_pos.2 hfq)
  set N := (M + ‖q‖) ^ 2
  set r := (N + 1) / δ
  have hr : 0 < r := div_pos (by positivity) hδ0
  refine ⟨q - r • circlePoint φ, r, φ, sub_add_cancel _ _, fun p hp => ?_⟩
  have h1 : ⟪circlePoint φ, p - q⟫ ≤ -δ := by
    rw [hφ, real_inner_smul_left, inner_sub_right, hwf, hwf, hδ, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [hfK p hp]) (inv_pos.2 hw0).le
  have h2 : ‖p - q‖ ^ 2 ≤ N :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hM p hp])) 2
  rw [mem_ball_iff_norm, show p - (q - r • circlePoint φ) = (p - q) + r • circlePoint φ by abel]
  refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, norm_circlePoint,
    mul_one, Real.norm_eq_abs, sq_abs]
  have h3 : r * δ = N + 1 := div_mul_cancel₀ _ hδ0.ne'
  nlinarith [mul_le_mul_of_nonneg_left h1 hr.le, sq_nonneg (M + ‖q‖)]

/-- The `m` lines of a point of the simplex, as lines `⟪u, p⟫ = c`. The first line contains the
point at which the division of the circle starts. -/
theorem PiercedByLinesThrough.of_lineFun {d m : ℕ} (hm : 0 < m) {c : Plane} {r φ : ℝ}
    {x : Fin (d + 1) → ℝ} {F : Set (Set Plane)}
    (h : ∀ S ∈ F, ∃ k < m, ∃ p ∈ S, lineFun c r φ m x k p = 0) :
    PiercedByLinesThrough (c + r • circlePoint φ) m F := by
  refine ⟨fun k => circlePoint ((arcAngle φ x k + arcAngle φ x (k + m)) / 2), fun k =>
    ⟪circlePoint ((arcAngle φ x k + arcAngle φ x (k + m)) / 2), c⟫ +
      r * Real.cos ((arcAngle φ x (k + m) - arcAngle φ x k) / 2),
    fun k => circlePoint_ne_zero _, ⟨⟨0, hm⟩, ?_⟩, fun S hS => ?_⟩
  · have h0 := chordFun_left c r φ (arcAngle φ x (0 + m))
    rw [chordFun_eq_zero_iff] at h0
    simpa only [arcAngle_zero] using h0
  · obtain ⟨k, hk, p, hp, h0⟩ := h S hS
    exact ⟨⟨k, hk⟩, p, hp, (chordFun_eq_zero_iff ..).1 h0⟩

/-- Let `F₀, …, F_d` be families of compact connected subsets of a compact convex set `K`,
`d + 1 = 2 * m`, and let `q` be a point outside `K`. Either some family is pierced by `m` lines, one
of which contains `q`, or the `2 * m` regions of a point of the simplex contain members of `2 * m`
different families. -/
theorem exists_piercedByLinesThrough_or_regions {d m : ℕ} (hm : d + 1 = 2 * m)
    (F : Fin (d + 1) → Set (Set Plane)) (hcpt : ∀ i, ∀ S ∈ F i, IsCompact S)
    (hconn : ∀ i, ∀ S ∈ F i, IsConnected S) {K : Set Plane} (hK : IsCompact K)
    (hKconv : Convex ℝ K) (hFK : ∀ i, ∀ S ∈ F i, S ⊆ K) {q : Plane} (hq : q ∉ K) :
    (∃ i, PiercedByLinesThrough q m (F i)) ∨ ∃ (c : Plane) (r φ : ℝ),
      ∃ x ∈ simplex (Fin (d + 1)), ∃ τ : Equiv.Perm (Fin (d + 1)),
        ∀ i, ∃ S ∈ F (τ i), S ⊆ region c r φ m x i := by
  obtain ⟨c, r, φ, rfl, hball⟩ := exists_subset_ball_of_notMem hK hKconv hq
  rcases exists_lines_or_regions hm c r φ F hcpt hconn
    (fun i S hS => (hFK i S hS).trans hball) with ⟨i, x, -, h⟩ | h
  · exact Or.inl ⟨i, .of_lineFun (by omega) h⟩
  · exact Or.inr ⟨c, r, φ, h⟩

/-- Lines that pierce the sets `convexHull ℝ (S ∩ T)` for the members `S` of a family of connected
sets also pierce the family. -/
theorem PiercedByLinesThrough.of_convexHull_inter {q : Plane} {k : ℕ} {F : Set (Set Plane)}
    (hconn : ∀ S ∈ F, IsConnected S) {T : Set Plane}
    (h : PiercedByLinesThrough q k ((fun S => convexHull ℝ (S ∩ T)) '' F)) :
    PiercedByLinesThrough q k F := by
  obtain ⟨u, c, hu, hq, hF⟩ := h
  refine ⟨u, c, hu, hq, fun S hS => ?_⟩
  obtain ⟨i, p, hp, hpi⟩ := hF _ ⟨S, hS, rfl⟩
  obtain ⟨p', hp', h'⟩ := exists_mem_inner_eq_of_mem_convexHull (u := u i)
    (hconn S hS).isPreconnected (convexHull_mono inter_subset_left hp)
  exact ⟨i, p', hp', h'.trans hpi⟩

/-- Finitely many nonempty sets have a finite set of representatives. -/
theorem exists_finite_forall_inter_nonempty {U : Set (Set Plane)} (hU : U.Finite)
    (hne : ∀ S ∈ U, S.Nonempty) : ∃ T : Set Plane, T.Finite ∧ ∀ S ∈ U, (S ∩ T).Nonempty := by
  choose! f hf using hne
  exact ⟨f '' U, hU.image f, fun S hS => ⟨f S, hf S hS, mem_image_of_mem f hS⟩⟩

/-- The alternative of `exists_piercedByLinesThrough_or_regions` for families of connected sets that
need not be compact, all of which meet a finite set `T`. The members of the families are replaced by
the polygons `convexHull ℝ (S ∩ T)`. -/
theorem exists_piercedByLinesThrough_or_regions_inter {d m : ℕ} (hm : d + 1 = 2 * m)
    (F : Fin (d + 1) → Set (Set Plane)) (hconn : ∀ i, ∀ S ∈ F i, IsConnected S) {T : Set Plane}
    (hT : T.Finite) (hne : ∀ i, ∀ S ∈ F i, (S ∩ T).Nonempty) {q : Plane}
    (hq : q ∉ convexHull ℝ ((⋃ i, ⋃₀ F i) ∩ T)) :
    (∃ i, PiercedByLinesThrough q m (F i)) ∨ ∃ (c : Plane) (r φ : ℝ),
      ∃ x ∈ simplex (Fin (d + 1)), ∃ τ : Equiv.Perm (Fin (d + 1)),
        ∀ i, ∃ S ∈ F (τ i), convexHull ℝ (S ∩ T) ⊆ region c r φ m x i := by
  rcases exists_piercedByLinesThrough_or_regions hm
      (fun i => (fun S => convexHull ℝ (S ∩ T)) '' F i)
    (by
      rintro i _ ⟨S, -, rfl⟩
      exact (hT.subset inter_subset_right).isCompact_convexHull ℝ)
    (by
      rintro i _ ⟨S, hS, rfl⟩
      exact (convex_convexHull ℝ _).isConnected (hne i S hS).convexHull)
    ((hT.subset inter_subset_right).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    (by
      rintro i _ ⟨S, hS, rfl⟩
      exact convexHull_mono (inter_subset_inter_left T
        ((subset_sUnion_of_mem hS).trans (subset_iUnion (fun i => ⋃₀ F i) i)))) hq with
    ⟨i, h⟩ | ⟨c, r, φ, x, hx, τ, h⟩
  · exact Or.inl ⟨i, h.of_convexHull_inter (hconn i)⟩
  · refine Or.inr ⟨c, r, φ, x, hx, τ, fun i => ?_⟩
    obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := h i
    exact ⟨S, hS, h⟩

/-- Some point lies outside the convex hull of a finite set in the plane. -/
theorem exists_notMem_convexHull_of_finite {T : Set Plane} (hT : T.Finite) :
    ∃ q, q ∉ convexHull ℝ T := by
  by_contra! h
  exact (hT.isCompact_convexHull ℝ).ne_univ (eq_univ_of_forall h)

end TopComb.LineTransversals
