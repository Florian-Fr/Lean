module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.GromovHausdorff.ConvexHull
public import TopComb.GromovHausdorff.Hausdorff

/-!
# The ratio of Gromov–Hausdorff and Hausdorff distances

Theorem 5 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride): for every `ε > 0` there
are a compact metric space `Z` and a subset `X ⊆ Z` with `d_GH(X, Z) < ε d_H(X, Z)`.

The construction is the paper's. In `ℝⁿ` with `n = m + 1` and coordinates indexed by
`Fin (m + 1)`, the paper's point `x_j = ∑_{i ≤ j} i e_i` is `ratioPoint m (j - 1)`. The set
`Z = {x_1, …, x_n}` is `ratioZ m` and `X = {x_1, …, x_{n-1}}` is `ratioX m`. Then
`d_H(X, Z) ≥ ‖x_n - x_{n-1}‖ = n`, while the cyclic shift of coordinates, an isometry, moves `Z`
to within Hausdorff distance `√n` of `X`, so that `d_GH(X, Z) ≤ √n`.

## Main results

* `HausdorffGH.theorem_5`: the statement for finite subsets of a Euclidean space, with the
  correspondence distance `Metric.correspondenceEGHDist`.
* `HausdorffGH.theorem_5_ghDist`: the statement with Mathlib's `GromovHausdorff.ghDist`, for a
  compact metric space `Z` and a compact subset `X`.
* `HausdorffGH.remark_8_1`, `HausdorffGH.remark_8_1_correspondenceEGHDist`: Remark 8.1, the same
  for the convex hulls `conv X ⊆ conv Z`.
* `HausdorffGH.remark_8_1_hausdorffEDist_eq`: the two equalities printed in Remark 8.1,
  `d_H(conv X, conv Z) = n` and `d_H(f(conv X), conv Z) = √n`.
-/

@[expose] public section

open Metric ENNReal

namespace HausdorffGH

/-- The `ℕ`-valued coordinates of the points of the proof of Theorem 5 of arXiv:2309.16648:
coordinate `i` of `ratioPoint m j` is `i + 1` if `i ≤ j` and `0` otherwise. -/
def ratioCoord {m : ℕ} (j i : Fin (m + 1)) : ℕ := if (i : ℕ) ≤ j then i + 1 else 0

/-- The point `∑_{i ≤ j} (i + 1) e_i` of `ℝ^{m+1}` (coordinates indexed from `0`), the paper's
`x_{j+1}` in the proof of Theorem 5 of arXiv:2309.16648. -/
noncomputable def ratioPoint (m : ℕ) (j : Fin (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i ↦ (ratioCoord j i : ℝ)

/-- The cyclic shift of coordinates of `ℝ^{m+1}`, the inverse of the isometry `f` of the proof of
Theorem 5 of arXiv:2309.16648. -/
noncomputable def ratioShift (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i ↦ v (finRotate (m + 1) i)

/-- The set `Z = {x_1, …, x_n}` of the proof of Theorem 5 of arXiv:2309.16648. -/
noncomputable def ratioZ (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  Set.range (ratioPoint m)

/-- The set `X = {x_1, …, x_{n-1}}` of the proof of Theorem 5 of arXiv:2309.16648. -/
noncomputable def ratioX (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  ratioPoint m '' {j | j ≠ Fin.last m}

lemma isometry_ratioShift (m : ℕ) : Isometry (ratioShift m) := by
  refine Isometry.of_dist_eq fun v w ↦ ?_
  simp only [EuclideanSpace.dist_eq, ratioShift]
  congr 1
  exact Equiv.sum_comp (finRotate (m + 1)) (fun i ↦ dist (v i) (w i) ^ 2)

/-- Two points of `ℝ^{m+1}` whose coordinates differ by at most `1` are at distance at most
`√(m + 1)`. -/
lemma dist_le_sqrt_of_abs_sub_le_one {m : ℕ} {v w : EuclideanSpace ℝ (Fin (m + 1))}
    (h : ∀ i, |v i - w i| ≤ 1) : dist v w ≤ √(m + 1 : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, dist (v i) (w i) ^ 2 ≤ ∑ _i : Fin (m + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.dist_eq, sq_abs]
        have := h i
        nlinarith [abs_nonneg (v i - w i), sq_abs (v i - w i)]
    _ = m + 1 := by simp

lemma abs_natCast_sub_le_one {a b : ℕ} (h₁ : a ≤ b + 1) (h₂ : b ≤ a + 1) :
    |(a : ℝ) - b| ≤ 1 := by
  have h₁' : (a : ℝ) ≤ b + 1 := by exact_mod_cast h₁
  have h₂' : (b : ℝ) ≤ a + 1 := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

lemma coe_finRotate_eq {m : ℕ} (i : Fin (m + 1)) :
    (finRotate (m + 1) i : ℕ) = if (i : ℕ) = m then 0 else (i : ℕ) + 1 := by
  rw [coe_finRotate]
  simp [Fin.ext_iff]

lemma val_lt_of_ne_last {m : ℕ} {j : Fin (m + 1)} (hj : j ≠ Fin.last m) : (j : ℕ) < m := by
  have := j.isLt
  have : (j : ℕ) ≠ m := fun h ↦ hj (Fin.ext (by simpa using h))
  omega

/-- The shift of the point with index `k` is within `√(m + 1)` of the point with index `j` when
`k = j + 1`, or when `j = k = 0`. -/
lemma dist_ratioShift_le {m : ℕ} (j k : Fin (m + 1)) (hj : j ≠ Fin.last m)
    (hjk : (k : ℕ) = j + 1 ∨ ((k : ℕ) = 0 ∧ (j : ℕ) = 0)) :
    dist (ratioShift m (ratioPoint m k)) (ratioPoint m j) ≤ √(m + 1 : ℝ) := by
  have hj' := val_lt_of_ne_last hj
  refine dist_le_sqrt_of_abs_sub_le_one fun i ↦ ?_
  simp only [ratioShift, ratioPoint, PiLp.toLp_apply, ratioCoord, coe_finRotate_eq]
  have hi := i.isLt
  refine abs_natCast_sub_le_one ?_ ?_ <;> split_ifs <;> omega

/-- The last point is at distance at least `m + 1` from every other point. -/
lemma le_dist_ratioPoint_last {m : ℕ} (j : Fin (m + 1)) (hj : j ≠ Fin.last m) :
    (m + 1 : ℝ) ≤ dist (ratioPoint m (Fin.last m)) (ratioPoint m j) := by
  have hj' := val_lt_of_ne_last hj
  rw [EuclideanSpace.dist_eq]
  refine Real.le_sqrt_of_sq_le ?_
  calc (m + 1 : ℝ) ^ 2 = dist (ratioPoint m (Fin.last m) (Fin.last m))
        (ratioPoint m j (Fin.last m)) ^ 2 := by
        simp only [ratioPoint, PiLp.toLp_apply, ratioCoord, Fin.val_last, le_refl, ite_true,
          Real.dist_eq]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        push_cast
        rw [sub_zero, sq_abs]
    _ ≤ ∑ i, dist (ratioPoint m (Fin.last m) i) (ratioPoint m j i) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ dist (ratioPoint m (Fin.last m) i)
          (ratioPoint m j i) ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ _)

lemma ratioX_subset (m : ℕ) : ratioX m ⊆ ratioZ m := Set.image_subset_range _ _

lemma zero_ne_last {m : ℕ} (hm : 1 ≤ m) : (0 : Fin (m + 1)) ≠ Fin.last m := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  omega

lemma ratioX_nonempty {m : ℕ} (hm : 1 ≤ m) : (ratioX m).Nonempty :=
  ⟨ratioPoint m 0, 0, zero_ne_last hm, rfl⟩

/-- `d_H(X, Z) ≥ n`. -/
lemma le_hausdorffEDist_ratio (m : ℕ) :
    ENNReal.ofReal (m + 1) ≤ hausdorffEDist (ratioX m) (ratioZ m) := by
  rw [hausdorffEDist_comm]
  refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem (Set.mem_range_self (Fin.last m)))
  refine le_infEDist.mpr ?_
  rintro _ ⟨j, hj, rfl⟩
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (le_dist_ratioPoint_last j hj)

/-- The shifted `Z` is within Hausdorff distance `√n` of `X`. -/
lemma hausdorffEDist_ratio_le {m : ℕ} (hm : 1 ≤ m) :
    hausdorffEDist (ratioX m) (ratioShift m '' ratioZ m) ≤ ENNReal.ofReal √(m + 1 : ℝ) := by
  refine hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro _ ⟨j, hj, rfl⟩
    have hj' : (j : ℕ) + 1 < m + 1 := by have := val_lt_of_ne_last hj; omega
    refine ⟨ratioShift m (ratioPoint m ⟨j + 1, hj'⟩), ⟨_, Set.mem_range_self _, rfl⟩, ?_⟩
    rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal (dist_ratioShift_le j _ hj (Or.inl rfl))
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    by_cases hk : (k : ℕ) = 0
    · refine ⟨ratioPoint m 0, ⟨0, zero_ne_last hm, rfl⟩, ?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (dist_ratioShift_le 0 k (zero_ne_last hm) (Or.inr ⟨hk, rfl⟩))
    · have hk' : (k : ℕ) - 1 < m + 1 := by omega
      have hl : (⟨k - 1, hk'⟩ : Fin (m + 1)) ≠ Fin.last m := by
        simp only [ne_eq, Fin.ext_iff, Fin.val_last]
        omega
      refine ⟨ratioPoint m ⟨k - 1, hk'⟩, ⟨_, hl, rfl⟩, ?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (dist_ratioShift_le _ k hl (Or.inl (by simp only; omega)))

/-- `d_GH(X, Z) ≤ √n`. -/
lemma correspondenceEGHDist_ratio_le {m : ℕ} (hm : 1 ≤ m) :
    correspondenceEGHDist (ratioX m) (ratioZ m) ≤ ENNReal.ofReal √(m + 1 : ℝ) := by
  rw [correspondenceEGHDist_comm]
  refine (TopComb.correspondenceEGHDist_le_hausdorffEDist_image (isometry_ratioShift m) _ _).trans
    ?_
  rw [hausdorffEDist_comm]
  exact hausdorffEDist_ratio_le hm

/-- For every `ε > 0` there is `m ≥ 1` with `√(m + 1) < ε (m + 1)`. -/
lemma exists_sqrt_lt {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, 1 ≤ m ∧ √(m + 1 : ℝ) < ε * (m + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨m + 1, by omega, ?_⟩
  have hNpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
  set N : ℝ := ((m + 1 : ℕ) : ℝ) + 1 with hN
  have hsq : 0 < √N := Real.sqrt_pos.mpr hNpos
  have hNsq : √N * √N = N := Real.mul_self_sqrt hNpos.le
  -- `ε √N > 1` because `N > 1 / ε²`.
  have hgt : 1 / ε ^ 2 < N := by
    have : (m : ℝ) < N := by rw [hN]; push_cast; linarith
    linarith
  have h2 : 1 < ε ^ 2 * N := by
    rw [div_lt_iff₀ (by positivity)] at hgt
    linarith
  have h1 : 1 < ε * √N := by
    by_contra hcon
    push Not at hcon
    have : (ε * √N) * (ε * √N) ≤ 1 := by
      nlinarith [mul_pos hε hsq]
    nlinarith
  calc √N = 1 * √N := (one_mul _).symm
    _ < ε * √N * √N := by gcongr
    _ = ε * N := by rw [mul_assoc, hNsq]

/-- **Theorem 5 of arXiv:2309.16648.** For every `ε > 0` there are a finite set `Z` in a
Euclidean space and a nonempty subset `X ⊆ Z` with `d_GH(X, Z) < ε · d_H(X, Z)`; here `d_GH` is
the correspondence Gromov–Hausdorff distance `Metric.correspondenceEGHDist` and `d_H` is the
Hausdorff distance `Metric.hausdorffEDist`. -/
theorem theorem_5 {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), X.Finite ∧ X.Nonempty ∧
      ∃ Z : Set (EuclideanSpace ℝ (Fin n)), Z.Finite ∧ X ⊆ Z ∧
        correspondenceEGHDist X Z < ENNReal.ofReal ε * hausdorffEDist X Z := by
  obtain ⟨m, hm, hlt⟩ := exists_sqrt_lt hε
  refine ⟨m + 1, ratioX m, (Set.finite_range _).subset (ratioX_subset m), ratioX_nonempty hm,
    ratioZ m, Set.finite_range _, ratioX_subset m, ?_⟩
  calc correspondenceEGHDist (ratioX m) (ratioZ m) ≤ ENNReal.ofReal √(m + 1 : ℝ) :=
        correspondenceEGHDist_ratio_le hm
    _ < ENNReal.ofReal (ε * (m + 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt
    _ = ENNReal.ofReal ε * ENNReal.ofReal (m + 1) := ENNReal.ofReal_mul hε.le
    _ ≤ ENNReal.ofReal ε * hausdorffEDist (ratioX m) (ratioZ m) := by
        gcongr
        exact le_hausdorffEDist_ratio m

lemma ratioZ_finite (m : ℕ) : (ratioZ m).Finite := Set.finite_range _

lemma hausdorffEDist_ne_top_of_finite {m : ℕ} {s t : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hs : s.Nonempty) (ht : t.Nonempty) (hs' : s.Finite) (ht' : t.Finite) :
    hausdorffEDist s t ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht hs'.isBounded ht'.isBounded

/-- **Theorem 5 of arXiv:2309.16648**, with Mathlib's Gromov–Hausdorff distance: for every
`ε > 0` there are a compact metric space `Z` and a nonempty compact subset `X ⊆ Z` with
`d_GH(X, Z) < ε · d_H(X, Z)`. -/
theorem theorem_5_ghDist {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z) (X : Set Z)
      (_ : Nonempty X) (_ : CompactSpace X),
      GromovHausdorff.ghDist X Z < ε * hausdorffDist X Set.univ := by
  obtain ⟨m, hm, hlt⟩ := exists_sqrt_lt hε
  have : Finite (ratioZ m) := (ratioZ_finite m).to_subtype
  have : CompactSpace (ratioZ m) := Finite.compactSpace
  have : Nonempty (ratioZ m) := ⟨⟨ratioPoint m 0, Set.mem_range_self _⟩⟩
  let X : Set (ratioZ m) := Subtype.val ⁻¹' ratioX m
  have hXne : X.Nonempty := ⟨⟨ratioPoint m 0, Set.mem_range_self _⟩, 0, zero_ne_last hm, rfl⟩
  have hXc : IsCompact X := X.toFinite.isCompact
  have : Nonempty X := hXne.to_subtype
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXc
  have himX : Subtype.val '' X = ratioX m := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    exact Set.inter_eq_left.mpr (ratioX_subset m)
  refine ⟨ratioZ m, inferInstance, inferInstance, inferInstance, X, inferInstance, inferInstance,
    ?_⟩
  -- Upper bound: compare `X` with the shifted copy of `Z` inside `ℝⁿ`.
  let Φ : X → EuclideanSpace ℝ (Fin (m + 1)) := fun x ↦ (x : ratioZ m)
  let Ψ : ratioZ m → EuclideanSpace ℝ (Fin (m + 1)) := fun z ↦ ratioShift m z
  have hΦ : Isometry Φ := isometry_subtype_coe.comp isometry_subtype_coe
  have hΨ : Isometry Ψ := (isometry_ratioShift m).comp isometry_subtype_coe
  have hrΦ : Set.range Φ = ratioX m := by
    rw [show Φ = Subtype.val ∘ Subtype.val from rfl, Set.range_comp, Subtype.range_coe, himX]
  have hrΨ : Set.range Ψ = ratioShift m '' ratioZ m := by
    ext v; simp [Ψ, ratioZ]
  have hfin : hausdorffEDist (Set.range Φ) (Set.range Ψ) ≠ ⊤ := by
    rw [hrΦ, hrΨ]
    exact hausdorffEDist_ne_top_of_finite (ratioX_nonempty hm)
      ((Set.range_nonempty _).image _) ((ratioZ_finite m).subset (ratioX_subset m))
      ((ratioZ_finite m).image _)
  have hup : GromovHausdorff.ghDist X (ratioZ m) ≤ √(m + 1 : ℝ) := by
    refine (GromovHausdorff.ghDist_le_hausdorffDist hΦ hΨ).trans ?_
    rw [hausdorffDist, ← ENNReal.toReal_ofReal (Real.sqrt_nonneg ((m : ℝ) + 1))]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    rw [hrΦ, hrΨ]
    exact hausdorffEDist_ratio_le hm
  -- Lower bound: `d_H(X, Z) ≥ n`, computed in `ℝⁿ`.
  have hlow : (m + 1 : ℝ) ≤ hausdorffDist X Set.univ := by
    rw [← Metric.hausdorffDist_image (isometry_subtype_coe (s := ratioZ m)), himX, Set.image_univ,
      Subtype.range_coe]
    rw [hausdorffDist]
    have hne : hausdorffEDist (ratioX m) (ratioZ m) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_finite (ratioX_nonempty hm) (Set.range_nonempty _)
        ((ratioZ_finite m).subset (ratioX_subset m)) (ratioZ_finite m)
    rw [← ENNReal.ofReal_le_iff_le_toReal hne]
    exact le_hausdorffEDist_ratio m
  calc GromovHausdorff.ghDist X (ratioZ m) ≤ √(m + 1 : ℝ) := hup
    _ < ε * (m + 1) := hlt
    _ ≤ ε * hausdorffDist X Set.univ := by gcongr


/-! ### Remark 8.1: the convex hulls -/

/-- The cyclic shift `ratioShift` as a linear isometry equivalence. -/
noncomputable def ratioShiftEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate (m + 1)).symm

lemma coe_ratioShiftEquiv (m : ℕ) : ⇑(ratioShiftEquiv m) = ratioShift m := by
  funext v
  ext i
  simp [ratioShiftEquiv, ratioShift, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply]

/-- The points of `conv X` have last coordinate `0`. -/
lemma convexHull_ratioX_apply_last {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ convexHull ℝ (ratioX m)) : y (Fin.last m) = 0 := by
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin (m + 1)) | y (Fin.last m) = 0} := by
    intro x hx z hz a b _ _ _
    simp only [Set.mem_ofPred_eq] at hx hz ⊢
    simp [hx, hz]
  refine convexHull_min ?_ hconv hy
  rintro _ ⟨j, hj, rfl⟩
  have hj' := val_lt_of_ne_last hj
  simp only [Set.mem_ofPred_eq, ratioPoint, ratioCoord, Fin.val_last]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  simp

/-- `d_H(conv X, conv Z) ≥ n`. -/
lemma le_hausdorffEDist_convexHull_ratio (m : ℕ) :
    ENNReal.ofReal (m + 1) ≤
      hausdorffEDist (convexHull ℝ (ratioX m)) (convexHull ℝ (ratioZ m)) := by
  rw [hausdorffEDist_comm]
  refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem
    (subset_convexHull ℝ _ (Set.mem_range_self (Fin.last m))))
  refine le_infEDist.mpr fun y hy ↦ ?_
  refine le_trans ?_ (PiLp.edist_apply_le _ _ (Fin.last m))
  rw [convexHull_ratioX_apply_last hy, edist_dist]
  simp [ratioPoint, ratioCoord]
  exact le_of_eq (by rw [abs_of_nonneg (by positivity)])

/-- The shifted `conv Z` is within Hausdorff distance `√n` of `conv X`. -/
lemma hausdorffEDist_convexHull_ratio_le {m : ℕ} (hm : 1 ≤ m) :
    hausdorffEDist (convexHull ℝ (ratioX m)) (ratioShiftEquiv m '' convexHull ℝ (ratioZ m)) ≤
      ENNReal.ofReal √(m + 1 : ℝ) := by
  have himg : ratioShiftEquiv m '' convexHull ℝ (ratioZ m) =
      convexHull ℝ (ratioShift m '' ratioZ m) := by
    rw [← coe_ratioShiftEquiv]
    exact LinearMap.image_convexHull (ratioShiftEquiv m).toLinearEquiv.toLinearMap _
  rw [himg]
  exact (TopComb.hausdorffEDist_convexHull_le _ _).trans (hausdorffEDist_ratio_le hm)

/-- Moving the isometry to the other side: `d_H(f(conv X), conv Z) = d_H(conv X, f⁻¹(conv Z))`. -/
lemma hausdorffEDist_symm_image_convexHull_ratio (m : ℕ) :
    hausdorffEDist ((ratioShiftEquiv m).symm '' convexHull ℝ (ratioX m)) (convexHull ℝ (ratioZ m)) =
      hausdorffEDist (convexHull ℝ (ratioX m)) (ratioShiftEquiv m '' convexHull ℝ (ratioZ m)) := by
  rw [← hausdorffEDist_image (ratioShiftEquiv m).isometry, Set.image_image]
  simp

/-- `d_H(X, Z) ≤ n`: the only point of `Z` outside `X` is `x_n`, at distance `n` from
`x_{n-1}`. -/
lemma hausdorffEDist_ratio_le_succ {m : ℕ} (hm : 1 ≤ m) :
    hausdorffEDist (ratioX m) (ratioZ m) ≤ ENNReal.ofReal (m + 1) := by
  refine hausdorffEDist_le_of_mem_edist (fun x hx ↦ ⟨x, ratioX_subset m hx, by simp⟩) ?_
  rintro _ ⟨k, rfl⟩
  by_cases hk : k = Fin.last m
  · have hl : (⟨m - 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_last]
      omega
    refine ⟨ratioPoint m ⟨m - 1, by omega⟩, ⟨_, hl, rfl⟩, ?_⟩
    subst hk
    rw [edist_dist, EuclideanSpace.dist_eq]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    calc ∑ i, dist (ratioPoint m (Fin.last m) i) (ratioPoint m ⟨m - 1, by omega⟩ i) ^ 2
        = ∑ i : Fin (m + 1), if i = Fin.last m then ((m : ℝ) + 1) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := i.isLt
          simp only [ratioPoint, PiLp.toLp_apply, ratioCoord, Fin.val_last, Real.dist_eq,
            Fin.ext_iff]
          split_ifs <;> first | omega | (push_cast; simp [*])
      _ ≤ ((m : ℝ) + 1) ^ 2 := by simp
  · exact ⟨ratioPoint m k, ⟨k, hk, rfl⟩, by simp⟩

/-- The points of `conv X` have coordinate `i` at most `i + 1`. -/
lemma convexHull_ratioX_apply_le {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ convexHull ℝ (ratioX m)) (i : Fin (m + 1)) : y i ≤ (i : ℝ) + 1 := by
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin (m + 1)) | y i ≤ (i : ℝ) + 1} := by
    intro x hx z hz a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hz ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  refine convexHull_min ?_ hconv hy
  rintro _ ⟨j, -, rfl⟩
  simp only [Set.mem_ofPred_eq, ratioPoint, ratioCoord]
  split_ifs <;> push_cast <;> linarith

/-- Every coordinate of `f⁻¹(x_n) - p`, for `p ∈ conv X`, is at least `1`, so `f⁻¹(x_n)` is at
distance at least `√n` from `conv X`. -/
lemma sqrt_le_dist_ratioShift_last {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ convexHull ℝ (ratioX m)) :
    √(m + 1 : ℝ) ≤ dist (ratioShift m (ratioPoint m (Fin.last m))) y := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc (m + 1 : ℝ) = ∑ _i : Fin (m + 1), (1 : ℝ) := by simp
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : 1 ≤ ratioShift m (ratioPoint m (Fin.last m)) i - y i := by
          simp only [ratioShift, ratioPoint, PiLp.toLp_apply, ratioCoord, coe_finRotate_eq,
            Fin.val_last]
          have hi := i.isLt
          by_cases him : (i : ℕ) = m
          · have : i = Fin.last m := Fin.ext (by simpa using him)
            rw [this, convexHull_ratioX_apply_last hy]
            simp
          · have := convexHull_ratioX_apply_le hy i
            have h2 : (i : ℕ) + 1 ≤ m := by omega
            simp only [him, h2, ↓reduceIte]
            push_cast
            linarith
        rw [Real.dist_eq, sq_abs]
        nlinarith

/-- `d_H(conv X, f⁻¹(conv Z)) ≥ √n`. -/
lemma sqrt_le_hausdorffEDist_convexHull_ratio (m : ℕ) :
    ENNReal.ofReal √(m + 1 : ℝ) ≤
      hausdorffEDist (convexHull ℝ (ratioX m)) (ratioShiftEquiv m '' convexHull ℝ (ratioZ m)) := by
  rw [hausdorffEDist_comm]
  refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem (Set.mem_image_of_mem _
    (subset_convexHull ℝ _ (Set.mem_range_self (Fin.last m)))))
  refine le_infEDist.mpr fun y hy ↦ ?_
  rw [edist_dist, coe_ratioShiftEquiv]
  exact ENNReal.ofReal_le_ofReal (sqrt_le_dist_ratioShift_last hy)

/-- **Remark 8.1 of arXiv:2309.16648**, the two printed equalities: for `n = m + 1 ≥ 2`, the sets
`X ⊆ Z` of Theorem 5 and the isometry `f` (the inverse cyclic shift of coordinates),
`d_H(conv X, conv Z) = n` and `d_H(f(conv X), conv Z) = √n`. -/
theorem remark_8_1_hausdorffEDist_eq {m : ℕ} (hm : 1 ≤ m) :
    hausdorffEDist (convexHull ℝ (ratioX m)) (convexHull ℝ (ratioZ m)) =
        ENNReal.ofReal (m + 1) ∧
      hausdorffEDist ((ratioShiftEquiv m).symm '' convexHull ℝ (ratioX m))
        (convexHull ℝ (ratioZ m)) = ENNReal.ofReal √(m + 1 : ℝ) := by
  refine ⟨le_antisymm ?_ (le_hausdorffEDist_convexHull_ratio m), ?_⟩
  · exact (TopComb.hausdorffEDist_convexHull_le _ _).trans (hausdorffEDist_ratio_le_succ hm)
  · rw [hausdorffEDist_symm_image_convexHull_ratio]
    exact le_antisymm (hausdorffEDist_convexHull_ratio_le hm)
      (sqrt_le_hausdorffEDist_convexHull_ratio m)

/-- **Remark 8.1 of arXiv:2309.16648.** In Theorem 5 the finite sets `X ⊆ Z` may be replaced by
their convex hulls: for every `ε > 0` there are finite sets `X ⊆ Z` in a Euclidean space, `X`
nonempty, and a linear isometry `f` of the space with
`d_H(f(conv X), conv Z) < ε · d_H(conv X, conv Z)`. -/
theorem remark_8_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (X Z : Set (EuclideanSpace ℝ (Fin n))), X.Finite ∧ X.Nonempty ∧ Z.Finite ∧
      X ⊆ Z ∧ ∃ f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        hausdorffEDist (f '' convexHull ℝ X) (convexHull ℝ Z) <
          ENNReal.ofReal ε * hausdorffEDist (convexHull ℝ X) (convexHull ℝ Z) := by
  obtain ⟨m, hm, hlt⟩ := exists_sqrt_lt hε
  refine ⟨m + 1, ratioX m, ratioZ m, (ratioZ_finite m).subset (ratioX_subset m),
    ratioX_nonempty hm, ratioZ_finite m, ratioX_subset m, (ratioShiftEquiv m).symm, ?_⟩
  calc hausdorffEDist ((ratioShiftEquiv m).symm '' convexHull ℝ (ratioX m))
        (convexHull ℝ (ratioZ m))
      = hausdorffEDist (convexHull ℝ (ratioX m))
          (ratioShiftEquiv m '' convexHull ℝ (ratioZ m)) :=
        hausdorffEDist_symm_image_convexHull_ratio m
    _ ≤ ENNReal.ofReal √(m + 1 : ℝ) := hausdorffEDist_convexHull_ratio_le hm
    _ < ENNReal.ofReal (ε * (m + 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt
    _ = ENNReal.ofReal ε * ENNReal.ofReal (m + 1) := ENNReal.ofReal_mul hε.le
    _ ≤ ENNReal.ofReal ε *
          hausdorffEDist (convexHull ℝ (ratioX m)) (convexHull ℝ (ratioZ m)) := by
        gcongr
        exact le_hausdorffEDist_convexHull_ratio m

/-- **Remark 8.1 of arXiv:2309.16648**, for the Gromov–Hausdorff distance: for every `ε > 0`
there are finite sets `X ⊆ Z` in a Euclidean space, `X` nonempty, with
`d_GH(conv X, conv Z) < ε · d_H(conv X, conv Z)`. -/
theorem remark_8_1_correspondenceEGHDist {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (X Z : Set (EuclideanSpace ℝ (Fin n))), X.Finite ∧ X.Nonempty ∧ Z.Finite ∧
      X ⊆ Z ∧ correspondenceEGHDist (convexHull ℝ X) (convexHull ℝ Z) <
        ENNReal.ofReal ε * hausdorffEDist (convexHull ℝ X) (convexHull ℝ Z) := by
  obtain ⟨n, X, Z, hX, hXne, hZ, hXZ, f, hf⟩ := remark_8_1 hε
  exact ⟨n, X, Z, hX, hXne, hZ, hXZ,
    (TopComb.correspondenceEGHDist_le_hausdorffEDist_image f.isometry _ _).trans_lt hf⟩

end HausdorffGH
