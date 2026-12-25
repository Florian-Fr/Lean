module

public import TopComb.GromovHausdorff.SpaceTopology
public import TopComb.GromovHausdorff.Gluing

/-!
# Optimal correspondences: realizations and shortest curves

Results of A. Ivanov, S. Iliadis, A. Tuzhilin, *Realizations of Gromov–Hausdorff distance*,
arXiv:1603.08850. A correspondence `R` between compact metric spaces `X` and `Y` is *optimal* if
`d_GH(X, Y) = dis(R) / 2`; one exists by `GromovHausdorff.optimalCorrespondence`.

* `TopComb.distortion_closure`: a relation and its closure have the same distortion.
* `TopComb.hausdorffDist_correspondencePseudoMetric`: gluing `X` and `Y` along a correspondence `R`
  of finite distortion, with the pairs of `R` at distance `dis(R) / 2`, gives a pseudometric on
  `X ⊕ Y` for which `X` and `Y` have Hausdorff distance `dis(R) / 2`.
* `TopComb.exists_isOptimalCorrespondence`, `TopComb.exists_pseudoMetric_hausdorffDist_eq`,
  `TopComb.exists_isometry_hausdorffDist_eq`: the Gromov–Hausdorff distance is attained by a closed
  correspondence, by a pseudometric on `X ⊕ Y` and by isometric embeddings in a compact space.
* `TopComb.optimalCurve`: for a closed correspondence `R`, the curve `t ↦ (R, ρ_t)` in the
  Gromov–Hausdorff space, with `ρ_t = (1 - t) d_X + t d_Y`. If `R` is optimal, then it is a shortest
  curve from `X` to `Y`, parametrized proportionally to arc length: `TopComb.dist_optimalCurve`.
* `TopComb.exists_geodesic`: any two points of the Gromov–Hausdorff space are joined by a shortest
  curve.

For `t = 0` and `t = 1` the function `ρ_t` is only a pseudometric on `R`, and the metric space that
it defines is `X`, respectively `Y`. The curve is therefore defined for all `t ∈ [0, 1]` by the
quotient of `R` by the relation `ρ_t = 0`. The relation `R` is assumed to be closed, so that
`(R, ρ_t)` is compact; by `TopComb.IsOptimalCorrespondence.closure` the closure of an optimal
correspondence is optimal.
-/

@[expose] public section

noncomputable section

open Metric Set GromovHausdorff

namespace TopComb

universe u v

/-! ### The distortion of the closure -/

section Closure

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A relation and its closure have the same extended distortion (arXiv:1603.08850, Section 1). -/
theorem edistortion_closure (R : Set (X × Y)) : edistortion (closure R) = edistortion R := by
  refine le_antisymm (edistortion_le_iff.2 fun p hp q hq => ?_) (edistortion_mono subset_closure)
  have hclosed : IsClosed {z : (X × Y) × X × Y |
      edist (dist z.1.1 z.2.1) (dist z.1.2 z.2.2) ≤ edistortion R} :=
    isClosed_le (by fun_prop) continuous_const
  have hmem : (p, q) ∈ closure (R ×ˢ R) := by
    rw [closure_prod_eq]
    exact ⟨hp, hq⟩
  exact closure_minimal (s := R ×ˢ R) (fun z hz => edist_dist_le_edistortion hz.1 hz.2) hclosed
    hmem

/-- A relation and its closure have the same distortion (arXiv:1603.08850, Section 1). -/
theorem distortion_closure (R : Set (X × Y)) : distortion (closure R) = distortion R := by
  rw [distortion_def, distortion_def, edistortion_closure]

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
/-- A relation that contains a correspondence is a correspondence. -/
theorem _root_.Metric.IsCorrespondence.mono {R S : Set (X × Y)} (hR : IsCorrespondence R)
    (h : R ⊆ S) : IsCorrespondence S :=
  ⟨fun x => (hR.1 x).imp fun _ hy => h hy, fun y => (hR.2 y).imp fun _ hx => h hx⟩

end Closure

/-! ### The pseudometric of a correspondence -/

section Gluing

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- The pseudometric of a correspondence `R` of finite distortion on `X ⊕ Y`: it extends the metrics
of `X` and `Y`, and `ρ(x, y) = inf_{(x', y') ∈ R} (d(x, x') + d(y, y')) + dis(R) / 2`
(arXiv:1603.08850, Section 1). -/
@[instance_reducible]
def correspondencePseudoMetric (R : Set (X × Y)) [Nonempty R] (hR : edistortion R ≠ ⊤) :
    PseudoMetricSpace (X ⊕ Y) where
  dist := glueDist (fun p : R => p.1.1) (fun p : R => p.1.2) (distortion R / 2)
  dist_self := by
    rintro (x | y) <;> exact dist_self _
  dist_comm := by
    rintro (x | y) (x' | y')
    · exact dist_comm _ _
    · rfl
    · rfl
    · exact dist_comm _ _
  dist_triangle := by
    set D := distortion R / 2 with hD
    set g := fun ε : ℝ => glueDist (fun p : R => p.1.1) (fun p : R => p.1.2) ε with hg
    have h1 : ∀ δ > 0, ∀ a b, g D a b ≤ g (D + δ) a b := by
      rintro δ hδ (x | y) (x' | y') <;> simp only [hg, glueDist] <;> linarith
    have h2 : ∀ δ > 0, ∀ a b, g (D + δ) a b ≤ g D a b + δ := by
      rintro δ hδ (x | y) (x' | y') <;> simp only [hg, glueDist] <;> linarith
    intro a b c
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hδ' : 0 < δ / 2 := by positivity
    have hpos : 0 < D + δ / 2 := add_pos_of_nonneg_of_pos
      (div_nonneg (distortion_nonneg R) zero_le_two) hδ'
    have hdis : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * (D + δ / 2) :=
      fun p hp q hq => (abs_dist_sub_le_distortion hR hp hq).trans (by rw [hD]; linarith)
    have h : g (D + δ / 2) a c ≤ g (D + δ / 2) a b + g (D + δ / 2) b c :=
      (correspondenceGlueMetric R hpos hdis).dist_triangle a b c
    have := h1 _ hδ' a c
    have := h2 _ hδ' a b
    have := h2 _ hδ' b c
    change g D a c ≤ g D a b + g D b c + δ
    linarith

/-- For the pseudometric of a correspondence `R` of finite distortion, the Hausdorff distance of `X`
and `Y` is `dis(R) / 2` (arXiv:1603.08850, Section 1). -/
theorem hausdorffDist_correspondencePseudoMetric (R : Set (X × Y)) [Nonempty R]
    (hR : edistortion R ≠ ⊤) (hc : IsCorrespondence R) :
    letI := correspondencePseudoMetric R hR
    hausdorffDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) = distortion R / 2 := by
  let := correspondencePseudoMetric R hR
  have hD : 0 ≤ distortion R / 2 := div_nonneg (distortion_nonneg R) zero_le_two
  have hpair : ∀ p ∈ R, dist (Sum.inl p.1 : X ⊕ Y) (Sum.inr p.2) = distortion R / 2 :=
    fun p hp => glueDist_glued_points (fun p : R => p.1.1) (fun p : R => p.1.2) _ ⟨p, hp⟩
  have hge : ∀ x y, distortion R / 2 ≤ dist (Sum.inl x : X ⊕ Y) (Sum.inr y) :=
    fun x y => le_glueDist_inl_inr (fun p : R => p.1.1) (fun p : R => p.1.2) _ x y
  have hleft : ∀ a ∈ range (Sum.inl : X → X ⊕ Y), ∃ b ∈ range (Sum.inr : Y → X ⊕ Y),
      dist a b ≤ distortion R / 2 := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hc.1 x
    exact ⟨_, mem_range_self y, (hpair _ hy).le⟩
  have hright : ∀ b ∈ range (Sum.inr : Y → X ⊕ Y), ∃ a ∈ range (Sum.inl : X → X ⊕ Y),
      dist b a ≤ distortion R / 2 := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hc.2 y
    exact ⟨_, mem_range_self x, by rw [dist_comm]; exact (hpair _ hx).le⟩
  refine le_antisymm (hausdorffDist_le_of_mem_dist hD hleft hright) ?_
  have hfin : hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (distortion R / 2)) ?_ ?_)
    · intro a ha
      obtain ⟨b, hb, h⟩ := hleft a ha
      exact ⟨b, hb, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h⟩
    · intro b hb
      obtain ⟨a, ha, h⟩ := hright b hb
      exact ⟨a, ha, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h⟩
  obtain ⟨p⟩ := ‹Nonempty R›
  refine le_trans ?_ (infDist_le_hausdorffDist_of_mem (mem_range_self p.1.1) hfin)
  refine (le_infDist ⟨_, mem_range_self p.1.2⟩).2 ?_
  rintro _ ⟨y, rfl⟩
  exact hge _ y

end Gluing

/-! ### Optimal correspondences -/

section Optimal

variable {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y]
  [CompactSpace Y] [Nonempty Y]

/-- A correspondence `R` between compact metric spaces is optimal if `d_GH(X, Y) = dis(R) / 2`
(arXiv:1603.08850, Section 2). -/
def IsOptimalCorrespondence (R : Set (X × Y)) : Prop :=
  IsCorrespondence R ∧ ghDist X Y = distortion R / 2

/-- The closure of an optimal correspondence is an optimal correspondence. -/
theorem IsOptimalCorrespondence.closure {R : Set (X × Y)} (h : IsOptimalCorrespondence R) :
    IsOptimalCorrespondence (closure R) :=
  ⟨h.1.mono subset_closure, by rw [distortion_closure, h.2]⟩

variable (X Y) in
/-- Compact metric spaces have a closed optimal correspondence (arXiv:1603.08850, theorem of
Section 2). -/
theorem exists_isOptimalCorrespondence :
    ∃ R : Set (X × Y), IsClosed R ∧ IsOptimalCorrespondence R := by
  refine ⟨closure (optimalCorrespondence X Y), isClosed_closure, IsOptimalCorrespondence.closure
    ⟨isCorrespondence_optimalCorrespondence X Y, ?_⟩⟩
  rw [distortion_optimalCorrespondence, mul_div_cancel_left₀ _ two_ne_zero]

variable (X Y) in
/-- The Gromov–Hausdorff distance of two compact metric spaces is the Hausdorff distance of `X` and
`Y` for a pseudometric on `X ⊕ Y` that extends both metrics (arXiv:1603.08850, corollary of
Section 2, part 2). -/
theorem exists_pseudoMetric_hausdorffDist_eq :
    ∃ _ : PseudoMetricSpace (X ⊕ Y),
      Isometry (Sum.inl : X → X ⊕ Y) ∧ Isometry (Sum.inr : Y → X ⊕ Y) ∧
        hausdorffDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) = ghDist X Y := by
  obtain ⟨R, -, hR, hopt⟩ := exists_isOptimalCorrespondence X Y
  have hne : Nonempty R := ⟨⟨_, (hR.1 (Classical.arbitrary X)).choose_spec⟩⟩
  have hfin := edistortion_ne_top_of_compactSpace R
  refine ⟨correspondencePseudoMetric R hfin, ?_, ?_, ?_⟩
  · exact @Isometry.of_dist_eq _ _ _ (correspondencePseudoMetric R hfin) _ fun _ _ => rfl
  · exact @Isometry.of_dist_eq _ _ _ (correspondencePseudoMetric R hfin) _ fun _ _ => rfl
  · rw [hopt]
    exact hausdorffDist_correspondencePseudoMetric R hfin hR

variable (X Y) in
/-- Compact metric spaces `X` and `Y` have isometric embeddings into a compact metric space such
that the Hausdorff distance of the images is `d_GH(X, Y)` (arXiv:1603.08850, corollary of Section 2,
part 3). -/
theorem exists_isometry_hausdorffDist_eq :
    ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (_ : CompactSpace Z) (φ : X → Z) (ψ : Y → Z),
      Isometry φ ∧ Isometry ψ ∧ hausdorffDist (range φ) (range ψ) = ghDist X Y :=
  ⟨OptimalGHCoupling X Y, inferInstance, inferInstance, optimalGHInjl X Y, optimalGHInjr X Y,
    isometry_optimalGHInjl X Y, isometry_optimalGHInjr X Y, hausdorffDist_optimal⟩

end Optimal

/-! ### Shortest curves -/

section Curve

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- The relation `R` with the pseudometric `ρ_t = (1 - t) d_X + t d_Y`. -/
@[nolint unusedArguments]
def Interpolation (R : Set (X × Y)) (_t : unitInterval) : Type u := R

variable (R : Set (X × Y)) (t : unitInterval)

instance : PseudoMetricSpace (Interpolation R t) where
  dist p q := (1 - t : ℝ) * dist p.1.1 q.1.1 + t * dist p.1.2 q.1.2
  dist_self p := by simp
  dist_comm p q := by simp only [dist_comm]
  dist_triangle p q r := by
    have h1 := mul_le_mul_of_nonneg_left (dist_triangle p.1.1 q.1.1 r.1.1)
      (sub_nonneg.2 t.2.2)
    have h2 := mul_le_mul_of_nonneg_left (dist_triangle p.1.2 q.1.2 r.1.2) t.2.1
    linarith

theorem dist_interpolation (p q : Interpolation R t) :
    dist p q = (1 - t : ℝ) * dist p.1.1 q.1.1 + t * dist p.1.2 q.1.2 := rfl

/-- The identity from `R`, with the metric of `X × Y`, to `(R, ρ_t)`. -/
def toInterpolation (p : R) : Interpolation R t := p

theorem continuous_toInterpolation : Continuous (toInterpolation R t) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun p q => ?_).continuous
  change (1 - t : ℝ) * dist p.1.1 q.1.1 + t * dist p.1.2 q.1.2 ≤ 1 * dist p q
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (dist p.1.1 q.1.1) (dist p.1.2 q.1.2))
    (sub_nonneg.2 t.2.2)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)) t.2.1
  rw [Subtype.dist_eq, Prod.dist_eq]
  linarith

/-- For `0 < t < 1` the function `ρ_t` is a metric on `R`, so that no points are identified. -/
theorem injective_mk_interpolation (h0 : 0 < t) (h1 : t < 1) :
    Function.Injective (SeparationQuotient.mk : Interpolation R t → _) := by
  intro p q h
  have h := Metric.inseparable_iff.1 (SeparationQuotient.mk_eq_mk.1 h)
  rw [dist_interpolation] at h
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  have ha := mul_nonneg (sub_nonneg.2 h1'.le) (dist_nonneg (x := p.1.1) (y := q.1.1))
  have hb := mul_nonneg h0'.le (dist_nonneg (x := p.1.2) (y := q.1.2))
  have hx := (mul_eq_zero.1 (by linarith : (1 - t : ℝ) * dist p.1.1 q.1.1 = 0)).resolve_left
    (by linarith)
  have hy := (mul_eq_zero.1 (by linarith : (t : ℝ) * dist p.1.2 q.1.2 = 0)).resolve_left h0'.ne'
  exact Subtype.ext (Prod.ext (dist_eq_zero.1 hx) (dist_eq_zero.1 hy))

variable {R} [CompactSpace X] [CompactSpace Y] [Nonempty X]

omit [Nonempty X] in
theorem compactSpace_interpolation (hR : IsClosed R) :
    CompactSpace (SeparationQuotient (Interpolation R t)) := by
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR.isCompact
  exact (SeparationQuotient.surjective_mk.comp fun p => ⟨p, rfl⟩ : Function.Surjective
    (SeparationQuotient.mk ∘ toInterpolation R t)).compactSpace
      (SeparationQuotient.continuous_mk.comp (continuous_toInterpolation R t))

omit [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] in
theorem nonempty_interpolation (hR : IsCorrespondence R) : Nonempty (Interpolation R t) :=
  ⟨⟨_, (hR.1 (Classical.arbitrary X)).choose_spec⟩⟩

variable (R) in
/-- The curve `t ↦ (R, ρ_t)`, `t ∈ [0, 1]`, in the Gromov–Hausdorff space, for a closed
correspondence `R` between the compact metric spaces `X` and `Y`, where
`ρ_t((x, y), (x', y')) = (1 - t) d(x, x') + t d(y, y')`. The points at `ρ_t`-distance zero are
identified, which matters only for `t = 0` and `t = 1` (arXiv:1603.08850, Section 3). -/
def optimalCurve (hR : IsCorrespondence R) (hc : IsClosed R) (t : unitInterval) : GHSpace :=
  haveI := compactSpace_interpolation t hc
  haveI := nonempty_interpolation t hR
  toGHSpace (SeparationQuotient (Interpolation R t))

variable (hR : IsCorrespondence R) (hc : IsClosed R)

/-- At `t = 0` the curve is at `X`. -/
theorem optimalCurve_zero : optimalCurve R hR hc 0 = toGHSpace X := by
  have := compactSpace_interpolation 0 hc
  have := nonempty_interpolation 0 hR
  refine dist_le_zero.1 ((GHSpace.dist_toGHSpace_le (I := Interpolation R 0)
    (a := SeparationQuotient.mk)
    (b := fun p => p.1.1) SeparationQuotient.surjective_mk
    (fun x => ⟨⟨_, (hR.1 x).choose_spec⟩, rfl⟩) (ε := 0) fun p q => ?_).trans_eq (zero_div _))
  simp [SeparationQuotient.dist_mk, dist_interpolation]

/-- At `t = 1` the curve is at `Y`. -/
theorem optimalCurve_one [Nonempty Y] : optimalCurve R hR hc 1 = toGHSpace Y := by
  have := compactSpace_interpolation 1 hc
  have := nonempty_interpolation 1 hR
  refine dist_le_zero.1 ((GHSpace.dist_toGHSpace_le (I := Interpolation R 1)
    (a := SeparationQuotient.mk)
    (b := fun p => p.1.2) SeparationQuotient.surjective_mk
    (fun y => ⟨⟨_, (hR.2 y).choose_spec⟩, rfl⟩) (ε := 0) fun p q => ?_).trans_eq (zero_div _))
  simp [SeparationQuotient.dist_mk, dist_interpolation]

/-- The curve is Lipschitz with constant `dis(R) / 2`. -/
theorem dist_optimalCurve_le (s t : unitInterval) :
    dist (optimalCurve R hR hc s) (optimalCurve R hR hc t) ≤
      |(s : ℝ) - t| * (distortion R / 2) := by
  have := compactSpace_interpolation s hc
  have := nonempty_interpolation s hR
  have := compactSpace_interpolation t hc
  have := nonempty_interpolation t hR
  refine (GHSpace.dist_toGHSpace_le (I := R)
    (a := SeparationQuotient.mk ∘ toInterpolation R s)
    (b := SeparationQuotient.mk ∘ toInterpolation R t)
    (SeparationQuotient.surjective_mk.comp fun p => ⟨p, rfl⟩)
    (SeparationQuotient.surjective_mk.comp fun p => ⟨p, rfl⟩)
    (ε := |(s : ℝ) - t| * distortion R) fun p q => ?_).trans_eq (mul_div_assoc _ _ _)
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    SeparationQuotient.dist_mk, SeparationQuotient.dist_mk, dist_interpolation,
    dist_interpolation]
  simp only [toInterpolation]
  have h : (1 - s : ℝ) * dist p.1.1 q.1.1 + s * dist p.1.2 q.1.2 -
      ((1 - t) * dist p.1.1 q.1.1 + t * dist p.1.2 q.1.2) =
      -((s - t) * (dist p.1.1 q.1.1 - dist p.1.2 q.1.2)) := by ring
  rw [h, abs_neg, abs_mul]
  gcongr
  exact abs_dist_sub_le_distortion (edistortion_ne_top_of_compactSpace R) p.2 q.2

/-- **Optimal correspondences give shortest curves** (arXiv:1603.08850, theorem of Section 3). Let
`R` be a closed optimal correspondence between the compact metric spaces `X` and `Y`. Then the
curve `t ↦ (R, ρ_t)` from `X` to `Y` satisfies
`d_GH((R, ρ_s), (R, ρ_t)) = |s - t| d_GH(X, Y)` for all `s, t ∈ [0, 1]`. -/
theorem dist_optimalCurve [Nonempty Y] (hopt : IsOptimalCorrespondence R) (s t : unitInterval) :
    dist (optimalCurve R hopt.1 hc s) (optimalCurve R hopt.1 hc t) =
      |(s : ℝ) - t| * ghDist X Y := by
  have hR := hopt.1
  have hle : ∀ s t : unitInterval, dist (optimalCurve R hR hc s) (optimalCurve R hR hc t) ≤
      |(s : ℝ) - t| * ghDist X Y := fun s t => by
    refine (dist_optimalCurve_le hR hc s t).trans_eq ?_
    rw [hopt.2]
  have key : ∀ s t : unitInterval, (s : ℝ) ≤ t → |(s : ℝ) - t| * ghDist X Y ≤
      dist (optimalCurve R hR hc s) (optimalCurve R hR hc t) := fun s t hst => by
    have h0 := hle 0 s
    have h1 := hle t 1
    have h := dist_triangle4 (optimalCurve R hR hc 0) (optimalCurve R hR hc s)
      (optimalCurve R hR hc t) (optimalCurve R hR hc 1)
    have hXY : dist (optimalCurve R hR hc 0) (optimalCurve R hR hc 1) = ghDist X Y := by
      rw [optimalCurve_zero, optimalCurve_one, ghDist]
    rw [hXY] at h
    rw [abs_of_nonpos (by simpa using s.2.1)] at h0
    rw [abs_of_nonpos (by simpa using t.2.2)] at h1
    rw [abs_of_nonpos (sub_nonpos.2 hst)]
    simp only [Icc.coe_zero, Icc.coe_one] at h0 h1
    linarith
  refine le_antisymm (hle s t) ?_
  rcases le_total (s : ℝ) t with h | h
  · exact key s t h
  · rw [dist_comm, abs_sub_comm]
    exact key t s h

end Curve

/-- Any two points of the Gromov–Hausdorff space are joined by a shortest curve, parametrized
proportionally to arc length (arXiv:1603.08850, Section 3). -/
theorem exists_geodesic (p q : GHSpace) : ∃ γ : unitInterval → GHSpace, γ 0 = p ∧ γ 1 = q ∧
    ∀ s t, dist (γ s) (γ t) = |(s : ℝ) - t| * dist p q := by
  obtain ⟨R, hc, hopt⟩ := exists_isOptimalCorrespondence p.Rep q.Rep
  refine ⟨optimalCurve R hopt.1 hc, ?_, ?_, fun s t => ?_⟩
  · rw [optimalCurve_zero, GHSpace.toGHSpace_rep]
  · rw [optimalCurve_one, GHSpace.toGHSpace_rep]
  · rw [dist_optimalCurve hc hopt, dist_ghDist]

end TopComb
