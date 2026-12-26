module

public import TopComb.MetricCones.Topology
public import TopComb.LengthSpaces.CurvatureBounds
public import TopComb.LengthStructures.FiniteDistance

/-!
# A space with its distances truncated at `π`

The cone `KCone κ X` over a space `X`, whose distances may be infinite, depends only on the
distances of `X` truncated at `π`, the angles at the apex. `AngleSpace X` is the set `X` with this
metric, `dist x y = angDist x y`. It is a metric space with distances at most `π` for every `X`,
connected or not, and `KCone κ X` is isometric to `KCone κ (AngleSpace X)`
(`angleSpaceConeEquiv`).

The comparison with the unit sphere concerns only triangles of perimeter less than `2π`, whose
sides are shorter than `π`. So it does not see the truncation:

* `isCATSpace_angleSpace_iff_finiteComponent`: `AngleSpace X` is a CAT(1) space if and only if every
  component of finiteness of `X` is one; the same for CBB(1) and for the local bounds
  (`curvatureLE_angleSpace_iff_finiteComponent`).
* `isCATSpace_angleSpace_iff`: for a metric space `X` the condition is that `X` is a CAT(1) space.

The general statement is `IsIsometryBelowPi.isCATOn_image_iff` for a map that is an isometry between
points at distance less than `π`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.LengthStructures
open scoped ENNReal Topology

namespace TopComb.ConeCurvature

/-! ### Maps that are isometric below `π` -/

section BelowPi

variable {A B : Type*} [MetricSpace A] [MetricSpace B] {f : A → B} {V : Set A}

/-- A map that **preserves distances less than `π`**: if one of `d(x, y)`, `d(f x, f y)` is less
than `π`, they are equal, and all points at distance less than `π` from a point of the image belong
to the image. -/
structure IsIsometryBelowPi (f : A → B) : Prop where
  dist_eq (x y : A) (h : dist x y < π ∨ dist (f x) (f y) < π) : dist (f x) (f y) = dist x y
  exists_eq (x : A) (b : B) (h : dist (f x) b < π) : ∃ y, f y = b

/-- In a triangle of perimeter less than `2π` the sides and the distances from a vertex to the
points of the opposite side are less than `π`. -/
theorem dist_lt_pi_of_perimeter {x y z m : A} (hm : dist x m + dist m y = dist x y)
    (h : √1 * (dist x y + dist y z + dist z x) < 2 * π) :
    dist x y < π ∧ dist z x < π ∧ dist z y < π ∧ dist x m < π ∧ dist m y < π ∧ dist z m < π := by
  rw [sqrt_one, one_mul] at h
  have h1 := dist_triangle x z y
  have h2 := dist_triangle z y x
  have h3 := dist_triangle z x y
  have h4 := dist_triangle z x m
  have h5 := dist_triangle z y m
  have h6 := dist_comm y x
  have h7 := dist_comm z y
  have h8 := dist_comm z x
  have h9 := dist_comm y m
  have h10 := dist_nonneg (x := x) (y := m)
  have h11 := dist_nonneg (x := m) (y := y)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

namespace IsIsometryBelowPi

variable (hf : IsIsometryBelowPi f)
include hf

private theorem injective {x y : A} (h : f x = f y) : x = y := by
  have := hf.dist_eq x y (.inr (by rw [h, dist_self]; exact pi_pos))
  rwa [h, dist_self, eq_comm, dist_eq_zero] at this

private theorem exists_segment_iff {x y : A} (h : dist x y < π) :
    (∃ γ : ℝ → B, IsGeodesicSegment γ (f x) (f y)) ↔ ∃ γ : ℝ → A, IsGeodesicSegment γ x y := by
  have hxy := hf.dist_eq x y (.inl h)
  have hlt {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      |s - t| * dist x y < π := by
    refine (mul_le_of_le_one_left dist_nonneg ?_).trans_lt h
    exact abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · rintro ⟨γ, hγ⟩
    have hex (t : ℝ) : ∃ a, t ∈ Icc (0 : ℝ) 1 → f a = γ t := by
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · obtain ⟨a, ha⟩ := hf.exists_eq x (γ t) (by
          rw [← hγ.source, hγ.dist_eq 0 h0 t ht, hxy]; exact hlt h0 ht)
        exact ⟨a, fun _ => ha⟩
      · exact ⟨x, fun h => (ht h).elim⟩
    choose δ hδ using hex
    refine ⟨δ, hf.injective ?_, hf.injective ?_, fun s hs t ht => ?_⟩
    · rw [hδ 0 h0, hγ.source]
    · rw [hδ 1 h1, hγ.target]
    · have h2 := hγ.dist_eq s hs t ht
      rw [← hδ s hs, ← hδ t ht, hxy] at h2
      rw [← h2]
      exact (hf.dist_eq _ _ (.inr (by rw [h2]; exact hlt hs ht))).symm
  · rintro ⟨γ, hγ⟩
    refine ⟨f ∘ γ, congrArg f hγ.source, congrArg f hγ.target, fun s hs t ht => ?_⟩
    have h2 := hγ.dist_eq s hs t ht
    rw [Function.comp_apply, Function.comp_apply, hxy, ← h2]
    exact hf.dist_eq _ _ (.inl (by rw [h2]; exact hlt hs ht))

/-- A comparison of the distances in triangles of perimeter less than `2π` holds in the image if and
only if it holds in the source. -/
private theorem triangles_iff {P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop} :
    (∀ x ∈ f '' V, ∀ y ∈ f '' V, ∀ z ∈ f '' V, ∀ m, dist x m + dist m y = dist x y →
      √1 * (dist x y + dist y z + dist z x) < 2 * π →
      P (dist z m) (dist z x) (dist z y) (dist x m) (dist m y)) ↔
    ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, ∀ m, dist x m + dist m y = dist x y →
      √1 * (dist x y + dist y z + dist z x) < 2 * π →
      P (dist z m) (dist z x) (dist z y) (dist x m) (dist m y) := by
  constructor
  · intro h x hx y hy z hz m hm hp
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dist_lt_pi_of_perimeter hm hp
    have := h _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) _ (mem_image_of_mem f hz) (f m)
    rw [dist_comm (f y), hf.dist_eq x m (.inl d4), hf.dist_eq m y (.inl d5),
      hf.dist_eq x y (.inl d1), hf.dist_eq z y (.inl d3), hf.dist_eq z x (.inl d2),
      hf.dist_eq z m (.inl d6)] at this
    exact this hm (by rwa [dist_comm y z] at hp)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ m hm hp
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dist_lt_pi_of_perimeter hm hp
    obtain ⟨m, rfl⟩ := hf.exists_eq x m d4
    rw [dist_comm (f y), hf.dist_eq x y (.inr d1), hf.dist_eq z y (.inr d3),
      hf.dist_eq z x (.inr d2), dist_comm z y] at hp
    rw [hf.dist_eq x m (.inr d4), hf.dist_eq m y (.inr d5), hf.dist_eq x y (.inr d1)] at hm
    rw [hf.dist_eq x m (.inr d4), hf.dist_eq m y (.inr d5), hf.dist_eq z y (.inr d3),
      hf.dist_eq z x (.inr d2), hf.dist_eq z m (.inr d6)]
    exact h x hx y hy z hz m hm hp

private theorem segments_iff :
    (∀ x ∈ f '' V, ∀ y ∈ f '' V, √1 * dist x y < π → ∃ γ : ℝ → B, IsGeodesicSegment γ x y) ↔
      ∀ x ∈ V, ∀ y ∈ V, √1 * dist x y < π → ∃ γ : ℝ → A, IsGeodesicSegment γ x y := by
  simp only [sqrt_one, one_mul]
  constructor
  · intro h x hx y hy hd
    refine (hf.exists_segment_iff hd).1 (h _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) ?_)
    rwa [hf.dist_eq x y (.inl hd)]
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hd
    have hd' : dist x y < π := by rwa [← hf.dist_eq x y (.inr hd)]
    exact (hf.exists_segment_iff hd').2 (h x hx y hy hd')

/-- **Curvature at most `1`, in the sense of triangles of perimeter less than `2π`, depends only on
the distances less than `π`.** -/
theorem isCATOn_image_iff : IsCATOn 1 (f '' V) ↔ IsCATOn 1 V := by
  have h1 := hf.segments_iff (V := V)
  have h2 := hf.triangles_iff (V := V) (P := fun d a b p q => d ≤ cevianDist 1 a b p q)
  exact ⟨fun h => ⟨fun hx hy => h1.1 (fun x hx y hy => h.1 hx hy) _ hx _ hy, fun hx hy hz hm hp =>
      h2.1 (fun x hx y hy z hz m => h.2 hx hy hz) _ hx _ hy _ hz _ hm hp⟩,
    fun h => ⟨fun hx hy => h1.2 (fun x hx y hy => h.1 hx hy) _ hx _ hy, fun hx hy hz hm hp =>
      h2.2 (fun x hx y hy z hz m => h.2 hx hy hz) _ hx _ hy _ hz _ hm hp⟩⟩

/-- **Curvature at least `1`, in the sense of triangles of perimeter less than `2π`, depends only on
the distances less than `π`.** -/
theorem isCBBOn_image_iff : IsCBBOn 1 (f '' V) ↔ IsCBBOn 1 V := by
  have h1 := hf.segments_iff (V := V)
  have h2 := hf.triangles_iff (V := V) (P := fun d a b p q => cevianDist 1 a b p q ≤ d)
  exact ⟨fun h => ⟨fun hx hy => h1.1 (fun x hx y hy => h.1 hx hy) _ hx _ hy, fun hx hy hz hm hp =>
      h2.1 (fun x hx y hy z hz m => h.2 hx hy hz) _ hx _ hy _ hz _ hm hp⟩,
    fun h => ⟨fun hx hy => h1.2 (fun x hx y hy => h.1 hx hy) _ hx _ hy, fun hx hy hz hm hp =>
      h2.2 (fun x hx y hy z hz m => h.2 hx hy hz) _ hx _ hy _ hz _ hm hp⟩⟩

private theorem isInducing : Topology.IsInducing f := by
  refine (Metric.isUniformInducing_iff.2 ⟨?_, fun δ hδ => ?_⟩).isInducing
  · refine Metric.uniformContinuous_iff.2 fun ε hε => ⟨min ε π, lt_min hε pi_pos, fun {a b} h => ?_⟩
    rw [hf.dist_eq _ _ (.inl (h.trans_le (min_le_right _ _)))]
    exact h.trans_le (min_le_left _ _)
  · refine ⟨min δ π, lt_min hδ pi_pos, fun {a b} h => ?_⟩
    rw [← hf.dist_eq _ _ (.inr (h.trans_le (min_le_right _ _)))]
    exact h.trans_le (min_le_left _ _)

private theorem image_mem_nhds {x : A} (hV : V ∈ 𝓝 x) : f '' V ∈ 𝓝 (f x) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hV
  refine Metric.mem_nhds_iff.2 ⟨min r π, lt_min hr pi_pos, fun b hb => ?_⟩
  rw [Metric.mem_ball, dist_comm] at hb
  obtain ⟨y, rfl⟩ := hf.exists_eq x b (hb.trans_le (min_le_right _ _))
  refine mem_image_of_mem f (h ?_)
  rw [Metric.mem_ball, dist_comm, ← hf.dist_eq x y (.inr (hb.trans_le (min_le_right _ _)))]
  exact hb.trans_le (min_le_left _ _)

/-- The upper bound near a point of the source and of the image. -/
theorem exists_isCATOn_iff (x : A) :
    (∃ U ∈ 𝓝 (f x), IsCATOn 1 U) ↔ ∃ V ∈ 𝓝 x, IsCATOn 1 V := by
  constructor
  · rintro ⟨U, hU, h⟩
    exact ⟨f ⁻¹' U, hf.isInducing.continuous.continuousAt hU,
      hf.isCATOn_image_iff.1 (h.mono (image_preimage_subset f U))⟩
  · rintro ⟨V, hV, h⟩
    exact ⟨f '' V, hf.image_mem_nhds hV, hf.isCATOn_image_iff.2 h⟩

/-- The lower bound near a point of the source and of the image. -/
theorem exists_isCBBOn_iff (x : A) :
    (∃ U ∈ 𝓝 (f x), IsCBBOn 1 U) ↔ ∃ V ∈ 𝓝 x, IsCBBOn 1 V := by
  constructor
  · rintro ⟨U, hU, h⟩
    exact ⟨f ⁻¹' U, hf.isInducing.continuous.continuousAt hU,
      hf.isCBBOn_image_iff.1 (h.mono (image_preimage_subset f U))⟩
  · rintro ⟨V, hV, h⟩
    exact ⟨f '' V, hf.image_mem_nhds hV, hf.isCBBOn_image_iff.2 h⟩

end IsIsometryBelowPi

end BelowPi

/-! ### The truncated metric -/

/-- The set `X` with the metric `min (d(x, y)) π`. -/
def AngleSpace (X : Type*) : Type _ := X

/-- The identity map from `X` to `AngleSpace X`. -/
def toAngleSpace {X : Type*} : X ≃ AngleSpace X := Equiv.refl X

section Truncated

variable {X : Type*} [EMetricSpace X]

noncomputable instance : MetricSpace (AngleSpace X) where
  dist x y := angDist (toAngleSpace.symm x) (toAngleSpace.symm y)
  dist_self x := angDist_self _
  dist_comm x y := angDist_comm _ _
  dist_triangle x y z := angDist_triangle _ _ _
  eq_of_dist_eq_zero {x y} h :=
    toAngleSpace.symm.injective (edist_eq_zero.1 (angDist_eq_zero_iff.1 h))

theorem dist_toAngleSpace (x y : X) : dist (toAngleSpace x) (toAngleSpace y) = angDist x y := rfl

instance [h : Nonempty X] : Nonempty (AngleSpace X) := h

theorem dist_angleSpace_le (x y : AngleSpace X) : dist x y ≤ π := angDist_le_pi _ _

theorem angDist_toAngleSpace (x y : X) :
    angDist (toAngleSpace x) (toAngleSpace y) = angDist x y := by
  rw [angDist_eq_dist (dist_angleSpace_le _ _), dist_toAngleSpace]

theorem lipschitzWith_toAngleSpace : LipschitzWith 1 (toAngleSpace : X → AngleSpace X) :=
  fun x y => by
    rw [edist_dist, dist_toAngleSpace, ENNReal.coe_one, one_mul]
    exact ofReal_angDist_le x y

/-- The identity map from `X` to `AngleSpace X` is a homeomorphism. -/
theorem isHomeomorph_toAngleSpace : IsHomeomorph (toAngleSpace : X → AngleSpace X) := by
  refine isHomeomorph_iff_exists_inverse.2 ⟨lipschitzWith_toAngleSpace.continuous,
    toAngleSpace.symm, toAngleSpace.symm_apply_apply, toAngleSpace.apply_symm_apply, ?_⟩
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, EMetric.tendsto_nhds]
  intro ε hε
  have h1 : 0 < min ε (ENNReal.ofReal π) := lt_min hε (ENNReal.ofReal_pos.2 pi_pos)
  have h2 : min ε (ENNReal.ofReal π) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  filter_upwards [Metric.ball_mem_nhds x (ENNReal.toReal_pos h1.ne' h2)] with y hy
  have h3 : angDist (toAngleSpace.symm y) (toAngleSpace.symm x) < _ := hy
  rw [angDist_lt_iff (ENNReal.toReal_le_of_le_ofReal pi_pos.le (min_le_right _ _)),
    ENNReal.ofReal_toReal h2] at h3
  exact h3.trans_le (min_le_left _ _)

/-- The cone over `X` is the cone over `AngleSpace X`. -/
noncomputable def angleSpaceConeEquiv (κ : ℝ) (X : Type*) [EMetricSpace X] :
    KCone κ X ≃ᵢ KCone κ (AngleSpace X) :=
  KCone.congr κ toAngleSpace angDist_toAngleSpace

theorem isIsometryBelowPi_finiteComponent (x : X) :
    IsIsometryBelowPi fun y : finiteComponent x => toAngleSpace (y : X) := by
  refine ⟨fun y z h => ?_, fun y b h => ?_⟩
  · have hne := edist_ne_top_of_mem_finiteComponent y.2 z.2
    rw [dist_toAngleSpace] at h ⊢
    rw [dist_finiteComponent] at h ⊢
    refine angDist_of_le ?_
    rcases h with h | h
    · rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal h.le
    · exact ((angDist_lt_iff le_rfl).1 h).le
  · have h1 : edist (y : X) (toAngleSpace.symm b) < ENNReal.ofReal π := (angDist_lt_iff le_rfl).1 h
    refine ⟨⟨toAngleSpace.symm b, ?_⟩, toAngleSpace.apply_symm_apply b⟩
    rw [finiteComponent_eq (mem_finiteComponent.1 y.2)]
    exact mem_finiteComponent.2 (h1.trans ENNReal.ofReal_lt_top).ne

/-! ### The bounds for the truncated space and for the components -/

private theorem ball_subset_range (x : X) : Metric.ball (toAngleSpace x) π ⊆
    (fun y : finiteComponent x => toAngleSpace (y : X)) '' univ := fun b hb => by
  rw [Metric.mem_ball, dist_comm] at hb
  obtain ⟨y, rfl⟩ := (isIsometryBelowPi_finiteComponent x).exists_eq
    ⟨x, self_mem_finiteComponent x⟩ b hb
  exact mem_image_of_mem _ (mem_univ y)

/-- **The truncated space is a CAT(1) space if and only if the components of `X` are.** -/
theorem isCATSpace_angleSpace_iff_finiteComponent :
    IsCATSpace 1 (AngleSpace X) ↔ ∀ x : X, IsCATSpace 1 (finiteComponent x) := by
  constructor
  · exact fun h x => ⟨(isIsometryBelowPi_finiteComponent x).isCATOn_image_iff.1
      (IsCATSpace.isCATOn _)⟩
  · intro h
    have key (x : X) : IsCATOn 1 (Metric.ball (toAngleSpace x) π) :=
      ((isIsometryBelowPi_finiteComponent x).isCATOn_image_iff.2 (h x).isCATOn_univ).mono
        (ball_subset_range x)
    refine ⟨⟨fun {x y} _ _ hd => ?_, fun {x y z m} _ _ _ hm hp => ?_⟩⟩
    · have hd' := hd
      rw [sqrt_one, one_mul] at hd'
      exact (key x).exists_isGeodesicSegment (Metric.mem_ball_self pi_pos)
        (Metric.mem_ball'.2 hd') hd
    · obtain ⟨d1, d2, -⟩ := dist_lt_pi_of_perimeter hm hp
      exact (key x).dist_le (Metric.mem_ball_self pi_pos) (Metric.mem_ball'.2 d1)
        (Metric.mem_ball.2 d2) hm hp

/-- **The truncated space is a CBB(1) space if and only if the components of `X` are.** -/
theorem isCBBSpace_angleSpace_iff_finiteComponent :
    IsCBBSpace 1 (AngleSpace X) ↔ ∀ x : X, IsCBBSpace 1 (finiteComponent x) := by
  constructor
  · exact fun h x => ⟨(isIsometryBelowPi_finiteComponent x).isCBBOn_image_iff.1
      (IsCBBSpace.isCBBOn _)⟩
  · intro h
    have key (x : X) : IsCBBOn 1 (Metric.ball (toAngleSpace x) π) :=
      ((isIsometryBelowPi_finiteComponent x).isCBBOn_image_iff.2 (h x).isCBBOn_univ).mono
        (ball_subset_range x)
    refine ⟨⟨fun {x y} _ _ hd => ?_, fun {x y z m} _ _ _ hm hp => ?_⟩⟩
    · have hd' := hd
      rw [sqrt_one, one_mul] at hd'
      exact (key x).exists_isGeodesicSegment (Metric.mem_ball_self pi_pos)
        (Metric.mem_ball'.2 hd') hd
    · obtain ⟨d1, d2, -⟩ := dist_lt_pi_of_perimeter hm hp
      exact (key x).le_dist (Metric.mem_ball_self pi_pos) (Metric.mem_ball'.2 d1)
        (Metric.mem_ball.2 d2) hm hp

/-- The bound `≤ 1` near a point of the truncated space and of its component of finiteness. -/
theorem exists_isCATOn_toAngleSpace_iff {x : X} (y : finiteComponent x) :
    (∃ U ∈ 𝓝 (toAngleSpace (y : X)), IsCATOn 1 U) ↔ ∃ V ∈ 𝓝 y, IsCATOn 1 V :=
  (isIsometryBelowPi_finiteComponent x).exists_isCATOn_iff y

/-- The bound `≥ 1` near a point of the truncated space and of its component of finiteness. -/
theorem exists_isCBBOn_toAngleSpace_iff {x : X} (y : finiteComponent x) :
    (∃ U ∈ 𝓝 (toAngleSpace (y : X)), IsCBBOn 1 U) ↔ ∃ V ∈ 𝓝 y, IsCBBOn 1 V :=
  (isIsometryBelowPi_finiteComponent x).exists_isCBBOn_iff y

/-- The local bound `≤ 1` for the truncated space and for the components of `X`. -/
theorem curvatureLE_angleSpace_iff_finiteComponent :
    CurvatureLE 1 (AngleSpace X) ↔ ∀ x : X, CurvatureLE 1 (finiteComponent x) :=
  ⟨fun h _ => ⟨fun y => (exists_isCATOn_toAngleSpace_iff y).1 (h.exists_isCATOn _)⟩,
    fun h => ⟨toAngleSpace.surjective.forall.2 fun x => (exists_isCATOn_toAngleSpace_iff
      (⟨x, self_mem_finiteComponent x⟩ : finiteComponent x)).2 ((h x).exists_isCATOn _)⟩⟩

/-- The local bound `≥ 1` for the truncated space and for the components of `X`. -/
theorem curvatureGE_angleSpace_iff_finiteComponent :
    CurvatureGE 1 (AngleSpace X) ↔ ∀ x : X, CurvatureGE 1 (finiteComponent x) :=
  ⟨fun h _ => ⟨fun y => (exists_isCBBOn_toAngleSpace_iff y).1 (h.exists_isCBBOn _)⟩,
    fun h => ⟨toAngleSpace.surjective.forall.2 fun x => (exists_isCBBOn_toAngleSpace_iff
      (⟨x, self_mem_finiteComponent x⟩ : finiteComponent x)).2 ((h x).exists_isCBBOn _)⟩⟩

end Truncated

/-! ### Metric spaces -/

section Metric

variable {X : Type*} [MetricSpace X]

theorem isIsometryBelowPi_toAngleSpace : IsIsometryBelowPi (toAngleSpace : X → AngleSpace X) := by
  refine ⟨fun x y h => ?_, fun _ b _ => ⟨toAngleSpace.symm b, toAngleSpace.apply_symm_apply b⟩⟩
  rw [dist_toAngleSpace, angDist_eq_min] at h ⊢
  rcases h with h | h
  · exact min_eq_left h.le
  · exact min_eq_left ((min_lt_iff.1 h).resolve_right (lt_irrefl π)).le

theorem isCATOn_toAngleSpace_image_iff {V : Set X} :
    IsCATOn 1 (toAngleSpace '' V) ↔ IsCATOn 1 V :=
  isIsometryBelowPi_toAngleSpace.isCATOn_image_iff

theorem isCBBOn_toAngleSpace_image_iff {V : Set X} :
    IsCBBOn 1 (toAngleSpace '' V) ↔ IsCBBOn 1 V :=
  isIsometryBelowPi_toAngleSpace.isCBBOn_image_iff

theorem isCATSpace_angleSpace_iff : IsCATSpace 1 (AngleSpace X) ↔ IsCATSpace 1 X := by
  have := isCATOn_toAngleSpace_image_iff (V := (univ : Set X))
  rw [image_univ, toAngleSpace.surjective.range_eq] at this
  exact ⟨fun h => ⟨this.1 h.1⟩, fun h => ⟨this.2 h.1⟩⟩

theorem isCBBSpace_angleSpace_iff : IsCBBSpace 1 (AngleSpace X) ↔ IsCBBSpace 1 X := by
  have := isCBBOn_toAngleSpace_image_iff (V := (univ : Set X))
  rw [image_univ, toAngleSpace.surjective.range_eq] at this
  exact ⟨fun h => ⟨this.1 h.1⟩, fun h => ⟨this.2 h.1⟩⟩

theorem curvatureLE_angleSpace_iff : CurvatureLE 1 (AngleSpace X) ↔ CurvatureLE 1 X :=
  ⟨fun h => ⟨fun x => (isIsometryBelowPi_toAngleSpace.exists_isCATOn_iff x).1
      (h.exists_isCATOn _)⟩,
    fun h => ⟨toAngleSpace.surjective.forall.2 fun x =>
      (isIsometryBelowPi_toAngleSpace.exists_isCATOn_iff x).2 (h.exists_isCATOn x)⟩⟩

theorem curvatureGE_angleSpace_iff : CurvatureGE 1 (AngleSpace X) ↔ CurvatureGE 1 X :=
  ⟨fun h => ⟨fun x => (isIsometryBelowPi_toAngleSpace.exists_isCBBOn_iff x).1
      (h.exists_isCBBOn _)⟩,
    fun h => ⟨toAngleSpace.surjective.forall.2 fun x =>
      (isIsometryBelowPi_toAngleSpace.exists_isCBBOn_iff x).2 (h.exists_isCBBOn x)⟩⟩

end Metric

end TopComb.ConeCurvature
