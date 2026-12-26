module

public import TopComb.MetricCoverings.LocalIsometries
public import TopComb.LengthSpaces.CurvatureBounds
public import TopComb.MetricGluing.Homogeneous

/-!
# Local properties and local isometries

Let `f : X → Y` be a local isometry.

* `IsLocalIsometry.curvatureLE`, `IsLocalIsometry.curvatureGE`: curvature bounds of `Y` are
  curvature bounds of `X`. If `f` is surjective, the converse holds
  (`IsLocalIsometry.curvatureLE_iff`, `IsLocalIsometry.curvatureGE_iff`).
* `IsLocalIsometry.isLocallyIsometricTo`: `X` is locally isometric to `Y`; if `Y` is flat, so is `X`
  (`IsLocalIsometry.isFlat`).
* `IsLocalIsometry.locallyCompactSpace`: if `Y` is locally compact, so is `X`.

In particular this applies to coverings with the lifted metric.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.4 and 4.6.
-/

@[expose] public section

open Set Filter TauCeti Metric TopComb.LengthStructures TopComb.LengthSpaces TopComb.MetricGluing
open scoped ENNReal NNReal Topology

namespace TopComb.MetricCoverings

/-! ### Curvature bounds -/

section Curvature

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} {κ r : ℝ} {x : X}

/-- Points between two points near the centre of a ball stay in the ball. -/
private theorem mem_ball_of_between {a b m : X} (ha : a ∈ ball x (r / 3)) (hb : b ∈ ball x (r / 3))
    (hm : dist a m + dist m b = dist a b) : m ∈ ball x r := by
  rw [Metric.mem_ball] at *
  have h1 := dist_triangle_right a b x
  have h2 := dist_triangle m a x
  have h3 := dist_nonneg (x := m) (y := b)
  rw [dist_comm m a] at h2
  linarith

/-- Shortest paths in the target of a partial isometry between balls come from the source. -/
private theorem exists_segment (h : ∀ a ∈ ball x r, ∀ b ∈ ball x r, dist (f a) (f b) = dist a b)
    (hs : SurjOn f (ball x r) (ball (f x) r)) {a b : X} (ha : a ∈ ball x (r / 3))
    (hb : b ∈ ball x (r / 3)) (hab : ∃ γ : ℝ → Y, IsGeodesicSegment γ (f a) (f b)) :
    ∃ γ : ℝ → X, IsGeodesicSegment γ a b := by
  have hr : 0 < r := by linarith [dist_nonneg.trans_lt ha]
  have hsub : ball x (r / 3) ⊆ ball x r := ball_subset_ball (by linarith)
  have hx := mem_ball_self (x := x) hr
  have hm {c : X} (hc : c ∈ ball x (r / 3)) : f c ∈ ball (f x) (r / 3) := by
    rw [Metric.mem_ball, h c (hsub hc) x hx]
    exact hc
  obtain ⟨γ, hγ⟩ := hab
  have hs' : ∀ y ∈ ball (f x) r, ∃ c ∈ ball x r, f c = y := hs
  have : Nonempty X := ⟨x⟩
  choose! g hg hfg using hs'
  have hγm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ ball (f x) r :=
    mem_ball_of_between (hm ha) (hm hb) (hγ.dist_add_dist ht)
  have hinv {c : X} (hc : c ∈ ball x (r / 3)) : g (f c) = c := by
    have h1 : f c ∈ ball (f x) r := ball_subset_ball (by linarith) (hm hc)
    rw [← dist_eq_zero, ← h _ (hg _ h1) c (hsub hc), hfg _ h1, dist_self]
  refine ⟨g ∘ γ, by simp [hγ.source, hinv ha], by simp [hγ.target, hinv hb], fun s hs t ht => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← h _ (hg _ (hγm hs)) _ (hg _ (hγm ht)),
    hfg _ (hγm hs), hfg _ (hγm ht), hγ.dist_eq s hs t ht, h a (hsub ha) b (hsub hb)]

/-- An upper curvature bound near `f x` gives one near `x`, if `f` maps a ball at `x` isometrically
onto the ball at `f x`. -/
private theorem exists_isCATOn_of_ball (hr : 0 < r)
    (h : ∀ a ∈ ball x r, ∀ b ∈ ball x r, dist (f a) (f b) = dist a b)
    (hs : SurjOn f (ball x r) (ball (f x) r)) (hY : ∃ V ∈ 𝓝 (f x), IsCATOn κ V) :
    ∃ U ∈ 𝓝 x, IsCATOn κ U := by
  obtain ⟨V, hV, hY⟩ := hY
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  have hsub {c : X} (hc : c ∈ ball x (min (r / 3) δ)) : c ∈ ball x (r / 3) :=
    ball_subset_ball (min_le_left _ _) hc
  have hsub' {c : X} (hc : c ∈ ball x (min (r / 3) δ)) : c ∈ ball x r :=
    ball_subset_ball (by linarith) (hsub hc)
  have hfV {c : X} (hc : c ∈ ball x (min (r / 3) δ)) : f c ∈ V := hδV <| by
    rw [Metric.mem_ball, h c (hsub' hc) x (mem_ball_self hr)]
    exact ball_subset_ball (min_le_right _ _) hc
  refine ⟨_, ball_mem_nhds x (lt_min (by linarith : 0 < r / 3) hδ), fun ha hb hab => ?_,
    fun {a b c m} ha hb hc hm hp => ?_⟩
  · refine exists_segment h hs (hsub ha) (hsub hb)
      (hY.exists_isGeodesicSegment (hfV ha) (hfV hb) ?_)
    rwa [h _ (hsub' ha) _ (hsub' hb)]
  · have hmr := mem_ball_of_between (hsub ha) (hsub hb) hm
    have := hY.dist_le (hfV ha) (hfV hb) (hfV hc) (m := f m)
    rw [h _ (hsub' ha) _ hmr, h _ hmr _ (hsub' hb), h _ (hsub' ha) _ (hsub' hb),
      h _ (hsub' hb) _ (hsub' hc), h _ (hsub' hc) _ (hsub' ha), h _ (hsub' hc) _ hmr,
      h _ (hsub' hc) _ (hsub' hb)] at this
    exact this hm hp

/-- A lower curvature bound near `f x` gives one near `x`, if `f` maps a ball at `x` isometrically
onto the ball at `f x`. -/
private theorem exists_isCBBOn_of_ball (hr : 0 < r)
    (h : ∀ a ∈ ball x r, ∀ b ∈ ball x r, dist (f a) (f b) = dist a b)
    (hs : SurjOn f (ball x r) (ball (f x) r)) (hY : ∃ V ∈ 𝓝 (f x), IsCBBOn κ V) :
    ∃ U ∈ 𝓝 x, IsCBBOn κ U := by
  obtain ⟨V, hV, hY⟩ := hY
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  have hsub {c : X} (hc : c ∈ ball x (min (r / 3) δ)) : c ∈ ball x (r / 3) :=
    ball_subset_ball (min_le_left _ _) hc
  have hsub' {c : X} (hc : c ∈ ball x (min (r / 3) δ)) : c ∈ ball x r :=
    ball_subset_ball (by linarith) (hsub hc)
  have hfV {c : X} (hc : c ∈ ball x (min (r / 3) δ)) : f c ∈ V := hδV <| by
    rw [Metric.mem_ball, h c (hsub' hc) x (mem_ball_self hr)]
    exact ball_subset_ball (min_le_right _ _) hc
  refine ⟨_, ball_mem_nhds x (lt_min (by linarith : 0 < r / 3) hδ), fun ha hb hab => ?_,
    fun {a b c m} ha hb hc hm hp => ?_⟩
  · refine exists_segment h hs (hsub ha) (hsub hb)
      (hY.exists_isGeodesicSegment (hfV ha) (hfV hb) ?_)
    rwa [h _ (hsub' ha) _ (hsub' hb)]
  · have hmr := mem_ball_of_between (hsub ha) (hsub hb) hm
    have := hY.le_dist (hfV ha) (hfV hb) (hfV hc) (m := f m)
    rw [h _ (hsub' ha) _ hmr, h _ hmr _ (hsub' hb), h _ (hsub' ha) _ (hsub' hb),
      h _ (hsub' hb) _ (hsub' hc), h _ (hsub' hc) _ (hsub' ha), h _ (hsub' hc) _ hmr,
      h _ (hsub' hc) _ (hsub' hb)] at this
    exact this hm hp

/-- Near `f x`, a local isometry has a local inverse, which is an isometry between balls. -/
private theorem exists_inverse_ball (hf : IsLocalIsometry f) (x : X) :
    ∃ (g : Y → X) (r : ℝ), 0 < r ∧ g (f x) = x ∧
      (∀ a ∈ ball (f x) r, ∀ b ∈ ball (f x) r, dist (g a) (g b) = dist a b) ∧
      SurjOn g (ball (f x) r) (ball (g (f x)) r) := by
  obtain ⟨r, hr, h, hs⟩ := isMetricLocalIsometry_iff.2 hf x
  have : Nonempty X := ⟨x⟩
  have hx := mem_ball_self (x := x) hr
  choose! g hg hfg using hs
  have hinv {c : X} (hc : c ∈ ball x r) : f c ∈ ball (f x) r ∧ g (f c) = c := by
    have h1 : f c ∈ ball (f x) r := by
      rw [Metric.mem_ball, h c hc x hx]
      exact hc
    exact ⟨h1, by rw [← dist_eq_zero, ← h _ (hg _ h1) c hc, hfg _ h1, dist_self]⟩
  refine ⟨g, r, hr, (hinv hx).2, fun a ha b hb => ?_, fun c hc => ?_⟩
  · rw [← h _ (hg a ha) _ (hg b hb), hfg a ha, hfg b hb]
  · rw [(hinv hx).2] at hc
    exact ⟨f c, hinv hc⟩

namespace IsLocalIsometry

/-- **Upper curvature bounds lift**: if `Y` has curvature at most `κ` and `f : X → Y` is a local
isometry, then `X` has curvature at most `κ`. -/
theorem curvatureLE (hf : IsLocalIsometry f) (κ : ℝ) [CurvatureLE κ Y] : CurvatureLE κ X :=
  ⟨fun x => by
    obtain ⟨r, hr, h, hs⟩ := isMetricLocalIsometry_iff.2 hf x
    exact exists_isCATOn_of_ball hr h hs (CurvatureLE.exists_isCATOn (f x))⟩

/-- **Lower curvature bounds lift**: if `Y` has curvature at least `κ` and `f : X → Y` is a local
isometry, then `X` has curvature at least `κ`. -/
theorem curvatureGE (hf : IsLocalIsometry f) (κ : ℝ) [CurvatureGE κ Y] : CurvatureGE κ X :=
  ⟨fun x => by
    obtain ⟨r, hr, h, hs⟩ := isMetricLocalIsometry_iff.2 hf x
    exact exists_isCBBOn_of_ball hr h hs (CurvatureGE.exists_isCBBOn (f x))⟩

/-- For a surjective local isometry the upper curvature bounds of source and target agree. -/
theorem curvatureLE_iff (hf : IsLocalIsometry f) (hs : Function.Surjective f) (κ : ℝ) :
    CurvatureLE κ X ↔ CurvatureLE κ Y := by
  refine ⟨fun _ => ⟨fun y => ?_⟩, fun _ => hf.curvatureLE κ⟩
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨g, r, hr, hgx, h1, h2⟩ := exists_inverse_ball hf x
  exact exists_isCATOn_of_ball hr h1 h2 (by rw [hgx]; exact CurvatureLE.exists_isCATOn x)

/-- For a surjective local isometry the lower curvature bounds of source and target agree. -/
theorem curvatureGE_iff (hf : IsLocalIsometry f) (hs : Function.Surjective f) (κ : ℝ) :
    CurvatureGE κ X ↔ CurvatureGE κ Y := by
  refine ⟨fun _ => ⟨fun y => ?_⟩, fun _ => hf.curvatureGE κ⟩
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨g, r, hr, hgx, h1, h2⟩ := exists_inverse_ball hf x
  exact exists_isCBBOn_of_ball hr h1 h2 (by rw [hgx]; exact CurvatureGE.exists_isCBBOn x)

end IsLocalIsometry

end Curvature

/-! ### Local isometry of spaces, local compactness -/

section Extended

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] {f : X → Y}

/-- If there is a local isometry `X → Y`, then `X` is locally isometric to `Y`. -/
theorem IsLocalIsometry.isLocallyIsometricTo (hf : IsLocalIsometry f) :
    IsLocallyIsometricTo X Y := fun x => by
  obtain ⟨U, hU, ho, h⟩ := hf x
  have h1 : Isometry (U.domRestrict f) := fun a b => h a a.2 b b.2
  exact ⟨U, hU, _, by rwa [Set.range_domRestrict], ⟨h1.isometryEquivOnRange⟩⟩

/-- If the target of a local isometry is locally isometric to `Z`, then so is the source. -/
theorem IsLocalIsometry.trans_isLocallyIsometricTo {Z : Type*} [PseudoEMetricSpace Z]
    (hf : IsLocalIsometry f) (h : IsLocallyIsometricTo Y Z) :
    IsLocallyIsometricTo X Z := fun x => by
  obtain ⟨U, hU, ho, h1⟩ := hf x
  obtain ⟨V, hV, W, hW, ⟨i⟩⟩ := h (f x)
  let j : (U ∩ f ⁻¹' interior V : Set X) → Z := fun a => i ⟨f a, interior_subset a.2.2⟩
  have hj : Isometry j := fun a b => (i.edist_eq _ _).trans (h1 a a.2.1 b b.2.1)
  refine ⟨_, inter_mem hU (hf.continuous.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hV)),
    range j, ?_, ⟨hj.isometryEquivOnRange⟩⟩
  have h2 : range j = (↑) '' (i '' ((↑) ⁻¹' (f '' U ∩ interior V))) := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨⟨f a, interior_subset a.2.2⟩, ⟨mem_image_of_mem f a.2.1, a.2.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨_, _⟩, ⟨⟨a, ha, rfl⟩, hb⟩, rfl⟩, rfl⟩
      exact ⟨⟨a, ha, hb⟩, rfl⟩
  rw [h2]
  exact hW.isOpenMap_subtype_val _ (i.toHomeomorph.isOpenMap _
    ((ho.inter isOpen_interior).preimage continuous_subtype_val))

/-- If the target of a local isometry is flat, then the source is flat. -/
theorem IsLocalIsometry.isFlat (hf : IsLocalIsometry f) (h : IsFlat Y) : IsFlat X :=
  h.imp fun _ => hf.trans_isLocallyIsometricTo

/-- If the target of a local isometry is locally compact, then so is the source. -/
theorem IsLocalIsometry.locallyCompactSpace [LocallyCompactSpace Y] (hf : IsLocalIsometry f) :
    LocallyCompactSpace X := by
  have (x : X) : ∃ K, IsCompact K ∧ K ∈ 𝓝 x := by
    obtain ⟨φ, hx, rfl⟩ := hf.isLocalHomeomorph x
    obtain ⟨K, hK, hKφ, hKc⟩ := local_compact_nhds (φ.open_target.mem_nhds (φ.map_source hx))
    refine ⟨φ.symm '' K, hKc.image_of_continuousOn (φ.symm.continuousOn.mono hKφ), ?_⟩
    have h1 := φ.symm.image_mem_nhds (φ.map_source hx) hK
    rwa [φ.left_inv hx] at h1
  have : WeaklyLocallyCompactSpace X := ⟨this⟩
  infer_instance

end Extended

end TopComb.MetricCoverings
