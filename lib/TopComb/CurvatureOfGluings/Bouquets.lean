module

public import TopComb.CurvatureOfGluings.Families
public import TopComb.LengthSpaces.UpperBounds
public import TopComb.LengthSpaces.ConvexRegions
public import TopComb.ModelSpaces.Subspaces

/-!
# Metric bouquets

The metric bouquet of a family of spaces `X i` with base points `a i` is obtained by gluing all base
points to one point (`MetricBouquet a`). The spaces embed isometrically, and the distance of points
of different spaces is the sum of the distances from the base points.

* `isCATSpace_metricBouquet`: a bouquet of CAT(κ) spaces is a CAT(κ) space.
* `curvatureLE_metricBouquet`: a bouquet of spaces of curvature at most `κ` has curvature at most
  `κ`, provided that the comparison holds in balls of the same radius around all base points. For
  finite families this condition holds (`curvatureLE_metricBouquet_of_finite`), for infinite
  families it cannot be omitted: see `not_curvatureLE_metricBouquet_addCircle`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 4.2.2.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.MetricGluing TopComb.MetricCoverings
open scoped ENNReal Topology

namespace TopComb.CurvatureOfGluings

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] {κ : ℝ}

/-- The **metric bouquet** of the spaces `X i` with the base points `a i`: the metric quotient of
the disjoint union by the identification of all base points (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Definition 4.2.7). -/
def MetricBouquet (a : ∀ i, X i) : Type _ := MetricQuotient (wedgeRel a)

namespace MetricBouquet

variable {a : ∀ i, X i}

noncomputable instance : MetricSpace (MetricBouquet a) :=
  commonMetricSpace (Z := Unit) fun i _ => a i

instance [∀ i, IsLengthSpace (X i)] : IsLengthSpace (MetricBouquet a) :=
  inferInstanceAs (IsLengthSpace (MetricQuotient (wedgeRel a)))

/-- The point `x` of the space `X i` in the bouquet. -/
noncomputable def mk (a : ∀ i, X i) (i : ι) (x : X i) : MetricBouquet a :=
  MetricQuotient.mk (wedgeRel a) (.mk i x)

theorem exists_mk (p : MetricBouquet a) : ∃ i x, mk a i x = p := by
  obtain ⟨⟨i, x⟩, rfl⟩ := MetricQuotient.mk_surjective p
  exact ⟨i, x, rfl⟩

/-- **The spaces of a bouquet embed isometrically.** -/
theorem isometry_mk (a : ∀ i, X i) (i : ι) : Isometry (mk a i) := fun x y =>
  (MetricQuotient.edist_mk _ _).trans (gluingEDist_wedgeRel_same a x y)

theorem dist_mk (i : ι) (x y : X i) : dist (mk a i x) (mk a i y) = dist x y :=
  (isometry_mk a i).dist_eq x y

/-- The distance of points of different spaces. -/
theorem dist_mk_of_ne {i j : ι} (h : i ≠ j) (x : X i) (y : X j) :
    dist (mk a i x) (mk a j y) = dist x (a i) + dist (a j) y := by
  have h1 : edist (mk a i x) (mk a j y) = edist x (a i) + edist (a j) y :=
    (MetricQuotient.edist_mk _ _).trans (gluingEDist_wedgeRel_of_ne a h x y)
  rw [dist_edist, h1, ENNReal.toReal_add (edist_ne_top _ _) (edist_ne_top _ _), ← dist_edist,
    ← dist_edist]

/-- The base points are identified. -/
theorem mk_base (i j : ι) : mk a i (a i) = mk a j (a j) :=
  MetricQuotient.mk_eq_of_rel (wedgeRel_mk a i j)

theorem dist_base (i j : ι) (y : X j) : dist (mk a i (a i)) (mk a j y) = dist (a j) y := by
  rw [mk_base i j, dist_mk]

/-- The bouquet maps to each of its spaces: the other spaces are collapsed to the base point. This
does not increase distances. -/
theorem exists_retraction (a : ∀ i, X i) (i : ι) : ∃ f : MetricBouquet a → X i, LipschitzWith 1 f ∧
    (∀ x, f (mk a i x) = x) ∧ ∀ j x, j ≠ i → f (mk a j x) = a i := by
  classical
  have h (p : MetricBouquet a) : ∃ y : X i, (∀ x, mk a i x = p → y = x) ∧
      ∀ j x, j ≠ i → mk a j x = p → y = a i := by
    by_cases hp : ∃ x, mk a i x = p
    · obtain ⟨x, rfl⟩ := hp
      refine ⟨x, fun x' h => ((isometry_mk a i).injective h).symm, fun j y hj h => ?_⟩
      have := dist_mk_of_ne (a := a) hj y x
      rw [h, dist_self] at this
      exact (dist_eq_zero.1 (le_antisymm
        (by linarith [dist_nonneg (x := y) (y := a j)]) dist_nonneg)).symm
    · exact ⟨a i, fun x h => absurd ⟨x, h⟩ hp, fun _ _ _ _ => rfl⟩
  choose f hf hf' using h
  refine ⟨f, LipschitzWith.of_dist_le_mul fun p q => ?_, fun x => hf _ x rfl,
    fun j x hj => hf' _ j x hj rfl⟩
  rw [NNReal.coe_one, one_mul]
  obtain ⟨j, x, rfl⟩ := exists_mk p
  obtain ⟨k, y, rfl⟩ := exists_mk q
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst hj; subst hk
    rw [hf _ x rfl, hf _ y rfl, dist_mk]
  · subst hj
    rw [hf _ x rfl, hf' _ k y hk rfl, dist_mk_of_ne (Ne.symm hk)]
    exact le_add_of_nonneg_right dist_nonneg
  · subst hk
    rw [hf _ y rfl, hf' _ j x hj rfl, dist_mk_of_ne hj]
    exact le_add_of_nonneg_left dist_nonneg
  · rw [hf' _ j x hj rfl, hf' _ k y hk rfl, dist_self]
    exact dist_nonneg

/-- Near a point different from the base point the space `X i` is not changed. -/
theorem isLocalIsometryAt_mk (i : ι) {x : X i} (hx : x ≠ a i) : IsLocalIsometryAt (mk a i) x := by
  refine isLocalIsometryAt_iff_exists_eball.2 ⟨edist x (a i), edist_pos.2 hx,
    fun y _ z _ => (isometry_mk a i).edist_eq y z, subset_antisymm ?_ fun p hp => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rwa [mem_eball, (isometry_mk a i).edist_eq]
  · obtain ⟨j, y, rfl⟩ := exists_mk p
    by_cases hj : j = i
    · subst hj
      exact ⟨y, by rwa [mem_eball, (isometry_mk a j).edist_eq] at hp, rfl⟩
    · rw [mem_eball, edist_comm, edist_dist, edist_dist, dist_mk_of_ne (Ne.symm hj)] at hp
      replace hp := (ENNReal.ofReal_lt_ofReal_iff (dist_pos.2 hx)).1 hp
      exact absurd hp (not_lt.2 (le_add_of_nonneg_right dist_nonneg))

end MetricBouquet

/-! ### Bounds in the large -/

open MetricBouquet

/-- **A bouquet of CAT(κ) spaces is a CAT(κ) space**, for any set of indices. -/
instance isCATSpace_metricBouquet [∀ i, IsCATSpace κ (X i)] (a : ∀ i, X i) :
    IsCATSpace κ (MetricBouquet a) :=
  isCATSpace_metricQuotient_commonRel (Z := Unit) (Φ := fun i _ => a i)
    (fun _ => isometry_subsingleton)
    fun _ => isConvexBelow_of_subsingleton κ (subsingleton_range _)

/-! ### Curvature bounds -/

/-- A geodesic segment that stays in a subset is a geodesic segment of the subset. -/
theorem exists_isGeodesicSegment_subtype {Y : Type*} [MetricSpace Y] {A : Set Y} {x y : A}
    {γ : ℝ → Y} (hγ : IsGeodesicSegment γ x y) (hA : MapsTo γ (Icc 0 1) A) :
    ∃ γ' : ℝ → A, IsGeodesicSegment γ' x y := by
  classical
  have e {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ((if h : γ t ∈ A then ⟨γ t, h⟩ else x : A) : Y) = γ t := by rw [dite_eq_left (hA ht)]
  refine ⟨fun t => if h : γ t ∈ A then ⟨γ t, h⟩ else x, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · rw [e (by simp), hγ.source]
  · rw [e (by simp), hγ.target]
  · intro s hs t ht
    rw [Subtype.dist_eq, e hs, e ht, hγ.dist_eq s hs t ht, Subtype.dist_eq]

/-- If a neighbourhood of `p` is a CAT(κ) space, then the comparison holds near `p`. -/
theorem exists_isCATOn_of_mem_nhds {Y : Type*} [MetricSpace Y] {A : Set Y} {p : Y} (hA : A ∈ 𝓝 p)
    [IsCATSpace κ A] : ∃ U ∈ 𝓝 p, IsCATOn κ U := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hA
  have hs : ball p (r / 3) ⊆ A := (ball_subset_ball (by linarith)).trans h
  refine ⟨ball p (r / 3), ball_mem_nhds p (by positivity), fun {x y} hx hy hd => ?_,
    fun {x y z m} hx hy hz hm hp => ?_⟩
  · obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := κ) (univ : Set A)).exists_isGeodesicSegment
      (x := ⟨x, hs hx⟩) (y := ⟨y, hs hy⟩) (mem_univ _) (mem_univ _) hd
    exact ⟨_, hγ.comp_isometry isometry_subtype_coe⟩
  · have hmA : m ∈ A := h (by
      rw [mem_ball] at hx hy ⊢
      have h1 := dist_triangle_right x y p
      have h2 := dist_triangle_left m p x
      linarith [dist_nonneg (x := m) (y := y)])
    exact (IsCATSpace.isCATOn (κ := κ) (univ : Set A)).dist_le (x := ⟨x, hs hx⟩) (y := ⟨y, hs hy⟩)
      (z := ⟨z, hs hz⟩) (m := ⟨m, hmA⟩) (mem_univ _) (mem_univ _) (mem_univ _) hm hp

/-- A small closed ball is a CAT(κ) space if the comparison holds in a larger ball. -/
theorem isCATSpace_closedBall {Y : Type*} [MetricSpace Y] {p : Y} {r s : ℝ}
    (h : IsCATOn κ (ball p r)) (hs : 0 ≤ s) (hsr : s < r) (hs' : √κ * s < π / 2) :
    IsCATSpace κ ↥(closedBall p s) := by
  have hsub : closedBall p s ⊆ ball p r := closedBall_subset_ball hsr
  have hp : p ∈ ball p r := mem_ball_self (hs.trans_lt hsr)
  refine ⟨⟨fun {x y} _ _ hd => ?_, fun {x y z m} _ _ _ hm hq => ?_⟩⟩
  · obtain ⟨γ, hγ⟩ := h.exists_isGeodesicSegment (hsub x.2) (hsub y.2) hd
    have h1 : dist p x ≤ s := by rw [dist_comm]; exact x.2
    have h2 : dist p y ≤ s := by rw [dist_comm]; exact y.2
    have hm : MapsTo γ (Icc 0 1) (closedBall p s) := fun t ht => by
      rw [mem_closedBall, dist_comm]
      refine h.dist_le_of_between (hsub x.2) (hsub y.2) hp (hγ.dist_add_dist ht) h1 h2 hs'.le ?_
      have h3 : dist (x : Y) y + dist (y : Y) p + dist p x ≤ 4 * s := by
        linarith [dist_triangle_left (x : Y) y p, dist_comm (y : Y) p]
      have := mul_le_mul_of_nonneg_left h3 (sqrt_nonneg κ)
      linarith
    exact exists_isGeodesicSegment_subtype hγ hm
  · exact h.dist_le (hsub x.2) (hsub y.2) (hsub z.2) hm hq

/-- At the base point. -/
private theorem exists_isCATOn_base {a : ∀ i, X i} {r : ℝ} (hr : 0 < r)
    (h : ∀ i, IsCATOn κ (ball (a i) r)) (i₀ : ι) :
    ∃ U ∈ 𝓝 (mk a i₀ (a i₀)), IsCATOn κ U := by
  obtain ⟨s, hs, hsr, hs'⟩ : ∃ s, 0 < s ∧ s < r ∧ √κ * s < π / 2 := by
    have h1 := sqrt_nonneg κ
    refine ⟨min (r / 2) (π / 4 / (√κ + 1)), by positivity,
      (min_le_left _ _).trans_lt (half_lt_self hr), ?_⟩
    calc √κ * min (r / 2) (π / 4 / (√κ + 1)) ≤ (√κ + 1) * (π / 4 / (√κ + 1)) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = π / 4 := by field_simp
      _ < π / 2 := by linarith [pi_pos]
  have (i : ι) : IsCATSpace κ ↥(closedBall (a i) s) := isCATSpace_closedBall (h i) hs.le hsr hs'
  let o : MetricBouquet a := mk a i₀ (a i₀)
  let W (i : ι) : Set (MetricBouquet a) := mk a i '' closedBall (a i) s
  have ho (i : ι) : mk a i (a i) = o := mk_base i i₀
  have : ∀ i, IsCATSpace κ (W i) := fun i => by
    have := (isCATSpace_closedBall (h i) hs.le hsr hs').of_isometryEquiv
      ((isometry_mk a i).comp isometry_subtype_coe).isometryEquivOnRange
    rwa [range_comp, Subtype.range_coe] at this
  have hoW (i : ι) : o ∈ W i := ⟨a i, mem_closedBall_self hs.le, ho i⟩
  have hU : closedBall o s ⊆ ⋃ i, W i := fun p hp => by
    obtain ⟨j, x, rfl⟩ := exists_mk p
    rw [mem_closedBall, dist_comm, dist_base, dist_comm] at hp
    exact mem_iUnion.2 ⟨j, x, hp, rfl⟩
  have hW : Pairwise fun i j => W i ∩ W j ⊆ {o} := by
    rintro i j hij _ ⟨⟨x, -, rfl⟩, y, -, hy⟩
    have h1 := dist_mk_of_ne (a := a) hij x y
    rw [hy, dist_self] at h1
    rw [mem_singleton_iff, ← ho i, dist_eq_zero.1 (le_antisymm
      (by linarith [dist_nonneg (x := a j) (y := y)]) dist_nonneg : dist x (a i) = 0)]
  have hclosed (i : ι) : IsClosed (W i) := by
    have hf := isometry_mk a i
    refine isClosed_of_closure_subset fun p hp => ?_
    obtain ⟨j, y, rfl⟩ := exists_mk p
    by_cases hij : i = j
    · subst hij
      rw [← mem_preimage, ← hf.isUniformInducing.isInducing.closure_eq_preimage_closure_image,
        isClosed_closedBall.closure_eq] at hp
      exact mem_image_of_mem _ hp
    · have h0 : dist (a j) y = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε => by
        obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hp ε hε
        rw [dist_comm, dist_mk_of_ne hij] at hx
        linarith [dist_nonneg (x := x) (y := a i)]) dist_nonneg
      rw [← dist_eq_zero.1 h0, ho j]
      exact hoW i
  have := isCATSpace_iUnion (κ := κ) (fun i => singleton_subset_iff.2 (hoW i)) hW hclosed
    isCompact_singleton.isComplete (isConvexBelow_of_subsingleton κ subsingleton_singleton) (by
      rintro i j hij _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ ε hε
      refine ⟨o, rfl, ?_⟩
      rw [dist_mk_of_ne hij, ← ho i, dist_mk, ho i, ← ho j, dist_mk]
      linarith)
  exact exists_isCATOn_of_mem_nhds (Filter.mem_of_superset (closedBall_mem_nhds o hs) hU)

/-- **Bouquets and upper curvature bounds.** A bouquet of spaces of curvature at most `κ` has
curvature at most `κ` if there is a number `r > 0` such that the comparison holds in the balls of
radius `r` around all base points. The set of indices may be infinite. -/
theorem curvatureLE_metricBouquet [∀ i, CurvatureLE κ (X i)] {a : ∀ i, X i}
    (h : ∃ r > 0, ∀ i, IsCATOn κ (ball (a i) r)) : CurvatureLE κ (MetricBouquet a) := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨fun p => ?_⟩
  obtain ⟨i, x, rfl⟩ := exists_mk p
  by_cases hx : x = a i
  · rw [hx]
    exact exists_isCATOn_base hr h i
  · exact (ModelSpaces.exists_isCATOn_iff_of_isLocalIsometryAt (isLocalIsometryAt_mk i hx)).1
      (CurvatureLE.exists_isCATOn x)

/-- A bouquet of finitely many spaces of curvature at most `κ` has curvature at most `κ`. -/
instance curvatureLE_metricBouquet_of_finite [Finite ι] [∀ i, CurvatureLE κ (X i)] (a : ∀ i, X i) :
    CurvatureLE κ (MetricBouquet a) := by
  choose r hr h using fun i => CurvatureLE.exists_ball (κ := κ) (a i)
  cases isEmpty_or_nonempty ι
  · exact curvatureLE_metricBouquet ⟨1, one_pos, fun i => isEmptyElim i⟩
  · refine curvatureLE_metricBouquet ⟨⨅ i, r i, ?_, fun i => (h i).mono (ball_subset_ball
      (ciInf_le (finite_range r).bddBelow i))⟩
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := r)
    exact hi ▸ hr i

/-- An isometric copy of a circle of length `ℓ` is not contained in a set in which the comparison
with a plane of curvature `κ` holds, provided that `√κ * ℓ < 2π`. -/
theorem not_isCATOn_of_isometry_addCircle {Y : Type*} [MetricSpace Y] {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hκ : √κ * ℓ < 2 * π) {f : AddCircle ℓ → Y} (hf : Isometry f) {U : Set Y} (hU : range f ⊆ U) :
    ¬ IsCATOn κ U := by
  intro h
  have hd (s t : ℝ) (hst : |s - t| ≤ ℓ / 2) : dist (f (s : AddCircle ℓ)) (f t) = |s - t| := by
    rw [hf.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff ℓ hℓ.ne').2 (by rwa [abs_of_pos hℓ])
  have h1 : dist (f ((0 : ℝ) : AddCircle ℓ)) (f ((ℓ / 2 : ℝ) : AddCircle ℓ)) = ℓ / 2 := by
    have : |0 - ℓ / 2| = ℓ / 2 := by rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    rw [hd _ _ this.le, this]
  have h2 : dist (f ((0 : ℝ) : AddCircle ℓ)) (f ((ℓ / 4 : ℝ) : AddCircle ℓ)) = ℓ / 4 := by
    have : |0 - ℓ / 4| = ℓ / 4 := by rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    rw [hd _ _ (by linarith), this]
  have h3 : dist (f ((ℓ / 4 : ℝ) : AddCircle ℓ)) (f ((ℓ / 2 : ℝ) : AddCircle ℓ)) = ℓ / 4 := by
    have : |ℓ / 4 - ℓ / 2| = ℓ / 4 := by
      rw [show ℓ / 4 - ℓ / 2 = -(ℓ / 4) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [hd _ _ (by linarith), this]
  have h4 : dist (f ((0 : ℝ) : AddCircle ℓ)) (f ((-(ℓ / 4) : ℝ) : AddCircle ℓ)) = ℓ / 4 := by
    have : |0 - -(ℓ / 4)| = ℓ / 4 := by rw [zero_sub, neg_neg, abs_of_pos (by positivity)]
    rw [hd _ _ (by linarith), this]
  have h5 : dist (f ((-(ℓ / 4) : ℝ) : AddCircle ℓ)) (f ((ℓ / 2 : ℝ) : AddCircle ℓ)) = ℓ / 4 := by
    have h6 : ((ℓ / 2 : ℝ) : AddCircle ℓ) = ((-(ℓ / 2) : ℝ) : AddCircle ℓ) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, sub_neg_eq_add, add_halves, AddCircle.coe_period]
    have : |-(ℓ / 4) - -(ℓ / 2)| = ℓ / 4 := by
      rw [show -(ℓ / 4) - -(ℓ / 2) = ℓ / 4 by ring, abs_of_pos (by positivity)]
    rw [h6, hd _ _ (by linarith), this]
  have h7 : dist (f ((ℓ / 4 : ℝ) : AddCircle ℓ)) (f ((-(ℓ / 4) : ℝ) : AddCircle ℓ)) = ℓ / 2 := by
    have : |ℓ / 4 - -(ℓ / 4)| = ℓ / 2 := by
      rw [show ℓ / 4 - -(ℓ / 4) = ℓ / 2 by ring, abs_of_pos (by positivity)]
    rw [hd _ _ this.le, this]
  have := h.dist_eq_zero_of_between (hU ⟨_, rfl⟩) (hU ⟨_, rfl⟩) (hU ⟨_, rfl⟩)
    (m := f ((-(ℓ / 4) : ℝ) : AddCircle ℓ)) (m' := f ((ℓ / 4 : ℝ) : AddCircle ℓ))
    (by rw [h1]; linarith) (by rw [h1, h4, h5]; ring) (by rw [h1, h2, h3]; ring) (by rw [h2, h4])
  rw [h7] at this
  linarith

/-- **The common radius cannot be omitted**: a bouquet of circles that contains circles of
arbitrarily small length has no upper curvature bound, although each of the circles is locally
isometric to a line. -/
theorem not_curvatureLE_metricBouquet_addCircle {ℓ : ι → ℝ} (hℓ : ∀ i, 0 < ℓ i)
    (hℓ' : ∀ ε > 0, ∃ i, ℓ i < ε) (κ : ℝ) (a : ∀ i, AddCircle (ℓ i)) :
    ¬ CurvatureLE κ (MetricBouquet a) := by
  intro h
  obtain ⟨i₀, -⟩ := hℓ' 1 one_pos
  obtain ⟨r, hr, h⟩ := h.exists_ball (mk a i₀ (a i₀))
  obtain ⟨n, hn⟩ := hℓ' _ (lt_min hr (show 0 < 2 * π / (√κ + 1) by positivity))
  refine not_isCATOn_of_isometry_addCircle (κ := κ) (hℓ n) ?_ (isometry_mk a n) ?_ h
  · have h1 := (lt_div_iff₀ (by positivity)).1 (hn.trans_le (min_le_right _ _))
    linarith [hℓ n]
  · rintro _ ⟨x, rfl⟩
    rw [mem_ball, dist_comm, dist_base, dist_eq_norm]
    refine (AddCircle.norm_le_half_period _ (hℓ n).ne').trans_lt ?_
    rw [abs_of_pos (hℓ n)]
    linarith [hn.trans_le (min_le_left _ _), hℓ n]

end TopComb.CurvatureOfGluings
