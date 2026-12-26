module

public import TopComb.CurvatureOfGluings.UnionsAtPoint
public import TopComb.ConeCurvature.CircularCones
public import TopComb.ConeCurvature.CirclesAndSegments
public import TopComb.MetricGluing.ConeAndParaboloid
public import TopComb.Globalization.OneDimensional
import TopComb.Globalization.Overview
public import TopComb.ModelSpaces.Subspaces

/-!
# Planes, lines and cones with one common point

* `not_curvatureGE_metricBouquet`: a bouquet in which a shortest path branches at the base point
  does not have curvature at least `κ` for any `κ`.
* `isCATSpace_of_iUnion_convex`: a finite union of closed convex subsets of an inner product space
  with only the point `o` in common is a CAT(0) space for its induced length metric. An example is
  the union of a plane and a line, or of several planes.
* `not_curvatureLE_doubleCone`, `not_curvatureGE_doubleCone`: the cone `x² + y² = z²` in `ℝ³` with
  its induced length metric is neither nonpositively nor nonnegatively curved, although it is
  homeomorphic to the bouquet of two planes (`nonempty_homeomorph_doubleCone`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 4.2.2.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
  TopComb.MetricGluing TopComb.ConeCurvature TopComb.ModelSpaces
open scoped ENNReal Topology Pointwise

namespace TopComb.CurvatureOfGluings

/-! ### Isometric embeddings of geodesic spaces -/

section Isometry

variable {X Y : Type*} [MetricSpace X] [IsGeodesicSpace X] [MetricSpace Y] {f : X → Y} {κ : ℝ}

/-- A geodesic space that embeds isometrically into a space of curvature at most `κ` has curvature
at most `κ`. -/
theorem curvatureLE_of_isometry (hf : Isometry f) [CurvatureLE κ Y] : CurvatureLE κ X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, h⟩ := CurvatureLE.exists_isCATOn (κ := κ) (f x)
  refine ⟨f ⁻¹' U, hf.continuous.continuousAt.preimage_mem_nhds hU,
    fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y, fun hx hy hz hm hp => ?_⟩
  simp only [← hf.dist_eq] at hm hp ⊢
  exact h.dist_le hx hy hz hm hp

/-- A geodesic space that embeds isometrically into a space of curvature at least `κ` has curvature
at least `κ`. -/
theorem curvatureGE_of_isometry (hf : Isometry f) [CurvatureGE κ Y] : CurvatureGE κ X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, h⟩ := CurvatureGE.exists_isCBBOn (κ := κ) (f x)
  refine ⟨f ⁻¹' U, hf.continuous.continuousAt.preimage_mem_nhds hU,
    fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y, fun hx hy hz hm hp => ?_⟩
  simp only [← hf.dist_eq] at hm hp ⊢
  exact h.le_dist hx hy hz hm hp

end Isometry

/-! ### Bouquets are branched -/

section Branching

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] {a : ∀ i, X i}

/-- The distance from the base point. -/
theorem dist_mk_add_dist_mk {i j : ι} (h : i ≠ j) (x : X i) (y : X j) (k : ι) :
    dist (MetricBouquet.mk a i x) (MetricBouquet.mk a k (a k)) +
      dist (MetricBouquet.mk a k (a k)) (MetricBouquet.mk a j y) =
        dist (MetricBouquet.mk a i x) (MetricBouquet.mk a j y) := by
  rw [MetricBouquet.dist_mk_of_ne h, MetricBouquet.mk_base k i, MetricBouquet.dist_mk,
    MetricBouquet.mk_base i j, MetricBouquet.dist_mk]

/-- A bouquet of geodesic spaces is a geodesic space. -/
instance [∀ i, IsGeodesicSpace (X i)] : IsGeodesicSpace (MetricBouquet a) := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨i, x, rfl⟩ := MetricBouquet.exists_mk p
  obtain ⟨j, y, rfl⟩ := MetricBouquet.exists_mk q
  by_cases h : i = j
  · subst h
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
    exact ⟨_, hγ.comp_isometry (MetricBouquet.isometry_mk a i)⟩
  · obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x (a i)
    obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (a j) y
    have h1 := hγ.comp_isometry (MetricBouquet.isometry_mk a i)
    have h2 := hσ.comp_isometry (MetricBouquet.isometry_mk a j)
    rw [MetricBouquet.mk_base j i] at h2
    obtain ⟨τ, hτ, -⟩ := exists_isGeodesicSegment_through h1 h2 (dist_mk_add_dist_mk h x y i)
    exact ⟨τ, hτ⟩

/-- **A bouquet with a branching point does not have curvature bounded below**: let `c` be a point
different from the base point of `X j`, and let `x` and `y` be points of spaces different from
`X j`. If the distance of `x` and `y` is not the difference of their distances from the base point,
then the bouquet does not have curvature at least `κ` for any `κ`. -/
theorem not_curvatureGE_metricBouquet [∀ i, IsGeodesicSpace (X i)] {i j k : ι} {x : X i} {c : X j}
    {y : X k} (hc : c ≠ a j) (hi : i ≠ j) (hk : k ≠ j) (hxy : dist (a i) x ≤ dist (a k) y)
    (h : dist (MetricBouquet.mk a i x) (MetricBouquet.mk a k y) ≠ dist (a k) y - dist (a i) x)
    (κ : ℝ) : ¬ CurvatureGE κ (MetricBouquet a) := by
  intro hκ
  have h1 := Globalization.dist_eq_sub_of_common_start κ (c := MetricBouquet.mk a j c)
    (e := MetricBouquet.mk a j (a j)) (x := MetricBouquet.mk a i x) (y := MetricBouquet.mk a k y)
    (by rw [MetricBouquet.dist_mk]; exact dist_pos.2 hc) (dist_mk_add_dist_mk hi.symm c x j)
    (dist_mk_add_dist_mk hk.symm c y j) (by
      rw [MetricBouquet.dist_mk_of_ne hi.symm, MetricBouquet.dist_mk_of_ne hk.symm]
      linarith)
  rw [MetricBouquet.dist_mk_of_ne hi.symm, MetricBouquet.dist_mk_of_ne hk.symm] at h1
  exact h (by linarith)

end Branching

/-! ### Unions of convex sets -/

section Union

variable {ι : Type*} [Finite ι]

/-- A space `Y` that is the union `S` of the sets `C i` with its induced length metric is isometric
to the bouquet. -/
theorem nonempty_isometryEquiv_of_iUnion {Z : Type*} [MetricSpace Z] {C : ι → Set Z} {o : Z}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] (hC : ∀ i, IsClosed (C i)) (ho : ∀ i, o ∈ C i)
    (hd : ∀ i j, i ≠ j → C i ∩ C j ⊆ {o}) (e : ∀ i, X i ≃ C i)
    (he : ∀ i y y', edist y y' = intrinsicEDist (e i y) (e i y')) {S : Set Z} (hS : ⋃ i, C i = S)
    {Y : Type*} [MetricSpace Y] (f : Y ≃ S)
    (hf : ∀ y y', edist y y' = intrinsicEDist (f y) (f y')) :
    Nonempty (MetricBouquet (fun i => (e i).symm ⟨o, ho i⟩) ≃ᵢ Y) := by
  subst hS
  obtain ⟨g, -, hg⟩ := exists_equiv_iUnion hC ho hd e he
  exact ⟨⟨g.trans f.symm, fun p q => by
    rw [hf, hg]
    simp⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : ι → Set E} {o : E}
  {Y : Type*} [MetricSpace Y]

/-- Convex subsets of an inner product space are CAT(0) spaces. -/
theorem isCATSpace_zero_of_convex {A : Set E} (hA : Convex ℝ A) : IsCATSpace 0 A := by
  have := isGeodesicSpace_of_convex hA
  exact .of_isometry isometry_subtype_coe fun x y _ => IsGeodesicSpace.exists_isGeodesicSegment x y

/-- The union of closed convex sets with one common point, with its induced length metric, is
isometric to the bouquet of these sets. -/
theorem nonempty_isometryEquiv_of_iUnion_convex (hC : ∀ i, IsClosed (C i))
    (hconv : ∀ i, Convex ℝ (C i)) (ho : ∀ i, o ∈ C i) (hd : ∀ i j, i ≠ j → C i ∩ C j ⊆ {o})
    {S : Set E} (hS : ⋃ i, C i = S) (f : Y ≃ S)
    (hf : ∀ y y', edist y y' = intrinsicEDist (f y) (f y')) :
    Nonempty (MetricBouquet (fun i => (⟨o, ho i⟩ : C i)) ≃ᵢ Y) :=
  nonempty_isometryEquiv_of_iUnion hC ho hd (fun _ => Equiv.refl _)
    (fun i y y' => (intrinsicEDist_eq_edist_of_convex (hconv i) y y').symm) hS f hf

/-- **A union of closed convex sets with one common point is a CAT(0) space** for its induced length
metric (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 4.2.5, for a
plane and a line). -/
theorem isCATSpace_of_iUnion_convex (hC : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (ho : ∀ i, o ∈ C i) (hd : ∀ i j, i ≠ j → C i ∩ C j ⊆ {o}) {S : Set E} (hS : ⋃ i, C i = S)
    (f : Y ≃ S) (hf : ∀ y y', edist y y' = intrinsicEDist (f y) (f y')) : IsCATSpace 0 Y := by
  obtain ⟨g⟩ := nonempty_isometryEquiv_of_iUnion_convex hC hconv ho hd hS f hf
  have (i : ι) : IsCATSpace 0 (C i) := isCATSpace_zero_of_convex (hconv i)
  exact .of_isometryEquiv g

end Union

/-! ### The double cone -/

section DoubleCone

/-- The length metric is invariant under isometries. -/
theorem intrinsicEDist_isometryEquiv {A B : Type*} [PseudoEMetricSpace A] [PseudoEMetricSpace B]
    (e : A ≃ᵢ B) (x y : A) : intrinsicEDist (e x) (e y) = intrinsicEDist x y := by
  refine le_antisymm ?_ ?_
  · refine le_intrinsicEDist_iff.2 fun γ => ?_
    refine ((γ.map e.continuous).intrinsicEDist_le_eVariationOn).trans (le_of_eq ?_)
    simp only [eVariationOn, Path.map_coe, Function.comp_apply, e.isometry.edist_eq]
  · refine le_intrinsicEDist_iff.2 fun γ => ?_
    have h1 := (γ.map e.symm.continuous).intrinsicEDist_le_eVariationOn
    simp only [IsometryEquiv.symm_apply_apply] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [eVariationOn, Path.map_coe, Function.comp_apply, e.symm.isometry.edist_eq]

/-- The two halves of the double cone. -/
private def half : Bool → Set Space3
  | true => cone 1
  | false => -cone 1

private theorem zero_mem_cone : (0 : Space3) ∈ cone 1 := (vertex 1).2

private theorem isClosed_cone : IsClosed (cone 1) := by
  have h1 : Continuous fun p : Space3 => p.fst := by fun_prop
  have h2 : Continuous fun p : Space3 => p.snd := by fun_prop
  exact (isClosed_eq (h1.norm.pow 2) ((h2.pow 2).const_mul 1)).inter
    (isClosed_le continuous_const h2)

private theorem isClosed_half (b : Bool) : IsClosed (half b) := by
  cases b
  · exact isClosed_cone.preimage continuous_neg
  · exact isClosed_cone

private theorem zero_mem_half (b : Bool) : (0 : Space3) ∈ half b := by
  cases b
  · exact mem_neg.2 (by rw [neg_zero]; exact zero_mem_cone)
  · exact zero_mem_cone

private theorem eq_zero_of_mem {p : Space3} (h : p ∈ cone 1) (h' : -p ∈ cone 1) : p = 0 := by
  have h1 : ‖p.fst‖ ^ 2 = 1 * p.snd ^ 2 := h.1
  have h2 : 0 ≤ p.snd := h.2
  have h3 : 0 ≤ -p.snd := h'.2
  have h4 : p.snd = 0 := by linarith
  rw [h4, zero_pow two_ne_zero, mul_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1
  change point3 p.fst p.snd = point3 0 0
  rw [h1, h4]

private theorem half_inter (b b' : Bool) (h : b ≠ b') : half b ∩ half b' ⊆ {0} := by
  rintro p ⟨h1, h2⟩
  cases b <;> cases b'
  · exact absurd rfl h
  · exact eq_zero_of_mem h2 h1
  · exact eq_zero_of_mem h1 h2
  · exact absurd rfl h

private theorem iUnion_half : ⋃ b, half b = doubleCone := by
  ext p
  have h0 : p ∈ doubleCone ↔ ‖p.fst‖ ^ 2 = p.snd ^ 2 := Iff.rfl
  have h1 : p ∈ cone 1 ↔ ‖p.fst‖ ^ 2 = 1 * p.snd ^ 2 ∧ 0 ≤ p.snd := Iff.rfl
  have h2 : p ∈ -cone 1 ↔ ‖-p.fst‖ ^ 2 = 1 * (-p.snd) ^ 2 ∧ 0 ≤ -p.snd := Iff.rfl
  rw [norm_neg, neg_sq] at h2
  rw [mem_iUnion, Bool.exists_bool, h0]
  change p ∈ -cone 1 ∨ p ∈ cone 1 ↔ _
  rw [h1, h2, one_mul, neg_nonneg, ← and_or_left]
  exact and_iff_left (le_total _ _)

/-- The reflection of the cone at its vertex. -/
private def negCone : cone 1 ≃ᵢ (-cone 1 : Set Space3) where
  toFun p := ⟨-p, mem_neg.2 (by rw [neg_neg]; exact p.2)⟩
  invFun p := ⟨-p, p.2⟩
  left_inv p := Subtype.ext (neg_neg _)
  right_inv p := Subtype.ext (neg_neg _)
  isometry_toFun p q := edist_neg_neg (p : Space3) (q : Space3)

/-- The cone over the circle as the half cone. -/
private noncomputable def coneEquiv :
    KCone 0 (AddCircle (coneLength 1)) ≃ cone 1 :=
  .ofBijective (circularConeMap one_pos)
    ⟨injective_circularConeMap one_pos, surjective_circularConeMap one_pos⟩

private noncomputable def halfEquiv : (b : Bool) → KCone 0 (AddCircle (coneLength 1)) ≃ half b
  | true => coneEquiv
  | false => coneEquiv.trans negCone.toEquiv

private theorem edist_halfEquiv (b : Bool) (p q : KCone 0 (AddCircle (coneLength 1))) :
    edist p q = intrinsicEDist (halfEquiv b p) (halfEquiv b q) := by
  have h : edist p q = intrinsicEDist (coneEquiv p) (coneEquiv q) :=
    (intrinsicEDist_circularConeMap one_pos p q).symm
  cases b
  · exact h.trans (intrinsicEDist_isometryEquiv negCone _ _).symm
  · exact h

private theorem halfEquiv_apex (b : Bool) : halfEquiv b KCone.apex = ⟨0, zero_mem_half b⟩ := by
  have h : ((circularConeMap one_pos KCone.apex : cone 1) : Space3) = 0 := by
    rw [circularConeMap_apex]
    rfl
  cases b
  · exact Subtype.ext ((congrArg Neg.neg h).trans neg_zero)
  · exact Subtype.ext h

/-- **The double cone `x² + y² = z²`** with its induced length metric is the bouquet of two cones
over a circle of length `√2 π`. -/
theorem nonempty_isometryEquiv_doubleCone {Y : Type*} [MetricSpace Y] (f : Y ≃ doubleCone)
    (hf : ∀ y y', edist y y' = intrinsicEDist (f y) (f y')) :
    Nonempty (MetricBouquet (fun _ : Bool =>
      (KCone.apex : KCone 0 (AddCircle (coneLength 1)))) ≃ᵢ Y) := by
  have h := nonempty_isometryEquiv_of_iUnion isClosed_half zero_mem_half half_inter halfEquiv
    edist_halfEquiv iUnion_half f hf
  have h1 : (fun b => (halfEquiv b).symm ⟨0, zero_mem_half b⟩) =
      fun _ : Bool => (KCone.apex : KCone 0 (AddCircle (coneLength 1))) :=
    funext fun b => (Equiv.symm_apply_eq _).2 (halfEquiv_apex b).symm
  rwa [h1] at h

private theorem isGeodesicSpace_kCone :
    IsGeodesicSpace (KCone 0 (AddCircle (coneLength 1))) := by
  have : IsGeodesicSpace (AddCircle (coneLength 1)) :=
    Globalization.isGeodesicSpace_addCircle (coneLength_pos one_pos)
  infer_instance

/-- **The double cone is not nonpositively curved.** -/
theorem not_curvatureLE_doubleCone {Y : Type*} [MetricSpace Y] (f : Y ≃ doubleCone)
    (hf : ∀ y y', edist y y' = intrinsicEDist (f y) (f y')) : ¬ CurvatureLE 0 Y := by
  intro h
  obtain ⟨g⟩ := nonempty_isometryEquiv_doubleCone f hf
  have := isGeodesicSpace_kCone
  have h2 : CurvatureLE 0 (KCone 0 (AddCircle (coneLength 1))) :=
    curvatureLE_of_isometry (g.isometry.comp (MetricBouquet.isometry_mk (fun _ : Bool =>
      (KCone.apex : KCone 0 (AddCircle (coneLength 1)))) true))
  exact (coneLength_lt one_pos).not_ge
    ((curvatureLE_kCone_addCircle_iff 0 (coneLength_pos one_pos)).1 h2)

/-- **The double cone does not have curvature bounded below.** -/
theorem not_curvatureGE_doubleCone {Y : Type*} [MetricSpace Y] (f : Y ≃ doubleCone)
    (hf : ∀ y y', edist y y' = intrinsicEDist (f y) (f y')) (κ : ℝ) : ¬ CurvatureGE κ Y := by
  intro h
  obtain ⟨g⟩ := nonempty_isometryEquiv_doubleCone f hf
  have := isGeodesicSpace_kCone
  have hL := coneLength_pos one_pos
  have hr (z : AddCircle (coneLength 1)) : KCone.radius (KCone.mk 0 1 z) = 1 :=
    KCone.radius_mk zero_le_one (by simp [pi_pos.le]) z
  let z : AddCircle (coneLength 1) := ((coneLength 1 / 2 : ℝ) : AddCircle (coneLength 1))
  have hz : dist (0 : AddCircle (coneLength 1)) z = coneLength 1 / 2 := by
    rw [dist_eq_norm, zero_sub, norm_neg, AddCircle.norm_half_period_eq, abs_of_pos hL]
  have hne : KCone.mk 0 1 (0 : AddCircle (coneLength 1)) ≠ KCone.mk 0 1 z := by
    rw [Ne, KCone.mk_eq_mk_iff zero_le_one (by simp [pi_pos.le]) zero_le_one
      (by simp [pi_pos.le]), edist_dist, hz]
    simp [hL, pi_pos.ne]
  refine not_curvatureGE_metricBouquet (a := fun _ : Bool =>
    (KCone.apex : KCone 0 (AddCircle (coneLength 1)))) (i := true) (j := false) (k := true)
    (x := KCone.mk 0 1 0) (c := KCone.mk 0 1 0) (y := KCone.mk 0 1 z) (fun h0 => ?_) (by decide)
    (by decide) (by rw [KCone.dist_apex_left, KCone.dist_apex_left, hr, hr]) ?_ κ
    (curvatureGE_of_isometry g.isometry)
  · have h1 := hr 0
    rw [h0, KCone.radius_apex] at h1
    exact zero_ne_one h1
  · rw [KCone.dist_apex_left, KCone.dist_apex_left, hr, hr, sub_self, MetricBouquet.dist_mk]
    exact dist_ne_zero.2 hne

/-- The map of two planes to the two halves of the double cone. -/
private noncomputable def planePoint (b : Bool) (z : ℂ) : Space3 :=
  if b then point3 z ‖z‖ else point3 z (-‖z‖)

private theorem fst_planePoint (b : Bool) (z : ℂ) : (planePoint b z).fst = z := by
  cases b <;> rfl

private theorem norm_fst_le (p : Space3) : ‖p.fst‖ ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h := dist_space3_sq p 0
  rw [dist_zero_right] at h
  rw [h]
  simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero]
  linarith [sq_nonneg p.snd]

private theorem norm_snd_le (p : Space3) : |p.snd| ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h := dist_space3_sq p 0
  rw [dist_zero_right] at h
  rw [h, sq_abs]
  simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero]
  linarith [sq_nonneg ‖p.fst‖]

private theorem norm_le_add (p : Space3) : ‖p‖ ≤ ‖p.fst‖ + |p.snd| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h := dist_space3_sq p 0
  rw [dist_zero_right] at h
  simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero] at h
  rw [h, add_sq, sq_abs]
  linarith [mul_nonneg (norm_nonneg p.fst) (abs_nonneg p.snd)]

private theorem dist_planePoint (b b' : Bool) (z z' : ℂ) :
    dist (MetricBouquet.mk (fun _ : Bool => (0 : ℂ)) b z) (MetricBouquet.mk _ b' z') ≤
        dist (planePoint b z) (planePoint b' z') ∧
      dist (planePoint b z) (planePoint b' z') ≤
        2 * dist (MetricBouquet.mk (fun _ : Bool => (0 : ℂ)) b z) (MetricBouquet.mk _ b' z') := by
  rw [dist_eq_norm (planePoint b z)]
  have h1 := norm_fst_le (planePoint b z - planePoint b' z')
  have h2 := norm_snd_le (planePoint b z - planePoint b' z')
  have h3 := norm_le_add (planePoint b z - planePoint b' z')
  have e1 : (planePoint b z - planePoint b' z').fst = z - z' := by
    rw [WithLp.sub_fst, fst_planePoint, fst_planePoint]
  rw [e1] at h1 h3
  rw [WithLp.sub_snd] at h2 h3
  by_cases hb : b = b'
  · subst hb
    rw [MetricBouquet.dist_mk, dist_eq_norm]
    refine ⟨h1, h3.trans ?_⟩
    have h4 : |(planePoint b z).snd - (planePoint b z').snd| ≤ ‖z - z'‖ := by
      cases b
      · change |-‖z‖ - -‖z'‖| ≤ _
        rw [neg_sub_neg, abs_sub_comm]
        exact abs_norm_sub_norm_le z z'
      · exact abs_norm_sub_norm_le z z'
    linarith
  · rw [MetricBouquet.dist_mk_of_ne hb, dist_zero_right, dist_zero_left]
    have h4 : |(planePoint b z).snd - (planePoint b' z').snd| = ‖z‖ + ‖z'‖ := by
      cases b <;> cases b'
      · exact absurd rfl hb
      · change |-‖z‖ - ‖z'‖| = _
        rw [← neg_add', abs_neg, abs_of_nonneg (by positivity)]
      · change |‖z‖ - -‖z'‖| = _
        rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]
      · exact absurd rfl hb
    rw [h4] at h2 h3
    exact ⟨h2, h3.trans (by linarith [norm_sub_le z z'])⟩

/-- **The bouquet of two planes is homeomorphic to the double cone** `x² + y² = z²`. -/
theorem nonempty_homeomorph_doubleCone :
    Nonempty (MetricBouquet (fun _ : Bool => (0 : ℂ)) ≃ₜ doubleCone) := by
  have hmem (b : Bool) (z : ℂ) : planePoint b z ∈ doubleCone := by
    cases b
    · change ‖z‖ ^ 2 = (-‖z‖) ^ 2
      rw [neg_sq]
    · change ‖z‖ ^ 2 = ‖z‖ ^ 2
      rfl
  choose g s hgs using MetricBouquet.exists_mk (a := fun _ : Bool => (0 : ℂ))
  let F : MetricBouquet (fun _ : Bool => (0 : ℂ)) → doubleCone := fun p => ⟨_, hmem (g p) (s p)⟩
  have h1 (p q : MetricBouquet (fun _ : Bool => (0 : ℂ))) :
      dist p q ≤ dist (F p) (F q) ∧ dist (F p) (F q) ≤ 2 * dist p q := by
    have h := dist_planePoint (g p) (g q) (s p) (s q)
    rwa [hgs, hgs] at h
  have hanti : AntilipschitzWith 1 F := .of_le_mul_dist fun p q => by simpa using (h1 p q).1
  have hlip : LipschitzWith 2 F := .of_dist_le_mul fun p q => (h1 p q).2
  have hsurj : Function.Surjective F := by
    rintro ⟨p, hp⟩
    have hp' : ‖p.fst‖ = |p.snd| := by
      rw [← abs_of_nonneg (norm_nonneg p.fst)]
      exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 hp
    obtain ⟨b, hb⟩ : ∃ b, planePoint b p.fst = p := by
      rcases abs_choice p.snd with h | h
      · refine ⟨true, ?_⟩
        change point3 p.fst ‖p.fst‖ = point3 p.fst p.snd
        rw [hp', h]
      · refine ⟨false, ?_⟩
        change point3 p.fst (-‖p.fst‖) = point3 p.fst p.snd
        rw [hp', h, neg_neg]
    refine ⟨MetricBouquet.mk _ b p.fst, dist_le_zero.1 ?_⟩
    have h := (dist_planePoint (g (MetricBouquet.mk _ b p.fst)) b
      (s (MetricBouquet.mk _ b p.fst)) p.fst).2
    rw [hgs, dist_self, mul_zero, hb] at h
    exact h
  exact ⟨(Equiv.ofBijective F ⟨hanti.injective, hsurj⟩).toHomeomorphOfIsInducing
    (hanti.isUniformInducing hlip.uniformContinuous).isInducing⟩

end DoubleCone

end TopComb.CurvatureOfGluings
