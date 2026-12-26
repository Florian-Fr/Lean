module

public import TopComb.SplittingTheorem.Parallel
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The splitting theorem

**Theorem** (`exists_isometryEquiv_prod`). Let `X` be a complete geodesic space of nonnegative
curvature in the sense of Alexandrov (`TauCeti.IsCBBZeroSpace`) that contains a line `γ`. Then `X`
is isometric to a product `ℝ × Y` with the Euclidean product metric, `WithLp 2 (ℝ × Y)`, where `Y`
is again a complete geodesic space of nonnegative curvature. The isometry takes `γ` to a line `ℝ ×
{y}`.

The space `Y` is the set `Slice γ` of the points whose nearest point on `γ` is `γ 0`, and the
isometry `splitting` takes `(t, y)` to the point with parameter `t` on the line through `y` that is
parallel to `γ`.

This is Theorem 10.5.1 in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), due
to V. Toponogov for Riemannian manifolds and to A. D. Milka, *Metric structure of some class of
spaces containing straight lines* (1967). It is stated there for locally compact spaces and
curvature bounds in the small. Here the comparison holds in the large, and local compactness is not
assumed.
-/

@[expose] public section

open Set TauCeti Metric Filter
open scoped Topology

universe u

namespace TopComb.SplittingTheorem

/-! ### Euclidean products of metric spaces -/

section Product

variable {A Y : Type*} [PseudoMetricSpace A] [PseudoMetricSpace Y]

/-- The Euclidean product metric. -/
theorem prod_dist_sq (x y : WithLp 2 (A × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : (0 : ℝ) ≤ dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by positivity
  rw [WithLp.prod_dist_eq_add (by norm_num), ENNReal.toReal_ofNat]
  simp only [Real.rpow_ofNat]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h]

theorem dist_snd_le (x y : WithLp 2 (A × Y)) : dist x.snd y.snd ≤ dist x y :=
  (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
    rw [prod_dist_sq]
    linarith [sq_nonneg (dist x.fst y.fst)])

theorem isometry_toLp_mk_left (a : A) : Isometry fun y : Y => WithLp.toLp 2 (a, y) :=
  Isometry.of_dist_eq fun y y' =>
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by simp [prod_dist_sq])

theorem isometry_toLp_mk_right (y : Y) : Isometry fun a : A => WithLp.toLp 2 (a, y) :=
  Isometry.of_dist_eq fun a a' =>
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by simp [prod_dist_sq])

/-- The Euclidean product of two geodesic spaces is a geodesic space. -/
theorem isGeodesicSpace_prod [IsGeodesicSpace A] [IsGeodesicSpace Y] :
    IsGeodesicSpace (WithLp 2 (A × Y)) where
  exists_isGeodesicSegment x y := by
    obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x.fst y.fst
    obtain ⟨τ, hτ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x.snd y.snd
    refine ⟨fun t => WithLp.toLp 2 (σ t, τ t), ?_, ?_, fun s hs t ht => ?_⟩
    · rw [hσ.source, hτ.source]
      rfl
    · rw [hσ.target, hτ.target]
      rfl
    · refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, prod_dist_sq, prod_dist_sq x y]
      change dist (σ s) (σ t) ^ 2 + dist (τ s) (τ t) ^ 2 = _
      rw [hσ.dist_eq s hs t ht, hτ.dist_eq s hs t ht]
      ring

/-- A factor of a geodesic product is geodesic. -/
theorem isGeodesicSpace_of_prod [Nonempty A] [IsGeodesicSpace (WithLp 2 (A × Y))] :
    IsGeodesicSpace Y where
  exists_isGeodesicSegment x y := by
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (WithLp.toLp 2 (a, x))
      (WithLp.toLp 2 (a, y))
    have e : dist (WithLp.toLp 2 (a, x)) (WithLp.toLp 2 (a, y)) = dist x y :=
      (isometry_toLp_mk_left a).dist_eq x y
    refine ⟨fun t => (σ t).snd, isGeodesicSegment_of_dist_le (by simp [hσ.source])
      (by simp [hσ.target]) fun s hs t ht hst => (dist_snd_le _ _).trans_eq ?_⟩
    rw [hσ.dist_eq s hs t ht, e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]

/-- A factor of a product of nonnegative curvature has nonnegative curvature. -/
theorem isCBBZeroSpace_of_prod [Nonempty A] [IsCBBZeroSpace (WithLp 2 (A × Y))] :
    IsCBBZeroSpace Y :=
  have : IsGeodesicSpace Y := isGeodesicSpace_of_prod (A := A)
  .of_isometry (isometry_toLp_mk_left (Classical.arbitrary A))

end Product

/-! ### The splitting along a line -/

variable {X : Type*} [MetricSpace X] {γ : ℝ → X}

/-- The set of the points whose nearest point on the line `γ` is `γ 0`. -/
def Slice (γ : ℝ → X) : Type _ := {x : X // footParam γ x = 0}

instance : MetricSpace (Slice γ) := inferInstanceAs (MetricSpace {x : X // footParam γ x = 0})

instance [CompleteSpace X] : CompleteSpace (Slice γ) :=
  (isClosed_eq (continuous_footParam γ) continuous_const).completeSpace_coe

variable [CompleteSpace X] [IsCBBZeroSpace X]

/-- The line through `p` that is parallel to `γ`, parametrized such that the point of `γ` nearest to
`lineThrough hγ p t` is `γ t`. -/
noncomputable def lineThrough (hγ : Isometry γ) (p : X) : ℝ → X := (exists_isDirectedBy hγ p).choose

theorem isDirectedBy_lineThrough (hγ : Isometry γ) (p : X) : IsDirectedBy (lineThrough hγ p) γ :=
  (exists_isDirectedBy hγ p).choose_spec.1

@[simp]
theorem lineThrough_footParam (hγ : Isometry γ) (p : X) : lineThrough hγ p (footParam γ p) = p :=
  (exists_isDirectedBy hγ p).choose_spec.2

theorem IsDirectedBy.eq_lineThrough {l : ℝ → X} (hγ : Isometry γ) (hl : IsDirectedBy l γ) (t : ℝ) :
    lineThrough hγ (l t) = l :=
  (isDirectedBy_lineThrough hγ _).eq_of_apply_eq hγ hl (s := t) (t := t) (by
    have h := lineThrough_footParam hγ (l t)
    rwa [hl.footParam_apply] at h)

/-- **The splitting along a line**: the isometry from `ℝ × Slice γ` with the Euclidean product
metric to `X` that takes `(t, y)` to the point with parameter `t` on the line through `y` parallel
to `γ`. -/
noncomputable def splitting (hγ : Isometry γ) : WithLp 2 (ℝ × Slice γ) ≃ᵢ X where
  toFun x := lineThrough hγ x.snd.1 x.fst
  invFun p := WithLp.toLp 2 (footParam γ p, ⟨lineThrough hγ p 0,
    (isDirectedBy_lineThrough hγ p).footParam_apply 0⟩)
  left_inv x := by
    have hl := isDirectedBy_lineThrough hγ x.snd.1
    have h0 : lineThrough hγ x.snd.1 0 = x.snd.1 := by
      have := lineThrough_footParam hγ x.snd.1
      rwa [x.snd.2] at this
    refine WithLp.ofLp_injective 2 (Prod.ext (hl.footParam_apply _) (Subtype.ext ?_))
    exact (congrFun (hl.eq_lineThrough hγ x.fst) 0).trans h0
  right_inv p := by
    have := (isDirectedBy_lineThrough hγ p).eq_lineThrough hγ 0
    exact (congrFun this _).trans (lineThrough_footParam hγ p)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    have h0 (y : Slice γ) : lineThrough hγ y.1 0 = y.1 := by
      have := lineThrough_footParam hγ y.1
      rwa [y.2] at this
    refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [(isDirectedBy_lineThrough hγ _).dist_sq hγ (isDirectedBy_lineThrough hγ _), prod_dist_sq,
      h0, h0, Real.dist_eq, sq_abs]
    rfl

/-- The first coordinate of the splitting is the parameter of the nearest point on `γ`. -/
@[simp]
theorem splitting_symm_fst (hγ : Isometry γ) (p : X) :
    ((splitting hγ).symm p).fst = footParam γ p := rfl

/-- The points with first coordinate `0` are the points of the slice. -/
theorem splitting_zero (hγ : Isometry γ) (y : Slice γ) :
    splitting hγ (WithLp.toLp 2 (0, y)) = y.1 := by
  have := lineThrough_footParam hγ y.1
  rwa [y.2] at this

/-- The point `γ 0` of the slice. -/
def Slice.base (hγ : Isometry γ) : Slice γ := ⟨γ 0, footParam_apply hγ 0⟩

/-- The line `γ` corresponds to the line `ℝ × {γ 0}`. -/
theorem splitting_base (hγ : Isometry γ) (t : ℝ) :
    splitting hγ (WithLp.toLp 2 (t, Slice.base hγ)) = γ t :=
  congrFun ((IsDirectedBy.refl hγ).eq_lineThrough hγ 0) t

theorem splitting_symm_apply_line (hγ : Isometry γ) (t : ℝ) :
    (splitting hγ).symm (γ t) = WithLp.toLp 2 (t, Slice.base hγ) := by
  rw [← splitting_base hγ, IsometryEquiv.symm_apply_apply]

/-- The slice of a line in a complete space of nonnegative curvature has nonnegative curvature. -/
theorem isCBBZeroSpace_slice (hγ : Isometry γ) : IsCBBZeroSpace (Slice γ) :=
  have := IsCBBZeroSpace.of_isometryEquiv (splitting hγ).symm
  isCBBZeroSpace_of_prod (A := ℝ)

/-- **The splitting theorem** (V. Toponogov, A. D. Milka; Theorem 10.5.1 in D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001). Let `X` be a complete geodesic space of nonnegative
curvature in the sense of Alexandrov, and let `γ` be a line in `X`. Then `X` is isometric to the
product `ℝ × Y` of the line with a complete geodesic space `Y` of nonnegative curvature, with the
Euclidean product metric, such that `γ` corresponds to a line `ℝ × {y}`. -/
theorem exists_isometryEquiv_prod {X : Type u} [MetricSpace X] [CompleteSpace X] [IsCBBZeroSpace X]
    {γ : ℝ → X} (hγ : Isometry γ) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : IsCBBZeroSpace Y)
      (e : X ≃ᵢ WithLp 2 (ℝ × Y)) (y : Y), ∀ t, e (γ t) = WithLp.toLp 2 (t, y) :=
  ⟨Slice γ, inferInstance, inferInstance, isCBBZeroSpace_slice hγ, (splitting hγ).symm,
    Slice.base hγ, splitting_symm_apply_line hγ⟩

/-- A nonempty complete geodesic space `X` of nonnegative curvature contains a line if and only if
it is isometric to a product `ℝ × Y`, where `Y` is a nonempty complete geodesic space of nonnegative
curvature. -/
theorem exists_line_iff {X : Type u} [MetricSpace X] [CompleteSpace X] [IsCBBZeroSpace X] :
    (∃ γ : ℝ → X, Isometry γ) ↔
      ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : IsCBBZeroSpace Y),
        Nonempty Y ∧ Nonempty (X ≃ᵢ WithLp 2 (ℝ × Y)) := by
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨Y, h1, h2, h3, e, y, -⟩ := exists_isometryEquiv_prod hγ
    exact ⟨Y, h1, h2, h3, ⟨y⟩, ⟨e⟩⟩
  · rintro ⟨Y, _, _, _, ⟨y⟩, ⟨e⟩⟩
    exact ⟨_, e.symm.isometry.comp (isometry_toLp_mk_right y)⟩

end TopComb.SplittingTheorem
