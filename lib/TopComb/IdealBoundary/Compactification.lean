module

public import TopComb.IdealBoundary.ConeTopology
public import TopComb.IdealBoundary.Horofunctions
import Mathlib.Tactic.Linarith

/-!
# The compactification of a proper Hadamard space by its ideal boundary

Let `X` be a complete CAT(0) space.

* `isClosedEmbedding_geodesicTo`: the bordification is the closed subset of the product of copies of
  `X` that consists of the families `(f t)` for which `f s` is the point at the time `s` on the
  geodesic from `p` to `f t`, for `s ≤ t`. It is the inverse limit of the closed balls with centre
  `p`.
* If `X` is proper, then `Bordification X` and `IdealBoundary X` are compact (instances), and the
  ideal boundary is not empty unless `X` is bounded (`nonempty_idealBoundary`).
* `busemannHomeomorph y`: **for a proper Hadamard space the compactification by the ideal boundary
  coincides with the Busemann compactification**. A point at infinity corresponds to its Busemann
  function that vanishes at `y`, and a point of the space to its normalized distance function.
* `idealBoundaryHomeomorph y`: the ideal boundary is homeomorphic to the Busemann boundary. In
  particular every function of the Busemann boundary is the Busemann function of a ray
  (`exists_ray_of_mem_busemannBoundary`).

Compare Definition II.8.5 and Theorem II.8.13 of M. Bridson, A. Haefliger, *Metric Spaces of
Non-Positive Curvature* (1999).
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces Topology
open scoped NNReal

namespace TopComb.IdealBoundary

namespace Bordification

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X] [CompleteSpace X]

/-- The geodesics from `p` to the points of the bordification are the families of points that are
compatible with the projections of the closed balls with centre `p`. -/
theorem range_geodesicTo (p : X) : range (geodesicTo p : Bordification X → ℝ≥0 → X) =
    {f | (∀ t : ℝ≥0, dist p (f t) ≤ t) ∧ ∀ s t, s ≤ t → stoppedGeodesic p (f t) s = f s} := by
  ext f
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨dist_geodesicTo_le p z, fun s t h => by rw [stoppedGeodesic_geodesicTo, min_eq_left h]⟩
  · rintro ⟨h1, h2⟩
    by_cases h : ∃ t : ℝ≥0, dist p (f t) < t
    · obtain ⟨t, ht⟩ := h
      refine ⟨point (f t), funext fun s => ?_⟩
      rcases le_total s t with hst | hst
      · exact h2 s t hst
      · have h3 := h2 t s hst
        have h4 := dist_left_stoppedGeodesic p (f s) t
        rw [h3] at h4
        have h5 : dist p (f s) < t := by
          rw [h4, min_lt_iff] at ht
          exact ht.resolve_left (lt_irrefl _)
        rw [stoppedGeodesic_of_le h5.le] at h3
        rw [geodesicTo_point, stoppedGeodesic_of_le (ht.le.trans (by exact_mod_cast hst)), h3]
    · push Not at h
      have h3 (t : ℝ≥0) : dist p (f t) = t := (h1 t).antisymm (h t)
      have h0 : f 0 = p := (dist_eq_zero.1 (by simpa using h3 0)).symm
      have key {s t : ℝ≥0} (hst : s ≤ t) : dist (f s) (f t) = t - s := by
        rw [← h2 s t hst, dist_stoppedGeodesic_right, h3, min_eq_left (by exact_mod_cast hst)]
      have hf : Isometry f := Isometry.of_dist_eq fun s t => by
        rw [NNReal.dist_eq]
        rcases le_total s t with hst | hst
        · rw [key hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))]
        · rw [dist_comm, key hst, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))]
      refine ⟨ideal (rayEnd hf), ?_⟩
      rw [geodesicTo_ideal, ← h0]
      exact idealRay_rayEnd hf

/-- **The bordification is an inverse limit of closed balls**: it is embedded as a closed subset in
the product of the balls with centre `p`. -/
theorem isClosedEmbedding_geodesicTo (p : X) :
    IsClosedEmbedding (geodesicTo p : Bordification X → ℝ≥0 → X) := by
  refine ⟨isEmbedding_geodesicTo p, ?_⟩
  rw [range_geodesicTo, ofPred_and]
  refine IsClosed.inter ?_ ?_
  · rw [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_le (by fun_prop) continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq ((lipschitzWith_stoppedGeodesic p s).continuous.comp (continuous_apply t))
        (continuous_apply s)

/-- **The compactification of a proper Hadamard space**: the space together with its ideal boundary
is compact. -/
instance [ProperSpace X] : CompactSpace (Bordification X) := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨p⟩⟩
  · have : IsEmpty (Bordification X) := ⟨fun z => h.false (by
      cases z with
      | point x => exact x
      | ideal ξ => exact (Quotient.out ξ).1 0)⟩
    infer_instance
  · refine ⟨?_⟩
    have h1 : (univ : Set (Bordification X)) =
        geodesicTo p ⁻¹' (univ.pi fun t : ℝ≥0 => closedBall p t) := by
      refine (eq_univ_of_forall fun z t _ => ?_).symm
      rw [mem_closedBall']
      exact dist_geodesicTo_le p z t
    rw [h1]
    exact (isClosedEmbedding_geodesicTo p).isCompact_preimage
      (isCompact_univ_pi fun t => isCompact_closedBall p t)

/-! ### The Busemann compactification -/

/-- The function `v ↦ busemannCocycle z v y`: the normalized distance function of a point of the
space, and the Busemann function that vanishes at `y` of a point at infinity. -/
noncomputable def horofunction (y : X) (z : Bordification X) : C(X, ℝ) :=
  ⟨fun v => busemannCocycle z v y, (lipschitzWith_busemannCocycle z y).continuous⟩

@[simp]
theorem horofunction_apply (y : X) (z : Bordification X) (v : X) :
    horofunction y z v = busemannCocycle z v y := rfl

theorem horofunction_point (y x : X) : horofunction y (point x) = normalizedDist y x := rfl

theorem horofunction_rayEnd (y : X) {γ : ℝ≥0 → X} (hγ : Isometry γ) :
    horofunction y (ideal (rayEnd hγ)) = busemannMap hγ y := by
  ext v
  rw [horofunction_apply, busemannCocycle_rayEnd, busemannMap_apply]

theorem continuous_horofunction (y : X) : Continuous (horofunction y) :=
  continuous_of_lipschitzWith (fun z => lipschitzWith_busemannCocycle z y)
    fun v => continuous_busemannCocycle v y

/-- **The points of the bordification are determined by their Busemann functions.** -/
theorem horofunction_injective (y : X) : Function.Injective (horofunction y) := by
  have hmix (x : X) (ξ : IdealBoundary X) :
      horofunction y (point x) ≠ horofunction y (ideal ξ) := by
    intro h
    set t : ℝ≥0 := nndist x y + 1 with ht
    have h1 : busemannCocycle (point x) (idealRay y ξ t) y =
        busemannCocycle (ideal ξ) (idealRay y ξ t) y := DFunLike.congr_fun h _
    rw [busemannCocycle_ideal, busemann_ray (isometry_idealRay _ _), busemannCocycle_point, ht,
      NNReal.coe_add, coe_nndist, NNReal.coe_one] at h1
    linarith [dist_nonneg (x := x) (y := idealRay y ξ (nndist x y + 1))]
  intro z z' h
  cases z with
  | point x =>
    cases z' with
    | point x' => rw [injective_normalizedDist y h]
    | ideal ξ => exact absurd h (hmix x ξ)
  | ideal ξ =>
    cases z' with
    | point x => exact absurd h.symm (hmix x ξ)
    | ideal η =>
      refine geodesicTo_injective y (funext fun t => ?_)
      have h1 : busemannCocycle (ideal η) (idealRay y ξ t) y = -t := by
        rw [← busemann_ray (isometry_idealRay y ξ) t]
        exact (DFunLike.congr_fun h _).symm
      refine dist_eq_zero.1 (le_antisymm ?_ dist_nonneg)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      set δ := min 1 (ε ^ 2 / (2 * t + 1)) with hδ
      have hδ0 : 0 < δ := by positivity
      have h2 := dist_geodesicTo_sq_le (z := ideal η) hδ0.le (dist_idealRay y ξ t).le
        (by rw [h1]; linarith)
      have h3 : δ ≤ ε ^ 2 / (2 * t + 1) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h3
      have h4 : δ ≤ 1 := min_le_left _ _
      refine le_of_sq_le_sq (h2.trans ?_) hε.le
      nlinarith

theorem horofunction_mem (y : X) (z : Bordification X) :
    horofunction y z ∈ busemannCompactification y :=
  mem_closure_of_tendsto (((continuous_horofunction y).tendsto z).comp
    (tendsto_point_geodesicTo y z)) (.of_forall fun s => ⟨geodesicTo y z s, rfl⟩)

variable [ProperSpace X]

theorem range_horofunction (y : X) : range (horofunction y) = busemannCompactification y := by
  refine subset_antisymm (range_subset_iff.2 (horofunction_mem y))
    (closure_minimal ?_ (isCompact_range (continuous_horofunction y)).isClosed)
  rintro _ ⟨x, rfl⟩
  exact ⟨point x, horofunction_point y x⟩

/-- **The compactification of a proper Hadamard space by its ideal boundary is its Busemann
compactification.** -/
noncomputable def busemannHomeomorph (y : X) :
    Bordification X ≃ₜ busemannCompactification y :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z => ⟨horofunction y z, horofunction_mem y z⟩)
      ⟨fun _ _ h => horofunction_injective y (congrArg Subtype.val h), fun f => by
        obtain ⟨z, hz⟩ := (range_horofunction y).ge f.2
        exact ⟨z, Subtype.ext hz⟩⟩)
    ((continuous_horofunction y).subtype_mk _)

@[simp]
theorem coe_busemannHomeomorph (y : X) (z : Bordification X) :
    (busemannHomeomorph y z : C(X, ℝ)) = horofunction y z := rfl

theorem busemannHomeomorph_point (y x : X) :
    busemannHomeomorph y (point x) = toCompactification y x := rfl

end Bordification

/-! ### The ideal boundary -/

section Boundary

open Bordification

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X] [CompleteSpace X]

theorem horofunction_ideal_mem (y : X) (ξ : IdealBoundary X) :
    horofunction y (ideal ξ) ∈ busemannBoundary y := by
  refine ⟨horofunction_mem y _, ?_⟩
  rintro ⟨x, hx⟩
  exact absurd (horofunction_injective y (a₁ := point x) hx) (by simp)

variable [ProperSpace X]

/-- **The ideal boundary of a proper Hadamard space is compact.** -/
instance : CompactSpace (IdealBoundary X) := isClosedEmbedding_ideal.compactSpace

/-- An unbounded proper Hadamard space has a point at infinity. -/
theorem nonempty_idealBoundary (h : ¬ Bornology.IsBounded (univ : Set X)) :
    Nonempty (IdealBoundary X) := by
  by_contra h0
  refine h (IsCompact.isBounded (isOpenEmbedding_point.isInducing.isCompact_iff.2 ?_))
  have h1 : range (point : X → Bordification X) = univ := by
    rw [← compl_empty_iff, range_point_compl, range_eq_empty_iff]
    exact not_nonempty_iff.1 h0
  rw [image_univ, h1]
  exact isCompact_univ

/-- **The ideal boundary of a proper Hadamard space is its Busemann boundary**: a point at infinity
corresponds to the Busemann function that vanishes at `y`. -/
noncomputable def idealBoundaryHomeomorph (y : X) : IdealBoundary X ≃ₜ busemannBoundary y :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun ξ => ⟨horofunction y (ideal ξ), horofunction_ideal_mem y ξ⟩)
      ⟨fun _ _ h => ideal_injective (horofunction_injective y (congrArg Subtype.val h)), fun f => by
        obtain ⟨z, hz⟩ := (range_horofunction y).ge f.2.1
        cases z with
        | point x => exact absurd ⟨x, hz⟩ f.2.2
        | ideal ξ => exact ⟨ξ, Subtype.ext hz⟩⟩)
    (((continuous_horofunction y).comp isClosedEmbedding_ideal.continuous).subtype_mk _)

@[simp]
theorem coe_idealBoundaryHomeomorph (y : X) (ξ : IdealBoundary X) :
    (idealBoundaryHomeomorph y ξ : C(X, ℝ)) = horofunction y (ideal ξ) := rfl

/-- **Every function of the Busemann boundary of a proper Hadamard space is the Busemann function of
a ray**, and the ray may start at the reference point. -/
theorem exists_ray_of_mem_busemannBoundary {y : X} {f : C(X, ℝ)} (hf : f ∈ busemannBoundary y) :
    ∃ γ : ℝ≥0 → X, Isometry γ ∧ γ 0 = y ∧ ⇑f = busemann γ := by
  obtain ⟨ξ, hξ⟩ := (idealBoundaryHomeomorph y).surjective ⟨f, hf⟩
  refine ⟨idealRay y ξ, isometry_idealRay y ξ, idealRay_zero y ξ, ?_⟩
  funext v
  exact (DFunLike.congr_fun (congrArg Subtype.val hξ) v).symm

end Boundary

end TopComb.IdealBoundary
