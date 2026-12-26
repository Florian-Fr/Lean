module

public import TopComb.Subdivisions.SecondaryPolytope
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Fiber polytopes

Let `P` be a polytope in a finite-dimensional real vector space `V` and `π : V → E` a linear map
such that the polytope `π '' P` has full dimension in `E`. A section is a map `γ` from `π '' P` to
`P` with `π (γ x) = x`. The **fiber polytope** `fiberPolytope μ P π` of Billera and Sturmfels is the
set of the averages of the continuous sections over `π '' P`, the normalized Minkowski integral of
the fibers.

Let `P` be the convex hull of a finite family `p : ι → V`. The projected points form a point
configuration `π ∘ p` in `E`.

* `map_eq_average_of_mem_fiberPolytope`: the fiber polytope lies in the fiber of `π` over the mean
  value of the identity of `π '' P`.
* `fiberPolytope_eq_secondaryImage`: the fiber polytope is a linear image of the secondary polytope
  of the configuration `π ∘ p`; hence it is a polytope (`isPolytope_fiberPolytope`).
* `average_mem_fiberPolytope`: sections that are only integrable give the same set of averages.
* `fiberFaceOrderIso`: **the theorem of Billera and Sturmfels**. The nonempty faces of the fiber
  polytope are the `π`-coherent subdivisions of `π ∘ p`, ordered by refinement: the regular
  subdivisions whose heights are the values `f (p i)` of a linear functional `f` on `V`.
* `isFace_convexHull_of_mem_cells`: the cells of a coherent subdivision are the projections of faces
  of `P`.
* `affineDim_fiberPolytope`: the dimension of the fiber polytope is `dim P - dim (π '' P)`.
* `fiberPolytope_simplex`: if `P` is a simplex, the fiber polytope is the secondary polytope up to a
  factor.

## References

* L. Billera, B. Sturmfels, *Fiber polytopes* (1992).
* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open MeasureTheory Finset Module TopComb.Subdivisions
open Set (range)
open scoped Pointwise

namespace TopComb.FiberPolytopes

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A section of the linear map `π` over the image of the set `P`, continuous on this image. -/
structure IsSection (P : Set V) (π : V →ₗ[ℝ] E) (γ : E → V) : Prop where
  continuousOn : ContinuousOn γ (π '' P)
  mem {x : E} : x ∈ π '' P → γ x ∈ P
  map_eq {x : E} : x ∈ π '' P → π (γ x) = x

/-- **The fiber polytope** of a polytope `P` and a linear map `π`: the set of the averages of the
continuous sections of `π` over `π '' P`. -/
def fiberPolytope (μ : Measure E) (P : Set V) (π : V →ₗ[ℝ] E) : Set V :=
  {v | ∃ γ : E → V, IsSection P π γ ∧ ⨍ x in π '' P, γ x ∂μ = v}

variable (μ : Measure E) {P : Set V} {π : V →ₗ[ℝ] E} {p : ι → V} {S : Subdivision fun i => π (p i)}

omit [MeasurableSpace E] [Fintype ι] in
theorem image_convexHull_range (p : ι → V) (π : V →ₗ[ℝ] E) :
    π '' convexHull ℝ (range p) = convexHull ℝ (range fun i => π (p i)) := by
  rw [LinearMap.image_convexHull, ← Set.range_comp]; rfl

variable [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
theorem convex_fiberPolytope (hP : IsCompact P) (hc : Convex ℝ P) :
    Convex ℝ (fiberPolytope μ P π) := by
  have hQ : IsCompact (π '' P) := hP.image π.continuous_of_finiteDimensional
  rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ s t hs ht hst
  refine ⟨fun x => s • γ x + t • γ' x, ⟨?_, fun hx => ?_, fun hx => ?_⟩, ?_⟩
  · exact (hγ.continuousOn.const_smul s).add (hγ'.continuousOn.const_smul t)
  · exact hc (hγ.mem hx) (hγ'.mem hx) hs ht hst
  · rw [map_add, map_smul, map_smul, hγ.map_eq hx, hγ'.map_eq hx, ← add_smul, hst, one_smul]
  · have h1 : IntegrableOn (fun x => s • γ x) (π '' P) μ :=
      (hγ.continuousOn.integrableOn_compact hQ).smul s
    have h2 : IntegrableOn (fun x => t • γ' x) (π '' P) μ :=
      (hγ'.continuousOn.integrableOn_compact hQ).smul t
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add h1 h2, integral_smul,
      integral_smul, smul_add, smul_comm s, smul_comm t]

/-- **The fiber polytope lies in a fiber of the projection**: all its points are mapped to the mean
value of the identity over `π '' P`. -/
theorem map_eq_average_of_mem_fiberPolytope (hP : IsCompact P) {v : V}
    (hv : v ∈ fiberPolytope μ P π) : π v = ⨍ x in π '' P, x ∂μ := by
  obtain ⟨γ, hγ, rfl⟩ := hv
  have hπ := π.continuous_of_finiteDimensional
  have hQ : IsCompact (π '' P) := hP.image hπ
  let π' : V →L[ℝ] E := ⟨π, hπ⟩
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ V
  rw [setAverage_eq, setAverage_eq, map_smul]
  congr 1
  refine (π'.integral_comp_comm (hγ.continuousOn.integrableOn_compact hQ)).symm.trans ?_
  exact setIntegral_congr_fun hQ.measurableSet fun x hx => hγ.map_eq hx

/-- The factor between the secondary polytope and the fiber polytope of a simplex. -/
noncomputable def fiberFactor (Q : Set E) : ℝ := (((finrank ℝ E : ℝ) + 1) * μ.real Q)⁻¹

omit [BorelSpace E] in
theorem fiberFactor_pos {a : ι → E} (ha : affineSpan ℝ (range a) = ⊤) :
    0 < fiberFactor μ (convexHull ℝ (range a)) := by
  have h1 : 0 < μ (convexHull ℝ (range a)) :=
    ((isOpen_interior.measure_pos μ (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 ha))).trans_le
      (measure_mono interior_subset)
  have h2 : μ (convexHull ℝ (range a)) ≠ ⊤ := (isCompact_convexHull_range a).measure_lt_top.ne
  have : 0 < μ.real (convexHull ℝ (range a)) := ENNReal.toReal_pos h1.ne' h2
  rw [fiberFactor]
  positivity

/-- A triangulation of the projected points gives a section; its average is a multiple of the point
of the triangulation. -/
theorem gkzPoint_mem_fiberPolytope {T : Subdivision fun i => π (p i)} (hT : T.IsTriangulation) :
    fiberFactor μ (convexHull ℝ (range fun i => π (p i))) • gkzPoint μ _ p T ∈
      fiberPolytope μ (convexHull ℝ (range p)) π := by
  have hc := Subdivision.continuousOn_coords hT
  refine ⟨fun x => ∑ i, T.coords x i • p i, ⟨?_, fun hx => ?_, fun hx => ?_⟩, ?_⟩
  · rw [image_convexHull_range]; fun_prop
  · rw [image_convexHull_range] at hx
    have := T.isRep_coords hx
    exact mem_convexHull_range_iff.2 ⟨_, this.nonneg, this.sum_eq, rfl⟩
  · rw [image_convexHull_range] at hx
    simp_rw [map_sum, map_smul]
    exact (T.isRep_coords hx).sum_smul
  · have hint := integrable_pi_iff.1 (integrableOn_coords μ hT)
    have h1 (i : ι) : ∫ x in convexHull ℝ (range fun i => π (p i)), T.coords x i ∂μ =
        ((finrank ℝ E : ℝ) + 1)⁻¹ * gkzVector μ T i := by
      rw [← eval_integral hint, integral_coords μ hT, Pi.smul_apply, smul_eq_mul]
    rw [setAverage_eq, image_convexHull_range, integral_finsetSum _ fun i _ =>
        (hint i).smul_const (p i), fiberFactor, gkzPoint]
    simp_rw [integral_smul_const, h1, mul_smul, ← smul_sum, smul_smul]
    rw [mul_inv, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The value of a functional at a point of the polytope is at least the lower hull at its
projection. -/
theorem lowerHull_le_apply (f : V →ₗ[ℝ] ℝ) {z : V} (hz : z ∈ convexHull ℝ (range p)) :
    lowerHull (fun i => π (p i)) (fun i => f (p i)) (π z) ≤ f z := by
  obtain ⟨w, hw⟩ := mem_convexHull_range_iff.1 hz
  have h1 : IsRep (fun i => π (p i)) w (π z) :=
    ⟨hw.nonneg, hw.sum_eq, by rw [← hw.sum_smul, map_sum]; simp⟩
  refine (lowerHull_le h1).trans_eq ?_
  rw [← hw.sum_smul, map_sum]
  simp

/-- The average of an integrable section lies in the scaled image of the secondary polytope. -/
theorem average_mem_smul_secondaryImage (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) {γ : E → V}
    (hγ : IntegrableOn γ (convexHull ℝ (range fun i => π (p i))) μ)
    (hsec : ∀ᵐ x ∂μ, x ∈ convexHull ℝ (range fun i => π (p i)) →
      γ x ∈ convexHull ℝ (range p) ∧ π (γ x) = x) :
    ⨍ x in convexHull ℝ (range fun i => π (p i)), γ x ∂μ ∈
      secondaryImage μ (fun i => π (p i))
        fun i => fiberFactor μ (convexHull ℝ (range fun i => π (p i))) • p i := by
  set a : ι → E := fun i => π (p i) with ha'
  set Q := convexHull ℝ (range a) with hQ
  set c := fiberFactor μ Q with hc
  have hc0 : 0 < c := fiberFactor_pos μ ha
  have hQc : IsCompact Q := isCompact_convexHull_range a
  by_contra hv
  obtain ⟨f, u, hfu, huf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (isPolytope_secondaryImage μ a fun i => c • p i).isCompact.isClosed hv
  obtain ⟨T, hT, hTS⟩ := (regularSubdivision a fun i => f (p i)).exists_isTriangulation_le
  have h1 : f (gkzPoint μ a (fun i => c • p i) T) = c * lowerHullIntegral μ a (fun i => f (p i)) := by
    rw [← (lowerHullIntegral_eq_iff μ ha hT _).2 hTS, mul_sum]
    have := apply_gkzPoint (a := a) (p := fun i => c • p i) (T := T) μ (f : V →ₗ[ℝ] ℝ)
    simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul] at this
    rw [this]
    exact sum_congr rfl fun i _ => by ring
  have h2 := huf _ (subset_convexHull ℝ _ ⟨T, hT, rfl⟩ :
    gkzPoint μ a (fun i => c • p i) T ∈ secondaryImage μ a fun i => c • p i)
  rw [h1] at h2
  have h3 : c * lowerHullIntegral μ a (fun i => f (p i)) ≤ f (⨍ x in Q, γ x ∂μ) := by
    rw [setAverage_eq, map_smul, ← ContinuousLinearMap.integral_comp_comm f hγ, smul_eq_mul, hc,
      fiberFactor, lowerHullIntegral, mul_inv]
    have hd : (finrank ℝ E : ℝ) + 1 ≠ 0 := by positivity
    have : ((finrank ℝ E : ℝ) + 1)⁻¹ * (μ.real Q)⁻¹ * (((finrank ℝ E : ℝ) + 1) *
        ∫ x in Q, lowerHull a (fun i => f (p i)) x ∂μ) =
        (μ.real Q)⁻¹ * ∫ x in Q, lowerHull a (fun i => f (p i)) x ∂μ := by
      field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine setIntegral_mono_on_ae ((continuousOn_lowerHull a _).integrableOn_compact hQc)
      (f.integrable_comp hγ) hQc.measurableSet ?_
    filter_upwards [hsec] with x hx hxQ
    have := lowerHull_le_apply (π := π) (f : V →ₗ[ℝ] ℝ) (hx hxQ).1
    rwa [(hx hxQ).2] at this
  linarith

/-- **The fiber polytope is a linear image of the secondary polytope** of the projected points, up
to a factor. -/
theorem fiberPolytope_eq_secondaryImage (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    fiberPolytope μ (convexHull ℝ (range p)) π = secondaryImage μ (fun i => π (p i))
      fun i => fiberFactor μ (convexHull ℝ (range fun i => π (p i))) • p i := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_
    (convex_fiberPolytope μ (isCompact_convexHull_range p) (convex_convexHull ℝ _)))
  · rintro _ ⟨γ, hγ, rfl⟩
    have hc := hγ.continuousOn
    rw [image_convexHull_range] at hc ⊢
    refine average_mem_smul_secondaryImage μ ha
      (hc.integrableOn_compact (isCompact_convexHull_range _)) (.of_forall fun x hx => ?_)
    rw [← image_convexHull_range] at hx
    exact ⟨hγ.mem hx, hγ.map_eq hx⟩
  · rintro _ ⟨T, hT, rfl⟩
    have := gkzPoint_mem_fiberPolytope μ (p := p) (π := π) hT
    rw [gkzPoint, smul_sum] at this
    rw [gkzPoint]
    simp_rw [smul_comm _ (fiberFactor μ _)]
    exact this

/-- Integrable sections, defined almost everywhere, have the same averages as continuous sections.
-/
theorem average_mem_fiberPolytope (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) {γ : E → V}
    (hγ : IntegrableOn γ (π '' convexHull ℝ (range p)) μ)
    (hsec : ∀ᵐ x ∂μ, x ∈ π '' convexHull ℝ (range p) → γ x ∈ convexHull ℝ (range p) ∧ π (γ x) = x) :
    ⨍ x in π '' convexHull ℝ (range p), γ x ∂μ ∈ fiberPolytope μ (convexHull ℝ (range p)) π := by
  rw [fiberPolytope_eq_secondaryImage μ ha]
  rw [image_convexHull_range] at hγ hsec ⊢
  exact average_mem_smul_secondaryImage μ ha hγ hsec

theorem isPolytope_fiberPolytope (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    Convex.IsPolytope (fiberPolytope μ (convexHull ℝ (range p)) π) := by
  rw [fiberPolytope_eq_secondaryImage μ ha]
  exact isPolytope_secondaryImage μ _ _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
theorem isCoherent_smul_iff {a : ι → E} {S : Subdivision a} {c : ℝ} (hc : 0 < c) :
    S.IsCoherent (fun i => c • p i) ↔ S.IsCoherent p := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨c • f, ?_⟩
    simp
  · rintro ⟨f, rfl⟩
    refine ⟨c⁻¹ • f, ?_⟩
    simp [hc.ne']

/-- **The theorem of Billera and Sturmfels**: the nonempty faces of the fiber polytope are the
coherent subdivisions of the projected points, ordered by refinement. -/
noncomputable def fiberFaceOrderIso (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    {S : Subdivision fun i => π (p i) // S.IsCoherent p} ≃o
      {F : Set V // F ∈ PaperLib.polytopeFaces (fiberPolytope μ (convexHull ℝ (range p)) π)} :=
  let e : {S : Subdivision fun i => π (p i) // S.IsCoherent p} ≃o {S : Subdivision fun i => π (p i) //
      S.IsCoherent fun i => fiberFactor μ (convexHull ℝ (range fun i => π (p i))) • p i} :=
    ⟨Equiv.subtypeEquivRight fun _ => (isCoherent_smul_iff (fiberFactor_pos μ ha)).symm, Iff.rfl⟩
  (e.trans (secondaryImageFaceOrderIso μ _ ha)).trans
    (Set.orderIsoOfEq _ _ (by rw [fiberPolytope_eq_secondaryImage μ ha]))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The cells of a coherent subdivision are the projections of faces of the polytope: the convex
hull of the points `p i` with `i` in the cell is a face, and the cell consists of all labels of
points on this face. -/
theorem isFace_convexHull_of_mem_cells (hS : S.IsCoherent p) {C : Finset ι} (hC : C ∈ S.cells) :
    Convex.IsFace (convexHull ℝ (range p)) (convexHull ℝ (p '' (C : Set ι))) ∧
      ∀ i, p i ∈ convexHull ℝ (p '' (C : Set ι)) → i ∈ C := by
  obtain ⟨f, rfl⟩ := hS
  obtain ⟨hne, ℓ, hℓ, hCℓ⟩ := hC
  -- the functional `f - ℓ ∘ π` is minimal on the face
  let g : V →ᵃ[ℝ] ℝ := f.toAffineMap - ℓ.comp π.toAffineMap
  have hg (z : V) : g z = f z - ℓ (π z) := rfl
  have hlin (z : V) : g z = g.linear z + g 0 := by
    have := g.map_vadd 0 z
    simpa using this
  have hnn : ∀ z ∈ convexHull ℝ (range p), 0 ≤ g z := by
    intro z hz
    obtain ⟨w, hw⟩ := mem_convexHull_range_iff.1 hz
    rw [hw.affineMap_eq g]
    exact sum_nonneg fun i _ => mul_nonneg (hw.nonneg i) (by rw [hg]; linarith [hℓ i])
  have h0 (z : V) : z ∈ convexHull ℝ (p '' (C : Set ι)) ↔ z ∈ convexHull ℝ (range p) ∧ g z = 0 := by
    constructor
    · intro hz
      refine ⟨convexHull_mono (Set.image_subset_range p _) hz, ?_⟩
      obtain ⟨w, hw, hwC⟩ := mem_convexHull_image_iff.1 hz
      rw [hw.affineMap_eq g]
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : w i = 0
      · simp [hi]
      · rw [hg, (hCℓ i).1 (hwC i hi), sub_self, mul_zero]
    · rintro ⟨hz, hz0⟩
      obtain ⟨w, hw⟩ := mem_convexHull_range_iff.1 hz
      refine mem_convexHull_image_iff.2 ⟨w, hw, fun i hi => (hCℓ i).2 ?_⟩
      rw [hw.affineMap_eq g, sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hw.nonneg i) (by rw [hg]; linarith [hℓ i])] at hz0
      have := (mul_eq_zero.1 (hz0 i (mem_univ i))).resolve_left hi
      rw [hg] at this
      linarith
  refine ⟨fun _ => ⟨-LinearMap.toContinuousLinearMap g.linear, ?_⟩, fun i hi => (hCℓ i).2 ?_⟩
  · obtain ⟨j, hj⟩ := hne
    have hj' := (h0 (p j)).1 (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
    ext z
    rw [h0]
    refine and_congr_right fun hz => ⟨fun hz0 y hy => ?_, fun H => ?_⟩
    · have := hnn y hy
      rw [hlin] at this hz0
      simp only [neg_apply, LinearMap.coe_toContinuousLinearMap']
      linarith
    · have h1 := H (p j) hj'.1
      have h2 := hj'.2
      have h3 := hnn z hz
      rw [hlin] at h2 h3 ⊢
      simp only [neg_apply, LinearMap.coe_toContinuousLinearMap'] at h1
      linarith
  · have := ((h0 (p i)).1 hi).2
    rw [hg] at this
    linarith

/-! ### The dimension -/

omit [FiniteDimensional ℝ V] in
/-- The direction space of a finite set of points in terms of weights. -/
theorem mem_vectorSpan_range_iff {v : V} :
    v ∈ vectorSpan ℝ (range p) ↔ ∃ z : ι → ℝ, ∑ i, z i = 0 ∧ ∑ i, z i • p i = v := by
  classical
  constructor
  · intro hv
    rw [vectorSpan] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := hv
      exact ⟨Pi.single i 1 - Pi.single j 1, by simp, by simp [sub_smul, Pi.single_apply]⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨y, h1, rfl⟩ := hu
      obtain ⟨z, h2, rfl⟩ := hv
      exact ⟨y + z, by simp [sum_add_distrib, h1, h2], by simp [add_smul, sum_add_distrib]⟩
    | smul c v _ hv =>
      obtain ⟨z, h2, rfl⟩ := hv
      exact ⟨c • z, by simp [← mul_sum, h2], by simp [mul_smul, smul_sum]⟩
  · rintro ⟨z, hz, rfl⟩
    rcases isEmpty_or_nonempty ι with h | ⟨⟨j⟩⟩
    · simp
    have : ∑ i, z i • p i = ∑ i, z i • (p i - p j) := by
      simp [smul_sub, ← sum_smul, hz]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem map_dependences (p : ι → V) (π : V →ₗ[ℝ] E) {c : ℝ} (hc : c ≠ 0) :
    (dependences fun i => π (p i)).map (Fintype.linearCombination ℝ fun i => c • p i) =
      vectorSpan ℝ (range p) ⊓ LinearMap.ker π := by
  have hsmul (z : ι → ℝ) : Fintype.linearCombination ℝ (fun i => c • p i) z = c • ∑ i, z i • p i := by
    rw [Fintype.linearCombination_apply, smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _
  have hspan := fun v => mem_vectorSpan_range_iff (p := p) (v := v)
  ext v
  rw [Submodule.mem_map, Submodule.mem_inf, hspan, LinearMap.mem_ker]
  constructor
  · rintro ⟨z, ⟨hz0, hz⟩, rfl⟩
    rw [hsmul]
    refine ⟨⟨c • z, by simp [← mul_sum, hz0], by simp [mul_smul, smul_sum]⟩, ?_⟩
    rw [map_smul, map_sum]
    simp_rw [map_smul]
    rw [hz, smul_zero]
  · rintro ⟨⟨z, hz0, rfl⟩, hz⟩
    refine ⟨c⁻¹ • z, ⟨by simp [← mul_sum, hz0], ?_⟩, ?_⟩
    · rw [map_sum] at hz
      simp_rw [map_smul] at hz
      simp [mul_smul, ← smul_sum, hz]
    · rw [hsmul]
      simp [mul_smul, ← smul_sum, hc]

/-- **The dimension of the fiber polytope** is `dim P - dim (π '' P)`. -/
theorem affineDim_fiberPolytope (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    Convex.affineDim (fiberPolytope μ (convexHull ℝ (range p)) π) + finrank ℝ E =
      Convex.affineDim (convexHull ℝ (range p)) := by
  have hc := (fiberFactor_pos μ ha).ne'
  set W := vectorSpan ℝ (range p) with hW
  have h1 : vectorSpan ℝ (fiberPolytope μ (convexHull ℝ (range p)) π) = W ⊓ LinearMap.ker π := by
    have h := AffineMap.map_vectorSpan (s := secondaryPolytope μ fun i => π (p i))
      (Fintype.linearCombination ℝ
        fun i => fiberFactor μ (convexHull ℝ (range fun i => π (p i))) • p i).toAffineMap
    rw [LinearMap.toAffineMap_linear, vectorSpan_secondaryPolytope μ ha, map_dependences p π hc] at h
    rw [fiberPolytope_eq_secondaryImage μ ha, secondaryImage_eq_image]
    exact h.symm
  have h2 : W.map π = ⊤ := by
    have h := AffineMap.map_vectorSpan (s := range p) π.toAffineMap
    rw [LinearMap.toAffineMap_linear] at h
    rw [hW, h, ← direction_affineSpan]
    have : π.toAffineMap '' range p = range fun i => π (p i) := by rw [← Set.range_comp]; rfl
    rw [this, ha, AffineSubspace.direction_top]
  have h3 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W)
  rw [LinearMap.range_domRestrict, h2, finrank_top, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h3
  rw [Convex.affineDim, h1, Convex.affineDim, ← direction_affineSpan ℝ (convexHull ℝ (range p)),
    affineSpan_convexHull, direction_affineSpan, ← hW]
  omega

/-! ### The secondary polytope as a fiber polytope -/

omit [FiniteDimensional ℝ V] in
open scoped Classical in
/-- **The secondary polytope is a fiber polytope**: for the standard simplex and the linear map that
sends its vertices to the points of the configuration, the fiber polytope is the secondary polytope,
multiplied by a positive factor. -/
theorem fiberPolytope_simplex (a : ι → E) (ha : affineSpan ℝ (range a) = ⊤) :
    fiberPolytope μ (convexHull ℝ (range fun i => (Pi.single i 1 : ι → ℝ)))
        (Fintype.linearCombination ℝ a) =
      fiberFactor μ (convexHull ℝ (range a)) • secondaryPolytope μ a := by
  have h (i : ι) : Fintype.linearCombination ℝ a (Pi.single i 1) = a i := by
    simp [Fintype.linearCombination_apply, Pi.single_apply]
  have h' : (fun i => Fintype.linearCombination ℝ a (Pi.single i 1)) = a := funext h
  have key := fiberPolytope_eq_secondaryImage μ (p := fun i => (Pi.single i 1 : ι → ℝ))
    (π := Fintype.linearCombination ℝ a) (by rw [h']; exact ha)
  rw [h'] at key
  rw [key, secondaryPolytope, ← convexHull_smul, secondaryImage, ← Set.image_smul, Set.image_image]
  congr 1
  refine Set.image_congr fun T _ => ?_
  rw [← gkzPoint_single, gkzPoint, gkzPoint, smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

end TopComb.FiberPolytopes
