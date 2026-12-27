module

public import TopComb.FiberPolytopes.CoherentSections
public import TopComb.Polytopes.LowerFaces
public import Mathlib.Analysis.Convex.Integral

/-!
# Fiber polytopes in simple cases

Let `P` be a polytope and `π` a linear map with `Q = π(P)`. The point `q₀ = ⨍ x in Q, x ∂μ` is the
barycenter of `Q`.

* `TopComb.FiberPolytopes.fiberPolytope_eq_self`: if `Q` is a point, the fiber polytope is `P`.
* `TopComb.FiberPolytopes.fiberPolytope_prod`: the fiber polytope of the projection `R × Q → Q` is
  `R × {q₀}`.
* `TopComb.FiberPolytopes.fiberPolytope_id`: the fiber polytope of the identity of `Q` is `{q₀}`;
  `TopComb.FiberPolytopes.exists_fiberPolytope_eq_singleton`: if `dim P = dim Q`, the fiber polytope
  is the point of `P` over `q₀`.
* `TopComb.FiberPolytopes.fiberPolytope_fst_eq_segment`: for a polytope `P` of full dimension in
  `E × ℝ` and the projection to `E`, **the fiber polytope is the segment between the averages of the
  lower envelope and of the upper envelope of `P`**. The graph of the lower envelope is the union of
  the lower faces of `P` (`TopComb.FiberPolytopes.graph_lowerEnvelope`), and the graph of the upper
  envelope is the union of the upper faces (`TopComb.FiberPolytopes.graph_upperEnvelope`).

## References

* L. Billera, B. Sturmfels, *Fiber polytopes* (1992).
* G. M. Ziegler, *Lectures on Polytopes*, Section 9.2.
-/

@[expose] public section

open MeasureTheory Module Set Convex Pointwise TopComb.Polytopes TopComb.Subdivisions

namespace TopComb.FiberPolytopes

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **The projection to a point**: if the target of `π` is a point, the fiber polytope is `P`. -/
theorem fiberPolytope_eq_self [Subsingleton E] {P : Set V} (hP : P.Nonempty) (π : V →ₗ[ℝ] E) :
    fiberPolytope μ P π = P := by
  have huniv : π '' P = univ := by
    obtain ⟨x, hx⟩ := hP
    exact eq_univ_of_forall fun y => ⟨x, hx, Subsingleton.elim _ _⟩
  have hne : μ univ ≠ 0 := (isOpen_univ.measure_pos μ univ_nonempty).ne'
  have hfin : μ (univ : Set E) ≠ ⊤ := by
    have : (univ : Set E) = {0} := Set.eq_singleton_iff_unique_mem.2
      ⟨mem_univ _, fun _ _ => Subsingleton.elim _ _⟩
    rw [this]
    exact isCompact_singleton.measure_lt_top.ne
  have havg (γ : E → V) : ⨍ x in π '' P, γ x ∂μ = γ 0 := by
    have hγ : γ = fun _ => γ 0 := funext fun x => congrArg γ (Subsingleton.elim x 0)
    have := FiniteDimensional.completeSpace ℝ V
    rw [huniv, hγ, setAverage_const hne hfin]
  ext v
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [havg]
    exact hγ.mem (huniv ▸ mem_univ _)
  · intro hv
    exact ⟨fun _ => v, ⟨continuousOn_const, fun _ => hv, fun _ => Subsingleton.elim _ _⟩, havg _⟩

/-! ### Products -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [μ.IsAddHaarMeasure] in
/-- Linear maps commute with averages. -/
theorem map_setAverage {γ : E → V} {Q : Set E} (hγ : IntegrableOn γ Q μ) (L : V →L[ℝ] W) :
    L (⨍ x in Q, γ x ∂μ) = ⨍ x in Q, L (γ x) ∂μ := by
  have := FiniteDimensional.completeSpace ℝ V
  have := FiniteDimensional.completeSpace ℝ W
  rw [setAverage_eq, setAverage_eq, map_smul, L.integral_comp_comm hγ]

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A set with interior points has positive measure. -/
theorem measure_pos_of_interior {Q : Set E} (hQ : (interior Q).Nonempty) : μ Q ≠ 0 :=
  ((isOpen_interior.measure_pos μ hQ).trans_le (measure_mono interior_subset)).ne'

/-- **The projection of a product**: the fiber polytope of `R × Q → Q` is the translate `R × {q₀}`
of `R`, where `q₀` is the barycenter of `Q`. -/
theorem fiberPolytope_prod {R : Set W} {Q : Set E} (hR : IsPolytope R) (hne : R.Nonempty)
    (hQ : IsPolytope Q) (hint : (interior Q).Nonempty) :
    fiberPolytope μ (R ×ˢ Q) (LinearMap.snd ℝ W E) = R ×ˢ {⨍ x in Q, x ∂μ} := by
  have himg : LinearMap.snd ℝ W E '' R ×ˢ Q = Q := snd_image_prod hne Q
  have hQc := hQ.isCompact
  have hpos := measure_pos_of_interior μ hint
  ext v
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [himg]
    have hc : ContinuousOn γ Q := himg ▸ hγ.continuousOn
    have hmem {x : E} (hx : x ∈ Q) : γ x ∈ R ×ˢ Q := hγ.mem (himg.symm ▸ hx)
    have hi := hc.integrableOn_compact (μ := μ) hQc
    refine ⟨?_, ?_⟩
    · have h1 := map_setAverage μ hi (ContinuousLinearMap.fst ℝ W E)
      refine (show (⨍ x in Q, γ x ∂μ).1 = ⨍ x in Q, (γ x).1 ∂μ from h1) ▸ ?_
      refine _root_.Convex.set_average_mem hR.convex hR.isCompact.isClosed hpos
        hQc.measure_lt_top.ne ?_ ?_
      · exact (ae_restrict_iff' hQc.measurableSet).2 (.of_forall fun x hx => (hmem hx).1)
      · exact (continuous_fst.comp_continuousOn hc).integrableOn_compact hQc
    · have h1 := map_setAverage μ hi (ContinuousLinearMap.snd ℝ W E)
      refine (show (⨍ x in Q, γ x ∂μ).2 = ⨍ x in Q, (γ x).2 ∂μ from h1).trans ?_
      rw [setAverage_eq, setAverage_eq]
      congr 1
      exact setIntegral_congr_fun hQc.measurableSet fun x hx => hγ.map_eq (himg.symm ▸ hx)
  · rintro ⟨hr, hq⟩
    have hc : Continuous fun x : E => (v.1, x) := by fun_prop
    have hi := hc.continuousOn.integrableOn_compact (μ := μ) hQc
    refine ⟨fun x => (v.1, x), ⟨hc.continuousOn, fun hx => ⟨hr, himg ▸ hx⟩, fun _ => rfl⟩, ?_⟩
    rw [himg]
    refine Prod.ext ?_ ?_
    · refine (map_setAverage μ hi (ContinuousLinearMap.fst ℝ W E)).trans ?_
      have := FiniteDimensional.completeSpace ℝ W
      exact setAverage_const hpos hQc.measure_lt_top.ne v.1
    · exact (map_setAverage μ hi (ContinuousLinearMap.snd ℝ W E)).trans hq.symm

/-! ### Equal dimensions -/

/-- **The identity**: the fiber polytope of the identity of `Q` is the barycenter of `Q`. -/
theorem fiberPolytope_id {Q : Set E} (hQ : IsPolytope Q) :
    fiberPolytope μ Q LinearMap.id = {⨍ x in Q, x ∂μ} := by
  have himg : (LinearMap.id : E →ₗ[ℝ] E) '' Q = Q := image_id Q
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨id, ⟨continuousOn_id, fun hx => himg ▸ hx,
    fun _ => rfl⟩, by rw [himg]; rfl⟩, fun v hv => ?_⟩
  have := map_eq_average_of_mem_fiberPolytope μ hQ.isCompact hv
  rwa [himg] at this

/-- The fiber polytope is not empty. -/
theorem fiberPolytope_nonempty {ι : Type*} [Fintype ι] {p : ι → V} {π : V →ₗ[ℝ] E}
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    (fiberPolytope μ (convexHull ℝ (range p)) π).Nonempty := by
  rw [fiberPolytope_eq_secondaryImage μ ha]
  exact secondaryImage_nonempty μ _ _

/-- The fiber polytope is contained in `P`. -/
theorem fiberPolytope_subset {ι : Type*} [Fintype ι] {p : ι → V} {π : V →ₗ[ℝ] E}
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    fiberPolytope μ (convexHull ℝ (range p)) π ⊆ convexHull ℝ (range p) := by
  have hP : IsCompact (convexHull ℝ (range p)) := isCompact_convexHull_range p
  have hQ : IsCompact (π '' convexHull ℝ (range p)) := hP.image π.continuous_of_finiteDimensional
  rintro _ ⟨γ, hγ, rfl⟩
  have hpos : μ (π '' convexHull ℝ (range p)) ≠ 0 := fun h => by
    have := measureReal_image_pos μ ha
    rw [measureReal_def, h] at this
    simp at this
  exact _root_.Convex.set_average_mem (convex_convexHull ℝ _) hP.isClosed hpos hQ.measure_lt_top.ne
    ((ae_restrict_iff' hQ.measurableSet).2 (.of_forall fun x hx => hγ.mem hx))
    (hγ.continuousOn.integrableOn_compact hQ)

/-- **Equal dimensions**: if `dim P = dim Q`, the fiber polytope is a point, the point of `P` over
the barycenter of `Q`. -/
theorem exists_fiberPolytope_eq_singleton {ι : Type*} [Fintype ι] {p : ι → V} {π : V →ₗ[ℝ] E}
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (hd : affineDim (convexHull ℝ (range p)) = finrank ℝ E) :
    ∃ v ∈ convexHull ℝ (range p), π v = ⨍ x in π '' convexHull ℝ (range p), x ∂μ ∧
      fiberPolytope μ (convexHull ℝ (range p)) π = {v} := by
  obtain ⟨v, hv⟩ := fiberPolytope_nonempty μ ha
  have h1 := affineDim_fiberPolytope μ ha
  have h2 := affineDim_eq_zero_iff_subsingleton.1 (by omega :
    affineDim (fiberPolytope μ (convexHull ℝ (range p)) π) = 0)
  exact ⟨v, fiberPolytope_subset μ ha hv,
    map_eq_average_of_mem_fiberPolytope μ (isCompact_convexHull_range p) hv,
    h2.eq_singleton_of_mem hv⟩

/-- **Codimension one**: if `dim P = dim Q + 1`, the fiber polytope is a segment between two
different points. -/
theorem exists_fiberPolytope_eq_segment {ι : Type*} [Fintype ι] {p : ι → V} {π : V →ₗ[ℝ] E}
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (hd : affineDim (convexHull ℝ (range p)) = finrank ℝ E + 1) :
    ∃ v w, v ≠ w ∧ fiberPolytope μ (convexHull ℝ (range p)) π = segment ℝ v w := by
  have h1 := affineDim_fiberPolytope μ ha
  exact exists_eq_segment_of_affineDim_eq_one (isPolytope_fiberPolytope μ ha) (by omega)

/-! ### Lower and upper envelopes -/

section Envelopes

variable {P : Set (E × ℝ)}

/-- The upper envelope of a set in `E × ℝ`: the supremum of the heights of its points over `x`. -/
noncomputable def upperEnvelope (P : Set (E × ℝ)) (x : E) : ℝ := sSup {y | (x, y) ∈ P}

/-- A nonempty face `F` of `P` is an **upper face** if no point of `P` lies above a point of `F`. -/
def IsUpperFace (P F : Set (E × ℝ)) : Prop :=
  IsFace P F ∧ F.Nonempty ∧ ∀ q ∈ F, ∀ t : ℝ, 0 < t → (q.1, q.2 + t) ∉ P

/-- The reflection of the last coordinate. -/
def reflectLast (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.neg ℝ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[simp] theorem reflectLast_apply (q : E × ℝ) : reflectLast E q = (q.1, -q.2) := rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem mem_image_reflectLast {q : E × ℝ} : q ∈ reflectLast E '' P ↔ (q.1, -q.2) ∈ P := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · exact fun h => ⟨_, h, by simp⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem isPolytope_image_reflectLast (hP : IsPolytope P) : IsPolytope (reflectLast E '' P) :=
  hP.image_linearMap (reflectLast E).toLinearMap

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem upperEnvelope_eq (P : Set (E × ℝ)) (x : E) :
    upperEnvelope P x = -lowerEnvelope (reflectLast E '' P) x := by
  have h : {y | (x, y) ∈ P} = -{y | (x, y) ∈ reflectLast E '' P} := by
    ext y
    change (x, y) ∈ P ↔ (x, -y) ∈ reflectLast E '' P
    rw [mem_image_reflectLast, neg_neg]
  rw [upperEnvelope, h, lowerEnvelope, Real.sInf_def, neg_neg]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem fst_image_reflectLast (P : Set (E × ℝ)) :
    Prod.fst '' (reflectLast E '' P) = Prod.fst '' P := by
  rw [image_image]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The upper envelope is the maximum of the heights of the points of the polytope over `x`. -/
theorem isGreatest_upperEnvelope (hP : IsPolytope P) {x : E} (hx : x ∈ Prod.fst '' P) :
    IsGreatest {y | (x, y) ∈ P} (upperEnvelope P x) := by
  have h := isLeast_lowerEnvelope (isPolytope_image_reflectLast hP) (x := x)
    (by rwa [fst_image_reflectLast])
  rw [upperEnvelope_eq]
  refine ⟨mem_image_reflectLast.1 h.1, fun y hy => ?_⟩
  exact le_neg_of_le_neg (h.2 (mem_image_reflectLast.2 (by simpa using hy)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The graph of the lower envelope is the union of the lower faces.** -/
theorem graph_lowerEnvelope (hP : IsPolytope P) :
    (fun x => (x, lowerEnvelope P x)) '' (Prod.fst '' P) = ⋃₀ {F | IsLowerFace P F} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨F, hF, q, hq, rfl⟩ := exists_isLowerFace_of_mem hP hx
    have h1 := isLeast_lowerEnvelope hP hx
    refine ⟨F, hF, ?_⟩
    exact (Prod.ext rfl (le_antisymm (h1.2 (hF.1.subset hq)) (hF.snd_le hq h1.1)) :
      (q.1, lowerEnvelope P q.1) = q) ▸ hq
  · rintro ⟨F, hF, hq⟩
    have hx : q.1 ∈ Prod.fst '' P := ⟨q, hF.1.subset hq, rfl⟩
    have h1 := isLeast_lowerEnvelope hP hx
    exact ⟨q.1, hx, Prod.ext rfl (le_antisymm (h1.2 (hF.1.subset hq)) (hF.snd_le hq h1.1))⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem isLowerFace_image_reflectLast {F : Set (E × ℝ)} :
    IsLowerFace (reflectLast E '' P) (reflectLast E '' F) ↔ IsUpperFace P F := by
  have h1 : IsFace (reflectLast E '' P) (reflectLast E '' F) ↔ IsFace P F :=
    isFace_image_affineEquiv_iff (reflectLast E).toLinearEquiv.toAffineEquiv P F
  refine and_congr h1 (and_congr image_nonempty ?_)
  rw [forall_mem_image]
  refine forall₂_congr fun q _ => forall₂_congr fun t _ => ?_
  rw [mem_image_reflectLast]
  simp only [reflectLast_apply, neg_sub, sub_neg_eq_add, add_comm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The graph of the upper envelope is the union of the upper faces.** -/
theorem graph_upperEnvelope (hP : IsPolytope P) :
    (fun x => (x, upperEnvelope P x)) '' (Prod.fst '' P) = ⋃₀ {F | IsUpperFace P F} := by
  have h := graph_lowerEnvelope (isPolytope_image_reflectLast hP)
  rw [fst_image_reflectLast] at h
  have h1 : (fun x => (x, upperEnvelope P x)) '' (Prod.fst '' P) =
      reflectLast E '' ⋃₀ {F | IsLowerFace (reflectLast E '' P) F} := by
    rw [← h, image_image (reflectLast E)]
    exact image_congr fun x _ => congrArg (Prod.mk x) (upperEnvelope_eq P x)
  rw [h1]
  ext q
  constructor
  · rintro ⟨r, ⟨F, hF, hr⟩, rfl⟩
    have h2 : reflectLast E '' (reflectLast E '' F) = F := by
      rw [image_image]
      simp
    rw [← h2] at hF
    exact ⟨_, isLowerFace_image_reflectLast.1 hF, r, hr, rfl⟩
  · rintro ⟨F, hF, hq⟩
    exact ⟨(q.1, -q.2), ⟨_, isLowerFace_image_reflectLast.2 hF, q, hq, rfl⟩, by simp⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The lower envelope is continuous on the projection of the polytope. -/
theorem continuousOn_lowerEnvelope (hP : IsPolytope P) :
    ContinuousOn (lowerEnvelope P) (Prod.fst '' P) := by
  obtain ⟨s, hs⟩ := hP
  let p : s → E × ℝ := (↑)
  have hp : convexHull ℝ (range p) = P := by rw [← hs]; exact congrArg _ Subtype.range_coe
  have h1 : Prod.fst '' P = convexHull ℝ (range fun i => (p i).1) := by
    rw [← hp]
    exact image_convexHull_range p (LinearMap.fst ℝ E ℝ)
  rw [h1]
  refine (continuousOn_lowerHull (fun i => (p i).1) fun i => (p i).2).congr fun x _ => ?_
  rw [lowerEnvelope, lowerHull]
  congr 1
  ext y
  rw [mem_ofPred_eq, ← hp, mem_convexHull_range_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ⟨hw.nonneg, hw.sum_eq, ?_⟩, ?_⟩
    · have := congrArg Prod.fst hw.sum_smul
      rwa [Prod.fst_sum] at this
    · have := congrArg Prod.snd hw.sum_smul
      rwa [Prod.snd_sum] at this
  · rintro ⟨w, hw, h2⟩
    refine ⟨w, hw.nonneg, hw.sum_eq, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_sum]
      exact hw.sum_smul
    · rw [Prod.snd_sum]
      exact h2

omit [MeasurableSpace E] [BorelSpace E] in
/-- The upper envelope is continuous on the projection of the polytope. -/
theorem continuousOn_upperEnvelope (hP : IsPolytope P) :
    ContinuousOn (upperEnvelope P) (Prod.fst '' P) := by
  have h := (continuousOn_lowerEnvelope (isPolytope_image_reflectLast hP)).neg
  rw [fst_image_reflectLast] at h
  exact h.congr fun x _ => upperEnvelope_eq P x

/-- **The fiber polytope in codimension one**: for a polytope `P` of full dimension in `E × ℝ` and
the projection to `E`, the fiber polytope is the segment between the average of the lower envelope
and the average of the upper envelope. The two averages are different points over the barycenter of
the projection. -/
theorem fiberPolytope_fst_eq_segment (hP : IsPolytope P) (hint : (interior P).Nonempty) :
    fiberPolytope μ P (LinearMap.fst ℝ E ℝ) =
        segment ℝ (⨍ x in Prod.fst '' P, (x, lowerEnvelope P x) ∂μ)
          (⨍ x in Prod.fst '' P, (x, upperEnvelope P x) ∂μ) ∧
      ⨍ x in Prod.fst '' P, (x, lowerEnvelope P x) ∂μ ≠
        ⨍ x in Prod.fst '' P, (x, upperEnvelope P x) ∂μ := by
  have hQ : IsCompact (Prod.fst '' P) := hP.isCompact.image continuous_fst
  set Q := Prod.fst '' P with hQdef
  have hl := continuousOn_lowerEnvelope hP
  have hu := continuousOn_upperEnvelope hP
  have hsec (g : E → ℝ) (hg : ContinuousOn g Q) (hmem : ∀ x ∈ Q, (x, g x) ∈ P) :
      IsSection P (LinearMap.fst ℝ E ℝ) fun x => (x, g x) :=
    ⟨continuousOn_id.prodMk hg, fun hx => hmem _ hx, fun _ => rfl⟩
  have h1 : ⨍ x in Q, (x, lowerEnvelope P x) ∂μ ∈ fiberPolytope μ P (LinearMap.fst ℝ E ℝ) :=
    ⟨_, hsec _ hl fun x hx => (isLeast_lowerEnvelope hP hx).1, rfl⟩
  have h2 : ⨍ x in Q, (x, upperEnvelope P x) ∂μ ∈ fiberPolytope μ P (LinearMap.fst ℝ E ℝ) :=
    ⟨_, hsec _ hu fun x hx => (isGreatest_upperEnvelope hP hx).1, rfl⟩
  have hfst {v : E × ℝ} (hv : v ∈ fiberPolytope μ P (LinearMap.fst ℝ E ℝ)) :
      v.1 = ⨍ x in Q, x ∂μ := map_eq_average_of_mem_fiberPolytope μ hP.isCompact hv
  have hsnd {γ : E → E × ℝ} (hγ : ContinuousOn γ Q) :
      (⨍ x in Q, γ x ∂μ).2 = ⨍ x in Q, (γ x).2 ∂μ :=
    map_setAverage μ (hγ.integrableOn_compact hQ) (ContinuousLinearMap.snd ℝ E ℝ)
  have hmono {f g : E → ℝ} (hf : ContinuousOn f Q) (hg : ContinuousOn g Q)
      (h : ∀ x ∈ Q, f x ≤ g x) : ⨍ x in Q, f x ∂μ ≤ ⨍ x in Q, g x ∂μ := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (hf.integrableOn_compact hQ)
      (hg.integrableOn_compact hQ) hQ.measurableSet h) (inv_nonneg.2 measureReal_nonneg)
  have hseg : fiberPolytope μ P (LinearMap.fst ℝ E ℝ) =
      segment ℝ (⨍ x in Q, (x, lowerEnvelope P x) ∂μ) (⨍ x in Q, (x, upperEnvelope P x) ∂μ) := by
    refine Subset.antisymm (fun v hv => ?_)
      ((convex_fiberPolytope μ hP.isCompact hP.convex).segment_subset h1 h2)
    have h3 := hfst hv
    obtain ⟨γ, hγ, rfl⟩ := hv
    have hγc : ContinuousOn γ Q := hγ.continuousOn
    have hγx {x : E} (hx : x ∈ Q) : (x, (γ x).2) ∈ P := by
      have h4 : (γ x).1 = x := hγ.map_eq hx
      have h5 := hγ.mem hx
      rwa [show γ x = (x, (γ x).2) from Prod.ext h4 rfl] at h5
    have h4 := hmono hl (continuous_snd.comp_continuousOn hγc) fun x hx =>
      (isLeast_lowerEnvelope hP hx).2 (hγx hx)
    have h5 := hmono (continuous_snd.comp_continuousOn hγc) hu fun x hx =>
      (isGreatest_upperEnvelope hP hx).2 (hγx hx)
    have h6 := hsnd (continuousOn_id.prodMk hl)
    have h7 := hsnd (continuousOn_id.prodMk hu)
    have h8 := hsnd hγc
    have h9 : (⨍ x in Q, γ x ∂μ).2 ∈
        segment ℝ (⨍ x in Q, lowerEnvelope P x ∂μ) (⨍ x in Q, upperEnvelope P x ∂μ) := by
      rw [segment_eq_Icc (h4.trans h5), h8]
      exact ⟨h4, h5⟩
    obtain ⟨s, t, hs, ht, hst, h⟩ := h9
    refine ⟨s, t, hs, ht, hst, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hfst h1, hfst h2, ← add_smul, hst, one_smul]
      exact h3.symm
    · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd]
      exact (congrArg₂ (fun y z => s • y + t • z) h6 h7).trans h
  refine ⟨hseg, fun heq => ?_⟩
  -- the dimension of the fiber polytope is one
  obtain ⟨S, hS⟩ := hP
  let p : S → E × ℝ := (↑)
  have hp : convexHull ℝ (range p) = P := by rw [← hS]; exact congrArg _ Subtype.range_coe
  have ha : affineSpan ℝ (range fun i => LinearMap.fst ℝ E ℝ (p i)) = ⊤ := by
    rw [← interior_convexHull_nonempty_iff_affineSpan_eq_top, ← image_convexHull_range, hp]
    exact (hint.image Prod.fst).mono (interior_maximal (image_mono interior_subset)
      (isOpenMap_fst _ isOpen_interior))
  have hd := affineDim_fiberPolytope μ ha
  rw [hp, hseg, heq, segment_same, affineDim_eq_finrank hint, Module.finrank_prod,
    Module.finrank_self, affineDim_eq_zero_iff_subsingleton.2 subsingleton_singleton] at hd
  omega

end Envelopes

end TopComb.FiberPolytopes
