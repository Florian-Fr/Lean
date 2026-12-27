module

public import TopComb.FiberPolytopes.InducedSubdivisions
public import TopComb.Subdivisions.Section

/-!
# The vertices of fiber polytopes

Let `P` be the convex hull of finitely many points `p i`, let `π` be a linear map, and suppose that
the points `π (p i)` span the target of `π`. A section `γ` of the projection `P → π(P)` is
**coherent** if there is a linear functional `c` that has its unique minimum on every fiber of the
projection at the point of `γ`.

* `TopComb.FiberPolytopes.IsCoherentSection`: the definition.
* `TopComb.FiberPolytopes.extremePoints_fiberPolytope`: **the vertices of the fiber polytope are the
  averages of the coherent sections.**
* `TopComb.FiberPolytopes.IsCoherentSection.eqOn_of_average_eq`: a section with the same average as
  a coherent section is equal to it.
* `TopComb.FiberPolytopes.exists_isCoherentSection`: if the coherent subdivision for a functional is
  tight, then the functional has a unique minimum on every fiber; the minima form a coherent
  section, whose image is the union of the faces of the subdivision.
* `TopComb.FiberPolytopes.coe_fiberFaceOrderIso`: the face of the fiber polytope that belongs to the
  coherent subdivision for `c` is the face at which `c` is minimal.
* `TopComb.FiberPolytopes.tightCoherentEquiv`: **the vertices of the fiber polytope correspond to
  the tight coherent subdivisions.**

## References

* L. Billera, B. Sturmfels, *Fiber polytopes* (1992).
* G. M. Ziegler, *Lectures on Polytopes*, Section 9.1.
-/

@[expose] public section

open MeasureTheory Module TopComb.Subdivisions
open Set (range)

namespace TopComb.FiberPolytopes

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A section `γ` of the projection of `P` by `π` is **coherent** if there is a linear functional
`c` that has its unique minimum on the fiber of `P` over each point `x` at `γ x`. -/
def IsCoherentSection (P : Set V) (π : V →ₗ[ℝ] E) (γ : E → V) : Prop :=
  IsSection P π γ ∧ ∃ c : V →ₗ[ℝ] ℝ, ∀ y ∈ P, c y ≤ c (γ (π y)) → y = γ (π y)

variable {P : Set V} {π : V →ₗ[ℝ] E} {p : ι → V} {γ γ' : E → V} {c : V →ₗ[ℝ] ℝ}

/-! ### Sections of tight coherent subdivisions -/

/-- **The section of a tight coherent subdivision**: if the coherent subdivision for the functional
`c` is tight, then `c` has a unique minimum on every fiber, these minima form a section, and the
points of the faces of the subdivision are the values of this section. -/
theorem exists_isCoherentSection [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hS : (regularSubdivision (fun i => π (p i)) fun i => c (p i)).IsTight p) :
    ∃ γ : E → V, IsSection (convexHull ℝ (range p)) π γ ∧
      (∀ y ∈ convexHull ℝ (range p), c y ≤ c (γ (π y)) → y = γ (π y)) ∧
      ∀ C ∈ (regularSubdivision (fun i => π (p i)) fun i => c (p i)).cells,
        ∀ y ∈ convexHull ℝ (p '' (C : Set ι)), y = γ (π y) := by
  set a : ι → E := fun i => π (p i) with ha
  set S := regularSubdivision a fun i => c (p i) with hSdef
  obtain ⟨T, hT, hTS⟩ := S.exists_isTriangulation_le
  have hc := Subdivision.continuousOn_coords hT
  -- the points of the section
  have hmem {x : E} (hx : x ∈ convexHull ℝ (range a)) :
      ∃ D ∈ S.cells, ∀ i, T.coords x i ≠ 0 → i ∈ D := by
    obtain ⟨C, hC, hxC⟩ := T.exists_mem_cells_coords hx
    obtain ⟨D, hD, hCD⟩ := hTS C hC
    exact ⟨D, hD, fun i hi => hCD (hxC i hi)⟩
  have hrep {y : V} {w : ι → ℝ} (hw : IsRep p w y) : IsRep a w (π y) :=
    ⟨hw.nonneg, hw.sum_eq, by rw [← hw.sum_smul, map_sum]; simp_rw [map_smul]; rfl⟩
  -- a point of a face of the subdivision is the point of the section
  have key {C : Finset ι} (hC : C ∈ S.cells) {y : V} (hy : y ∈ convexHull ℝ (p '' (C : Set ι))) :
      y = ∑ i, T.coords (π y) i • p i := by
    obtain ⟨w, hw, hwC⟩ := mem_convexHull_image_iff.1 hy
    have hx : π y ∈ convexHull ℝ (range a) := mem_convexHull_range_iff.2 ⟨w, hrep hw⟩
    have hr := T.isRep_coords hx
    obtain ⟨D, hD, hD'⟩ := hmem hx
    -- the face that carries `π y`
    obtain ⟨F, v, hF, hv, hvF⟩ := exists_carrier (mem_convexHull_image_iff.2 ⟨w, hrep hw, hwC⟩)
    have hne : F.Nonempty := by
      obtain ⟨i, hi⟩ := hv.exists_ne_zero
      exact ⟨i, (hvF i).1 hi⟩
    have hFS := S.mem_of_isCellFace hC hF hne
    have hFD := Subdivision.isCellFace_of_isRep hFS hD hv hvF hr hD'
    refine hS.eq_of_map_eq hFS (mem_convexHull_image_iff.2 ⟨w, hw, fun i hi =>
      hF.mem_of_isRep hv (fun i => (hvF i).1) (hrep hw) hwC i hi⟩)
      (mem_convexHull_image_iff.2 ⟨_, ⟨hr.nonneg, hr.sum_eq, rfl⟩, fun i hi =>
        hFD.mem_of_isRep hv (fun i => (hvF i).1) hr hD' i hi⟩) ?_
    rw [map_sum]
    simp_rw [map_smul]
    exact hr.sum_smul.symm
  refine ⟨fun x => ∑ i, T.coords x i • p i, ⟨?_, fun hx => ?_, fun hx => ?_⟩, fun y hy hle => ?_,
    fun C hC y hy => key hC hy⟩
  · rw [image_convexHull_range]
    fun_prop
  · rw [image_convexHull_range] at hx
    have := T.isRep_coords hx
    exact mem_convexHull_range_iff.2 ⟨_, this.nonneg, this.sum_eq, rfl⟩
  · rw [image_convexHull_range] at hx
    simp_rw [map_sum, map_smul]
    exact (T.isRep_coords hx).sum_smul
  · have hx : π y ∈ convexHull ℝ (range a) := image_convexHull_range p π ▸ ⟨y, hy, rfl⟩
    obtain ⟨w, hw⟩ := mem_convexHull_range_iff.1 hy
    have h1 : ∑ i, w i * c (p i) = lowerHull a (fun i => c (p i)) (π y) := by
      refine le_antisymm ?_ (lowerHull_le (hrep hw))
      rw [← (Subdivision.le_regularSubdivision_iff_coords hT).1 hTS _ hx]
      have h2 : c y = ∑ i, w i * c (p i) := by rw [← hw.sum_smul, map_sum]; simp
      have h3 : c (∑ i, T.coords (π y) i • p i) = ∑ i, T.coords (π y) i * c (p i) := by
        rw [map_sum]; simp
      rw [← h2, ← h3]
      exact hle
    obtain ⟨C, hC, hwC⟩ := (cost_eq_lowerHull_iff (hrep hw)).1 h1
    exact key hC (mem_convexHull_image_iff.2 ⟨w, hw, hwC⟩)

/-! ### Averages of coherent sections -/

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
/-- The projection of the polytope lies in the closure of its interior. -/
theorem image_convexHull_range_subset_closure (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    π '' convexHull ℝ (range p) ⊆ closure (interior (π '' convexHull ℝ (range p))) := by
  rw [image_convexHull_range]
  have h := convex_convexHull ℝ (range fun i => π (p i))
  rw [h.closure_interior_eq_closure_of_nonempty_interior
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 ha)]
  exact subset_closure

omit [BorelSpace E] [FiniteDimensional ℝ V] in
theorem measureReal_image_pos (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    0 < μ.real (π '' convexHull ℝ (range p)) := by
  have h := fiberFactor_pos μ ha
  rw [fiberFactor, inv_pos, ← image_convexHull_range] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- Let `γ` be a section at whose points the functional `c` has its unique minima on the fibers. If
the value of `c` at the average of a section `γ'` is not larger than at the average of `γ`, then the
two sections are equal. -/
theorem eqOn_of_average_le (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (hγ : IsSection (convexHull ℝ (range p)) π γ)
    (hc : ∀ y ∈ convexHull ℝ (range p), c y ≤ c (γ (π y)) → y = γ (π y))
    (hγ' : IsSection (convexHull ℝ (range p)) π γ')
    (h : c (⨍ x in π '' convexHull ℝ (range p), γ' x ∂μ) ≤
      c (⨍ x in π '' convexHull ℝ (range p), γ x ∂μ)) :
    Set.EqOn γ' γ (π '' convexHull ℝ (range p)) := by
  have hpos := measureReal_image_pos μ ha
  have hsub := image_convexHull_range_subset_closure ha
  set Q := π '' convexHull ℝ (range p) with hQdef
  have hQ : IsCompact Q :=
    (isCompact_convexHull_range p).image π.continuous_of_finiteDimensional
  let c' : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap c
  have hint (δ : E → V) (hδ : IsSection (convexHull ℝ (range p)) π δ) :
      IntegrableOn δ Q μ := hδ.continuousOn.integrableOn_compact hQ
  have hval (δ : E → V) (hδ : IsSection (convexHull ℝ (range p)) π δ) :
      c (⨍ x in Q, δ x ∂μ) = (μ.real Q)⁻¹ * ∫ x in Q, c (δ x) ∂μ := by
    rw [setAverage_eq, map_smul, smul_eq_mul]
    congr 1
    exact (c'.integral_comp_comm (hint δ hδ)).symm
  rw [hval γ' hγ', hval γ hγ] at h
  have h0 : ∫ x in Q, c (γ' x) ∂μ ≤ ∫ x in Q, c (γ x) ∂μ :=
    le_of_mul_le_mul_left h (inv_pos.2 hpos)
  have hle : ∀ x ∈ Q, c (γ x) ≤ c (γ' x) := fun x hx => by
    by_contra! hlt
    have h1 := hc (γ' x) (hγ'.mem hx) (by rw [hγ'.map_eq hx]; exact hlt.le)
    rw [hγ'.map_eq hx] at h1
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  have h1 : ∫ x in Q, (c (γ' x) - c (γ x)) ∂μ = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg hQ.measurableSet fun x hx => sub_nonneg.2 (hle x hx))
    exact (integral_sub (c'.integrable_comp (hint γ' hγ'))
      (c'.integrable_comp (hint γ hγ))).trans_le (sub_nonpos.2 h0)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae] at h1
  · refine Measure.eqOn_of_ae_eq (μ := μ) ?_ hγ'.continuousOn hγ.continuousOn hsub
    filter_upwards [h1, ae_restrict_mem hQ.measurableSet] with x h2 hx
    have h3 : c (γ' x) = c (γ x) := sub_eq_zero.1 h2
    have h4 := hc (γ' x) (hγ'.mem hx) (by rw [hγ'.map_eq hx]; exact h3.le)
    rwa [hγ'.map_eq hx] at h4
  · filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    exact sub_nonneg.2 (hle x hx)
  · exact (c'.integrable_comp (hint γ' hγ')).sub (c'.integrable_comp (hint γ hγ))

/-- **A coherent section is determined by its average.** -/
theorem IsCoherentSection.eqOn_of_average_eq (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (hγ : IsCoherentSection (convexHull ℝ (range p)) π γ)
    (hγ' : IsSection (convexHull ℝ (range p)) π γ')
    (h : ⨍ x in π '' convexHull ℝ (range p), γ' x ∂μ =
      ⨍ x in π '' convexHull ℝ (range p), γ x ∂μ) :
    Set.EqOn γ' γ (π '' convexHull ℝ (range p)) := by
  obtain ⟨hγ, c, hc⟩ := hγ
  exact eqOn_of_average_le μ ha hγ hc hγ' (h ▸ le_rfl)

/-- The average of a section at whose points a functional has its unique minima on the fibers is the
unique minimum of the functional on the fiber polytope. -/
theorem eq_average_of_le (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (hγ : IsSection (convexHull ℝ (range p)) π γ)
    (hc : ∀ y ∈ convexHull ℝ (range p), c y ≤ c (γ (π y)) → y = γ (π y)) {v : V}
    (hv : v ∈ fiberPolytope μ (convexHull ℝ (range p)) π)
    (h : c v ≤ c (⨍ x in π '' convexHull ℝ (range p), γ x ∂μ)) :
    v = ⨍ x in π '' convexHull ℝ (range p), γ x ∂μ := by
  obtain ⟨γ', hγ', rfl⟩ := hv
  have hQ : IsCompact (π '' convexHull ℝ (range p)) :=
    (isCompact_convexHull_range p).image π.continuous_of_finiteDimensional
  rw [setAverage_eq, setAverage_eq]
  congr 1
  exact setIntegral_congr_fun hQ.measurableSet (eqOn_of_average_le μ ha hγ hc hγ' h)

/-- The average of a coherent section is a vertex of the fiber polytope. -/
theorem IsCoherentSection.average_mem_extremePoints
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (hγ : IsCoherentSection (convexHull ℝ (range p)) π γ) :
    ⨍ x in π '' convexHull ℝ (range p), γ x ∂μ ∈
      (fiberPolytope μ (convexHull ℝ (range p)) π).extremePoints ℝ := by
  obtain ⟨hγ, c, hc⟩ := hγ
  have hmem : ⨍ x in π '' convexHull ℝ (range p), γ x ∂μ ∈
      fiberPolytope μ (convexHull ℝ (range p)) π := ⟨γ, hγ, rfl⟩
  refine mem_extremePoints.2 ⟨hmem, fun v hv w hw hvw => ?_⟩
  have key {v : V} (hv : v ∈ fiberPolytope μ (convexHull ℝ (range p)) π) :
      c (⨍ x in π '' convexHull ℝ (range p), γ x ∂μ) ≤ c v := by
    by_contra! hlt
    exact hlt.ne (congrArg c (eq_average_of_le μ ha hγ hc hv hlt.le))
  obtain ⟨s, t, hs, ht, hst, h⟩ := hvw
  have h1 : s * c v + t * c w = c (⨍ x in π '' convexHull ℝ (range p), γ x ∂μ) := by
    rw [← h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h2 := key hv
  have h3 := key hw
  obtain rfl : s = 1 - t := by linarith
  constructor
  · refine eq_average_of_le μ ha hγ hc hv ?_
    by_contra! hlt
    nlinarith
  · refine eq_average_of_le μ ha hγ hc hw ?_
    by_contra! hlt
    nlinarith

/-- **The face of a coherent subdivision**: the isomorphism of L. Billera and B. Sturmfels maps the
coherent subdivision for the functional `c` to the face of the fiber polytope at which `c` is
minimal. -/
theorem coe_fiberFaceOrderIso (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) (c : V →ₗ[ℝ] ℝ)
    (S : {S : Subdivision fun i => π (p i) // S.IsCoherent p})
    (hS : S.1 = regularSubdivision (fun i => π (p i)) fun i => c (p i)) :
    (fiberFaceOrderIso μ ha S : Set V) = {v ∈ fiberPolytope μ (convexHull ℝ (range p)) π |
      ∀ w ∈ fiberPolytope μ (convexHull ℝ (range p)) π, c v ≤ c w} := by
  have hpos := fiberFactor_pos μ ha
  set r := fiberFactor μ (convexHull ℝ (range fun i => π (p i))) with hr
  have h1 : (fiberFaceOrderIso μ ha S : Set V) =
      secondaryImageFace μ (fun i => π (p i)) (fun i => r • p i) S.1 := rfl
  have h2 : S.1 = regularSubdivision (fun i => π (p i)) (fun i => (r⁻¹ • c) (r • p i)) := by
    rw [hS]
    refine congrArg _ (funext fun i => ?_)
    rw [LinearMap.smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [h1, h2, secondaryImageFace_regularSubdivision μ _ ha, ← fiberPolytope_eq_secondaryImage μ ha]
  ext v
  refine and_congr_right fun _ => forall₂_congr fun w _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_iff_right₀ (inv_pos.2 hpos)

/-- The face of a tight coherent subdivision is the average of its section. -/
theorem exists_fiberFaceOrderIso_eq_singleton (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (S : {S : Subdivision fun i => π (p i) // S.IsCoherent p}) (hS : S.1.IsTight p) :
    ∃ γ, IsCoherentSection (convexHull ℝ (range p)) π γ ∧
      (∀ C ∈ S.1.cells, ∀ y ∈ convexHull ℝ (p '' (C : Set ι)), y = γ (π y)) ∧
      (fiberFaceOrderIso μ ha S : Set V) = {⨍ x in π '' convexHull ℝ (range p), γ x ∂μ} := by
  obtain ⟨S, c, rfl⟩ := S
  obtain ⟨γ, hγ, hc, hmem⟩ := exists_isCoherentSection hS
  refine ⟨γ, ⟨hγ, c, hc⟩, hmem, ?_⟩
  rw [coe_fiberFaceOrderIso μ ha c _ rfl]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨γ, hγ, rfl⟩, fun w hw => ?_⟩, fun v hv =>
    eq_average_of_le μ ha hγ hc hv.1 (hv.2 _ ⟨γ, hγ, rfl⟩)⟩
  by_contra! hlt
  exact hlt.ne (congrArg c (eq_average_of_le μ ha hγ hc hw hlt.le))

/-- The coherent subdivision of a vertex of the fiber polytope is tight. -/
theorem isTight_of_fiberFaceOrderIso_eq_singleton
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (S : {S : Subdivision fun i => π (p i) // S.IsCoherent p}) {v : V}
    (hv : (fiberFaceOrderIso μ ha S : Set V) = {v}) : S.1.IsTight p := by
  refine (Subdivision.minimal_isCoherent_iff.1 ⟨S.2, fun T hT hTS => ?_⟩).2
  have h1 : (fiberFaceOrderIso μ ha ⟨T, hT⟩ : Set V) ⊆ fiberFaceOrderIso μ ha S :=
    (fiberFaceOrderIso μ ha).monotone (a := ⟨T, hT⟩) (b := S) hTS
  have h2 : fiberFaceOrderIso μ ha ⟨T, hT⟩ = fiberFaceOrderIso μ ha S := by
    refine Subtype.ext ?_
    rw [hv] at h1 ⊢
    exact (Set.subset_singleton_iff_eq.1 h1).resolve_left
      (fiberFaceOrderIso μ ha ⟨T, hT⟩).2.2.ne_empty
  have h3 := (fiberFaceOrderIso μ ha).injective h2
  rw [← h3]

theorem singleton_mem_polytopeFaces (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) {v : V}
    (hv : v ∈ (fiberPolytope μ (convexHull ℝ (range p)) π).extremePoints ℝ) :
    ({v} : Set V) ∈ PaperLib.polytopeFaces (fiberPolytope μ (convexHull ℝ (range p)) π) :=
  ⟨(Polytopes.isFace_singleton_iff (isPolytope_fiberPolytope μ ha)).2 hv, Set.singleton_nonempty v⟩

/-- **The vertices of the fiber polytope are the averages of the coherent sections.** -/
theorem extremePoints_fiberPolytope (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    (fiberPolytope μ (convexHull ℝ (range p)) π).extremePoints ℝ =
      (fun γ : E → V => ⨍ x in π '' convexHull ℝ (range p), γ x ∂μ) ''
        {γ | IsCoherentSection (convexHull ℝ (range p)) π γ} := by
  ext v
  constructor
  · intro hv
    let F : {F : Set V // F ∈ PaperLib.polytopeFaces
      (fiberPolytope μ (convexHull ℝ (range p)) π)} := ⟨{v}, singleton_mem_polytopeFaces μ ha hv⟩
    have hS : (fiberFaceOrderIso μ ha ((fiberFaceOrderIso μ ha).symm F) : Set V) = {v} := by
      rw [OrderIso.apply_symm_apply]
    obtain ⟨γ, hγ, -, h⟩ := exists_fiberFaceOrderIso_eq_singleton μ ha _
      (isTight_of_fiberFaceOrderIso_eq_singleton μ ha _ hS)
    rw [hS] at h
    exact ⟨γ, hγ, (Set.singleton_injective h).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact hγ.average_mem_extremePoints μ ha

/-- **The vertices of the fiber polytope correspond to the tight coherent subdivisions**; the vertex
`v` belongs to the subdivision whose face is `{v}`. -/
noncomputable def tightCoherentEquiv (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    {S : Subdivision fun i => π (p i) // S.IsCoherent p ∧ S.IsTight p} ≃
      (fiberPolytope μ (convexHull ℝ (range p)) π).extremePoints ℝ := by
  have h (S : {S : Subdivision fun i => π (p i) // S.IsCoherent p ∧ S.IsTight p}) :
      ∃ v, (fiberFaceOrderIso μ ha ⟨S.1, S.2.1⟩ : Set V) = {v} := by
    obtain ⟨γ, -, -, h⟩ := exists_fiberFaceOrderIso_eq_singleton μ ha ⟨S.1, S.2.1⟩ S.2.2
    exact ⟨_, h⟩
  have hex (S) : (h S).choose ∈ (fiberPolytope μ (convexHull ℝ (range p)) π).extremePoints ℝ := by
    have h1 := (fiberFaceOrderIso μ ha ⟨S.1, S.2.1⟩).2.1
    rw [(h S).choose_spec] at h1
    exact (Polytopes.isFace_singleton_iff (isPolytope_fiberPolytope μ ha)).1 h1
  refine Equiv.ofBijective (fun S => ⟨(h S).choose, hex S⟩) ⟨fun S T hST => ?_, fun v => ?_⟩
  · have h1 : (fiberFaceOrderIso μ ha ⟨S.1, S.2.1⟩ : Set V) =
        fiberFaceOrderIso μ ha ⟨T.1, T.2.1⟩ := by
      rw [(h S).choose_spec, (h T).choose_spec]
      exact congrArg _ (congrArg Subtype.val hST)
    have h2 := (fiberFaceOrderIso μ ha).injective (Subtype.ext h1)
    exact Subtype.ext (Subtype.mk.inj h2)
  · let F : {F : Set V // F ∈ PaperLib.polytopeFaces
      (fiberPolytope μ (convexHull ℝ (range p)) π)} :=
      ⟨{v.1}, singleton_mem_polytopeFaces μ ha v.2⟩
    have hS : (fiberFaceOrderIso μ ha ((fiberFaceOrderIso μ ha).symm F) : Set V) = {v.1} := by
      rw [OrderIso.apply_symm_apply]
    let S : {S : Subdivision fun i => π (p i) // S.IsCoherent p ∧ S.IsTight p} :=
      ⟨((fiberFaceOrderIso μ ha).symm F).1, ((fiberFaceOrderIso μ ha).symm F).2,
        isTight_of_fiberFaceOrderIso_eq_singleton μ ha _ hS⟩
    exact ⟨S, Subtype.ext (Set.singleton_injective ((h S).choose_spec.symm.trans hS))⟩

theorem coe_tightCoherentEquiv (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (S : {S : Subdivision fun i => π (p i) // S.IsCoherent p ∧ S.IsTight p}) :
    (fiberFaceOrderIso μ ha ⟨S.1, S.2.1⟩ : Set V) = {(tightCoherentEquiv μ ha S).1} := by
  have h : ∃ v, (fiberFaceOrderIso μ ha ⟨S.1, S.2.1⟩ : Set V) = {v} := by
    obtain ⟨γ, -, -, h⟩ := exists_fiberFaceOrderIso_eq_singleton μ ha ⟨S.1, S.2.1⟩ S.2.2
    exact ⟨_, h⟩
  exact h.choose_spec

end TopComb.FiberPolytopes
