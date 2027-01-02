import SphericalRips.RipsMWGapGlue
import SphericalRips.RipsMWGapWeq
import SphericalRips.RipsVR
import TopComb.MetricThickening.Vietoris.Basic
import TopComb.MetricThickening.Vietoris.HomotopyEquivalence
import TopComb.MetricThickening.FewAtoms
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.Homotopy.Whitehead

/-!
# Gap criterion, IV: the comparison with `|VR|` and the proof of `MWCriterion`

We prove the gap criterion
`MWCriterion n` of `RipsVR` for every `n`, exactly as stated there (`mwCriterion`): if no
stationary diameter lies in `[r, s)`, the inclusion `|VR(S^n; r)| ↪ |VR(S^n; s)|` of weak
realizations of strict Vietoris–Rips complexes is a homotopy equivalence.

* The merging maps `labMerge`: a labeled law `(x, w)` of `Lab n N t`, `t < r`, is sent to the law
  `Σ wᵢ δ_{xᵢ}` of the strict metric thickening `VR^m_<(S^n; r)` (equal positions merge here).
* The lifts `liftC`: a compact subset of `|VR(S^n; s)|` uses finitely many vertices
  `v₁, …, v_N`, and its points `Σ λᵢ vᵢ` lift continuously to `(v, λ) ∈ Lab n N b` for a `b < s`
  bounding the diameters `< s` of the pairs of vertices.
* `isWeakHomotopyEquivalence_realizationMap`: the inclusion of realizations is a weak homotopy
  equivalence, by `isWeakHomotopyEquivalence_of_compactLifts` (`RipsMWGapWeq`) with the library
  homotopy equivalences `|VR_<| ≃ VR^m_<` (`HasOpenFaces.exists_homotopyEquiv`) and the
  homotopy equivalences of the labeled law spaces (`exists_homotopyEquiv_lab`, `RipsMWGapGlue`).
* `mwCriterion`: Whitehead's theorem (`ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv`)
  on the realizations, which have CW type (`cwType_realization'`).
-/

noncomputable section

open Real Set Topology TopComb TopComb.Rips AbstractSimplicialComplex TopComb.MetricThickening
open TopComb.FiniteProbability
open scoped RealInnerProductSpace

namespace SphericalRips.MWGap

variable {n N : ℕ}

/-! ## Elementary facts -/

/-- A finite family of reals has a largest value below `s`, above any given `c < s`. -/
theorem exists_gap_bound {ι : Type*} [Fintype ι] (g : ι → ℝ) {c s : ℝ} (hc : c < s) :
    ∃ b, c ≤ b ∧ b < s ∧ ∀ i, g i < s → g i ≤ b := by
  classical
  refine ⟨(Finset.univ.filter fun i => g i < s).fold max c g,
    (Finset.le_fold_max _).2 (Or.inl le_rfl),
    (Finset.fold_max_lt _).2 ⟨hc, fun i hi => (Finset.mem_filter.1 hi).2⟩, fun i hi =>
      (Finset.le_fold_max _).2 (Or.inr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, le_rfl⟩)⟩

/-- **Room below `r`, uniformly in the number of labels** (from
`exists_room_below_of_mw`). -/
theorem exists_room_below_uniform (N : ℕ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s ≤ π)
    (h : ∀ D, r ≤ D → D < s → ¬ StationaryDiam n D) :
    ∃ a, 0 < a ∧ a < r ∧ ∀ k ≤ N, ∀ D, a ≤ D → D < s → ¬ StationaryN n k D := by
  induction N with
  | zero =>
    obtain ⟨a, ha, har, hst⟩ := exists_room_below_of_mw (n := n) 0 hr hrs hs h
    exact ⟨a, ha, har, fun k hk => by rw [Nat.le_zero.1 hk]; exact hst⟩
  | succ N ih =>
    obtain ⟨a, ha, har, hst⟩ := ih
    obtain ⟨a', -, har', hst'⟩ := exists_room_below_of_mw (n := n) (N + 1) hr hrs hs h
    refine ⟨max a a', lt_max_of_lt_left ha, max_lt har har', fun k hk D hD1 hD2 => ?_⟩
    rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
    · exact hst k (Nat.lt_succ_iff.1 hk') D ((le_max_left _ _).trans hD1) hD2
    · rw [le_antisymm hk hk']
      exact hst' D ((le_max_right _ _).trans hD1) hD2

/-- A push-forward of a finitely supported function along an injection whose range contains the
support, of the pulled-back coordinates, is the function itself. -/
theorem mapDomain_equivFunOnFinite_comp {α β : Type*} [Fintype α] {v : α → β}
    (hv : Function.Injective v) (z : β →₀ ℝ) (hz : ∀ x ∈ z.support, x ∈ range v) :
    (Finsupp.equivFunOnFinite.symm fun i => z (v i)).mapDomain v = z := by
  ext x
  by_cases hx : x ∈ range v
  · obtain ⟨i, rfl⟩ := hx
    rw [Finsupp.mapDomain_apply_of_injective hv]
    simp
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hx]
    by_contra hne
    exact hx (hz x (Finsupp.mem_support_iff.2 (Ne.symm hne)))

/-! ## The merging maps -/

section Merge

variable {t : ℝ}

theorem lab_isUnit (q : Lab n N t) : IsUnit q.1.1 := (mem_lab_iff.1 q.2).choose_spec.1

theorem lab_weights (q : Lab n N t) : q.1.2 ∈ simplexWeights N :=
  (mem_lab_iff.1 q.2).choose_spec.2.1

/-- On the support of the weights, the positions have pairwise inner products at least
`cos t`. -/
theorem lab_inner_ge (q : Lab n N t) {i j : Fin N} (hi : q.1.2 i ≠ 0) (hj : q.1.2 j ≠ 0)
    (hij : i ≠ j) : cos t ≤ ⟪q.1.1 i, q.1.1 j⟫ := by
  obtain ⟨S, hS⟩ := mem_lab_iff.1 q.2
  have hiS : i ∈ S := by by_contra h; exact hi (hS.2.2.1 i h)
  have hjS : j ∈ S := by by_contra h; exact hj (hS.2.2.1 j h)
  exact hS.2.2.2 i hiS j hjS hij

/-- The positions of a labeled law, as points of the geodesic sphere. -/
def labPts (q : Lab n N t) (i : Fin N) : GeoSphere n := toGeo (q.1.1 i) (lab_isUnit q i)

theorem continuous_labPts : Continuous (labPts (n := n) (N := N) (t := t)) := by
  refine continuous_pi fun i => ?_
  have hmem : ∀ q : Lab n N t, q.1.1 i ∈ Metric.sphere (0 : Eu (n + 1)) 1 := fun q => by
    simpa [mem_sphere_zero_iff_norm] using lab_isUnit q i
  have hc : Continuous fun q : Lab n N t =>
      (⟨q.1.1 i, hmem q⟩ : Metric.sphere (0 : Eu (n + 1)) 1) :=
    ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  exact (GeoSphere.homeomorph n).symm.continuous.comp hc

/-- The law `Σ wᵢ δ_{xᵢ}` of a unit tuple and a probability vector. -/
def lawOf (p : Amb n N) (hu : IsUnit p.1) (hw : p.2 ∈ simplexWeights N) :
    FiniteProbability (GeoSphere n) :=
  FiniteProbability.simplexLaw (fun i => toGeo (p.1 i) (hu i)) p.2 hw

theorem lawOf_congr {p p' : Amb n N} (h : p = p') (hu : IsUnit p.1)
    (hw : p.2 ∈ simplexWeights N) (hu' : IsUnit p'.1) (hw' : p'.2 ∈ simplexWeights N) :
    lawOf p hu hw = lawOf p' hu' hw' := by
  subst h
  rfl

/-- The merged law `Σ wᵢ δ_{xᵢ}`. -/
def labLaw (q : Lab n N t) : FiniteProbability (GeoSphere n) :=
  lawOf q.1 (lab_isUnit q) (lab_weights q)

theorem continuous_labLaw : Continuous (labLaw (n := n) (N := N) (t := t)) := by
  have hp : Continuous fun q : Lab n N t =>
      (⟨(labPts q, q.1.2), lab_weights q, fun i j => GeoSphere.dist_le_pi _ _⟩ :
        simplexLawParams (GeoSphere n) π N) :=
    (continuous_labPts.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  exact isometry_toFiniteProbability.continuous.comp
    ((continuous_simplexLawThick (X := GeoSphere n) π N).comp hp)

theorem mem_support_labLaw {q : Lab n N t} {x : GeoSphere n}
    (hx : x ∈ (labLaw q).weights.support) : ∃ i, q.1.2 i ≠ 0 ∧ labPts q i = x := by
  classical
  have hx' := Finsupp.mapDomain_support (f := labPts q)
    (s := Finsupp.equivFunOnFinite.symm q.1.2) hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx'
  exact ⟨i, by simpa using hi, rfl⟩

theorem labLaw_mem {r : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (htr : t < r) (htπ : t ≤ π)
    (q : Lab n N t) : (labLaw q).weights.support ∈ vietorisRipsLtComplex (GeoSphere n) hr := by
  refine ⟨(labLaw q).support_nonempty, fun x hx y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_support_labLaw hx
  obtain ⟨j, hj, rfl⟩ := mem_support_labLaw hy
  by_cases hij : i = j
  · rw [hij, dist_self]; exact hr
  · rw [labPts, labPts, dist_toGeo]
    have h := lab_inner_ge q hi hj hij
    calc arccos ⟪q.1.1 i, q.1.1 j⟫ ≤ arccos (cos t) := arccos_le_arccos h
      _ = t := arccos_cos ht0 htπ
      _ < r := htr

/-- **The merging map** `Lab n N t → VR^m_<(S^n; r)` for `t < r`. -/
def labMerge {r : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (htr : t < r) (htπ : t ≤ π) :
    C(Lab n N t, ComplexThickening (vietorisRipsLtComplex (GeoSphere n) hr)) :=
  ⟨fun q => ⟨labLaw q, labLaw_mem hr ht0 htr htπ q⟩, continuous_labLaw.subtype_mk _⟩

end Merge

/-! ## The lifts of compact families -/

section Lift

variable (V : Finset (GeoSphere n))

/-- The enumerated vertices. -/
def vtx (i : Fin V.card) : GeoSphere n := (V.equivFin.symm i : GeoSphere n)

theorem vtx_injective : Function.Injective (vtx V) := fun _ _ h =>
  V.equivFin.symm.injective (Subtype.ext h)

theorem mem_range_vtx {x : GeoSphere n} (hx : x ∈ V) : x ∈ range (vtx V) :=
  ⟨V.equivFin ⟨x, hx⟩, by simp [vtx]⟩

/-- The enumerated vertices as unit vectors. -/
def vpos (i : Fin V.card) : Eu (n + 1) := ((vtx V i).toSphere : Eu (n + 1))

theorem vpos_isUnit : IsUnit (vpos V) := fun i =>
  mem_sphere_zero_iff_norm.1 ((vtx V i).toSphere).2

theorem toGeo_vpos (i : Fin V.card) : toGeo (vpos V i) (vpos_isUnit V i) = vtx V i := rfl

variable {V}

/-- The lift of a point `Σ λ_v v` of a realization supported in `V`. -/
theorem lift_mem {s t : ℝ} (hs : 0 < s) (htπ : t ≤ π)
    (hb : ∀ i j, dist (vtx V i) (vtx V j) < s → dist (vtx V i) (vtx V j) ≤ t)
    (z : (vietorisRipsComplex (GeoSphere n) s hs).Realization) (hz : z.1.support ⊆ V) :
    ((vpos V, fun i => z.1 (vtx V i)) : Amb n V.card) ∈ Lab n V.card t := by
  classical
  refine mem_lab_iff.2 ⟨Finset.univ.filter fun i => z.1 (vtx V i) ≠ 0, vpos_isUnit V,
    ⟨fun i => Realization.nonneg _ z _, ?_⟩, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · have h1 := Realization.sum_eq_one _ z
    rw [Finsupp.sum_of_support_subset z.1 hz (fun _ r => r) (fun _ _ => rfl)] at h1
    rw [← h1, ← Finset.sum_coe_sort V]
    exact Fintype.sum_equiv V.equivFin.symm _ _ fun i => rfl
  · by_contra h
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  · have hi' := (Finset.mem_filter.1 hi).2
    have hj' := (Finset.mem_filter.1 hj).2
    have hface := (mem_vietorisRipsComplex_iff.1 (support_mem _ z)).2 _
      (Finsupp.mem_support_iff.2 hi') _ (Finsupp.mem_support_iff.2 hj')
    have hd := hb i j hface
    rw [← toGeo_vpos V i, ← toGeo_vpos V j, dist_toGeo] at hd
    have hI : ⟪vpos V i, vpos V j⟫ ∈ Icc (-1 : ℝ) 1 := by
      have := abs_real_inner_le_norm (vpos V i) (vpos V j)
      rw [vpos_isUnit V i, vpos_isUnit V j, mul_one] at this
      exact abs_le.1 this
    have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) htπ hd
    rwa [cos_arccos hI.1 hI.2] at this

/-- **The lift** of a compact family supported in `V` to the labeled law space. -/
def liftC {s t : ℝ} (hs : 0 < s) (htπ : t ≤ π)
    (hb : ∀ i j, dist (vtx V i) (vtx V j) < s → dist (vtx V i) (vtx V j) ≤ t)
    (C : Set (vietorisRipsComplex (GeoSphere n) s hs).Realization)
    (hC : ∀ z ∈ C, z.1.support ⊆ V) : C(C, Lab n V.card t) :=
  ⟨fun z => ⟨(vpos V, fun i => z.1.1 (vtx V i)), lift_mem hs htπ hb z.1 (hC z.1 z.2)⟩, by
    refine Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun i => ?_)) _
    exact (continuous_apply (vtx V i)).comp
      ((continuous_realization_coe _).comp continuous_subtype_val)⟩

theorem labLaw_liftC {s t : ℝ} (hs : 0 < s) (htπ : t ≤ π)
    (hb : ∀ i j, dist (vtx V i) (vtx V j) < s → dist (vtx V i) (vtx V j) ≤ t)
    (C : Set (vietorisRipsComplex (GeoSphere n) s hs).Realization)
    (hC : ∀ z ∈ C, z.1.support ⊆ V) (z : C) :
    (labLaw (liftC hs htπ hb C hC z)).weights = z.1.1 := by
  change (Finsupp.equivFunOnFinite.symm fun i => z.1.1 (vtx V i)).mapDomain (vtx V) = _
  exact mapDomain_equivFunOnFinite_comp (vtx_injective V) _ fun x hx =>
    mem_range_vtx V (hC z.1 z.2 hx)

theorem liftC_val {s t : ℝ} (hs : 0 < s) (htπ : t ≤ π)
    (hb : ∀ i j, dist (vtx V i) (vtx V j) < s → dist (vtx V i) (vtx V j) ≤ t)
    (C : Set (vietorisRipsComplex (GeoSphere n) s hs).Realization)
    (hC : ∀ z ∈ C, z.1.support ⊆ V) (z : C) :
    (liftC hs htπ hb C hC z).1 = (vpos V, fun i => z.1.1 (vtx V i)) := rfl

end Lift

/-- The merged law depends only on the labeled law, not on the level. -/
theorem labLaw_congr {t t' : ℝ} (q : Lab n N t) (q' : Lab n N t') (h : q.1 = q'.1) :
    labLaw q = labLaw q' := by
  exact lawOf_congr h _ _ _ _

/-! ## The weak homotopy equivalence and Whitehead -/

/-- The inclusion map does not change points (stated over abstract sets, so that no two levels of
the law spaces are ever compared definitionally). -/
theorem val_inclC {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) (x : A) :
    ((⟨Set.inclusion h, continuous_inclusion h⟩ : C(A, B)) x).1 = x.1 := rfl

/-- Inclusions commute with homotopy equivalences that are inclusions on points. -/
theorem inclusion_comp_eq {X : Type*} [TopologicalSpace X] {A B C : Set X} (hBC : B ⊆ C)
    (e₁ : ContinuousMap.HomotopyEquiv A B) (e₂ : ContinuousMap.HomotopyEquiv A C)
    (h₁ : ∀ q, (e₁ q : X) = q) (h₂ : ∀ q, (e₂ q : X) = q) :
    (⟨Set.inclusion hBC, continuous_inclusion hBC⟩ : C(B, C)).comp e₁.toFun = e₂.toFun :=
  ContinuousMap.ext fun q => Subtype.ext ((h₁ q).trans (h₂ q).symm)

/-- The inclusion of strict Vietoris–Rips metric thickenings. -/
def thickIncl {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) :
    C(ComplexThickening (vietorisRipsLtComplex (GeoSphere n) hr),
      ComplexThickening (vietorisRipsLtComplex (GeoSphere n) hs)) :=
  ⟨fun μ => ⟨μ.1, (vietorisRipsComplex_mono (GeoSphere n) hr hs hrs) μ.2⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The inclusion of weak realizations, as a continuous map. -/
def vrIncl {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) :
    C((vietorisRipsComplex (GeoSphere n) r hr).Realization,
      (vietorisRipsComplex (GeoSphere n) s hs).Realization) :=
  ⟨realizationMap (vietorisRipsComplex_mono (GeoSphere n) hr hs hrs),
    continuous_realizationMap _⟩

theorem isWeakHomotopyEquivalence_toThickening {r : ℝ} (hr : 0 < r) :
    (ComplexThickening.toThickening
      (vietorisRipsLtComplex (GeoSphere n) hr)).IsWeakHomotopyEquivalence := by
  obtain ⟨e, he⟩ := (hasOpenFaces_vietorisRipsLtComplex (X := GeoSphere n) hr).exists_homotopyEquiv
  exact he ▸ e.isWeakHomotopyEquivalence

/-- The weak realization of a simplicial complex has CW type (as in the library's
`TopComb.cwType_realization`). -/
theorem cwType_realization' {ι : Type*} (K : AbstractSimplicialComplex ι) :
    TauCeti.CWType (Realization K) := by
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let _ := K.realizationCWComplex
  infer_instance

/-- **The inclusion `|VR(S^n; r)| ↪ |VR(S^n; s)|` is a weak homotopy equivalence** when no
stationary diameter lies in `[r, s)`. -/
theorem isWeakHomotopyEquivalence_vrIncl {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ π)
    (h : ∀ D, r ≤ D → D < s → ¬ StationaryDiam n D) :
    (vrIncl (n := n) hr (hr.trans_le hrs) hrs).IsWeakHomotopyEquivalence := by
  have hs0 : 0 < s := hr.trans_le hrs
  rcases hrs.eq_or_lt with rfl | hlt
  · have : vrIncl (n := n) hr hs0 hrs = ContinuousMap.id _ :=
      ContinuousMap.ext fun z => Subtype.ext
        (realizationMap_val (vietorisRipsComplex_mono (GeoSphere n) hr hs0 hrs) z)
    rw [this]
    exact ContinuousMap.IsWeakHomotopyEquivalence.id
  refine isWeakHomotopyEquivalence_of_compactLifts (vrIncl hr hs0 hrs)
    (ComplexThickening.toThickening (vietorisRipsLtComplex (GeoSphere n) hr))
    (ComplexThickening.toThickening (vietorisRipsLtComplex (GeoSphere n) hs0))
    (thickIncl hr hs0 hrs) (isWeakHomotopyEquivalence_toThickening hr)
    (isWeakHomotopyEquivalence_toThickening hs0)
    (ContinuousMap.ext fun z => Subtype.ext (FiniteProbability.ext
      (realizationMap_val (vietorisRipsComplex_mono (GeoSphere n) hr hs0 hrs) z).symm)) ?_
  intro C' C hC' hC hmaps
  -- the vertices used by the two compact sets
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact hC
  have hV' : ∀ z ∈ C', z.1.support ⊆ V := fun z hz => by
    have := hV _ (hmaps hz)
    rwa [show ((vrIncl (n := n) hr hs0 hrs z).1 : GeoSphere n →₀ ℝ) = z.1 from
      realizationMap_val (vietorisRipsComplex_mono (GeoSphere n) hr hs0 hrs) z] at this
  -- the levels `a ≤ b' < r` and `b' ≤ b < s`
  obtain ⟨a, ha0, har, hroom⟩ := exists_room_below_uniform (n := n) V.card hr hlt hs h
  obtain ⟨b', hab', hb'r, hb'⟩ := exists_gap_bound
    (fun p : Fin V.card × Fin V.card => dist (vtx V p.1) (vtx V p.2)) har
  obtain ⟨b, hb'b, hbs, hb⟩ := exists_gap_bound
    (fun p : Fin V.card × Fin V.card => dist (vtx V p.1) (vtx V p.2)) (hb'r.trans hlt)
  have hπ : b < π := hbs.trans_le hs
  have hb'0 : 0 ≤ b' := ha0.le.trans hab'
  -- the level inclusion `Lab b' ⊆ Lab b` is a weak homotopy equivalence
  obtain ⟨e₁, he₁⟩ := exists_homotopyEquiv_lab (n := n) (N := V.card) ha0 hab'
    (hb'r.trans (hlt.trans_le hs)) fun k hk D hD1 hD2 =>
      hroom k hk D hD1 (hD2.trans_lt (hb'r.trans hlt))
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_lab (n := n) (N := V.card) ha0 (hab'.trans hb'b) hπ
    fun k hk D hD1 hD2 => hroom k hk D hD1 (hD2.trans_lt hbs)
  let e : C(Lab n V.card b', Lab n V.card b) :=
    ⟨Set.inclusion (lab_mono hb'0 hb'b hπ.le), continuous_inclusion _⟩
  have he_val : ∀ q, (e q).1 = q.1 := fun q => val_inclC _ q
  have he : e.IsWeakHomotopyEquivalence := by
    refine ContinuousMap.IsWeakHomotopyEquivalence.of_precomp
      e₁.isWeakHomotopyEquivalence ?_
    rw [inclusion_comp_eq _ e₁ e₂ he₁ he₂]
    exact e₂.isWeakHomotopyEquivalence
  refine ⟨Lab n V.card b', Lab n V.card b, inferInstance, inferInstance, e,
    labMerge hr hb'0 hb'r (hb'r.trans (hlt.trans_le hs)).le, labMerge hs0 (hb'0.trans hb'b) hbs
      hπ.le,
    liftC hr (hb'r.trans (hlt.trans_le hs)).le (fun i j hij => hb' (i, j) hij) C' hV',
    liftC hs0 hπ.le (fun i j hij => hb (i, j) hij) C hV, he,
    ContinuousMap.ext fun q => Subtype.ext (labLaw_congr q (e q) (he_val q).symm),
    fun z => Subtype.ext (FiniteProbability.ext (labLaw_liftC _ _ _ _ _ z)),
    fun z => Subtype.ext (FiniteProbability.ext (labLaw_liftC _ _ _ _ _ z)), fun z hz => ?_⟩
  apply Subtype.ext
  rw [he_val, liftC_val, liftC_val]
  refine Prod.ext rfl (funext fun i => ?_)
  change z.1 (vtx V i) = (vrIncl (n := n) hr hs0 hrs z).1 (vtx V i)
  rw [show ((vrIncl (n := n) hr hs0 hrs z).1 : GeoSphere n →₀ ℝ) = z.1 from
    realizationMap_val (vietorisRipsComplex_mono (GeoSphere n) hr hs0 hrs) z]

/-- **The Mémoli–Wang gap criterion for the round spheres, proved**: `MWCriterion n` holds for
every `n`. If `0 < r ≤ s ≤ π` and no stationary diameter lies in `[r, s)`, the inclusion
`VR(S^n; r) ↪ VR(S^n; s)` of weak realizations of strict Vietoris–Rips complexes is a homotopy
equivalence. This removes the cited input (Mémoli–Wang, Cor. 3.19(i) with Prop. 4.2). -/
theorem mwCriterion (n : ℕ) : MWCriterion n := by
  intro r s hr hrs hs h
  have hs0 : 0 < s := hr.trans_le hrs
  have := cwType_realization' (vietorisRipsComplex (GeoSphere n) r hr)
  have := cwType_realization' (vietorisRipsComplex (GeoSphere n) s hs0)
  exact ⟨(isWeakHomotopyEquivalence_vrIncl hr hrs hs h).homotopyEquiv, rfl⟩

end SphericalRips.MWGap

namespace SphericalRips

/-- `MWCriterion n` holds for every `n` (`MWGap.mwCriterion`). -/
theorem mwCriterion (n : ℕ) : MWCriterion n := MWGap.mwCriterion n

end SphericalRips
