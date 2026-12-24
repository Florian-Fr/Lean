module

public import TauCeti.Geometry.Manifold.Submersion.Split
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import Mathlib.Topology.Maps.OpenQuotient

/-!
# Manifold structures on quotients by equivalence relations: slice charts

Let `R` be an equivalence relation on a manifold `M`. A *quotient slice* for `R` consists of a
smooth map `c : U → V` from an open subset of `M` onto an open subset of a normed space `F` and a
smooth section `s : V → U` of `c` such that two points of `U` are equivalent if and only if they
have the same image under `c`. Then `c` induces a homeomorphism from an open subset of `M/R` to `V`.

Suppose that each point of `M` lies in a quotient slice, and that for equivalent points `x`, `x'`
there is a smooth map `t`, defined near `x`, with `t x = x'` and `t z` equivalent to `z`. Then these
homeomorphisms are the charts of a manifold structure on `M/R` for which `M → M/R` is a submersion
(`exists_isSubmersion_quotientMk`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Topology Manifold

open scoped ContDiff Manifold

namespace TopComb

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] (R : Setoid M)
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ∞ω)

/-- **A quotient slice** for the equivalence relation `R` on the manifold `M`: a `C^n` map `coord`
from an open set `source` of `M` to an open set `target` of the normed space `F`, with a `C^n`
section `point`, such that two points of `source` are equivalent if and only if they have the same
image. -/
structure QuotientSlice where
  /-- The open subset of `M` on which the coordinates are defined. -/
  source : Set M
  /-- The image of the coordinates. -/
  target : Set F
  /-- The coordinates. -/
  coord : M → F
  /-- The section of the coordinates. -/
  point : F → M
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  contMDiffOn_coord : ContMDiffOn IM 𝓘(ℝ, F) n coord source
  contMDiffOn_point : ContMDiffOn 𝓘(ℝ, F) IM n point target
  mapsTo_coord : MapsTo coord source target
  mapsTo_point : MapsTo point target source
  coord_point : ∀ y ∈ target, coord (point y) = y
  rel_point : ∀ x ∈ source, R (point (coord x)) x
  coord_eq : ∀ x ∈ source, ∀ x' ∈ source, R x x' → coord x = coord x'

variable {IM R F n}

/-- Equivalent points are related by germs of `C^n` maps: for equivalent `x`, `x'` there is a map
`t`, of class `C^n` at `x`, with `t x = x'` and with `t z` equivalent to `z` for `z` near `x`. -/
def HasSmoothTransports (IM : ModelWithCorners ℝ EM HM) (R : Setoid M) (n : ℕ∞ω) : Prop :=
  ∀ x x' : M, R x x' → ∃ t : M → M, ContMDiffAt IM IM n t x ∧ t x = x' ∧ ∀ᶠ z in 𝓝 x, R (t z) z

/-- The quotient map `M → M/R` is open if equivalent points are related by germs of maps. -/
theorem HasSmoothTransports.isOpenQuotientMap (hR : HasSmoothTransports IM R n) :
    IsOpenQuotientMap (Quotient.mk R) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, fun U hU => ?_⟩
  refine (isQuotientMap_quot_mk (r := R)).isOpen_preimage.1 (isOpen_iff_mem_nhds.2 ?_)
  rintro x ⟨x', hx', hxx'⟩
  obtain ⟨t, ht, htx, htR⟩ := hR x x' (R.symm (Quotient.exact hxx'))
  have h1 : ∀ᶠ z in 𝓝 x, t z ∈ U := ht.continuousAt.eventually_mem (htx ▸ hU.mem_nhds hx')
  filter_upwards [h1, htR] with z hz hzR
  exact ⟨t z, hz, Quotient.sound hzR⟩

namespace QuotientSlice

variable (s : QuotientSlice IM R F n)

open Classical in
/-- The map from `M/R` to `F` which is induced by the coordinates of a quotient slice. -/
def quotientCoord (q : Quotient R) : F :=
  if h : ∃ x ∈ s.source, Quotient.mk R x = q then s.coord h.choose else 0

/-- The induced map at the class of a point of the slice. -/
theorem quotientCoord_mk {x : M} (hx : x ∈ s.source) :
    s.quotientCoord (Quotient.mk R x) = s.coord x := by
  have h : ∃ x' ∈ s.source, Quotient.mk R x' = Quotient.mk R x := ⟨x, hx, rfl⟩
  rw [quotientCoord, dite_eq_left h]
  exact s.coord_eq _ h.choose_spec.1 x hx (Quotient.exact h.choose_spec.2)

/-- The coordinates followed by the section do not change the class of a point. -/
theorem mk_point_coord {x : M} (hx : x ∈ s.source) :
    Quotient.mk R (s.point (s.coord x)) = Quotient.mk R x :=
  Quotient.sound (s.rel_point x hx)

/-- **The chart of `M/R`** which is induced by a quotient slice. -/
def chart (hR : IsOpenQuotientMap (Quotient.mk R)) : OpenPartialHomeomorph (Quotient R) F where
  toFun := s.quotientCoord
  invFun y := Quotient.mk R (s.point y)
  source := Quotient.mk R '' s.source
  target := s.target
  map_source' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [s.quotientCoord_mk hx]
    exact s.mapsTo_coord hx
  map_target' y hy := ⟨s.point y, s.mapsTo_point hy, rfl⟩
  left_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [s.quotientCoord_mk hx]
    exact s.mk_point_coord hx
  right_inv' y hy := by rw [s.quotientCoord_mk (s.mapsTo_point hy), s.coord_point y hy]
  open_source := hR.isOpenMap _ s.isOpen_source
  open_target := s.isOpen_target
  continuousOn_toFun := by
    rintro _ ⟨x, hx, rfl⟩
    refine ContinuousAt.continuousWithinAt (hR.continuousAt_comp_iff.1 ?_)
    refine (s.contMDiffOn_coord.continuousOn.continuousAt
      (s.isOpen_source.mem_nhds hx)).congr ?_
    filter_upwards [s.isOpen_source.mem_nhds hx] with z hz using (s.quotientCoord_mk hz).symm
  continuousOn_invFun := hR.continuous.comp_continuousOn s.contMDiffOn_point.continuousOn

/-- The coordinate changes between the charts of two quotient slices are of class `C^n`. -/
theorem contDiffAt_quotientCoord_point (hR : HasSmoothTransports IM R n)
    (s' : QuotientSlice IM R F n) {y : F} (hy : y ∈ s.target)
    (hy' : Quotient.mk R (s.point y) ∈ Quotient.mk R '' s'.source) :
    ContDiffAt ℝ n (fun z => s'.quotientCoord (Quotient.mk R (s.point z))) y := by
  obtain ⟨x', hx', hxx'⟩ := hy'
  obtain ⟨t, ht, htx, htR⟩ := hR (s.point y) x' (R.symm (Quotient.exact hxx'))
  have hp : ContMDiffAt 𝓘(ℝ, F) IM n s.point y :=
    s.contMDiffOn_point.contMDiffAt (s.isOpen_target.mem_nhds hy)
  have h1 : ContMDiffAt 𝓘(ℝ, F) IM n (t ∘ s.point) y := ht.comp y hp
  have h2 : (t ∘ s.point) y ∈ s'.source := by rwa [comp_apply, htx]
  have h3 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) n (s'.coord ∘ (t ∘ s.point)) y :=
    (s'.contMDiffOn_coord.contMDiffAt (s'.isOpen_source.mem_nhds h2)).comp y h1
  refine (contMDiffAt_iff_contDiffAt.1 h3).congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.eventually_mem (s'.isOpen_source.mem_nhds h2),
    hp.continuousAt.eventually htR] with z hz hzR
  rw [comp_apply, ← s'.quotientCoord_mk hz]
  exact congrArg s'.quotientCoord (Quotient.sound (R.symm hzR))

end QuotientSlice

section Quotient

variable (hR : HasSmoothTransports IM R n) (S : M → QuotientSlice IM R F n)
  (hS : ∀ x, x ∈ (S x).source)

/-- The charted space structure of `M/R` whose charts are induced by quotient slices. -/
@[instance_reducible]
def quotientChartedSpaceOfSlices : ChartedSpace F (Quotient R) where
  atlas := range fun x => (S x).chart hR.isOpenQuotientMap
  chartAt q := (S q.out).chart hR.isOpenQuotientMap
  mem_chart_source q := ⟨q.out, hS _, Quotient.out_eq q⟩
  chart_mem_atlas q := ⟨q.out, rfl⟩

/-- `M/R` with the charts which are induced by quotient slices is a `C^n` manifold. -/
theorem isManifold_quotientChartedSpaceOfSlices :
    letI := quotientChartedSpaceOfSlices hR S hS
    IsManifold 𝓘(ℝ, F) n (Quotient R) := by
  let _ := quotientChartedSpaceOfSlices hR S hS
  refine isManifold_of_contDiffOn 𝓘(ℝ, F) n (Quotient R) ?_
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩ y hy
  have hy1 : y ∈ (S x).target := hy.1.1
  exact ((S x).contDiffAt_quotientCoord_point hR (S x') hy1 hy.1.2).contDiffWithinAt

variable [FiniteDimensional ℝ EM] [FiniteDimensional ℝ F] [IM.Boundaryless] [IsManifold IM n M]

/-- **The quotient map is a submersion** for the manifold structure on `M/R` which is induced by
quotient slices. -/
theorem isSubmersion_quotientMk_of_slices (hn : 1 ≤ n) :
    letI := quotientChartedSpaceOfSlices hR S hS
    IsSubmersion IM 𝓘(ℝ, F) n (Quotient.mk R) := by
  let _ := quotientChartedSpaceOfSlices hR S hS
  have hM := isManifold_quotientChartedSpaceOfSlices hR S hS
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have hatlas : ∀ x, (S x).chart hR.isOpenQuotientMap ∈
      IsManifold.maximalAtlas 𝓘(ℝ, F) n (Quotient R) := fun x =>
    IsManifold.subset_maximalAtlas ⟨x, rfl⟩
  have hsmooth : ContMDiff IM 𝓘(ℝ, F) n (Quotient.mk R) := by
    intro x
    have h1 : ContMDiffAt IM 𝓘(ℝ, F) n (S x).coord x :=
      (S x).contMDiffOn_coord.contMDiffAt ((S x).isOpen_source.mem_nhds (hS x))
    have h2 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) n
        ((S x).chart hR.isOpenQuotientMap).symm ((S x).coord x) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (hatlas x)).contMDiffAt
        ((S x).isOpen_target.mem_nhds ((S x).mapsTo_coord (hS x)))
    refine (h2.comp x h1).congr_of_eventuallyEq ?_
    filter_upwards [(S x).isOpen_source.mem_nhds (hS x)] with z hz
    exact ((S x).mk_point_coord hz).symm
  refine (hsmooth.isSubmersionOfComplement_of_surjective_mfderiv hn fun x => ?_).isSubmersion
  -- A local section through `x`.
  let e := (S x).chart hR.isOpenQuotientMap
  have hq : Quotient.mk R x ∈ e.source := ⟨x, hS x, rfl⟩
  have heq : e (Quotient.mk R x) = (S x).coord x := (S x).quotientCoord_mk (hS x)
  have hrel : R ((S x).point (e (Quotient.mk R x))) x := heq ▸ (S x).rel_point x (hS x)
  obtain ⟨t, ht, htx, htR⟩ := hR _ _ hrel
  have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) n e (Quotient.mk R x) :=
    (contMDiffOn_of_mem_maximalAtlas (hatlas x)).contMDiffAt (e.open_source.mem_nhds hq)
  have h2 : ContMDiffAt 𝓘(ℝ, F) IM n (S x).point (e (Quotient.mk R x)) :=
    (S x).contMDiffOn_point.contMDiffAt ((S x).isOpen_target.mem_nhds (e.map_source hq))
  have h3 : ContMDiffAt 𝓘(ℝ, F) IM n ((S x).point ∘ e) (Quotient.mk R x) := h2.comp _ h1
  have h4 : ContMDiffAt 𝓘(ℝ, F) IM n (t ∘ ((S x).point ∘ e)) (Quotient.mk R x) :=
    ContMDiffAt.comp (f := (S x).point ∘ e) (Quotient.mk R x) ht h3
  have h5 : Quotient.mk R ∘ (t ∘ ((S x).point ∘ e)) =ᶠ[𝓝 (Quotient.mk R x)] id := by
    filter_upwards [e.open_source.mem_nhds hq, h3.continuousAt.eventually htR] with q hq' hqR
    exact (Quotient.sound hqR).trans (e.left_inv hq')
  have h6 := h5.mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, F))
  have h7 : (t ∘ ((S x).point ∘ e)) (Quotient.mk R x) = x := htx
  rw [mfderiv_comp _ (hsmooth.mdifferentiable hn0 _) (h4.mdifferentiableAt hn0), mfderiv_id] at h6
  have h8 : Surjective (mfderiv IM 𝓘(ℝ, F) (Quotient.mk R)
      ((t ∘ ((S x).point ∘ e)) (Quotient.mk R x))) := fun v => ⟨_, DFunLike.congr_fun h6 v⟩
  exact h7 ▸ h8

end Quotient

end TopComb
