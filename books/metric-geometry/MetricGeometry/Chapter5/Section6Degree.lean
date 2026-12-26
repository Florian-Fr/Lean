module

public import TopComb.MetricVolume.DegreeModTwo
public import TauCeti.Geometry.Manifold.Degree.Global
import TauCeti.Geometry.Manifold.RegularValue.Fibre
import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.SmoothApprox

/-!
# Chapter 5, Section 6: the degree of a map

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.6.1, pp. 202–205:
regular values, the degree modulo 2, and the integer valued degree of maps between oriented
manifolds.

Regular points and regular values are `TauCeti.IsRegularPoint` and `TauCeti.IsRegularValue`, the
degree modulo 2 is `TopComb.MetricVolume.degreeModTwo`, and the integer valued degree is
`TauCeti.degree`. The manifolds `M` and `N` have finite-dimensional models of the same dimension.
Boundary and corners are allowed; then the regular values are taken in the interior of `N`, and the
maps map the boundary of `M` to the boundary of `N`. The target is connected.
-/

@[expose] public section

open Function Manifold Module Set TauCeti TauCeti.Manifold.Orientation TopComb.MetricVolume
open scoped Manifold ContDiff

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N] in
/-- **Definition 5.6.1** (p. 202), regular points: `x` is a regular point of `f` if the derivative
of `f` at `x` is surjective. -/
theorem definition_5_6_1_point (f : M → N) (x : M) :
    IsRegularPoint I J f x ↔ Surjective (mfderiv I J f x) :=
  isRegularPoint_iff

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N] in
/-- **Definition 5.6.1** (p. 202), regular values: `y` is a regular value of `f` if all points of
the fibre over `y` are regular points. -/
theorem definition_5_6_1 (f : M → N) (y : N) :
    IsRegularValue I J f y ↔ ∀ x, f x = y → IsRegularPoint I J f x :=
  isRegularValue_iff

/-- **Remarks after Definition 5.6.1** (p. 202): the regular values of a smooth map are dense, for a
source without boundary and any dimensions. -/
theorem remark_5_6_1_dense [I.Boundaryless] [LindelofSpace M] {f : M → N}
    (hf : ContMDiff I J ∞ f) : Dense {y | IsRegularValue I J f y} :=
  hf.dense_isRegularValue (by simp)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- **Remarks after Definition 5.6.1** (p. 203): the fibre over a regular value is finite for a
compact source and manifolds of the same dimension. -/
theorem remark_5_6_1_finite [CompactSpace M] [T1Space N] (hdim : finrank ℝ E = finrank ℝ E')
    {f : M → N} (hf : Continuous f) {y : N} (hy : IsRegularValue I J f y) : (f ⁻¹' {y}).Finite :=
  hy.finite_preimage hdim hf

section ModTwo

variable [CompactSpace M] [T2Space M] [T2Space N]

/-- **Propositions 5.6.3 and 5.6.6** (p. 203): the parity of the number of points of the fibre over
a regular value, which is the number `deg₂(f; y)` of Definition 5.6.2, does not depend on the
regular value. The boundary of `M` is mapped to the boundary of `N`, and the regular values are in
the interior of `N`; both conditions are empty for manifolds without boundary. -/
theorem proposition_5_6_6 [ConnectedSpace N] (hdim : finrank ℝ E = finrank ℝ E') {f : M → N}
    (hf : ContMDiff I J ∞ f) (hb : MapsTo f (I.boundary M) (J.boundary N)) {y z : N}
    (hy : y ∈ J.interior N) (hyr : IsRegularValue I J f y) (hz : z ∈ J.interior N)
    (hzr : IsRegularValue I J f z) : ((f ⁻¹' {y}).ncard : ZMod 2) = (f ⁻¹' {z}).ncard :=
  (ZMod.natCast_eq_natCast_iff _ _ _).2 (ncard_fibre_modEq_two hdim hf hb hy hyr hz hzr)

/-- **Proposition 5.6.3** (p. 203): for manifolds without boundary, the parity of the number of
points of the fibre over a regular value does not depend on the regular value. -/
theorem proposition_5_6_3 [ConnectedSpace N] [BoundarylessManifold I M] [BoundarylessManifold J N]
    (hdim : finrank ℝ E = finrank ℝ E') {f : M → N} (hf : ContMDiff I J ∞ f) {y z : N}
    (hy : IsRegularValue I J f y) (hz : IsRegularValue I J f z) :
    ((f ⁻¹' {y}).ncard : ZMod 2) = (f ⁻¹' {z}).ncard :=
  proposition_5_6_6 hdim hf
    (fun x hx ↦ by rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx; exact hx.elim)
    BoundarylessManifold.isInteriorPoint hy BoundarylessManifold.isInteriorPoint hz

/-- **Definitions 5.6.2 and 5.6.4** (p. 203): the degree modulo 2 of `f` is the number modulo 2 of
points of the fibre over any regular value. The boundary may be nonempty, as in Proposition 5.6.6.
-/
theorem definition_5_6_4 [ConnectedSpace N] (hdim : finrank ℝ E = finrank ℝ E') {f : M → N}
    (hf : ContMDiff I J ∞ f) (hb : MapsTo f (I.boundary M) (J.boundary N)) {y : N}
    (hy : y ∈ J.interior N) (hyr : IsRegularValue I J f y) :
    degreeModTwo I J f = (f ⁻¹' {y}).ncard :=
  degreeModTwo_eq_of_isRegularValue hdim hf hb hy hyr

omit [T2Space M] [T2Space N] in
/-- **Definition 5.6.4** (p. 203): there are regular values, also in the interior of the target. -/
theorem definition_5_6_4_exists [Nonempty N] (hdim : finrank ℝ E = finrank ℝ E') {f : M → N}
    (hf : ContMDiff I J ∞ f) : ∃ y ∈ J.interior N, IsRegularValue I J f y := by
  obtain ⟨y, hy, hyr, -⟩ := (DegreeModTwo.dense_isRegularValue_inter hdim hf hf).nonempty
  exact ⟨y, hy, hyr⟩

/-- **Proposition 5.6.6** (p. 203), second part: two smooth maps that are joined by a homotopy of
maps that map the boundary to the boundary have the same degree modulo 2. The homotopy is only
assumed to be continuous. -/
theorem proposition_5_6_6_homotopy [ConnectedSpace N] (hdim : finrank ℝ E = finrank ℝ E')
    {f g : C(M, N)} (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g) (h : f.Homotopy g)
    (hb : ∀ t, ∀ x ∈ I.boundary M, h (t, x) ∈ J.boundary N) :
    degreeModTwo I J f = degreeModTwo I J g :=
  degreeModTwo_eq_of_homotopy hdim hf hg h hb

/-- **Proposition 5.6.5** (p. 203): homotopic smooth maps between manifolds without boundary have
the same degree modulo 2. -/
theorem proposition_5_6_5 [ConnectedSpace N] [BoundarylessManifold I M]
    (hdim : finrank ℝ E = finrank ℝ E') {f g : C(M, N)} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff I J ∞ g) (h : f.Homotopic g) : degreeModTwo I J f = degreeModTwo I J g := by
  obtain ⟨h⟩ := h
  exact degreeModTwo_eq_of_homotopy hdim hf hg h fun t x hx ↦ by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- **Remark after Proposition 5.6.5** (p. 203): a continuous map between manifolds without boundary
is homotopic to a smooth map, and the degree modulo 2 is the same for all these smooth maps. -/
theorem remark_5_6_5 [CompactSpace N] [ConnectedSpace N] [J.Boundaryless]
    [BoundarylessManifold I M] (hdim : finrank ℝ E = finrank ℝ E') (f : C(M, N)) :
    (∃ g : C(M, N), ContMDiff I J ∞ g ∧ f.Homotopic g) ∧
      ∃! d : ZMod 2, ∀ g : C(M, N), ContMDiff I J ∞ g → f.Homotopic g → degreeModTwo I J g = d :=
  exists_contMDiff_homotopic_and_existsUnique_degreeModTwo hdim f

/-- **Proposition 5.6.7** (p. 204): a continuous map `f` of nonzero degree modulo 2 is surjective.
The degree of `f` is the degree of a smooth map `g` that is joined to `f` by a homotopy of maps that
map the boundary to the boundary. -/
theorem proposition_5_6_7 [ConnectedSpace N] (hdim : finrank ℝ E = finrank ℝ E') {f g : C(M, N)}
    (hg : ContMDiff I J ∞ g) (h : f.Homotopy g)
    (hb : ∀ t, ∀ x ∈ I.boundary M, h (t, x) ∈ J.boundary N) (hdeg : degreeModTwo I J g ≠ 0) :
    Surjective f :=
  surjective_of_degreeModTwo_ne_zero hdim hg h hb hdeg

end ModTwo

section Oriented

variable {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ E G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold K ∞ P]
  [CompactSpace M] [T2Space M] [T2Space P] [CompactSpace P] [ConnectedSpace P]
  [BoundarylessManifold I M] [BoundarylessManifold K P] {k : ℕ}
  (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation K P (Fin k))

/-- **Remark 5.6.8** (p. 204): the integer valued degree of a smooth map between closed oriented
manifolds is the sum over the fibre of any regular value of the signs `ε(x)`, which are `1` where
the derivative preserves the orientation and `-1` where it reverses it. In particular this sum does
not depend on the regular value. -/
theorem remark_5_6_8 {f : M → P} (hf : ContMDiff I K ∞ f) {y : P} (hy : IsRegularValue I K f y) :
    degree o o' f = ∑ᶠ x ∈ f ⁻¹' {y}, orientationSign o o' f x := by
  have h : (f ⁻¹' {y}).Finite := hy.finite_preimage rfl hf.continuous
  rw [degree_eq_degreeAtRegularValue o o' hf hf.continuous.isProperMap hy,
    degreeAtRegularValue_eq_sum_of_finite h, finsum_mem_eq_finite_toFinset_sum _ h]

/-- **Remark 5.6.8** (p. 204), the analogue of Proposition 5.6.5: homotopic smooth maps have the
same integer valued degree. -/
theorem remark_5_6_8_homotopic [K.Boundaryless] {f g : C(M, P)} (hf : ContMDiff I K ∞ f)
    (hg : ContMDiff I K ∞ g) (h : f.Homotopic g) : degree o o' f = degree o o' g := by
  obtain ⟨F, hF, hF0, hF1⟩ := h.exists_contMDiff_homotopy (⊤ : ℕ∞) hf hg
  refine degree_eq_of_homotopy o o' hf hg (F := fun z ↦ F (z.1, z.2)) ?_ (fun x ↦ ?_) fun x ↦ ?_
  · exact hF.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  · simpa using hF0 x
  · simpa using hF1 x

/-- **Remark 5.6.8** (p. 204), the analogue of Proposition 5.6.7: a smooth map of nonzero integer
valued degree is surjective. -/
theorem remark_5_6_8_surjective {f : M → P} (hf : ContMDiff I K ∞ f) (h : degree o o' f ≠ 0) :
    Surjective f :=
  surjective_of_degree_ne_zero o o' hf hf.continuous.isProperMap h

/-- **Remark 5.6.8** (p. 205): the degree modulo 2 is the integer valued degree modulo 2. -/
theorem remark_5_6_8_mod_two {f : M → P} (hf : ContMDiff I K ∞ f) :
    degreeModTwo I K f = (degree o o' f : ZMod 2) := by
  obtain ⟨y, hy, hyr⟩ := definition_5_6_4_exists (J := K) rfl hf
  rw [degreeModTwo_eq_of_isRegularValue rfl hf (fun x hx ↦ by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim) hy hyr,
    degree_eq_degreeAtRegularValue o o' hf hf.continuous.isProperMap hyr]
  have h := (ZMod.intCast_eq_intCast_iff _ _ 2).2
    (degreeAtRegularValue_modEq_ncard (o := o) (o' := o') hyr)
  exact (h.trans (Int.cast_natCast _)).symm

end Oriented

end MetricGeometry
