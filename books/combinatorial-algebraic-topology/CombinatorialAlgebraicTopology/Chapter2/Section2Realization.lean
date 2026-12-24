module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyFinite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Topology.WedgeSum
public import TopComb.Homotopy.Backport.UnreducedSuspension
public import TopComb.Spaces.SphereJoin
public import TopComb.Spaces.LinearJoin
public import TopComb.Spaces.QuotientJoinTopology

/-!
# Chapter 2, Section 2: geometric realizations

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsections 2.2.1 and 2.2.2, pp. 16–23,
Definitions 2.26–2.28, Proposition 2.29, Definitions 2.30 and 2.31, Example 2.32 and
Proposition 2.33.

The realization of `K : AbstractSimplicialComplex V` is `K.Realization`: the finitely supported
functions `x : V → ℝ` with `x ≥ 0` and `∑ x v = 1` whose support is a simplex of `K`, with the weak
topology.
-/

@[expose] public section

open AbstractSimplicialComplex Topology

namespace CombinatorialAlgebraicTopology

/-! ### Simplices -/

/-- **Definition 2.26** (1) (p. 16). A set is a geometric `n`-simplex, that is, the convex hull of
`n + 1` affinely independent points, if and only if it is the closed interior of an affine
`n`-simplex in the sense of Mathlib. -/
theorem definition_2_26 {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ) (A : Set E) :
    (∃ p : Fin (n + 1) → E, AffineIndependent ℝ p ∧ convexHull ℝ (Set.range p) = A) ↔
      ∃ s : Affine.Simplex ℝ E n, s.closedInterior = A := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, (Affine.Simplex.convexHull_eq_closedInterior ⟨p, hp⟩).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.points, s.independent, s.convexHull_eq_closedInterior⟩

/-- **Definition 2.26**, the general form (p. 16). For a finite set `A` and `B ⊆ A` the standard
`B`-simplex in `ℝ^A`, spanned by the unit vectors with index in `B`, consists of the `x ≥ 0` with
coordinate sum `1` and with `x a = 0` for `a ∉ B`. -/
theorem definition_2_26_finite {A : Type*} [Fintype A] [DecidableEq A] (B : Finset A) :
    convexHull ℝ ((fun b => (Pi.single b 1 : A → ℝ)) '' (B : Set A)) =
      {x | (∀ a, 0 ≤ x a) ∧ (∀ a ∉ B, x a = 0) ∧ ∑ a, x a = 1} := by
  ext x
  rw [TauCeti.mem_convexHull_pi_single_iff]
  exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

/-- **Definition 2.26** (2) (p. 16). The standard `n`-simplex, the convex hull of the standard unit
vectors of `ℝ^(n+1)`, consists of the `x ≥ 0` with coordinate sum `1`. The unit vectors are affinely
independent, so that it is a geometric `n`-simplex. -/
theorem definition_2_26_standard (n : ℕ) :
    convexHull ℝ (Set.range fun i : Fin (n + 1) => (Pi.single i 1 : Fin (n + 1) → ℝ)) =
        {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} ∧
      AffineIndependent ℝ fun i : Fin (n + 1) => (Pi.single i 1 : Fin (n + 1) → ℝ) := by
  refine ⟨?_, (Pi.linearIndependent_single_one (Fin (n + 1)) ℝ).affineIndependent⟩
  have h := definition_2_26_finite (Finset.univ : Finset (Fin (n + 1)))
  rw [Finset.coe_univ, Set.image_univ] at h
  rw [h]
  simp

/-! ### The realization of a complex -/

variable {V W U : Type*}

/-- **Definition 2.27** (p. 16). For a finite complex `Δ` with vertex set `V` the space
`Δ.Realization` is homeomorphic to the union of the standard `s`-simplices in `ℝ^V` over the
simplices `s` of `Δ`, with the topology of a subspace; the homeomorphism preserves the
coordinates. -/
theorem definition_2_27 [Finite V] [DecidableEq V] (Δ : AbstractSimplicialComplex V) :
    ∃ e : Δ.Realization ≃ₜ
        (⋃ s ∈ Δ, convexHull ℝ ((fun v => (Pi.single v 1 : V → ℝ)) '' (s : Set V)) :
          Set (V → ℝ)),
      ∀ x, (e x : V → ℝ) = x.1 := by
  have := Fintype.ofFinite V
  have hfin : Δ.faces.Finite := Set.toFinite _
  have hr : (Set.range fun x : Δ.Realization => (x.1 : V → ℝ)) =
      ⋃ s ∈ Δ, convexHull ℝ ((fun v => (Pi.single v 1 : V → ℝ)) '' (s : Set V)) := by
    ext z
    rw [mem_range_realization_coe_iff]
    simp only [Set.mem_iUnion, definition_2_26_finite, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨_, h2, h0, fun a ha => ?_, h1⟩
      simpa using ha
    · rintro ⟨s, hs, h0, h1, h2⟩
      refine ⟨h0, h2, (Δ.isRelLowerSet_faces hs).2 (fun a ha => ?_) ?_⟩
      · by_contra hne
        exact Finsupp.mem_support_iff.1 ha (h1 a hne)
      · by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
        have hz : z = 0 := by
          funext a
          exact DFunLike.congr_fun hne a
        simp [hz] at h2
  exact ⟨(Δ.realizationHomeomorphRange hfin).trans (Homeomorph.setCongr hr), fun x =>
    Δ.coe_realizationHomeomorphRange_apply hfin x⟩

/-- **Definition 2.28** (pp. 17–18), the points. The points of the realization of `Δ` correspond to
the convex combinations of vertices, the functions `f : V → ℝ` with `f ≥ 0`, with finite support and
with `∑ f v = 1`, whose support is a simplex of `Δ`. -/
theorem definition_2_28 (Δ : AbstractSimplicialComplex V) :
    ∃ e : Δ.Realization ≃ {f : V → ℝ // (∀ v, 0 ≤ f v) ∧ (Function.support f).Finite ∧
        ∑ᶠ v, f v = 1 ∧ ∃ s ∈ Δ, (s : Set V) = Function.support f},
      ∀ x, (e x : V → ℝ) = x.1 := by
  have hsum : ∀ x : V →₀ ℝ, ∑ᶠ v, x v = x.sum fun _ r => r := fun x =>
    finsum_eq_sum_of_support_subset _ (by simp)
  let F : Δ.Realization → {f : V → ℝ // (∀ v, 0 ≤ f v) ∧ (Function.support f).Finite ∧
      ∑ᶠ v, f v = 1 ∧ ∃ s ∈ Δ, (s : Set V) = Function.support f} := fun x =>
    ⟨x.1, Realization.nonneg Δ x, x.1.hasFiniteSupport, by rw [hsum, Realization.sum_eq_one],
      x.1.support, support_mem Δ x, x.1.fun_support_eq.symm⟩
  refine ⟨Equiv.ofBijective F ⟨fun x y h => ?_, fun f => ?_⟩, fun _ => rfl⟩
  · exact Subtype.ext (DFunLike.coe_injective (congrArg Subtype.val h))
  · obtain ⟨f, h0, h1, h2, s, hs, hsf⟩ := f
    let x : V →₀ ℝ := Finsupp.ofSupportFinite f h1
    have hx : x.support = s := Finset.coe_injective ((x.fun_support_eq).symm.trans hsf.symm)
    refine ⟨⟨x, ?_⟩, rfl⟩
    rw [TauCeti.mem_standardGeometricComplex_space_iff]
    exact ⟨h0, (hsum x).symm.trans h2, hx ▸ hs⟩

/-! ### The metric -/

private theorem finsum_dist_eq {x y : V →₀ ℝ} {s : Finset V} (hx : x.support ⊆ s)
    (hy : y.support ⊆ s) : ∑ᶠ v, |x v - y v| = ∑ v ∈ s, |x v - y v| := by
  refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
  by_contra h
  have h1 : x v = 0 := Finsupp.notMem_support_iff.1 fun h' => h (hx h')
  have h2 : y v = 0 := Finsupp.notMem_support_iff.1 fun h' => h (hy h')
  exact hv (by simp [h1, h2])

/-- The set of points of the realization, with the metric of display (2.4). -/
private def MetricRealization (Δ : AbstractSimplicialComplex V) : Type _ := Δ.Realization

private def toMetric (Δ : AbstractSimplicialComplex V) (x : Δ.Realization) :
    MetricRealization Δ := x

private def ofMetric (Δ : AbstractSimplicialComplex V) (x : MetricRealization Δ) :
    Δ.Realization := x

private noncomputable instance metricSpace (Δ : AbstractSimplicialComplex V) :
    MetricSpace (MetricRealization Δ) := by
  classical
  exact {
    dist := fun x y => ∑ᶠ v, |x.1 v - y.1 v|
    dist_self := fun x => by simp
    dist_comm := fun x y => by simp only [abs_sub_comm]
    dist_triangle := fun x y z => by
      have hx : x.1.support ⊆ x.1.support ∪ y.1.support ∪ z.1.support := by
        rw [Finset.union_assoc]; exact Finset.subset_union_left
      have hy : y.1.support ⊆ x.1.support ∪ y.1.support ∪ z.1.support :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have hz : z.1.support ⊆ x.1.support ∪ y.1.support ∪ z.1.support :=
        Finset.subset_union_right
      rw [finsum_dist_eq hx hz, finsum_dist_eq hx hy, finsum_dist_eq hy hz,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => abs_sub_le _ _ _
    eq_of_dist_eq_zero := fun {x y} h => by
      have h' : ∑ᶠ v, |x.1 v - y.1 v| = 0 := h
      rw [finsum_dist_eq Finset.subset_union_left Finset.subset_union_right,
        Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _] at h'
      refine Subtype.ext (Finsupp.ext fun v => ?_)
      by_cases hv : v ∈ x.1.support ∪ y.1.support
      · exact sub_eq_zero.1 (abs_eq_zero.1 (h' v hv))
      · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff,
          Finsupp.notMem_support_iff] at hv
        rw [hv.1, hv.2] }

private theorem MetricRealization.dist_eq {Δ : AbstractSimplicialComplex V}
    (x y : MetricRealization Δ) : dist x y = ∑ᶠ v, |x.1 v - y.1 v| := rfl

private theorem continuous_toMetric (Δ : AbstractSimplicialComplex V) :
    Continuous (toMetric Δ) := by
  rw [continuous_iff_faceInclusion]
  refine fun s => continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hcoe : Continuous fun y : StandardSimplex s.1 => (y.1 : V → ℝ) := continuous_induced_dom
  have h0 : Filter.Tendsto (fun y : StandardSimplex s.1 => ∑ v ∈ s.1, |y.1 v - x.1 v|) (𝓝 x)
      (𝓝 (∑ v ∈ s.1, |x.1 v - x.1 v|)) := (continuous_finsetSum s.1 fun v _ =>
    (((continuous_apply v).comp hcoe).sub (continuous_const (y := x.1 v))).abs).tendsto x
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at h0
  refine h0.congr fun y => ?_
  change _ = ∑ᶠ v, |(faceInclusion Δ s y).1 v - (faceInclusion Δ s x).1 v|
  rw [faceInclusion_val, faceInclusion_val]
  exact (finsum_dist_eq (StandardSimplex.support_subset y) (StandardSimplex.support_subset x)).symm

private theorem continuous_metric_apply (Δ : AbstractSimplicialComplex V) (v : V) :
    Continuous fun x : MetricRealization Δ => x.1 v := by
  classical
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, MetricRealization.dist_eq,
    finsum_dist_eq (s := insert v (x.1.support ∪ y.1.support))
      (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      (Finset.subset_union_right.trans (Finset.subset_insert _ _))]
  exact Finset.single_le_sum (f := fun w => |x.1 w - y.1 w|) (fun _ _ => abs_nonneg _)
    (Finset.mem_insert_self _ _)

/-- **Display (2.4)** (p. 18). The function `d(x, y) = ∑ |x v - y v|` is a metric on the
realization of `Δ`. The sets that are open for the metric are open in `Δ.Realization`. If every
vertex of `Δ` lies in finitely many simplices, for example if `Δ` is finite, then the metric induces
the topology of `Δ.Realization`. -/
theorem display_2_4 (Δ : AbstractSimplicialComplex V) :
    ∃ m : MetricSpace Δ.Realization, (∀ x y, m.dist x y = ∑ᶠ v, |x.1 v - y.1 v|) ∧
      (∀ A, IsOpen[m.toUniformSpace.toTopologicalSpace] A → IsOpen A) ∧
      ((∀ v, {s ∈ Δ.faces | v ∈ s}.Finite) →
        ∀ A, IsOpen[m.toUniformSpace.toTopologicalSpace] A ↔ IsOpen A) := by
  classical
  have h1 : ∀ A : Set (MetricRealization Δ), IsOpen A →
      IsOpen (toMetric Δ ⁻¹' A) :=
    fun A hA => (continuous_toMetric Δ).isOpen_preimage A hA
  refine ⟨metricSpace Δ, fun _ _ => rfl, h1,
    fun hfin A => ⟨h1 A, fun hA => ?_⟩⟩
  have hemb := isEmbedding_realization_coe_of_finite_vertex_stars Δ fun v => by
    refine ((hfin v).biUnion fun s _ => (s.powerset.finite_toSet)).subset fun s hs => ?_
    rw [Set.mem_iUnion₂]
    have h := (PreAbstractSimplicialComplex.mem_closedStar_nonempty.1 hs).2
    exact ⟨s ∪ {v}, ⟨h, by simp⟩, by simp⟩
  have hc : Continuous (ofMetric Δ) := by
    rw [hemb.continuous_iff]
    exact continuous_pi fun v => continuous_metric_apply Δ v
  exact hc.isOpen_preimage A hA

/-! ### Simplicial maps -/

section Maps

variable [DecidableEq V] [DecidableEq W] [DecidableEq U] {Δ₁ : AbstractSimplicialComplex V}
  {Δ₂ : AbstractSimplicialComplex W} {Δ₃ : AbstractSimplicialComplex U}

omit [DecidableEq V] in
/-- **Proposition 2.29** (p. 18), with display (2.5). A simplicial map `f` from `Δ₁` to `Δ₂` induces
a continuous map of the realizations, which sends `∑ tᵢ vᵢ` to `∑ tᵢ f(vᵢ)`. It is
`f.realizationMap`. -/
theorem proposition_2_29 (f : PreAbstractSimplicialComplex.SimplicialMap
    Δ₁.toPreAbstractSimplicialComplex Δ₂.toPreAbstractSimplicialComplex) :
    Continuous f.realizationMap ∧
      ∀ x, (f.realizationMap x).1 = x.1.sum fun v t => Finsupp.single (f v) t :=
  ⟨f.realizationMap.continuous, fun x => f.realizationMap_val x⟩

omit [DecidableEq V] in
/-- **Display (2.6)** (p. 19): `|f ∘ g| = |f| ∘ |g|`. -/
theorem display_2_6 (g : PreAbstractSimplicialComplex.SimplicialMap
      Δ₁.toPreAbstractSimplicialComplex Δ₂.toPreAbstractSimplicialComplex)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      Δ₂.toPreAbstractSimplicialComplex Δ₃.toPreAbstractSimplicialComplex) :
    ⇑(f.comp g).realizationMap = f.realizationMap ∘ g.realizationMap := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
  rfl

/-- **Display (2.7)** (p. 19): `|f⁻¹| = |f|⁻¹`. If the simplicial map `f` has an inverse `g` that is
also a simplicial map, then `|f|` is a homeomorphism with inverse `|g|`. -/
theorem display_2_7 (f : PreAbstractSimplicialComplex.SimplicialMap
      Δ₁.toPreAbstractSimplicialComplex Δ₂.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap
      Δ₂.toPreAbstractSimplicialComplex Δ₁.toPreAbstractSimplicialComplex)
    (hgf : ∀ v, g (f v) = v) (hfg : ∀ w, f (g w) = w) :
    ∃ e : Δ₁.Realization ≃ₜ Δ₂.Realization, ⇑e = f.realizationMap ∧
      ⇑e.symm = g.realizationMap :=
  ⟨f.realizationHomeomorph g (DFunLike.ext _ _ fun v => by simpa using hgf v)
      (DFunLike.ext _ _ fun w => by simpa using hfg w),
    funext fun x => f.realizationHomeomorph_apply g _ _ x,
    funext fun x => f.realizationHomeomorph_symm_apply g _ _ x⟩

end Maps

/-! ### Star, wedge and join -/

/-- The decomposition after display (2.3) on p. 20: the realization of `Δ` is the union of the
closed subsets that belong to the closed star and to the deletion of a vertex `v`. -/
theorem section_2_2_star [DecidableEq V] (Δ : AbstractSimplicialComplex V) (v : V) :
    IsClosed {x : Δ.Realization | x.1.support ∈
        PreAbstractSimplicialComplex.closedStar Δ.toPreAbstractSimplicialComplex {v}} ∧
      IsClosed {x : Δ.Realization | x.1.support ∈
        PreAbstractSimplicialComplex.deletion Δ.toPreAbstractSimplicialComplex {v}} ∧
      {x : Δ.Realization | x.1.support ∈
          PreAbstractSimplicialComplex.closedStar Δ.toPreAbstractSimplicialComplex {v}} ∪
        {x : Δ.Realization | x.1.support ∈
          PreAbstractSimplicialComplex.deletion Δ.toPreAbstractSimplicialComplex {v}} =
        Set.univ := by
  refine ⟨isClosed_setOf_support_mem fun s hs => ?_, isClosed_setOf_support_mem fun s hs => ?_, ?_⟩
  · exact (PreAbstractSimplicialComplex.mem_closedStar.1 hs).1
  · exact (PreAbstractSimplicialComplex.mem_deletion.1 hs).1
  · refine Set.eq_univ_of_forall fun x => ?_
    by_cases hv : v ∈ x.1.support
    · refine Or.inl (PreAbstractSimplicialComplex.mem_closedStar.2 ⟨support_mem Δ x, ?_⟩)
      rw [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hv)]
      exact support_mem Δ x
    · exact Or.inr (PreAbstractSimplicialComplex.mem_deletion.2 ⟨support_mem Δ x,
        by simpa using hv⟩)

/-- **Definition 2.30** (p. 20). The wedge of `X 0` and `X 1` with respect to `x 0` and `x 1` is the
quotient of the disjoint union by the relation that identifies `x 0` with `x 1`: the map `q` from
the disjoint union is a quotient map, and two different points have the same image if and only if
they are the points `x 0` and `x 1`. -/
theorem definition_2_30 {X : Fin 2 → Type*} [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i) :
    let q : X 0 ⊕ X 1 → TauCeti.WedgeSum x :=
      Sum.elim (TauCeti.WedgeSum.incl x 0) (TauCeti.WedgeSum.incl x 1)
    IsQuotientMap q ∧ ∀ a b, q a = q b ↔ a = b ∨
      (a = Sum.inl (x 0) ∧ b = Sum.inr (x 1)) ∨ (a = Sum.inr (x 1) ∧ b = Sum.inl (x 0)) := by
  intro q
  have hq : Continuous q := (TauCeti.WedgeSum.incl x 0).continuous.sumElim
    (TauCeti.WedgeSum.incl x 1).continuous
  refine ⟨isQuotientMap_iff_isClosed.2 ⟨fun w => ?_, fun s => ⟨fun h => h.preimage hq, fun h =>
    TauCeti.WedgeSum.isClosed_iff.2 fun i => ?_⟩⟩, fun a b => ?_⟩
  · induction w using TauCeti.WedgeSum.ind with
    | base => exact ⟨Sum.inl (x 0), TauCeti.WedgeSum.incl_apply_self 0⟩
    | incl i y =>
      fin_cases i
      exacts [⟨Sum.inl y, rfl⟩, ⟨Sum.inr y, rfl⟩]
  · fin_cases i
    exacts [h.preimage continuous_inl, h.preimage continuous_inr]
  · rcases a with a | a <;> rcases b with b | b <;>
      simp [q, TauCeti.WedgeSum.incl_eq_incl_iff]

open TopComb in
open scoped unitInterval in
/-- **Definition 2.31** (p. 20). The join of `X` and `Y` is the quotient of `I × X × Y` by the
relation with `(0, x, y) ~ (0, x, y')` and `(1, x, y) ~ (1, x', y)`. In `QuotientJoin X Y` the
parameter comes last and has the opposite direction, so that the class of `(t, x, y)` is
`QuotientJoin.mk (x, y, 1 - t)`. -/
theorem definition_2_31 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    let q : I × X × Y → QuotientJoin X Y := fun p => QuotientJoin.mk (p.2.1, p.2.2, σ p.1)
    IsQuotientMap q ∧ ∀ (t t' : I) (x x' : X) (y y' : Y), q (t, x, y) = q (t', x', y') ↔
      (t, x, y) = (t', x', y') ∨ (t = 0 ∧ t' = 0 ∧ x = x') ∨ (t = 1 ∧ t' = 1 ∧ y = y') := by
  intro q
  let e : I × X × Y ≃ₜ X × Y × I :=
    (Homeomorph.prodComm _ _).trans ((Homeomorph.prodAssoc _ _ _).trans
      ((Homeomorph.refl X).prodCongr ((Homeomorph.refl Y).prodCongr unitInterval.symmHomeomorph)))
  refine ⟨QuotientJoin.isQuotientMap_mk.comp e.isQuotientMap, fun t t' x x' y y' => ?_⟩
  rw [QuotientJoin.mk_eq_mk_iff]
  simp only [Prod.mk.injEq, unitInterval.symm_eq_zero, unitInterval.symm_eq_one,
    unitInterval.symm_inj]
  tauto

section Join

private theorem sum_coe_eq_one [Fintype V] {Δ : AbstractSimplicialComplex V} (x : Δ.Realization) :
    ∑ v, x.1 v = 1 := by
  rw [← Realization.sum_eq_one Δ x, Finsupp.sum_fintype _ _ fun _ => rfl]

private theorem mem_of_scaled [Finite V] {Δ : AbstractSimplicialComplex V} (x : Δ.Realization)
    {s : Finset V} (hs : ∀ v ∈ s, x.1 v ≠ 0) : s = ∅ ∨ s ∈ Δ := by
  refine s.eq_empty_or_nonempty.imp id fun hne => ?_
  exact (Δ.isRelLowerSet_faces (support_mem Δ x)).2
    (fun v hv => Finsupp.mem_support_iff.2 (hs v hv)) hne

private theorem exists_scaled [Fintype V] [Nonempty V] {Δ : AbstractSimplicialComplex V}
    {z : V → ℝ} (h0 : ∀ v, 0 ≤ z v) {c : ℝ} (hc : ∑ v, z v = c)
    (hz : ∀ s : Finset V, (∀ v, v ∈ s ↔ z v ≠ 0) → s = ∅ ∨ s ∈ Δ) :
    ∃ x : Δ.Realization, ∀ v, c * x.1 v = z v := by
  classical
  by_cases h : c = 0
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨vertex Δ v₀, fun v => ?_⟩
    rw [h, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => h0 v).1 (hc.trans h) v
      (Finset.mem_univ v)).symm
  · have hc0 : 0 ≤ c := hc ▸ Finset.sum_nonneg fun v _ => h0 v
    refine ⟨⟨Finsupp.equivFunOnFinite.symm fun v => c⁻¹ * z v, ?_⟩, fun v => ?_⟩
    · rw [TauCeti.mem_standardGeometricComplex_space_iff]
      refine ⟨fun v => mul_nonneg (inv_nonneg.2 hc0) (h0 v), ?_, ?_⟩
      · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ v, c⁻¹ * z v = 1
        rw [← Finset.mul_sum, hc, inv_mul_cancel₀ h]
      · refine (hz _ fun v => ?_).resolve_left fun hs => h ?_
        · simp [h]
        · rw [← hc]
          refine Finset.sum_eq_zero fun v _ => ?_
          have : v ∉ (Finsupp.equivFunOnFinite.symm fun v => c⁻¹ * z v).support := by simp [hs]
          simpa [h] using this
    · change c * (c⁻¹ * z v) = z v
      rw [mul_inv_cancel_left₀ h]

open TopComb in
/-- **Display (2.9)** (p. 20), for finite complexes with at least one vertex: the join of the
realizations of `Δ₁` and `Δ₂` is homeomorphic to the realization of the simplicial join. In the
notation of p. 21 the point `(t x, (1 - t) y)` of the join is sent to the point with the
coordinates `t x v` and `(1 - t) y w`. -/
theorem display_2_9 [Finite V] [Finite W] [Nonempty V] [Nonempty W] [DecidableEq V] [DecidableEq W]
    (Δ₁ : AbstractSimplicialComplex V) (Δ₂ : AbstractSimplicialComplex W) :
    ∃ e : QuotientJoin Δ₁.Realization Δ₂.Realization ≃ₜ (Δ₁.join Δ₂).Realization,
      ∀ x y t, (∀ v, (e (QuotientJoin.mk (x, y, t))).1 (Sum.inl v) = t * x.1 v) ∧
        ∀ w, (e (QuotientJoin.mk (x, y, t))).1 (Sum.inr w) = (1 - t) * y.1 w := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  let f : Δ₁.Realization × Δ₂.Realization × unitInterval → V ⊕ W → ℝ := fun p =>
    Sum.elim (fun v => p.2.2 * p.1.1 v) fun w => (1 - p.2.2) * p.2.1.1 w
  have hmem : ∀ p, Finsupp.equivFunOnFinite.symm (f p) ∈
      (standardGeometricComplex (Δ₁.join Δ₂)).space := by
    rintro ⟨x, y, t⟩
    have h0 := t.2.1
    have h1 := sub_nonneg.2 t.2.2
    have hsum : ∑ u, f (x, y, t) u = 1 := by
      simp only [f, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
        sum_coe_eq_one]
      ring
    rw [TauCeti.mem_standardGeometricComplex_space_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (v | w)
      exacts [mul_nonneg h0 (Realization.nonneg _ x v), mul_nonneg h1 (Realization.nonneg _ y w)]
    · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact hsum
    · rw [AbstractSimplicialComplex.mem_join_iff]
      refine ⟨?_, mem_of_scaled x fun v hv h => ?_, mem_of_scaled y fun w hw h => ?_⟩
      · by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hz : ∀ u, f (x, y, t) u = 0 := fun u => by
          have : u ∉ (Finsupp.equivFunOnFinite.symm (f (x, y, t))).support := by simp [hne]
          simpa using this
        simp [hz] at hsum
      · simp [f, h] at hv
      · simp [f, h] at hw
  let F : Δ₁.Realization × Δ₂.Realization × unitInterval → (Δ₁.join Δ₂).Realization := fun p =>
    ⟨_, hmem p⟩
  have hcl := (Δ₁.join Δ₂).isClosedEmbedding_realization_coe (Set.toFinite _)
  have hF : Continuous F := by
    rw [hcl.isEmbedding.continuous_iff]
    have h1 := continuous_realization_coe Δ₁
    have h2 := continuous_realization_coe Δ₂
    refine continuous_pi ?_
    rintro (v | w)
    · exact (continuous_subtype_val.comp continuous_snd.snd).mul
        (((continuous_apply v).comp h1).comp continuous_fst)
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd.snd)).mul
        (((continuous_apply w).comp h2).comp continuous_snd.fst)
  have hfib : ∀ p p', F p = F p' ↔ QuotientJoin.mk p = QuotientJoin.mk p' := by
    rintro ⟨x, y, t⟩ ⟨x', y', t'⟩
    have hFf : F (x, y, t) = F (x', y', t') ↔ f (x, y, t) = f (x', y', t') := by
      simp [F, Subtype.ext_iff]
    rw [hFf, QuotientJoin.mk_eq_mk_iff_coords]
    constructor
    · intro h
      have hl : ∀ v, (t : ℝ) * x.1 v = t' * x'.1 v := fun v => congrFun h (Sum.inl v)
      have hr : ∀ w, (1 - (t : ℝ)) * y.1 w = (1 - t') * y'.1 w := fun w => congrFun h (Sum.inr w)
      have ht : t = t' := by
        have := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun v _ => hl v
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_coe_eq_one, sum_coe_eq_one] at this
        exact Subtype.ext (by simpa using this)
      subst ht
      refine ⟨rfl, fun h0 => Subtype.ext (Finsupp.ext fun v => ?_),
        fun h1 => Subtype.ext (Finsupp.ext fun w => ?_)⟩
      · exact mul_left_cancel₀ (fun h => h0 (Subtype.ext h)) (hl v)
      · exact mul_left_cancel₀ (fun h => h1 (Subtype.ext (sub_eq_zero.1 h).symm)) (hr w)
    · rintro ⟨h, hx, hy⟩
      obtain rfl : t = t' := h
      funext u
      rcases u with v | w
      · by_cases h0 : t = 0
        · simp [f, h0]
        · obtain rfl : x = x' := hx h0
          rfl
      · by_cases h1 : t = 1
        · simp [f, h1]
        · obtain rfl : y = y' := hy h1
          rfl
  let k : C(QuotientJoin Δ₁.Realization Δ₂.Realization, (Δ₁.join Δ₂).Realization) :=
    QuotientJoin.lift ⟨F, hF⟩ fun p p' h => (hfib p p').2 h
  have hk : ∀ p, k (QuotientJoin.mk p) = F p := fun p => QuotientJoin.lift_mk _ _ p
  have hbij : Function.Bijective k := by
    refine ⟨fun z z' h => ?_, fun z => ?_⟩
    · obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
      obtain ⟨p', rfl⟩ := QuotientJoin.exists_mk z'
      rw [hk, hk] at h
      exact (hfib p p').1 h
    · have hz0 := Realization.nonneg _ z
      have hz1 := sum_coe_eq_one z
      rw [Fintype.sum_sum_type] at hz1
      have hzs := AbstractSimplicialComplex.mem_join_iff.1 (support_mem _ z)
      obtain ⟨x, hx⟩ := exists_scaled (Δ := Δ₁) (fun v => hz0 (Sum.inl v)) rfl fun s hs => by
        convert hzs.2.1 <;> · ext v; simp [hs]
      obtain ⟨y, hy⟩ := exists_scaled (Δ := Δ₂) (fun w => hz0 (Sum.inr w)) rfl fun s hs => by
        convert hzs.2.2 <;> · ext v; simp [hs]
      refine ⟨QuotientJoin.mk (x, y, ⟨∑ v, z.1 (Sum.inl v),
        Finset.sum_nonneg fun v _ => hz0 _, ?_⟩), (hk _).trans (Subtype.ext ?_)⟩
      · rw [← hz1]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => hz0 _)
      · ext u
        rcases u with v | w
        · exact hx v
        · refine Eq.trans ?_ (hy w)
          change (1 - ∑ v, z.1 (Sum.inl v)) * y.1 w = _
          rw [← hz1, add_sub_cancel_left]
  refine ⟨k.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k hbij),
    fun x y t => ⟨fun v => ?_, fun w => ?_⟩⟩
  · exact congrArg (fun z : (Δ₁.join Δ₂).Realization => z.1 (Sum.inl v)) (hk (x, y, t))
  · exact congrArg (fun z : (Δ₁.join Δ₂).Realization => z.1 (Sum.inr w)) (hk (x, y, t))

end Join

open TopComb in
open scoped unitInterval in
/-- **Example 2.32** (1) (p. 21), the cone. The space `X ∗ point` is the cone over `X`: the
quotient of `I × X` by the relation that identifies all points `(1, x)`. -/
theorem example_2_32_cone (X : Type*) [TopologicalSpace X] :
    let q : I × X → QuotientJoin X Unit := fun p => QuotientJoin.mk (p.2, (), σ p.1)
    IsQuotientMap q ∧ ∀ (t t' : I) (x x' : X), q (t, x) = q (t', x') ↔
      (t, x) = (t', x') ∨ (t = 1 ∧ t' = 1) := by
  intro q
  let e : I × X ≃ₜ I × X × Unit :=
    (Homeomorph.refl I).prodCongr (Homeomorph.prodUnique X Unit).symm
  refine ⟨(definition_2_31 X Unit).1.comp e.isQuotientMap, fun t t' x x' => ?_⟩
  refine ((definition_2_31 X Unit).2 t t' x x' () ()).trans ?_
  simp only [Prod.mk.injEq, and_true]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩ | h)
    exacts [Or.inl h, Or.inl ⟨h1.trans h2.symm, h3⟩, Or.inr h]
  · rintro (h | h)
    exacts [Or.inl h, Or.inr (Or.inr h)]

open TopComb.Examples in
private theorem sphere_zero_apply (s : Sphere 0) : s.1 0 = 1 ∨ s.1 0 = -1 := by
  have h := s.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa using h

private theorem height_iff {a a' t t' : ℝ} {P : Prop} (ha : a = 1 ∨ a = -1)
    (ha' : a' = 1 ∨ a' = -1) (h1 : t ≤ 1) (h1' : t' ≤ 1) :
    ((1 + a * (1 - t)) / 2 = (1 + a' * (1 - t')) / 2 ∧
        (¬(1 + a * (1 - t)) / 2 = 0 → ¬(1 + a * (1 - t)) / 2 = 1 → P)) ↔
      t = t' ∧ (¬t = 0 → P) ∧ (¬t = 1 → a = a') := by
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨?_, fun h0 => h2 (fun h' => h0 ?_) (fun h' => h0 ?_), fun h0 => ?_⟩
    all_goals rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
    all_goals first | rfl | linarith | exact (h0 (by linarith)).elim
  · rintro ⟨rfl, h2, h3⟩
    refine ⟨?_, fun h0 h0' => h2 fun h => ?_⟩
    · by_cases h : t = 1
      · simp [h]
      · rw [h3 h]
    · rcases ha with rfl | rfl
      · exact h0' (by rw [h]; norm_num)
      · exact h0 (by rw [h]; norm_num)

open TopComb.Examples in
open scoped unitInterval in
/-- The height in the suspension of the point with parameter `t` on the segment to the point `s`
of `S⁰`. -/
private noncomputable def suspensionHeight (p : Sphere 0 × I) : I :=
  ⟨(1 + p.1.1 0 * (1 - p.2)) / 2, by
    have h0 := p.2.2.1
    have h1 := p.2.2.2
    rcases sphere_zero_apply p.1 with h | h <;> rw [h] <;> constructor <;> linarith⟩

open TopComb TopComb.Examples in
/-- **Example 2.32** (1) (p. 21), the suspension. The space `X ∗ S⁰` is the suspension of `X`,
the quotient of `X × I` by the relation that identifies all points `(x, 0)` and all points `(x, 1)`.
The homeomorphism sends the point `x` of the join to the class of `(x, 1/2)`. -/
theorem example_2_32_suspension (X : Type*) [TopologicalSpace X] :
    ∃ h : QuotientJoin X (Sphere 0) ≃ₜ TauCeti.UnreducedSuspension X, ∀ x s,
      h (QuotientJoin.mk (x, s, 1)) =
        TauCeti.UnreducedSuspension.mk X (x, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  have hψ : Continuous suspensionHeight := by
    unfold suspensionHeight
    fun_prop
  have hcomp : ∀ p p' : X × Sphere 0 × unitInterval,
      TauCeti.UnreducedSuspension.mk X (p.1, suspensionHeight p.2) =
        TauCeti.UnreducedSuspension.mk X (p'.1, suspensionHeight p'.2) ↔
          QuotientJoin.mk p = QuotientJoin.mk p' := by
    rintro ⟨x, s, t⟩ ⟨x', s', t'⟩
    have hs : s = s' ↔ s.1 0 = s'.1 0 := by
      refine ⟨fun h => by rw [h], fun h => Subtype.ext (PiLp.ext fun i => ?_)⟩
      fin_cases i
      exact h
    rw [TauCeti.UnreducedSuspension.mk_eq_mk_iff, QuotientJoin.mk_eq_mk_iff_coords]
    simp only [suspensionHeight, ne_eq, Subtype.ext_iff (a1 := (_ : unitInterval)), hs,
      Set.Icc.coe_zero, Set.Icc.coe_one]
    exact height_iff (sphere_zero_apply s) (sphere_zero_apply s') t.2.2 t'.2.2
  have hq : IsQuotientMap (Prod.map id suspensionHeight :
      X × Sphere 0 × unitInterval → X × unitInterval) := by
    refine ((isProperMap_id (X := X)).prodMap hψ.isProperMap).isClosedMap.isQuotientMap
      (continuous_id.prodMap hψ) (Function.surjective_id.prodMap fun u => ?_)
    obtain ⟨n, hn⟩ : ∃ n : Sphere 0, n.1 0 = 1 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩
    obtain ⟨m, hm⟩ : ∃ m : Sphere 0, m.1 0 = -1 :=
      ⟨⟨EuclideanSpace.single 0 (-1), by simp⟩, by simp⟩
    have h0 := u.2.1
    have h1 := u.2.2
    rcases le_total (1 / 2 : ℝ) u with h | h
    · refine ⟨(n, ⟨2 - 2 * u, by linarith, by linarith⟩), Subtype.ext ?_⟩
      simp only [suspensionHeight, hn]
      ring
    · refine ⟨(m, ⟨2 * u, by linarith, by linarith⟩), Subtype.ext ?_⟩
      simp only [suspensionHeight, hm]
      ring
  let k : C(QuotientJoin X (Sphere 0), TauCeti.UnreducedSuspension X) := QuotientJoin.lift
    ((TauCeti.UnreducedSuspension.mk X).comp
      ⟨Prod.map id suspensionHeight, continuous_id.prodMap hψ⟩) fun p p' h => (hcomp p p').2 h
  have hk : ∀ p, k (QuotientJoin.mk p) =
      TauCeti.UnreducedSuspension.mk X (p.1, suspensionHeight p.2) := fun p =>
    QuotientJoin.lift_mk _ _ p
  have hh : IsHomeomorph k := by
    refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨IsQuotientMap.of_comp
      QuotientJoin.continuous_mk k.continuous ?_, fun z z' h => ?_⟩
    · exact (funext hk : ⇑k ∘ QuotientJoin.mk = _) ▸
        TauCeti.UnreducedSuspension.isQuotientMap_mk.comp hq
    · obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
      obtain ⟨p', rfl⟩ := QuotientJoin.exists_mk z'
      rw [hk, hk] at h
      exact (hcomp p p').1 h
  refine ⟨hh.homeomorph, fun x s => (hk _).trans ?_⟩
  congr 2
  exact Subtype.ext (by simp [suspensionHeight])

open TopComb TopComb.Examples in
/-- **Example 2.32** (2) (p. 21), display (2.10): `S^m ∗ S^n` is homeomorphic to `S^(m+n+1)`. -/
theorem example_2_32_sphere (m n : ℕ) :
    Nonempty (QuotientJoin (Sphere m) (Sphere n) ≃ₜ Sphere (m + n + 1)) :=
  ⟨QuotientJoin.sphereHomeomorph m n⟩

/-! ### The barycentric subdivision -/

/-- **Proposition 2.33** (p. 22). The realizations of `Δ` and of its barycentric subdivision `Bd Δ`
are homeomorphic. The map from the realization of `Bd Δ` to that of `Δ` sends `∑ bᵢ sᵢ` to the point
whose coordinate at a vertex `v` is the sum of the numbers `bᵢ / |sᵢ|` over the simplices `sᵢ` that
contain `v`. -/
theorem proposition_2_33 [DecidableEq V] (Δ : AbstractSimplicialComplex V) :
    ∃ g : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ.toPreAbstractSimplicialComplex) ≃ₜ Δ.Realization,
      ∀ y v, (g y).1 v = ∑ s ∈ y.1.support with v ∈ s.1, y.1 s / s.1.card := by
  refine ⟨barycentricSubdivisionRealizationHomeomorph Δ, fun y v => ?_⟩
  rw [barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [div_eq_mul_inv]
  · rw [mul_zero]

end CombinatorialAlgebraicTopology
