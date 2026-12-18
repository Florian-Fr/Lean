module

public import TopComb.Dimension.OrbitSpace
public import PaperLib.Topology.Dimension.EuclideanDimension
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Covering dimension of locally Euclidean spaces

The covering dimension (`coveringDim` of the vendored PaperLib, with values in `WithBot ℕ∞`) of
topological manifolds and of spaces that are locally homeomorphic to Euclidean spaces, and an
upper bound for the total space of a locally trivial bundle. These are the dimension-theoretic
facts behind Section IV.3 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), where "dimension" is covering dimension.

* `TopComb.IsLocallyEuclideanAt x m`: the point `x` has an open neighborhood homeomorphic to
  `ℝᵐ`;
* `coveringDim_isOpen_euclideanSpace`: a nonempty open subset of `ℝᵐ` has dimension `m`;
* `IsLocallyEuclideanAt.eq`: the number `m` is determined by the point (invariance of dimension,
  from the covering dimension of open subsets of `ℝᵐ`);
* `coveringDim_le_of_forall_exists_isOpen'`: Dowker's local-to-global theorem with a bound in
  `WithBot ℕ∞`;
* `coveringDim_eq_of_forall_isLocallyEuclideanAt`, `coveringDim_eq_of_chartedSpace`: a nonempty
  paracompact, regular, totally normal space (for instance a metrizable space) that is locally
  homeomorphic to `ℝᵐ` has dimension `m`; in particular a Hausdorff, second countable topological
  `m`-manifold does;
* `coveringDim_prod_euclideanSpace_le`: `dim (X × ℝᵈ) ≤ dim X + d` for metrizable `X`;
* `coveringDim_le_add_of_forall_exists_prod`: if every point of a metrizable space `E` has an
  open neighborhood homeomorphic to `V × F` with `V` a subspace of a metrizable space `B` and `F`
  locally homeomorphic to Euclidean spaces of dimension at most `d`, then `dim E ≤ dim B + d`;
* `coveringDim_add_le_of_forall_exists_isOpen`,
  `coveringDim_add_le_of_countable_isLocallyClosed_cover`,
  `coveringDim_add_le_of_isLocallyEuclideanAt`: the local-to-global and countable sum theorems for
  bounds of the form `dim X + k ≤ d`, and their consequence for a subspace covered by countably
  many locally closed pieces which are locally Euclidean at the points of the subspace.
-/

@[expose] public section

noncomputable section

open Set Topology Module TopologicalSpace

namespace TopComb

section LocallyEuclidean

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Locally Euclidean at a point.** The point `x` has an open neighborhood homeomorphic to
`ℝᵐ`: it lies in the range of an open embedding `ℝᵐ → X`. -/
def IsLocallyEuclideanAt (x : X) (m : ℕ) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin m) → X, IsOpenEmbedding φ ∧ x ∈ range φ

/-- A ball of positive radius in `ℝᵐ` is homeomorphic to `ℝᵐ`. -/
def ballHomeomorphEuclidean {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin m) ≃ₜ Metric.ball c r :=
  ((Homeomorph.Set.univ _).symm.trans ((Homeomorph.setCongr
    (OpenPartialHomeomorph.univBall_source c r)).symm.trans
    (OpenPartialHomeomorph.univBall c r).toHomeomorphSourceTarget)).trans
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target c hr))

/-- **Dimension of open subsets of `ℝᵐ`.** A nonempty open subset of `ℝᵐ` has covering dimension
`m`: it lies in `ℝᵐ` and contains a ball, which is homeomorphic to `ℝᵐ`. -/
theorem coveringDim_isOpen_euclideanSpace {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hne : U.Nonempty) : coveringDim U = m := by
  refine le_antisymm ((coveringDim_subtype_le U).trans (coveringDim_euclideanSpace m).le) ?_
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  rw [← coveringDim_euclideanSpace m, (ballHomeomorphEuclidean x hr).coveringDim_congr]
  exact (IsEmbedding.inclusion hrU).coveringDim_le

/-- An open subset `W` of the range of an open embedding `φ : ℝᵐ → X` has dimension `m` if it is
nonempty. -/
theorem coveringDim_of_isOpenEmbedding {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → X}
    (hφ : IsOpenEmbedding φ) {W : Set X} (hW : IsOpen W) (hWφ : W ⊆ range φ)
    (hne : W.Nonempty) : coveringDim W = m := by
  rw [← (hφ.isEmbedding.homeomorphOfSubsetRange hWφ).coveringDim_congr]
  obtain ⟨_, hw⟩ := hne
  obtain ⟨v, rfl⟩ := hWφ hw
  exact coveringDim_isOpen_euclideanSpace (hW.preimage hφ.continuous) ⟨v, hw⟩

/-- The range of an open embedding `ℝᵐ → X` has dimension `m`. -/
theorem coveringDim_range_of_isOpenEmbedding {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → X}
    (hφ : IsOpenEmbedding φ) : coveringDim (range φ) = m :=
  coveringDim_of_isOpenEmbedding hφ hφ.isOpen_range subset_rfl (range_nonempty φ)

/-- An open embedding `ℝᵐ → X` can be shrunk into any neighborhood of a point of its range. -/
theorem IsLocallyEuclideanAt.exists_subset {x : X} {m : ℕ} (h : IsLocallyEuclideanAt x m)
    {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ φ : EuclideanSpace ℝ (Fin m) → X, IsOpenEmbedding φ ∧ x ∈ range φ ∧ range φ ⊆ W := by
  obtain ⟨φ, hφ, v, rfl⟩ := h
  have hV : φ ⁻¹' W ∈ 𝓝 v := hφ.continuous.continuousAt.preimage_mem_nhds hW
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  let e := ballHomeomorphEuclidean v hr
  refine ⟨φ ∘ Subtype.val ∘ e, hφ.comp (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp
    e.isOpenEmbedding), ⟨e.symm ⟨v, Metric.mem_ball_self hr⟩, by simp⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact hrV (e w).2

/-- **Invariance of dimension.** The dimension of a locally Euclidean point is unique: if `x` has
open neighborhoods homeomorphic to `ℝᵃ` and to `ℝᵇ`, then `a = b` (their intersection is an open
subset of both, of covering dimension `a` and `b`). -/
theorem IsLocallyEuclideanAt.eq {x : X} {a b : ℕ} (ha : IsLocallyEuclideanAt x a)
    (hb : IsLocallyEuclideanAt x b) : a = b := by
  obtain ⟨φ, hφ, hxφ⟩ := ha
  obtain ⟨ψ, hψ, hxψ⟩ := hb
  have h1 := coveringDim_of_isOpenEmbedding hφ (hφ.isOpen_range.inter hψ.isOpen_range)
    inter_subset_left ⟨x, hxφ, hxψ⟩
  have h2 := coveringDim_of_isOpenEmbedding hψ (hφ.isOpen_range.inter hψ.isOpen_range)
    inter_subset_right ⟨x, hxφ, hxψ⟩
  exact_mod_cast h1.symm.trans h2

/-- A locally Euclidean point of dimension `m` gives the lower bound `m ≤ dim X` on a totally
normal space. -/
theorem IsLocallyEuclideanAt.le_coveringDim [TotallyNormalSpace X] {x : X} {m : ℕ}
    (h : IsLocallyEuclideanAt x m) : (m : WithBot ℕ∞) ≤ coveringDim X := by
  obtain ⟨φ, hφ, -⟩ := h
  rw [← coveringDim_range_of_isOpenEmbedding hφ]
  exact coveringDim_subtype_le _

/-- A space with an embedding into a totally normal space `Y`: a locally Euclidean point of
dimension `m` of the domain gives `m ≤ dim Y`. -/
theorem IsLocallyEuclideanAt.le_coveringDim_of_isEmbedding [TotallyNormalSpace Y] {f : X → Y}
    (hf : IsEmbedding f) {x : X} {m : ℕ} (h : IsLocallyEuclideanAt x m) :
    (m : WithBot ℕ∞) ≤ coveringDim Y := by
  obtain ⟨φ, hφ, -⟩ := h
  rw [← coveringDim_range_of_isOpenEmbedding hφ]
  exact (hf.comp IsEmbedding.subtypeVal).coveringDim_le

/-- Locally Euclidean points are carried along open embeddings. -/
theorem IsLocallyEuclideanAt.map {f : X → Y} (hf : IsOpenEmbedding f) {x : X} {m : ℕ}
    (h : IsLocallyEuclideanAt x m) : IsLocallyEuclideanAt (f x) m := by
  obtain ⟨φ, hφ, v, rfl⟩ := h
  exact ⟨f ∘ φ, hf.comp hφ, v, rfl⟩

/-- Locally Euclidean points are reflected by open embeddings. -/
theorem IsLocallyEuclideanAt.of_map {f : X → Y} (hf : IsOpenEmbedding f) {x : X} {m : ℕ}
    (h : IsLocallyEuclideanAt (f x) m) : IsLocallyEuclideanAt x m := by
  obtain ⟨ψ, hψ, ⟨v, hv⟩, hψf⟩ := h.exists_subset (hf.isOpen_range.mem_nhds (mem_range_self x))
  let g : EuclideanSpace ℝ (Fin m) → X := fun w =>
    hf.isEmbedding.toHomeomorph.symm ⟨ψ w, hψf ⟨w, rfl⟩⟩
  have hfg : f ∘ g = ψ := funext fun w => by
    change ((hf.isEmbedding.toHomeomorph (hf.isEmbedding.toHomeomorph.symm _) : range f) : Y) = _
    rw [Homeomorph.apply_symm_apply]
  refine ⟨g, (IsOpenEmbedding.of_comp_iff g hf).1 (hfg ▸ hψ), v, hf.injective ?_⟩
  exact (congrFun hfg v).trans hv

/-- Products of locally Euclidean points are locally Euclidean, of the sum of the dimensions. -/
theorem IsLocallyEuclideanAt.prod {x : X} {y : Y} {a b : ℕ} (hx : IsLocallyEuclideanAt x a)
    (hy : IsLocallyEuclideanAt y b) : IsLocallyEuclideanAt (x, y) (a + b) := by
  obtain ⟨φ, hφ, v, rfl⟩ := hx
  obtain ⟨ψ, hψ, w, rfl⟩ := hy
  let e : EuclideanSpace ℝ (Fin (a + b)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨Prod.map φ ψ ∘ e, (hφ.prodMap hψ).comp e.toHomeomorph.isOpenEmbedding,
    e.symm (v, w), ?_⟩
  simp

/-- Every point of `ℝᵐ` is locally Euclidean of dimension `m`. -/
theorem isLocallyEuclideanAt_euclideanSpace {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    IsLocallyEuclideanAt v m :=
  ⟨id, .id, v, rfl⟩

/-- Every point of a finite-dimensional real normed space `E` is locally Euclidean of dimension
`dim E`. -/
theorem isLocallyEuclideanAt_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : E) : IsLocallyEuclideanAt v (finrank ℝ E) := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  simpa using (isLocallyEuclideanAt_euclideanSpace (e v)).map
    e.symm.toHomeomorph.isOpenEmbedding

/-- Every point of a manifold modelled on a finite-dimensional real normed space `E` is locally
Euclidean of dimension `dim E`. -/
theorem isLocallyEuclideanAt_of_chartedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] (x : X) :
    IsLocallyEuclideanAt x (finrank ℝ E) := by
  let c := chartAt E x
  let t : c.target := ⟨c x, c.map_source (mem_chart_source E x)⟩
  have ht : IsLocallyEuclideanAt t (finrank ℝ E) :=
    .of_map c.open_target.isOpenEmbedding_subtypeVal (isLocallyEuclideanAt_finiteDimensional _)
  have := ht.map c.symm.isOpenEmbedding_restrict
  simpa [t, c.left_inv (mem_chart_source E x)] using this

/-- A compact space all of whose points are locally Euclidean of dimension `0` is finite: every
point is open. -/
theorem finite_of_forall_isLocallyEuclideanAt_zero [CompactSpace X]
    (h : ∀ x : X, IsLocallyEuclideanAt x 0) : Finite X := by
  have : DiscreteTopology X := by
    refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
    obtain ⟨φ, hφ, v, rfl⟩ := h x
    convert hφ.isOpen_range using 1
    ext y
    constructor
    · rintro rfl
      exact ⟨v, rfl⟩
    · rintro ⟨w, rfl⟩
      rw [Subsingleton.elim w v]
      rfl
  exact finite_of_compact_of_discrete

/-- A space with a locally Euclidean point of positive dimension is infinite. -/
theorem infinite_of_isLocallyEuclideanAt {x : X} {m : ℕ} (h : IsLocallyEuclideanAt x m)
    (hm : 0 < m) : Infinite X := by
  obtain ⟨φ, hφ, -⟩ := h
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have hv : v ≠ 0 := by simp [v]
  exact Infinite.of_injective (φ ∘ fun t : ℝ => t • v)
    (hφ.injective.comp (smul_left_injective ℝ hv))

/-- A Hausdorff space all of whose points are locally Euclidean is locally compact. -/
theorem locallyCompactSpace_of_forall_isLocallyEuclideanAt [T2Space X]
    (h : ∀ x : X, ∃ m, IsLocallyEuclideanAt x m) : LocallyCompactSpace X := by
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨m, φ, hφ, v, rfl⟩ := h x
    exact ⟨φ '' Metric.closedBall v 1, (isCompact_closedBall v 1).image hφ.continuous,
      hφ.isOpenMap.image_mem_nhds (Metric.closedBall_mem_nhds v one_pos)⟩⟩
  infer_instance

/-- A Hausdorff, second countable space all of whose points are locally Euclidean is
metrizable. -/
theorem metrizableSpace_of_forall_isLocallyEuclideanAt [T2Space X] [SecondCountableTopology X]
    (h : ∀ x : X, ∃ m, IsLocallyEuclideanAt x m) : MetrizableSpace X := by
  have := locallyCompactSpace_of_forall_isLocallyEuclideanAt h
  exact metrizableSpace_of_t3_secondCountable X

/-- A compact Hausdorff space all of whose points are locally Euclidean is second countable and
metrizable: finitely many open sets homeomorphic to Euclidean spaces cover it. -/
theorem metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt [T2Space X]
    [CompactSpace X] (h : ∀ x : X, ∃ m, IsLocallyEuclideanAt x m) :
    MetrizableSpace X ∧ SecondCountableTopology X := by
  choose m φ hφ hx using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => range (φ x))
    (fun x => (hφ x).isOpen_range) (fun x _ => mem_iUnion.2 ⟨x, hx x⟩)
  have : ∀ i : t, SecondCountableTopology (range (φ i)) := fun i =>
    (hφ i).isEmbedding.toHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology X :=
    secondCountableTopology_of_countable_cover (U := fun i : t => range (φ i))
      (fun i => (hφ i).isOpen_range) (eq_univ_of_forall fun y => by
        obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
        exact mem_iUnion.2 ⟨⟨i, hi⟩, hy⟩)
  exact ⟨metrizableSpace_of_forall_isLocallyEuclideanAt fun x => ⟨m x, φ x, hφ x, hx x⟩, this⟩

end LocallyEuclidean

section LocalToGlobal

variable {X : Type*} [TopologicalSpace X]

/-- **Dowker's local-to-global theorem**, with a bound in `WithBot ℕ∞`. On a paracompact, regular,
totally normal space (for instance a metrizable space), if every point has an open neighborhood
of dimension `≤ d`, then `dim X ≤ d`. -/
theorem coveringDim_le_of_forall_exists_isOpen' [ParacompactSpace X] [RegularSpace X]
    [TotallyNormalSpace X] {d : WithBot ℕ∞}
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ coveringDim U ≤ d) : coveringDim X ≤ d := by
  rw [← localCoveringDim_eq_coveringDim_of_paracompact]
  refine localCoveringDim_le_iff_forall_exists_isOpen.2 fun x => ?_
  obtain ⟨U, hU, hxU, hd⟩ := h x
  obtain ⟨V, hV, hVc, hVU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
  have hsub : closure (interior V) ⊆ U := (closure_minimal interior_subset hVc).trans hVU
  exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV,
    (IsEmbedding.inclusion hsub).coveringDim_le.trans hd⟩

/-- The local-to-global theorem for metrizable spaces. -/
theorem coveringDim_le_of_forall_exists_isOpen_of_metrizable [MetrizableSpace X]
    {d : WithBot ℕ∞} (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ coveringDim U ≤ d) :
    coveringDim X ≤ d := by
  let _ := metrizableSpaceMetric X
  exact coveringDim_le_of_forall_exists_isOpen' h

/-- **Dimension of locally Euclidean spaces**, upper bound. A metrizable space every point of
which is locally Euclidean of some dimension `≤ m` has dimension `≤ m`. -/
theorem coveringDim_le_of_forall_isLocallyEuclideanAt [MetrizableSpace X] {m : ℕ}
    (h : ∀ x : X, ∃ k ≤ m, IsLocallyEuclideanAt x k) : coveringDim X ≤ m := by
  refine coveringDim_le_of_forall_exists_isOpen_of_metrizable fun x => ?_
  obtain ⟨k, hkm, φ, hφ, hx⟩ := h x
  exact ⟨range φ, hφ.isOpen_range, hx, (coveringDim_range_of_isOpenEmbedding hφ).trans_le
    (by exact_mod_cast hkm)⟩

/-- **Dimension of locally Euclidean spaces.** A nonempty metrizable space all of whose points are
locally Euclidean of dimension `m` has covering dimension `m`. -/
theorem coveringDim_eq_of_forall_isLocallyEuclideanAt [MetrizableSpace X] [Nonempty X] {m : ℕ}
    (h : ∀ x : X, IsLocallyEuclideanAt x m) : coveringDim X = m := by
  let _ := metrizableSpaceMetric X
  refine le_antisymm (coveringDim_le_of_forall_isLocallyEuclideanAt fun x => ⟨m, le_rfl, h x⟩) ?_
  exact (h (Classical.arbitrary X)).le_coveringDim

/-- **Dimension of topological manifolds.** A nonempty Hausdorff, second countable manifold
modelled on a finite-dimensional real normed space `E` has covering dimension `dim E`. -/
theorem coveringDim_eq_of_chartedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [T2Space X] [SecondCountableTopology X]
    [Nonempty X] : coveringDim X = finrank ℝ E := by
  have := ChartedSpace.locallyCompactSpace E X
  have := metrizableSpace_of_t3_secondCountable X
  exact coveringDim_eq_of_forall_isLocallyEuclideanAt isLocallyEuclideanAt_of_chartedSpace

/-- **Lower bound from an embedded Euclidean piece.** Let `f : Z → Y` be continuous and injective
on a compact set `K`, `Y` metrizable, and let `U ⊆ K` be open and contain a point at which `Z` is
locally Euclidean of dimension `m`. Then every subspace `T ⊇ f(U)` of `Y` has dimension `≥ m`. -/
theorem le_coveringDim_of_injOn {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    [MetrizableSpace Y] {K U : Set Z} (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K) {f : Z → Y}
    (hf : Continuous f) (hinj : InjOn f K) {z : Z} (hz : z ∈ U) {m : ℕ}
    (hzm : IsLocallyEuclideanAt z m) {T : Set Y} (hT : f '' U ⊆ T) :
    (m : WithBot ℕ∞) ≤ coveringDim T := by
  let _ := metrizableSpaceMetric Y
  have := isCompact_iff_compactSpace.1 hK
  have h1 : IsClosedEmbedding fun k : K => f k :=
    (hf.comp continuous_subtype_val).isClosedEmbedding fun a b h => Subtype.ext (hinj a.2 b.2 h)
  let g : U → T := fun u => ⟨f u, hT ⟨u, u.2, rfl⟩⟩
  have hg : IsEmbedding g := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
    (h1.isEmbedding.comp (IsEmbedding.inclusion hUK) : IsEmbedding fun u : U => f u)
  exact (hzm.of_map hU.isOpenEmbedding_subtypeVal (x := ⟨z, hz⟩)).le_coveringDim_of_isEmbedding hg

end LocalToGlobal

section Products

variable {X : Type*} [TopologicalSpace X]

/-- **Products with Euclidean spaces.** For a metrizable space `X`,
`dim (X × ℝᵈ) ≤ dim X + d` (iterating `coveringDim_prod_real_le`). -/
theorem coveringDim_prod_euclideanSpace_le [MetrizableSpace X] (d : ℕ) :
    coveringDim (X × EuclideanSpace ℝ (Fin d)) ≤ coveringDim X + d := by
  induction d with
  | zero =>
    let _ : Unique (EuclideanSpace ℝ (Fin 0)) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
    rw [Nat.cast_zero, add_zero]
    exact (Homeomorph.prodUnique X _).coveringDim_congr.le
  | succ d ih =>
    let e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    let f : X × EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ (X × EuclideanSpace ℝ (Fin d)) × ℝ :=
      ((Homeomorph.refl X).prodCongr e.toHomeomorph).trans (Homeomorph.prodAssoc _ _ _).symm
    let _ := metrizableSpaceMetric (X × EuclideanSpace ℝ (Fin d))
    rw [f.coveringDim_congr, Nat.cast_succ, ← add_assoc]
    exact (coveringDim_prod_real_le _).trans (by gcongr)

/-- **Dimension of a locally trivial bundle**, upper bound. Let `E` and `B` be metrizable and let
every point of `F` be locally Euclidean of some dimension `≤ d`. If every point of `E` has an open
neighborhood homeomorphic to `V × F` for some subspace `V` of `B`, then `dim E ≤ dim B + d`. -/
theorem coveringDim_le_add_of_forall_exists_prod {E B F : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace F] [MetrizableSpace E] [MetrizableSpace B] {d : ℕ}
    (hF : ∀ f : F, ∃ k ≤ d, IsLocallyEuclideanAt f k)
    (h : ∀ e : E, ∃ (U : Set E) (V : Set B), IsOpen U ∧ e ∈ U ∧ Nonempty (U ≃ₜ V × F)) :
    coveringDim E ≤ coveringDim B + d := by
  let _ := metrizableSpaceMetric B
  refine coveringDim_le_of_forall_exists_isOpen_of_metrizable fun e => ?_
  obtain ⟨U, V, hU, heU, ⟨Φ⟩⟩ := h e
  obtain ⟨k, hkd, ψ, hψ, w, hw⟩ := hF (Φ ⟨e, heU⟩).2
  let j : V × EuclideanSpace ℝ (Fin k) → E := Subtype.val ∘ Φ.symm ∘ Prod.map id ψ
  have hj : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal.comp
    (Φ.symm.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hψ))
  refine ⟨range j, hj.isOpen_range, ⟨((Φ ⟨e, heU⟩).1, w), ?_⟩, ?_⟩
  · simp [j, hw]
  · rw [← hj.isEmbedding.toHomeomorph.coveringDim_congr]
    calc coveringDim (V × EuclideanSpace ℝ (Fin k)) ≤ coveringDim V + k :=
          coveringDim_prod_euclideanSpace_le k
      _ ≤ coveringDim B + d := add_le_add (coveringDim_subtype_le V) (by exact_mod_cast hkd)

end Products

section AdditiveBounds

variable {X : Type*} [TopologicalSpace X]

/-- For `k ≤ n`, `a + k ≤ n` in `WithBot ℕ∞` exactly when `a ≤ n - k`. -/
theorem withBot_add_natCast_le_iff {a : WithBot ℕ∞} {k n : ℕ} (hkn : k ≤ n) :
    a + k ≤ n ↔ a ≤ ((n - k : ℕ) : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    rw [← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_natCast,
      ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe]
    induction a using ENat.recTopCoe with
    | top => simp
    | coe a =>
      norm_cast
      omega

/-- If `0 ≤ a` and `a + k ≤ d` in `WithBot ℕ∞`, then `k ≤ d`. -/
theorem natCast_le_of_add_le {a : WithBot ℕ∞} {k : ℕ} {d : WithBot ℕ∞} (ha : 0 ≤ a)
    (h : a + k ≤ d) : (k : WithBot ℕ∞) ≤ d :=
  le_trans (by simpa using add_le_add_left ha (k : WithBot ℕ∞)) h

/-- A bound `dim Y + k ≤ d` follows from the bounds `dim Y ≤ n - k` for `d = n` finite, given
that `k ≤ d` whenever `Y` is nonempty. -/
theorem coveringDim_add_le_of_forall_nat {Y : Type*} [TopologicalSpace Y] {k : ℕ}
    {d : WithBot ℕ∞} (hY : Nonempty Y → (k : WithBot ℕ∞) ≤ d)
    (h : ∀ n : ℕ, k ≤ n → (k : WithBot ℕ∞) ≤ d → (n : WithBot ℕ∞) = d →
      coveringDim Y ≤ ((n - k : ℕ) : WithBot ℕ∞)) :
    coveringDim Y + k ≤ d := by
  rcases isEmpty_or_nonempty Y with hY' | hne
  · rw [coveringDim_of_isEmpty, WithBot.bot_add]
    exact bot_le
  have hkd := hY hne
  induction d using WithBot.recBotCoe with
  | bot => exact absurd hkd (by simp)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      have hkn : k ≤ n := by exact_mod_cast hkd
      rw [WithBot.coe_natCast, withBot_add_natCast_le_iff hkn]
      exact h n hkn hkd (WithBot.coe_natCast n).symm

/-- **Dowker's local-to-global theorem**, additive form. If every point of a metrizable space `X`
has an open neighborhood `U` with `dim U + k ≤ d`, then `dim X + k ≤ d`. -/
theorem coveringDim_add_le_of_forall_exists_isOpen [MetrizableSpace X] {k : ℕ}
    {d : WithBot ℕ∞} (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ coveringDim U + k ≤ d) :
    coveringDim X + k ≤ d := by
  refine coveringDim_add_le_of_forall_nat (fun ⟨x⟩ => ?_) fun n hkn _ hn => ?_
  · obtain ⟨U, -, hx, hU⟩ := h x
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact natCast_le_of_add_le (coveringDim_nonneg_of_nonempty _) hU
  · refine coveringDim_le_of_forall_exists_isOpen_of_metrizable fun x => ?_
    obtain ⟨U, hU, hx, hd⟩ := h x
    rw [← hn, withBot_add_natCast_le_iff hkn] at hd
    exact ⟨U, hU, hx, hd⟩

/-- **The countable sum theorem**, additive form. If a metrizable space `X` is the union of
countably many locally closed sets `Aᵢ` with `dim Aᵢ + k ≤ d`, then `dim X + k ≤ d`. -/
theorem coveringDim_add_le_of_countable_isLocallyClosed_cover [MetrizableSpace X] {ι : Type*}
    [Countable ι] {A : ι → Set X} (hA : ∀ i, IsLocallyClosed (A i)) (hcov : ⋃ i, A i = univ)
    {k : ℕ} {d : WithBot ℕ∞} (h : ∀ i, coveringDim (A i) + k ≤ d) :
    coveringDim X + k ≤ d := by
  let _ := metrizableSpaceMetric X
  refine coveringDim_add_le_of_forall_nat (fun ⟨x⟩ => ?_) fun n hkn _ hn => ?_
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
    have : Nonempty (A i) := ⟨⟨x, hi⟩⟩
    exact natCast_le_of_add_le (coveringDim_nonneg_of_nonempty _) (h i)
  · refine coveringDim_le_iff.2 (hasCoveringDimLE_of_countable_isLocallyClosed_cover hA hcov
      fun i => coveringDim_le_iff.1 ?_)
    have := h i
    rwa [← hn, withBot_add_natCast_le_iff hkn] at this

/-- **Dimension of a subspace covered by locally Euclidean pieces.** Let countably many locally
closed sets `Pᵢ` of a metrizable space cover `Z`, and suppose that every `Pᵢ` is locally
Euclidean of some dimension `e` with `e + k ≤ d` at every point of `Z ∩ Pᵢ`. Then
`dim Z + k ≤ d`. -/
theorem coveringDim_add_le_of_isLocallyEuclideanAt [MetrizableSpace X] {ι : Type*} [Countable ι]
    {P : ι → Set X} (hP : ∀ i, IsLocallyClosed (P i)) {Z : Set X} (hZ : Z ⊆ ⋃ i, P i) {k : ℕ}
    {d : WithBot ℕ∞}
    (h : ∀ i, ∀ z ∈ Z, ∀ hz : z ∈ P i, ∃ e : ℕ, IsLocallyEuclideanAt (⟨z, hz⟩ : P i) e ∧
      (e : WithBot ℕ∞) + k ≤ d) :
    coveringDim Z + k ≤ d := by
  let _ := metrizableSpaceMetric X
  refine coveringDim_add_le_of_countable_isLocallyClosed_cover
    (A := fun i => ((↑) : Z → X) ⁻¹' P i) (fun i => (hP i).preimage continuous_subtype_val)
    (eq_univ_of_forall fun z => mem_iUnion.2 (mem_iUnion.1 (hZ z.2) : ∃ i, (z : X) ∈ P i))
    fun i => ?_
  refine coveringDim_add_le_of_forall_exists_isOpen fun z => ?_
  obtain ⟨e, ⟨φ, hφ, hz⟩, hed⟩ := h i z.1.1 z.1.2 z.2
  let j : (((↑) : Z → X) ⁻¹' P i) → P i := fun t => ⟨t.1.1, t.2⟩
  have hj : IsEmbedding j := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
      IsEmbedding fun t : (((↑) : Z → X) ⁻¹' P i) => t.1.1)
  have hj' : IsEmbedding fun t : j ⁻¹' range φ => (⟨j t, t.2⟩ : range φ) :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 (hj.comp IsEmbedding.subtypeVal)
  refine ⟨j ⁻¹' range φ, hφ.isOpen_range.preimage hj.continuous, hz, ?_⟩
  calc coveringDim (j ⁻¹' range φ) + k ≤ coveringDim (range φ) + k := by
        gcongr
        exact hj'.coveringDim_le
    _ = e + k := by rw [coveringDim_range_of_isOpenEmbedding hφ]
    _ ≤ d := hed

end AdditiveBounds

end TopComb
