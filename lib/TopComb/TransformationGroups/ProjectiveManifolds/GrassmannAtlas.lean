module

public import Mathlib.Data.Fintype.Sort
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TopComb.TransformationGroups.HomogeneousExamples.Grassmann
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# The Grassmann manifolds over the real and complex numbers

T. tom Dieck, *Transformation Groups*, I(2.13). Let `𝕜` be a normed field and `G_k(𝕜ⁿ)`,
`n = k + m`, the space of the `k`-dimensional subspaces of `𝕜ⁿ`. A division `e` of the `n`
coordinates into `k` coordinates of the first kind and `m` of the second kind gives a chart: the
subspaces which are graphs of linear maps from the coordinate plane of the first kind to the one of
the second kind correspond to `k × m` matrices. If `V` is spanned by the rows of a `k × n` matrix
with blocks `F₁`, `F₂`, then `V` lies in the domain of the chart exactly if `F₁` is invertible, and
the chart sends `V` to `F₁⁻¹ F₂`. The changes of coordinates are rational functions, so `G_k(𝕜ⁿ)`
is an analytic manifold of dimension `k m` over `𝕜`: a real analytic manifold for `𝕜 = ℝ`, and a
complex manifold for `𝕜 = ℂ`.

* `TopComb.isManifold_finiteGrassmannian`: the manifold structure.
* `TopComb.contMDiffAt_of_eventually_eq_frameSpan`: a map into `G_k(𝕜ⁿ)` which is given near a point
  by a basis depending smoothly on the parameter is smooth.
* `TopComb.contMDiffSMul_finiteGrassmannian`: the action of `GL(n, 𝕜)` is analytic.
* `TopComb.isLocalDiffeomorph_complementGraph`, `TopComb.isOpenEmbedding_complementGraph`: for
  complementary subspaces `P`, `Q` with `dim P = k` the map which sends `T ∈ Hom(P, Q)` to its graph
  `{x + T x | x ∈ P}` is an analytic diffeomorphism onto the open set of the complements of `Q`.
-/

@[expose] public section

noncomputable section

open Set Matrix Topology TauCeti TauCeti.finiteGrassmannian

open scoped Manifold ContDiff TopComb.HomogeneousExamples

namespace TopComb

/-! ### Coordinates of a subspace -/

section Algebra

variable {𝕜 : Type*} [Field 𝕜] {k m : ℕ}

/-- The square block `F₁` of the `k × n` matrix with rows `f₁, …, f_k`: the entries in the columns
of the first kind. -/
def frameMinor (e : Fin k ⊕ Fin m ≃ Fin (k + m)) (f : Fin k → Fin (k + m) → 𝕜) :
    Matrix (Fin k) (Fin k) 𝕜 :=
  Matrix.of fun i j => f i (e (.inl j))

/-- The block `F₂` of the `k × n` matrix with rows `f₁, …, f_k`: the entries in the columns of the
second kind. -/
def frameRest (e : Fin k ⊕ Fin m ≃ Fin (k + m)) (f : Fin k → Fin (k + m) → 𝕜) :
    Matrix (Fin k) (Fin m) 𝕜 :=
  Matrix.of fun i j => f i (e (.inr j))

/-- The entries of the matrix `F₁⁻¹ F₂`. -/
def frameCoords (e : Fin k ⊕ Fin m ≃ Fin (k + m)) (f : Fin k → Fin (k + m) → 𝕜) :
    Fin k → Fin m → 𝕜 :=
  fun i j => ((frameMinor e f)⁻¹ * frameRest e f) i j

/-- The `k` vectors whose matrix has the blocks `1` and `A`. -/
def coordVectors (e : Fin k ⊕ Fin m ≃ Fin (k + m)) (A : Fin k → Fin m → 𝕜) :
    Fin k → Fin (k + m) → 𝕜 :=
  fun i l => Sum.elim (Pi.single i 1 : Fin k → 𝕜) (A i) (e.symm l)

variable (e : Fin k ⊕ Fin m ≃ Fin (k + m))

/-- The first block of the matrix of `coordVectors e A` is the identity matrix. -/
theorem frameMinor_coordVectors (A : Fin k → Fin m → 𝕜) : frameMinor e (coordVectors e A) = 1 := by
  ext i j
  simp [frameMinor, coordVectors, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The second block of the matrix of `coordVectors e A` is `A`. -/
theorem frameRest_coordVectors (A : Fin k → Fin m → 𝕜) :
    frameRest e (coordVectors e A) = Matrix.of A := by
  ext i j
  simp [frameRest, coordVectors]

/-- The coordinates of `coordVectors e A` are the entries of `A`. -/
theorem frameCoords_coordVectors (A : Fin k → Fin m → 𝕜) :
    frameCoords e (coordVectors e A) = A := by
  funext i j
  rw [frameCoords, frameMinor_coordVectors, frameRest_coordVectors, inv_one, Matrix.one_mul,
    Matrix.of_apply]

/-- If the block `F₁` is invertible, then the rows are linearly independent. -/
theorem linearIndependent_of_isUnit_frameMinor {f : Fin k → Fin (k + m) → 𝕜}
    (h : IsUnit (frameMinor e f)) : LinearIndependent 𝕜 f :=
  LinearIndependent.of_comp (LinearMap.funLeft 𝕜 𝕜 (e ∘ Sum.inl))
    (Matrix.linearIndependent_rows_of_isUnit h)

/-- The vectors `coordVectors e A` are linearly independent. -/
theorem linearIndependent_coordVectors (A : Fin k → Fin m → 𝕜) :
    LinearIndependent 𝕜 (coordVectors e A) :=
  linearIndependent_of_isUnit_frameMinor e (by rw [frameMinor_coordVectors]; exact isUnit_one)

/-- The subspace of `𝕜ⁿ` spanned by the rows of the matrix with the blocks `1` and `A`. It is the
graph of the linear map with matrix `A` from the coordinate plane of the first kind to the
coordinate plane of the second kind. -/
def coordPlane (A : Fin k → Fin m → 𝕜) : finiteGrassmannian 𝕜 k (k + m) :=
  frameSpan ⟨coordVectors e A, linearIndependent_coordVectors e A⟩

/-- The first block of the matrix of the frame `M • f` is `M F₁`. -/
theorem frameMinor_smul (M : GL (Fin k) 𝕜) (f : finiteFullRankFrame 𝕜 k (k + m)) :
    frameMinor e (M • f).1 = M.1 * frameMinor e f.1 := by
  ext i j
  simp [frameMinor, finiteFullRankFrame.coe_smul, Matrix.mul_apply]

/-- The second block of the matrix of the frame `M • f` is `M F₂`. -/
theorem frameRest_smul (M : GL (Fin k) 𝕜) (f : finiteFullRankFrame 𝕜 k (k + m)) :
    frameRest e (M • f).1 = M.1 * frameRest e f.1 := by
  ext i j
  simp [frameRest, finiteFullRankFrame.coe_smul, Matrix.mul_apply]

/-- If `F₁` is invertible, then the span of the frame `f` is the plane with coordinates
`F₁⁻¹ F₂`. -/
theorem frameSpan_eq_coordPlane (f : finiteFullRankFrame 𝕜 k (k + m))
    (hf : IsUnit (frameMinor e f.1)) : frameSpan f = coordPlane e (frameCoords e f.1) := by
  have hinv : (hf.unit⁻¹).1 = (frameMinor e f.1)⁻¹ := Matrix.coe_units_inv hf.unit
  rw [← frameSpan_smul hf.unit⁻¹ f, coordPlane]
  refine congrArg _ (Subtype.ext (funext fun i => funext fun l => ?_))
  obtain ⟨p, rfl⟩ := e.surjective l
  rcases p with j | j
  · have h : frameMinor e (hf.unit⁻¹ • f).1 = 1 := by
      rw [frameMinor_smul]
      exact hf.val_inv_mul
    have h' := congrFun (congrFun h i) j
    simpa [frameMinor, coordVectors, Matrix.one_apply, Pi.single_apply, eq_comm] using h'
  · have h : frameRest e (hf.unit⁻¹ • f).1 = (frameMinor e f.1)⁻¹ * frameRest e f.1 := by
      rw [frameRest_smul, hinv]
    have h' := congrFun (congrFun h i) j
    simpa [frameRest, coordVectors, frameCoords] using h'

/-- The span of a frame `f` is the plane with coordinates `A` exactly if `F₁` is invertible and
`F₁⁻¹ F₂ = A`. -/
theorem frameSpan_eq_coordPlane_iff (f : finiteFullRankFrame 𝕜 k (k + m))
    (A : Fin k → Fin m → 𝕜) :
    frameSpan f = coordPlane e A ↔ IsUnit (frameMinor e f.1) ∧ frameCoords e f.1 = A := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := frameSpan_eq_frameSpan_iff.1 h.symm
    subst f
    have h1 : frameMinor e (M • (⟨coordVectors e A, linearIndependent_coordVectors e A⟩ :
        finiteFullRankFrame 𝕜 k (k + m))).1 = M.1 := by
      rw [frameMinor_smul, frameMinor_coordVectors, Matrix.mul_one]
    refine ⟨h1 ▸ M.isUnit, funext fun i => funext fun j => ?_⟩
    rw [frameCoords, h1, frameRest_smul, frameRest_coordVectors, ← Matrix.mul_assoc,
      ← Matrix.coe_units_inv, Units.inv_mul, Matrix.one_mul, Matrix.of_apply]
  · rintro ⟨h, rfl⟩
    exact frameSpan_eq_coordPlane e f h

/-- The coordinates determine the plane. -/
theorem coordPlane_injective : Function.Injective (coordPlane (𝕜 := 𝕜) e) := fun A B h => by
  rw [← ((frameSpan_eq_coordPlane_iff e _ B).1 h).2, frameCoords_coordVectors]

/-- Every subspace of dimension `k` is the plane with some coordinates `A` for some division of the
coordinates of `𝕜ⁿ`. -/
theorem exists_mem_range_coordPlane (V : finiteGrassmannian 𝕜 k (k + m)) :
    ∃ e : Fin k ⊕ Fin m ≃ Fin (k + m), V ∈ range (coordPlane (𝕜 := 𝕜) e) := by
  obtain ⟨f, rfl⟩ := frameSpan_surjective V
  obtain ⟨s, hs⟩ := Function.ne_iff.1 ((plucker_ne_zero_iff f.1).2 f.2)
  have hs1 : s.1.card = k := s.2
  have hs2 : s.1ᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin, hs1, Nat.add_sub_cancel_left]
  refine ⟨finSumEquivOfFinset hs1 hs2, _, (frameSpan_eq_coordPlane _ f ?_).symm⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [plucker_apply] at hs
  exact hs

end Algebra

/-! ### The topology -/

section Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin (k + m))

/-- The vectors `coordVectors e A` depend analytically on `A`. -/
theorem contDiff_coordVectors (r : ℕ∞ω) :
    ContDiff 𝕜 r (coordVectors (𝕜 := 𝕜) e) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun l => ?_
  obtain ⟨p, rfl⟩ := e.surjective l
  rcases p with j | j
  · simp only [coordVectors, Equiv.symm_apply_apply, Sum.elim_inl]
    exact contDiff_const
  · simp only [coordVectors, Equiv.symm_apply_apply, Sum.elim_inr]
    exact contDiff_apply_apply 𝕜 i j

/-- The entries of `F₁⁻¹ F₂` are rational functions of the entries of `F₁` and `F₂`, and analytic
where `F₁` is invertible. -/
theorem contDiffAt_frameCoords (r : ℕ∞ω) {f : Fin k → Fin (k + m) → 𝕜}
    (hf : IsUnit (frameMinor e f)) : ContDiffAt 𝕜 r (frameCoords (𝕜 := 𝕜) e) f := by
  have hentry (i : Fin k) (l : Fin (k + m)) :
      ContDiff 𝕜 r fun g : Fin k → Fin (k + m) → 𝕜 => g i l :=
    contDiff_apply_apply 𝕜 i l
  have hdet : ContDiff 𝕜 r fun g : Fin k → Fin (k + m) → 𝕜 => (frameMinor e g).det :=
    ContDiff.matrix_det fun i j => hentry i _
  have hadj (i l : Fin k) :
      ContDiff 𝕜 r fun g : Fin k → Fin (k + m) → 𝕜 => (frameMinor e g).adjugate i l := by
    simp only [Matrix.adjugate_apply]
    refine ContDiff.matrix_det fun a b => ?_
    by_cases ha : a = l
    · subst ha
      simp only [Matrix.updateRow_self]
      exact contDiff_const
    · simp only [Matrix.updateRow_ne ha]
      exact hentry a _
  have h0 : (frameMinor e f).det ≠ 0 :=
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hf)
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  have h : (fun g : Fin k → Fin (k + m) → 𝕜 => frameCoords e g i j) = fun g =>
      ∑ l, ((frameMinor e g).det)⁻¹ * (frameMinor e g).adjugate i l * g l (e (.inr j)) := by
    funext g
    simp only [frameCoords, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, frameRest, Matrix.of_apply]
  rw [h]
  exact ContDiffAt.sum fun l _ =>
    ((hdet.contDiffAt.inv h0).mul (hadj i l).contDiffAt).mul (hentry l _).contDiffAt

/-- The set of the frames for which `F₁` is invertible is open. -/
theorem isOpen_isUnit_frameMinor :
    IsOpen {f : Fin k → Fin (k + m) → 𝕜 | IsUnit (frameMinor e f)} := by
  simp_rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine isOpen_ne.preimage (Continuous.matrix_det ?_)
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (e (.inl j))).comp (continuous_apply i)

/-- The planes with coordinates `A` depend continuously on `A`. -/
theorem continuous_coordPlane : Continuous (coordPlane (𝕜 := 𝕜) e) :=
  continuous_frameSpan.comp ((contDiff_coordVectors e 0).continuous.subtype_mk _)

/-- The map which sends a matrix `A` to the plane with coordinates `A` is an open embedding. -/
theorem isOpenEmbedding_coordPlane : IsOpenEmbedding (coordPlane (𝕜 := 𝕜) e) := by
  refine .of_continuous_injective_isOpenMap (continuous_coordPlane e) (coordPlane_injective e)
    fun s hs => ?_
  rw [← isQuotientMap_frameSpan.isOpen_preimage]
  have h : frameSpan ⁻¹' (coordPlane e '' s) = (Subtype.val : finiteFullRankFrame 𝕜 k (k + m) → _)
      ⁻¹' ({f | IsUnit (frameMinor e f)} ∩ frameCoords e ⁻¹' s) := by
    ext f
    constructor
    · rintro ⟨A, hA, hf⟩
      obtain ⟨hu, he⟩ := (frameSpan_eq_coordPlane_iff e f A).1 hf.symm
      exact ⟨hu, by rwa [mem_preimage, he]⟩
    · rintro ⟨hu, hs⟩
      exact ⟨_, hs, (frameSpan_eq_coordPlane e f hu).symm⟩
  rw [h]
  refine IsOpen.preimage continuous_subtype_val ?_
  exact ContinuousOn.isOpen_inter_preimage
    (fun f hf => (contDiffAt_frameCoords e 0 hf).continuousAt.continuousWithinAt)
    (isOpen_isUnit_frameMinor e) hs

/-- The chart of `G_k(𝕜ⁿ)` given by a division of the coordinates. Its inverse sends the matrix `A`
to the graph of `A`. -/
def grassmannChart :
    OpenPartialHomeomorph (finiteGrassmannian 𝕜 k (k + m)) (Fin k → Fin m → 𝕜) :=
  ((isOpenEmbedding_coordPlane e).toOpenPartialHomeomorph (coordPlane e)).symm

/-- The domain of the chart is the set of the planes with coordinates. -/
theorem grassmannChart_source :
    (grassmannChart (𝕜 := 𝕜) e).source = range (coordPlane e) := by
  simp [grassmannChart]

/-- The chart takes all matrices as values. -/
theorem grassmannChart_target : (grassmannChart (𝕜 := 𝕜) e).target = univ := by
  simp [grassmannChart]

/-- The inverse of the chart sends `A` to the plane with coordinates `A`. -/
theorem grassmannChart_symm_apply (A : Fin k → Fin m → 𝕜) :
    (grassmannChart e).symm A = coordPlane e A := by
  simp [grassmannChart]

/-- The chart sends the plane with coordinates `A` to `A`. -/
theorem grassmannChart_coordPlane (A : Fin k → Fin m → 𝕜) :
    grassmannChart e (coordPlane e A) = A := by
  rw [← grassmannChart_symm_apply]
  exact (grassmannChart e).right_inv (by rw [grassmannChart_target]; exact mem_univ _)

/-- The span of a frame lies in the domain of the chart exactly if `F₁` is invertible. -/
theorem frameSpan_mem_grassmannChart_source_iff (f : finiteFullRankFrame 𝕜 k (k + m)) :
    frameSpan f ∈ (grassmannChart e).source ↔ IsUnit (frameMinor e f.1) := by
  rw [grassmannChart_source]
  exact ⟨fun ⟨A, hA⟩ => ((frameSpan_eq_coordPlane_iff e f A).1 hA.symm).1,
    fun h => ⟨_, (frameSpan_eq_coordPlane e f h).symm⟩⟩

/-- The chart sends the span of a frame with blocks `F₁`, `F₂` to `F₁⁻¹ F₂`. -/
theorem grassmannChart_frameSpan (f : finiteFullRankFrame 𝕜 k (k + m))
    (hf : IsUnit (frameMinor e f.1)) : grassmannChart e (frameSpan f) = frameCoords e f.1 := by
  rw [frameSpan_eq_coordPlane e f hf, grassmannChart_coordPlane]

end Topology

/-! ### The manifold structure -/

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k m : ℕ}

/-- The atlas of `G_k(𝕜ⁿ)` consists of the charts given by the divisions of the coordinates. -/
instance grassmannChartedSpace :
    ChartedSpace (Fin k → Fin m → 𝕜) (finiteGrassmannian 𝕜 k (k + m)) where
  atlas := range grassmannChart
  chartAt V := grassmannChart (exists_mem_range_coordPlane V).choose
  mem_chart_source V := by
    rw [grassmannChart_source]
    exact (exists_mem_range_coordPlane V).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- **The Grassmann manifold `G_k(𝕜ⁿ)` is an analytic manifold over `𝕜`**: a real analytic manifold
for `𝕜 = ℝ` and a complex manifold for `𝕜 = ℂ`. -/
instance isManifold_finiteGrassmannian (r : ℕ∞ω) :
    IsManifold 𝓘(𝕜, Fin k → Fin m → 𝕜) r (finiteGrassmannian 𝕜 k (k + m)) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩ A hA
  have h1 : coordPlane e A ∈ (grassmannChart (𝕜 := 𝕜) e').source := by
    have h : (grassmannChart e).symm A ∈ (grassmannChart (𝕜 := 𝕜) e').source := hA.1.2
    rwa [grassmannChart_symm_apply] at h
  have h2 : IsUnit (frameMinor e' (coordVectors e A)) :=
    (frameSpan_mem_grassmannChart_source_iff e' _).1 h1
  have h3 : ContDiffAt 𝕜 r (fun B => frameCoords e' (coordVectors e B)) A :=
    (contDiffAt_frameCoords e' r h2).comp A (contDiff_coordVectors e r).contDiffAt
  refine (h3.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [((isOpen_isUnit_frameMinor (𝕜 := 𝕜) e').preimage
    (contDiff_coordVectors e 0).continuous).mem_nhds h2] with B hB
  change grassmannChart e' ((grassmannChart e).symm B) = _
  rw [grassmannChart_symm_apply]
  exact grassmannChart_frameSpan e' _ hB

/-- The complex Grassmann manifold is, with the same charts, a real analytic manifold. More
generally this holds for a normed algebra over `ℝ`. -/
theorem isManifold_real_finiteGrassmannian [NormedAlgebra ℝ 𝕜] (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, Fin k → Fin m → 𝕜) r (finiteGrassmannian 𝕜 k (k + m)) :=
  (isManifold_finiteGrassmannian (𝕜 := 𝕜) r).restrictScalars ℝ

/-- The charts given by the divisions of the coordinates belong to the manifold structure. -/
theorem grassmannChart_mem_maximalAtlas (r : ℕ∞ω) (e : Fin k ⊕ Fin m ≃ Fin (k + m)) :
    grassmannChart e ∈ IsManifold.maximalAtlas 𝓘(𝕜, Fin k → Fin m → 𝕜) r
      (finiteGrassmannian 𝕜 k (k + m)) :=
  IsManifold.subset_maximalAtlas (mem_range_self e)

/-- The map which sends `A` to the plane with coordinates `A` is analytic. -/
theorem contMDiff_coordPlane (r : ℕ∞ω) (e : Fin k ⊕ Fin m ≃ Fin (k + m)) :
    ContMDiff 𝓘(𝕜, Fin k → Fin m → 𝕜) 𝓘(𝕜, Fin k → Fin m → 𝕜) r (coordPlane (𝕜 := 𝕜) e) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (grassmannChart_mem_maximalAtlas (𝕜 := 𝕜) r e)
  rw [grassmannChart_target, contMDiffOn_univ] at h
  exact h.congr fun A => (grassmannChart_symm_apply e A).symm

section SmoothMaps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Let `Φ` be a map into `G_k(𝕜ⁿ)`. If the subspaces `Φ(y)` have for `y` near `x` a basis `F(y)`
which is a `C^r` function of `y`, then `Φ` is of class `C^r` at `x`. -/
theorem contMDiffAt_of_eventually_eq_frameSpan {Φ : M → finiteGrassmannian 𝕜 k (k + m)}
    {F : M → Fin k → Fin (k + m) → 𝕜} {x : M} {r : ℕ∞ω}
    (hF : ContMDiffAt I 𝓘(𝕜, Fin k → Fin (k + m) → 𝕜) r F x)
    (hΦ : ∀ᶠ y in 𝓝 x, ∃ h : LinearIndependent 𝕜 (F y), Φ y = frameSpan ⟨F y, h⟩) :
    ContMDiffAt I 𝓘(𝕜, Fin k → Fin m → 𝕜) r Φ x := by
  obtain ⟨hx, hx'⟩ := hΦ.self_of_nhds
  obtain ⟨e, he⟩ := exists_mem_range_coordPlane (Φ x)
  rw [← grassmannChart_source, hx', frameSpan_mem_grassmannChart_source_iff] at he
  have h1 : ContMDiffAt I 𝓘(𝕜, Fin k → Fin m → 𝕜) r (fun y => frameCoords e (F y)) x :=
    (contDiffAt_frameCoords e r he).contMDiffAt.comp x hF
  refine (((contMDiff_coordPlane r e) _).comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [hΦ, hF.continuousAt.preimage_mem_nhds
    ((isOpen_isUnit_frameMinor e).mem_nhds he)] with y ⟨hy, hy'⟩ hyu
  rw [hy']
  exact frameSpan_eq_coordPlane e _ hyu

end SmoothMaps

/-- Near every point of `G_k(𝕜ⁿ)` the subspaces have a basis which is an analytic function of the
subspace. -/
theorem exists_contMDiffAt_frame (r : ℕ∞ω) (V₀ : finiteGrassmannian 𝕜 k (k + m)) :
    ∃ F : finiteGrassmannian 𝕜 k (k + m) → Fin k → Fin (k + m) → 𝕜,
      ContMDiffAt 𝓘(𝕜, Fin k → Fin m → 𝕜) 𝓘(𝕜, Fin k → Fin (k + m) → 𝕜) r F V₀ ∧
        ∀ᶠ V in 𝓝 V₀, ∃ h : LinearIndependent 𝕜 (F V), V = frameSpan ⟨F V, h⟩ := by
  obtain ⟨e, he⟩ := exists_mem_range_coordPlane V₀
  rw [← grassmannChart_source] at he
  have hn : (grassmannChart e).source ∈ 𝓝 V₀ := (grassmannChart e).open_source.mem_nhds he
  refine ⟨fun V => coordVectors e (grassmannChart e V),
    (contDiff_coordVectors e r).contMDiff.contMDiffAt.comp V₀
      ((contMDiffOn_of_mem_maximalAtlas (grassmannChart_mem_maximalAtlas r e)).contMDiffAt hn), ?_⟩
  filter_upwards [hn] with V hV
  refine ⟨linearIndependent_coordVectors e _, ?_⟩
  have h := (grassmannChart e).left_inv hV
  rw [grassmannChart_symm_apply] at h
  exact h.symm

end Manifold

/-! ### The action of the general linear group -/

section GeneralLinear

variable {𝕜 : Type*} [RCLike 𝕜] {k m : ℕ}

/-- An invertible matrix sends linearly independent vectors to linearly independent vectors. -/
theorem linearIndependent_mulVec {f : Fin k → Fin (k + m) → 𝕜} (A : GL (Fin (k + m)) 𝕜)
    (hf : LinearIndependent 𝕜 f) : LinearIndependent 𝕜 fun i => A.1 *ᵥ f i :=
  hf.map' A.1.mulVecLin (LinearMap.ker_eq_bot.2 (mulVec_injective_iff_isUnit.2 A.isUnit))

/-- The image of the span of `f₁, …, f_k` under `A` is the span of `A f₁, …, A f_k`. -/
theorem gl_smul_frameSpan (A : GL (Fin (k + m)) 𝕜) (f : finiteFullRankFrame 𝕜 k (k + m)) :
    A • frameSpan f = frameSpan ⟨fun i => A.1 *ᵥ f.1 i, linearIndependent_mulVec A f.2⟩ := by
  refine Subtype.ext ?_
  rw [coe_grassmannian_gl_smul, coe_frameSpan, coe_frameSpan, Submodule.map_span, ← range_comp]
  rfl

/-- Every element of `GL(n, 𝕜)` acts on `G_k(𝕜ⁿ)` by an analytic map. -/
instance contMDiffConstSMul_finiteGrassmannian (r : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(𝕜, Fin k → Fin m → 𝕜) r (GL (Fin (k + m)) 𝕜)
      (finiteGrassmannian 𝕜 k (k + m)) where
  contMDiff_const_smul A V₀ := by
    obtain ⟨F, hF, hF'⟩ := exists_contMDiffAt_frame r V₀
    have h : ContDiff 𝕜 r fun f : Fin k → Fin (k + m) → 𝕜 => fun i => A.1 *ᵥ f i := by
      refine contDiff_pi.2 fun i => contDiff_pi.2 fun l => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply_apply 𝕜 i j)
    refine contMDiffAt_of_eventually_eq_frameSpan (h.contMDiff.contMDiffAt.comp V₀ hF) ?_
    filter_upwards [hF'] with V ⟨hV, hV'⟩
    refine ⟨linearIndependent_mulVec A hV, ?_⟩
    conv_lhs => rw [hV']
    exact gl_smul_frameSpan A _

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **The action of `GL(n, 𝕜)` on the Grassmann manifold `G_k(𝕜ⁿ)` is analytic**: real analytic for
`𝕜 = ℝ`, holomorphic for `𝕜 = ℂ`. Here `GL(n, 𝕜)` is an open subset of the vector space of all
matrices. -/
theorem contMDiffSMul_finiteGrassmannian (r : ℕ∞ω) :
    ContMDiffSMul 𝓘(𝕜, Matrix (Fin (k + m)) (Fin (k + m)) 𝕜) 𝓘(𝕜, Fin k → Fin m → 𝕜) r
      (GL (Fin (k + m)) 𝕜) (finiteGrassmannian 𝕜 k (k + m)) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨F, hF, hF'⟩ := exists_contMDiffAt_frame r p.2
  let J := 𝓘(𝕜, Matrix (Fin (k + m)) (Fin (k + m)) 𝕜).prod 𝓘(𝕜, Fin k → Fin m → 𝕜)
  have h1 (l j : Fin (k + m)) : ContMDiffAt J 𝓘(𝕜, 𝕜) r
      (fun q : GL (Fin (k + m)) 𝕜 × finiteGrassmannian 𝕜 k (k + m) => q.1.1 l j) p :=
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap 𝕜 𝕜 l j)).contMDiff.comp
      (Units.contMDiff_val.comp contMDiff_fst)) p
  have h2 (i : Fin k) (j : Fin (k + m)) : ContMDiffAt J 𝓘(𝕜, 𝕜) r
      (fun q : GL (Fin (k + m)) 𝕜 × finiteGrassmannian 𝕜 k (k + m) => F q.2 i j) p :=
    (contDiff_apply_apply 𝕜 i j).contMDiff.contMDiffAt.comp p (hF.comp p contMDiffAt_snd)
  have h3 : ContMDiffAt J 𝓘(𝕜, Fin k → Fin (k + m) → 𝕜) r
      (fun q : GL (Fin (k + m)) 𝕜 × finiteGrassmannian 𝕜 k (k + m) =>
        fun i => q.1.1 *ᵥ F q.2 i) p := by
    refine contMDiffAt_pi_module_iff.2 fun i => contMDiffAt_pi_module_iff.2 fun l => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContMDiffAt.sum fun j _ =>
      contDiff_mul.contMDiff.contMDiffAt.comp p ((h1 l j).prodMk_space (h2 i j))
  refine contMDiffAt_of_eventually_eq_frameSpan h3 ?_
  filter_upwards [continuousAt_snd.eventually hF'] with q ⟨hq, hq'⟩
  refine ⟨linearIndependent_mulVec q.1 hq, ?_⟩
  conv_lhs => rw [hq']
  exact gl_smul_frameSpan q.1 _

end GeneralLinear

/-! ### The charts `Hom(P, Q)` -/

section Complements

variable {𝕜 : Type*} [RCLike 𝕜] {k m : ℕ}

/-- The map which sends `A` to the plane with coordinates `A` is an analytic local
diffeomorphism. -/
theorem isLocalDiffeomorph_coordPlane (r : ℕ∞ω) (e : Fin k ⊕ Fin m ≃ Fin (k + m)) :
    IsLocalDiffeomorph 𝓘(𝕜, Fin k → Fin m → 𝕜) 𝓘(𝕜, Fin k → Fin m → 𝕜) r
      (coordPlane (𝕜 := 𝕜) e) := fun A => by
  let Φ : PartialDiffeomorph 𝓘(𝕜, Fin k → Fin m → 𝕜) 𝓘(𝕜, Fin k → Fin m → 𝕜)
      (Fin k → Fin m → 𝕜) (finiteGrassmannian 𝕜 k (k + m)) r :=
    { toPartialEquiv := (grassmannChart e).symm.toPartialEquiv
      open_source := (grassmannChart e).open_target
      open_target := (grassmannChart e).open_source
      contMDiffOn_toFun :=
        contMDiffOn_symm_of_mem_maximalAtlas (grassmannChart_mem_maximalAtlas r e)
      contMDiffOn_invFun :=
        contMDiffOn_of_mem_maximalAtlas (grassmannChart_mem_maximalAtlas r e) }
  have h : (Φ : (Fin k → Fin m → 𝕜) → _) = coordPlane e := funext (grassmannChart_symm_apply e)
  rw [← h]
  exact Φ.isLocalDiffeomorphAt _ _ _ ((grassmannChart_target e).ge (mem_univ A))

variable {P Q : Submodule 𝕜 (Fin (k + m) → 𝕜)}

/-- The linear map `x ↦ x + T x` from `P` to `𝕜ⁿ`. -/
def complementGraphMap (T : P →L[𝕜] Q) : P →ₗ[𝕜] (Fin (k + m) → 𝕜) :=
  P.subtype + Q.subtype ∘ₗ T.toLinearMap

/-- The value of the map `x ↦ x + T x`. -/
theorem complementGraphMap_apply (T : P →L[𝕜] Q) (x : P) :
    complementGraphMap T x = x.1 + (T x).1 :=
  rfl

/-- If `P ∩ Q = 0`, then the map `x ↦ x + T x` is injective. -/
theorem complementGraphMap_injective (hPQ : Disjoint P Q) (T : P →L[𝕜] Q) :
    Function.Injective (complementGraphMap T) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
  rw [complementGraphMap_apply] at hx
  refine (Submodule.disjoint_def.1 hPQ) x.1 x.2 ?_
  rw [eq_neg_of_add_eq_zero_left hx]
  exact neg_mem (T x).2

/-- The graph `{x + T x | x ∈ P}` of a linear map `T` from a `k`-dimensional subspace `P` of `𝕜ⁿ` to
a subspace `Q` with `P ∩ Q = 0`, as a point of `G_k(𝕜ⁿ)`. -/
def complementGraph (hPQ : Disjoint P Q) (hP : Module.finrank 𝕜 P = k) (T : P →L[𝕜] Q) :
    finiteGrassmannian 𝕜 k (k + m) :=
  ⟨(complementGraphMap T).range,
    (LinearMap.finrank_range_of_inj (complementGraphMap_injective hPQ T)).trans hP⟩

/-- The vectors of the graph of `T` are the vectors `x + T x` with `x ∈ P`. -/
theorem mem_complementGraph_iff (hPQ : Disjoint P Q) (hP : Module.finrank 𝕜 P = k)
    (T : P →L[𝕜] Q) (v : Fin (k + m) → 𝕜) :
    v ∈ (complementGraph hPQ hP T).1 ↔ ∃ x : P, x.1 + (T x).1 = v :=
  Iff.rfl

/-- The graphs of the linear maps from `P` to `Q` are the complements of `Q`. -/
theorem range_complementGraph (hPQ : IsCompl P Q) (hP : Module.finrank 𝕜 P = k) :
    range (complementGraph hPQ.disjoint hP) = {V | IsCompl V.1 Q} := by
  have hQ : k + Module.finrank 𝕜 Q = k + m := by
    have h := Submodule.finrank_add_eq_of_isCompl hPQ
    rwa [Module.finrank_fin_fun, hP] at h
  ext V
  constructor
  · rintro ⟨T, rfl⟩
    refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 (Submodule.disjoint_def.2 ?_)
    · rw [Module.finrank_fin_fun, (complementGraph hPQ.disjoint hP T).2, hQ]
    · rintro _ ⟨x, rfl⟩ hx
      rw [complementGraphMap_apply] at hx
      have hx' : x.1 = 0 := (Submodule.disjoint_def.1 hPQ.disjoint) x.1 x.2
        ((Submodule.add_mem_iff_left Q (T x).2).1 hx)
      rw [show x = 0 from Subtype.ext hx', map_zero]
  · intro hV
    have hV' : IsCompl Q V.1 := hV.symm
    let S : P →ₗ[𝕜] Q := -(Submodule.projectionOnto Q V.1 hV' ∘ₗ P.subtype)
    refine ⟨LinearMap.toContinuousLinearMap S, Subtype.ext ?_⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_
      ((complementGraph hPQ.disjoint hP (LinearMap.toContinuousLinearMap S)).2.trans V.2.symm)
    rintro _ ⟨x, rfl⟩
    rw [complementGraphMap_apply]
    have h : (Submodule.projectionOnto Q V.1 hV' x.1).1 +
        (Submodule.projectionOnto V.1 Q hV'.symm x.1).1 = x.1 :=
      LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hV') x.1
    have h2 : x.1 + (S x).1 = (Submodule.projectionOnto V.1 Q hV'.symm x.1).1 := by
      change x.1 + -(Submodule.projectionOnto Q V.1 hV' x.1).1 = _
      rw [← sub_eq_add_neg, sub_eq_iff_eq_add']
      exact h.symm
    change x.1 + (S x).1 ∈ V.1
    rw [h2]
    exact SetLike.coe_mem _

/-- The matrix of a linear map from `P` to `Q` with respect to bases of `P` and `Q`, as a linear
isomorphism from `Hom(P, Q)` to the space of `k × m` matrices. -/
def homMatrixEquiv (p : Module.Basis (Fin k) 𝕜 P) (q : Module.Basis (Fin m) 𝕜 Q) :
    (P →L[𝕜] Q) ≃L[𝕜] (Fin k → Fin m → 𝕜) :=
  let L : (P →L[𝕜] Q) ≃ₗ[𝕜] (Fin k → Fin m → 𝕜) :=
    (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := P) (F' := Q)).symm ≪≫ₗ
      (p.constr 𝕜).symm ≪≫ₗ LinearEquiv.piCongrRight fun _ => q.equivFun
  LinearEquiv.toContinuousLinearEquiv (𝕜 := 𝕜) (E := P →L[𝕜] Q) (F := Fin k → Fin m → 𝕜) L

/-- The matrix of `T` has the entries of the vectors `T pᵢ`. -/
theorem homMatrixEquiv_apply (p : Module.Basis (Fin k) 𝕜 P) (q : Module.Basis (Fin m) 𝕜 Q)
    (T : P →L[𝕜] Q) (i : Fin k) : homMatrixEquiv p q T i = q.equivFun (T (p i)) :=
  rfl

/-- For complementary subspaces `P`, `Q` with `dim P = k` there is an invertible matrix which moves
the graphs of the linear maps from the first to the second coordinate plane to the graphs of the
linear maps from `P` to `Q`. -/
theorem exists_complementGraph_eq_smul (hPQ : IsCompl P Q) (hP : Module.finrank 𝕜 P = k) :
    ∃ (A : GL (Fin (k + m)) 𝕜) (L : (P →L[𝕜] Q) ≃L[𝕜] (Fin k → Fin m → 𝕜)),
      ∀ T, complementGraph hPQ.disjoint hP T = A • coordPlane finSumFinEquiv (L T) := by
  have hQ : Module.finrank 𝕜 Q = m := by
    have h := Submodule.finrank_add_eq_of_isCompl hPQ
    rw [Module.finrank_fin_fun, hP] at h
    exact Nat.add_left_cancel h
  let p := Module.finBasisOfFinrankEq 𝕜 P hP
  let q := Module.finBasisOfFinrankEq 𝕜 Q hQ
  let b : Module.Basis (Fin (k + m)) 𝕜 (Fin (k + m) → 𝕜) :=
    ((p.prod q).map (Submodule.prodEquivOfIsCompl P Q hPQ)).reindex finSumFinEquiv
  have hbl (i : Fin k) : b (Fin.castAdd m i) = (p i).1 := by
    simp [b]
  have hbr (j : Fin m) : b (Fin.natAdd k j) = (q j).1 := by
    simp [b]
  have : Invertible ((Pi.basisFun 𝕜 (Fin (k + m))).toMatrix b) :=
    (Pi.basisFun 𝕜 (Fin (k + m))).invertibleToMatrix b
  let A : GL (Fin (k + m)) 𝕜 :=
    GeneralLinearGroup.mkOfDetNeZero ((Pi.basisFun 𝕜 (Fin (k + m))).toMatrix b)
      (Matrix.isUnit_det_of_invertible _).ne_zero
  have hA (v : Fin (k + m) → 𝕜) : A.1 *ᵥ v = ∑ l, v l • b l := by
    funext i
    change ∑ l, b l i * v l = _
    simp [Finset.sum_apply, mul_comm]
  refine ⟨A, homMatrixEquiv p q, fun T => ?_⟩
  rw [coordPlane, gl_smul_frameSpan]
  refine Subtype.ext ?_
  rw [coe_frameSpan]
  have h (i : Fin k) : A.1 *ᵥ coordVectors finSumFinEquiv (homMatrixEquiv p q T) i =
      complementGraphMap T (p i) := by
    rw [hA, Fin.sum_univ_add, complementGraphMap_apply]
    congr 1
    · simp [coordVectors, hbl, Pi.single_apply]
    · have h1 := congrArg Subtype.val (q.sum_equivFun (T (p i)))
      rw [Submodule.coe_sum] at h1
      simpa [coordVectors, hbr, homMatrixEquiv_apply] using h1
  simp only [h]
  change _ = Submodule.span 𝕜 (range (complementGraphMap T ∘ p))
  rw [range_comp (complementGraphMap T) p, Submodule.span_image, p.span_eq, Submodule.map_top]
  rfl

/-- **The affine charts of the Grassmann manifold.** Let `P`, `Q` be complementary subspaces of
`𝕜ⁿ` with `dim P = k`. The map which sends `T ∈ Hom(P, Q)` to its graph `{x + T x | x ∈ P}` is an
analytic local diffeomorphism from the vector space `Hom(P, Q)` to `G_k(𝕜ⁿ)`. -/
theorem isLocalDiffeomorph_complementGraph (r : ℕ∞ω) (hPQ : IsCompl P Q)
    (hP : Module.finrank 𝕜 P = k) :
    IsLocalDiffeomorph 𝓘(𝕜, P →L[𝕜] Q) 𝓘(𝕜, Fin k → Fin m → 𝕜) r
      (complementGraph hPQ.disjoint hP) := by
  obtain ⟨A, L, h⟩ := exists_complementGraph_eq_smul hPQ hP
  intro T
  have h1 := (ContinuousLinearEquiv.toContDiffDiffeomorph (𝕜 := 𝕜) (E := P →L[𝕜] Q)
    (F := Fin k → Fin m → 𝕜) L r).isLocalDiffeomorph T
  rw [ContinuousLinearEquiv.coe_toContDiffDiffeomorph] at h1
  have h2 := h1.comp (hg := isLocalDiffeomorph_coordPlane (𝕜 := 𝕜) r finSumFinEquiv (L T))
  have h3 := (Diffeomorph.constSmul (M := finiteGrassmannian 𝕜 k (k + m))
    𝓘(𝕜, Fin k → Fin m → 𝕜) r A).isLocalDiffeomorph (coordPlane finSumFinEquiv (L T))
  rw [Diffeomorph.coe_constSmul] at h3
  rw [show complementGraph hPQ.disjoint hP = (A • ·) ∘ coordPlane finSumFinEquiv ∘ L from
    funext h]
  exact h2.comp (hg := h3)

/-- For complementary subspaces `P`, `Q` with `dim P = k` the map which sends `T ∈ Hom(P, Q)` to its
graph is a homeomorphism onto an open subset of `G_k(𝕜ⁿ)`. -/
theorem isOpenEmbedding_complementGraph (hPQ : IsCompl P Q) (hP : Module.finrank 𝕜 P = k) :
    IsOpenEmbedding (complementGraph (k := k) hPQ.disjoint hP) := by
  obtain ⟨A, L, h⟩ := exists_complementGraph_eq_smul hPQ hP
  rw [show complementGraph hPQ.disjoint hP = (A • ·) ∘ coordPlane finSumFinEquiv ∘ L from
    funext h]
  exact (Homeomorph.smul A).isOpenEmbedding.comp
    ((isOpenEmbedding_coordPlane finSumFinEquiv).comp L.toHomeomorph.isOpenEmbedding)

end Complements

end TopComb
