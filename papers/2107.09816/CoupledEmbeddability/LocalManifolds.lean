module

public import CoupledEmbeddability.Local
public import TopComb.Manifold.ProductCharts
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

@[expose] public section

/-!
# Local coupled embeddings of products of manifolds

Definitions 3.7 and 3.8 and Proposition 3.9 of arXiv:2107.09816 for maps `f : M × N → ℝ^d` on a
product of smooth manifolds of dimensions `m` and `n`. A map is coupled nonsingular at `(x, y)`
if, in some charts `e` of `M` at `x` and `e'` of `N` at `y`, its coordinate expression
`z ↦ f (e.symm z.1, e'.symm z.2)` is coupled nonsingular at `(e x, e' y)` in the sense of
`IsCoupledNonsingularAt`. For a `C²` map this does not depend on the charts chosen
(`isMfdCoupledNonsingularAt_iff_forall`): a change of charts precomposes the coordinate
expression with a product of transition maps, which changes the mixed second derivative by their
invertible first derivatives (`TopComb.fderiv_fderiv_prodMap_apply` with TauCeti's
`exists_hasFDerivAt_symm_trans`). Proposition 3.9 follows
from its local form `proposition_3_9_at`, since charts are injective.
-/

noncomputable section

open Filter Topology Set Manifold ContDiff TopComb TopComb.Coupled

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {m n d : ℕ}

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `f : X × Y → ℝ^d` is a local coupled embedding (Definition 3.7 of arXiv:2107.09816): it is a
local coupled embedding at every point. -/
def IsLocalCoupledEmbedding (f : X × Y → E d) : Prop :=
  ∀ x y, IsLocalCoupledEmbeddingAt f x y

/-- The printed form of Definition 3.7: some neighborhood `W` of `(x, y)` contains no
axis-aligned parallelogram, that is, no solution of the parallelogram equation with distinct
coordinates whose four corners lie in `W`. -/
theorem isLocalCoupledEmbeddingAt_iff_nhds {f : X × Y → E d} {x : X} {y : Y} :
    IsLocalCoupledEmbeddingAt f x y ↔ ∃ W ∈ 𝓝 (x, y), ∀ x₁ x₂ y₁ y₂,
      (x₁, y₁) ∈ W → (x₁, y₂) ∈ W → (x₂, y₁) ∈ W → (x₂, y₂) ∈ W → x₁ ≠ x₂ → y₁ ≠ y₂ →
        rectangularDifference f x₁ x₂ y₁ y₂ ≠ 0 := by
  constructor
  · rintro ⟨U, hU, V, hV, h⟩
    exact ⟨U ×ˢ V, prod_mem_nhds hU hV, fun x₁ x₂ y₁ y₂ h₁₁ _ _ h₂₂ hx hy =>
      h x₁ h₁₁.1 x₂ h₂₂.1 y₁ h₁₁.2 y₂ h₂₂.2 hx hy⟩
  · rintro ⟨W, hW, h⟩
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
    exact ⟨U, hU, V, hV, fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ =>
      h x₁ x₂ y₁ y₂ (hUV ⟨hx₁, hy₁⟩) (hUV ⟨hx₁, hy₂⟩) (hUV ⟨hx₂, hy₁⟩) (hUV ⟨hx₂, hy₂⟩)⟩

end Topological

section Manifolds

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (E m) M] [TopologicalSpace N]
  [ChartedSpace (E n) N]

/-- The coordinate expression `z ↦ f (e.symm z.1, e'.symm z.2)` of `f : M × N → ℝ^d` in a chart
`e` of `M` and a chart `e'` of `N`. -/
def writtenInProdCharts (f : M × N → E d) (e : OpenPartialHomeomorph M (E m))
    (e' : OpenPartialHomeomorph N (E n)) : E m × E n → E d :=
  fun z => f (e.symm z.1, e'.symm z.2)

/-- `f : M × N → ℝ^d` is coupled nonsingular at `(x, y)` (Definition 3.8 of arXiv:2107.09816,
second formulation): in some charts `e` of `M` at `x` and `e'` of `N` at `y` of the smooth
structures, the second derivative of the coordinate expression of `f` at `(e x, e' y)` is nonzero
on every pair `(u, 0)`, `(0, v)` with `u ≠ 0` and `v ≠ 0`. The dimensions `m` and `n` are
explicit arguments. -/
def IsMfdCoupledNonsingularAt (m n : ℕ) {M N : Type*} [TopologicalSpace M] [ChartedSpace (E m) M]
    [TopologicalSpace N] [ChartedSpace (E n) N] (f : M × N → E d) (x : M) (y : N) : Prop :=
  ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E m) ∞ M, ∃ e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ N,
    x ∈ e.source ∧ y ∈ e'.source ∧
      IsCoupledNonsingularAt (writtenInProdCharts f e e') (e x) (e' y)

/-- `f : M × N → ℝ^d` is coupled nonsingular (Definition 3.8 of arXiv:2107.09816): it is coupled
nonsingular at every point. The dimensions `m` and `n` are explicit arguments. -/
def IsCoupledNonsingular (m n : ℕ) {M N : Type*} [TopologicalSpace M] [ChartedSpace (E m) M]
    [TopologicalSpace N] [ChartedSpace (E n) N] (f : M × N → E d) : Prop :=
  ∀ x y, IsMfdCoupledNonsingularAt m n f x y

variable [IsManifold 𝓘(ℝ, E m) ∞ M] [IsManifold 𝓘(ℝ, E n) ∞ N]

private theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ := ENat.LEInfty.out

private theorem chart_mem (x : M) :
    chartAt (E m) x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E m) ∞ M :=
  IsManifold.chart_mem_maximalAtlas x

private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) two_le_infty)

/-- The coordinate expression of a map that is `C²` at `(x, y)` is `C²` at `(e x, e' y)`. -/
theorem contDiffAt_writtenInProdCharts {f : M × N → E d} {x : M} {y : N}
    (hf : ContMDiffAt (𝓘(ℝ, E m).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E d) 2 f (x, y))
    {e : OpenPartialHomeomorph M (E m)} {e' : OpenPartialHomeomorph N (E n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E m) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ N) (hx : x ∈ e.source)
    (hy : y ∈ e'.source) :
    ContDiffAt ℝ 2 (writtenInProdCharts f e e') (e x, e' y) :=
  contDiffAt_comp_prod_symm_of_mem_maximalAtlas hf
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓘(ℝ, E m)) (M := M) two_le_infty he)
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓘(ℝ, E n)) (M := N) two_le_infty he') hx hy

/-- Coupled nonsingularity transfers from one pair of charts to another. -/
theorem isCoupledNonsingularAt_writtenInProdCharts_of {f : M × N → E d} {x : M} {y : N}
    (hf : ContMDiffAt (𝓘(ℝ, E m).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E d) 2 f (x, y))
    {e₁ e₂ : OpenPartialHomeomorph M (E m)} {e'₁ e'₂ : OpenPartialHomeomorph N (E n)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E m) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E m) ∞ M)
    (he'₁ : e'₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ N)
    (he'₂ : e'₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ N)
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) (hy₁ : y ∈ e'₁.source) (hy₂ : y ∈ e'₂.source)
    (h : IsCoupledNonsingularAt (writtenInProdCharts f e₁ e'₁) (e₁ x) (e'₁ y)) :
    IsCoupledNonsingularAt (writtenInProdCharts f e₂ e'₂) (e₂ x) (e'₂ y) := by
  intro u v hu hv
  have hA := IsManifold.maximalAtlas_subset_of_le (I := 𝓘(ℝ, E m)) (M := M) two_le_infty
  have hA' := IsManifold.maximalAtlas_subset_of_le (I := 𝓘(ℝ, E n)) (M := N) two_le_infty
  have hz : e₂ x ∈ (e₂.symm.trans e₁).source := PartialEquiv.mem_symm_trans_source _ hx₂ hx₁
  have hz' : e'₂ y ∈ (e'₂.symm.trans e'₁).source := PartialEquiv.mem_symm_trans_source _ hy₂ hy₁
  have hα := TauCeti.contDiffAt_symm_trans_of_mem_maximalAtlas (hA he₂) (hA he₁) hz
  have hβ := TauCeti.contDiffAt_symm_trans_of_mem_maximalAtlas (hA' he'₂) (hA' he'₁) hz'
  have hg : ContDiffAt ℝ 2 (writtenInProdCharts f e₁ e'₁)
      ((e₂.symm.trans e₁) (e₂ x), (e'₂.symm.trans e'₁) (e'₂ y)) := by
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e₂.left_inv hx₂,
      e'₂.left_inv hy₂]
    exact contDiffAt_writtenInProdCharts hf he₁ he'₁ hx₁ hy₁
  have hh : writtenInProdCharts f e₂ e'₂ =ᶠ[𝓝 (e₂ x, e'₂ y)]
      fun z => writtenInProdCharts f e₁ e'₁ ((e₂.symm.trans e₁) z.1, (e'₂.symm.trans e'₁) z.2) := by
    filter_upwards [continuousAt_fst.eventually ((e₂.symm.trans e₁).open_source.mem_nhds hz),
      continuousAt_snd.eventually ((e'₂.symm.trans e'₁).open_source.mem_nhds hz')] with w hw hw'
    have h₁ : e₂.symm w.1 ∈ e₁.source := hw.2
    have h₂ : e'₂.symm w.2 ∈ e'₁.source := hw'.2
    simp only [CoupledEmbeddability.writtenInProdCharts, OpenPartialHomeomorph.coe_trans,
      Function.comp_apply, e₁.left_inv h₁, e'₁.left_inv h₂]
  have key := fderiv_fderiv_prodMap_apply hg hα hβ hh u v
  obtain ⟨A, hA⟩ := TauCeti.exists_hasFDerivAt_symm_trans infty_ne_zero he₂ he₁ hz
  obtain ⟨B, hB⟩ := TauCeti.exists_hasFDerivAt_symm_trans infty_ne_zero he'₂ he'₁ hz'
  have p₁ : (e₂.symm.trans e₁) (e₂ x) = e₁ x := by simp [e₂.left_inv hx₂]
  have p₂ : (e'₂.symm.trans e'₁) (e'₂ y) = e'₁ y := by simp [e'₂.left_inv hy₂]
  rw [hA.fderiv, hB.fderiv, p₁, p₂] at key
  have := h (A u) (B v) (by simpa using hu) (by simpa using hv)
  unfold mixedDeriv at this ⊢
  rwa [key]

/-- For a `C²` map, coupled nonsingularity in one pair of charts is coupled nonsingularity in
every pair of charts. -/
theorem isMfdCoupledNonsingularAt_iff_forall {f : M × N → E d} {x : M} {y : N}
    (hf : ContMDiffAt (𝓘(ℝ, E m).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E d) 2 f (x, y)) :
    IsMfdCoupledNonsingularAt m n f x y ↔
      ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E m) ∞ M, ∀ e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ N,
        x ∈ e.source → y ∈ e'.source →
          IsCoupledNonsingularAt (writtenInProdCharts f e e') (e x) (e' y) := by
  constructor
  · rintro ⟨e₁, he₁, e'₁, he'₁, hx₁, hy₁, h⟩ e₂ he₂ e'₂ he'₂ hx₂ hy₂
    exact isCoupledNonsingularAt_writtenInProdCharts_of hf he₁ he₂ he'₁ he'₂ hx₁ hx₂ hy₁ hy₂ h
  · intro h
    exact ⟨chartAt (E m) x, chart_mem x, chartAt (E n) y,
      chart_mem y, mem_chart_source _ x, mem_chart_source _ y,
      h _ (chart_mem x) _ (chart_mem y)
        (mem_chart_source _ x) (mem_chart_source _ y)⟩

/-- For a `C²` map, coupled nonsingularity at `(x, y)` is coupled nonsingularity of the
coordinate expression in the preferred extended charts `extChartAt` at `x` and `y`. -/
theorem isMfdCoupledNonsingularAt_iff_extChartAt {f : M × N → E d} {x : M} {y : N}
    (hf : ContMDiffAt (𝓘(ℝ, E m).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E d) 2 f (x, y)) :
    IsMfdCoupledNonsingularAt m n f x y ↔
      IsCoupledNonsingularAt
        (fun z : E m × E n => f ((extChartAt 𝓘(ℝ, E m) x).symm z.1,
          (extChartAt 𝓘(ℝ, E n) y).symm z.2))
        (extChartAt 𝓘(ℝ, E m) x x) (extChartAt 𝓘(ℝ, E n) y y) := by
  have hfun : (fun z : E m × E n => f ((extChartAt 𝓘(ℝ, E m) x).symm z.1,
      (extChartAt 𝓘(ℝ, E n) y).symm z.2)) =
      writtenInProdCharts f (chartAt (E m) x) (chartAt (E n) y) := by
    funext z
    simp [CoupledEmbeddability.writtenInProdCharts]
  rw [hfun, isMfdCoupledNonsingularAt_iff_forall hf]
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id]
  constructor
  · intro h
    exact h _ (chart_mem x) _ (chart_mem y)
      (mem_chart_source _ x) (mem_chart_source _ y)
  · intro h e he e' he' hx hy
    exact isCoupledNonsingularAt_writtenInProdCharts_of hf (chart_mem x) he (chart_mem y) he'
      (mem_chart_source _ x) hx (mem_chart_source _ y) hy h

/-- On `ℝ^m × ℝ^n` with its standard charts, coupled nonsingularity in the sense of
`IsMfdCoupledNonsingularAt` is the local notion `IsCoupledNonsingularAt` of `proposition_3_9`. -/
theorem isMfdCoupledNonsingularAt_iff_euclidean {f : E m × E n → E d} {x : E m} {y : E n}
    (hf : ContMDiffAt (𝓘(ℝ, E m).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E d) 2 f (x, y)) :
    IsMfdCoupledNonsingularAt m n f x y ↔ IsCoupledNonsingularAt f x y := by
  rw [isMfdCoupledNonsingularAt_iff_extChartAt hf]
  simp

/-- Proposition 3.9 of arXiv:2107.09816 at one point, on a product of manifolds: a map that is
`C²` at `(x, y)` and coupled nonsingular at `(x, y)` is a local coupled embedding at
`(x, y)`. -/
theorem proposition_3_9_manifold_at {f : M × N → E d} {x : M} {y : N}
    (hf : ContMDiffAt (𝓘(ℝ, E m).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E d) 2 f (x, y))
    (hB : IsMfdCoupledNonsingularAt m n f x y) : IsLocalCoupledEmbeddingAt f x y := by
  obtain ⟨e, he, e', he', hx, hy, hB⟩ := hB
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    proposition_3_9_at (contDiffAt_writtenInProdCharts hf he he' hx hy) hB
  refine ⟨e.source ∩ e ⁻¹' U, inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx).preimage_mem_nhds hU),
    e'.source ∩ e' ⁻¹' V, inter_mem (e'.open_source.mem_nhds hy)
      ((e'.continuousAt hy).preimage_mem_nhds hV), ?_⟩
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hne hne'
  have hrect : rectangularDifference f x₁ x₂ y₁ y₂ =
      rectangularDifference (writtenInProdCharts f e e') (e x₁) (e x₂) (e' y₁) (e' y₂) := by
    simp only [rectangularDifference, CoupledEmbeddability.writtenInProdCharts,
      e.left_inv hx₁.1, e.left_inv hx₂.1, e'.left_inv hy₁.1, e'.left_inv hy₂.1]
  rw [hrect]
  exact hUV _ hx₁.2 _ hx₂.2 _ hy₁.2 _ hy₂.2
    (fun h => hne (e.injOn hx₁.1 hx₂.1 h)) (fun h => hne' (e'.injOn hy₁.1 hy₂.1 h))

/-- Proposition 3.9 of arXiv:2107.09816: a smooth coupled nonsingular map `f : M × N → ℝ^d` on a
product of smooth manifolds is a local coupled embedding. -/
theorem proposition_3_9_manifold {f : M × N → E d}
    (hf : ContMDiff (𝓘(ℝ, E m).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E d) ∞ f) (hB : IsCoupledNonsingular m n f) :
    IsLocalCoupledEmbedding f :=
  fun x y => proposition_3_9_manifold_at ((hf (x, y)).of_le two_le_infty) (hB x y)

end Manifolds

end CoupledEmbeddability
