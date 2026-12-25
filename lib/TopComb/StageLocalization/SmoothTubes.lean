module

public import TopComb.StageLocalization.Stage
public import TopComb.TransformationGroups.SmoothTubes.Uniqueness

/-!
# Tubes from smooth circle actions

Let the circle act smoothly on the manifold `M`. An open invariant tube `E(ξ) → M` of an equivariant
smooth embedding `f : A → M` with closed image, given by a smooth circle vector bundle `ξ` over `A`,
is an equivariant tube in the sense of `TopComb.StageLocalization.EquivariantTube`: the homotopy
from the projection to the zero section is the multiplication by `t ∈ [0, 1]` in the fibres.

* `TopComb.StageLocalization.smoothTube`: the equivariant tube with the total space `E(ξ)`;
* `TopComb.StageLocalization.smoothTube_core`: the inclusion of `A` is `f`;
* `TopComb.StageLocalization.exists_disjoint_isInvariantTube`: finitely many embeddings of compact
  manifolds, of possibly different dimensions, with disjoint images have tubes with disjoint images.
-/

@[expose] public section

noncomputable section

open Bundle Set Function Manifold MulAction Module TauCeti

open scoped Topology ContDiff Manifold

namespace TopComb.StageLocalization

variable {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {I : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [MulAction Circle M]

section Tube

variable {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A]

/-- The multiplication in the fibres of a smooth circle vector bundle is equivariant. -/
theorem fiberScale_circle_smul (ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A) (c : ℝ)
    (g : Circle) (p : ξ.Total) : fiberScale c (g • p) = g • fiberScale c p := by
  obtain ⟨x, v⟩ := p
  rw [ξ.isGBundle.smul_mk, fiberScale_mk, fiberScale_mk, ξ.isGBundle.smul_mk_smul]

/-- The contraction of the total space of a smooth circle vector bundle to the zero section. -/
def fiberContraction (ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A) :
    ((⟨fun x ↦ ⟨x, 0⟩, (Bundle.contMDiff_zeroSection ℝ ξ.Fiber (IB := IA) (n := 0)).continuous⟩ :
      C(A, ξ.Total)).comp
        ⟨TotalSpace.proj, FiberBundle.continuous_proj ξ.Model ξ.Fiber⟩).HomotopyWith
          (ContinuousMap.id ξ.Total) fun p ↦ ∀ (g : Circle) x, p (g • x) = g • p x where
  toFun z := fiberScale (z.1 : ℝ) z.2
  continuous_toFun := (contMDiff_fiberScale IA).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_zero_left p := fiberScale_zero p
  map_one_left p := fiberScale_one p
  prop' t g p := fiberScale_circle_smul ξ t g p

/-- **The equivariant tube of a smooth invariant tube.** -/
def smoothTube (ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A) {f : A → M} {φ : ξ.Total → M}
    (hφ : IsInvariantTube Circle IA IM f φ) (hf : IsClosed (range f)) : EquivariantTube M A where
  Total := ξ.Total
  proj := ⟨TotalSpace.proj, FiberBundle.continuous_proj ξ.Model ξ.Fiber⟩
  zero := ⟨fun x ↦ ⟨x, 0⟩, (Bundle.contMDiff_zeroSection ℝ ξ.Fiber (IB := IA) (n := 0)).continuous⟩
  proj_zero _ := rfl
  homotopic := ⟨(fiberContraction ξ).toHomotopy⟩
  embed := ⟨φ, hφ.isLocalDiffeomorph.isLocalHomeomorph.continuous⟩
  isOpenEmbedding := hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
    hφ.injective
  isClosed_range := by
    have e : f = fun x ↦ φ ⟨x, 0⟩ := funext fun x ↦ (hφ.map_zero x).symm
    rw [e] at hf
    exact hf
  continuousConstSMul := ⟨fun g ↦ (ξ.isGBundle.contMDiff_smul.continuous.comp
    (continuous_const.prodMk continuous_id))⟩
  proj_smul g p := ξ.isGBundle.proj_smul g p
  zero_smul g x := (ξ.isGBundle.smul_zero g x).symm
  embed_smul := hφ.map_smul
  homotopicWith := ⟨fiberContraction ξ⟩

/-- The inclusion of `A` in `M` is the embedding `f`. -/
theorem smoothTube_core (ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A) {f : A → M}
    {φ : ξ.Total → M} (hφ : IsInvariantTube Circle IA IM f φ) (hf : IsClosed (range f)) (x : A) :
    (smoothTube ξ hφ hf).core x = f x := hφ.map_zero x

/-- The image of the tube is the image of `φ`. -/
theorem range_smoothTube_embed (ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A) {f : A → M}
    {φ : ξ.Total → M} (hφ : IsInvariantTube Circle IA IM f φ) (hf : IsClosed (range f)) :
    range (smoothTube ξ hφ hf).embed = range φ := rfl

end Tube

section Family

variable {J : Type} [Finite J] {EA : J → Type} [∀ j, NormedAddCommGroup (EA j)]
  [∀ j, NormedSpace ℝ (EA j)] [∀ j, FiniteDimensional ℝ (EA j)] {HA : J → Type}
  [∀ j, TopologicalSpace (HA j)] {IA : ∀ j, ModelWithCorners ℝ (EA j) (HA j)} {A : J → Type}
  [∀ j, TopologicalSpace (A j)] [∀ j, ChartedSpace (HA j) (A j)] [∀ j, MulAction Circle (A j)]
  [FiniteDimensional ℝ EM] [LieGroup I ∞ Circle] [∀ j, IsManifold (IA j) ∞ (A j)]
  [∀ j, (IA j).Boundaryless] [∀ j, ContMDiffSMul I (IA j) ∞ Circle (A j)] [IsManifold IM ∞ M]
  [IM.Boundaryless] [T2Space M] [SecondCountableTopology M] [ContMDiffSMul I IM ∞ Circle M]

/-- **Disjoint tubes of finitely many submanifolds.** Let the circle act smoothly on `M`, and let
`f_j : A_j → M` be finitely many equivariant smooth embeddings with disjoint closed images, for
example the inclusions of the components of the fixed set. There are smooth circle vector bundles
`ξ_j` over `A_j` and open invariant tubes `E(ξ_j) → M` of `f_j` with disjoint images. The dimensions
of the `A_j` can be different. -/
theorem exists_disjoint_isInvariantTube [NormalSpace M]
    (f : ∀ j, SmoothEmbedding (IA j) IM ∞ (A j) M)
    (hf : ∀ j (g : Circle) (x : A j), f j (g • x) = g • f j x)
    (hclosed : ∀ j, IsClosed (range (f j)))
    (hd : Pairwise (Function.onFun Disjoint fun j ↦ range (f j))) :
    ∃ (ξ : ∀ j, SmoothGVectorBundle.{0, 0, 0} I (IA j) Circle (A j)) (φ : ∀ j, (ξ j).Total → M),
      (∀ j, IsInvariantTube Circle (IA j) IM (f j) (φ j)) ∧
        Pairwise (Function.onFun Disjoint fun j ↦ range (φ j)) := by
  have hs : ∃ O : J → Set M, (∀ j, IsOpen (O j)) ∧ (∀ j, range (f j) ⊆ O j) ∧
      Pairwise (Function.onFun Disjoint O) := by
    have h (i j : J) : ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ range (f i) ⊆ U ∧ range (f j) ⊆ V ∧
        (i ≠ j → Disjoint U V) := by
      by_cases hij : i = j
      · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
          fun h ↦ absurd hij h⟩
      · obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := normal_separation (hclosed i) (hclosed j) (hd hij)
        exact ⟨U, V, hU, hV, hiU, hjV, fun _ ↦ hUV⟩
    choose U V hU hV hiU hjV hUV using h
    refine ⟨fun i ↦ ⋂ j, U i j ∩ V j i, fun i ↦ isOpen_iInter_of_finite fun j ↦
      (hU i j).inter (hV j i), fun i ↦ subset_iInter fun j ↦ subset_inter (hiU i j) (hjV j i),
      fun i j hij ↦ ?_⟩
    exact (hUV i j hij).mono ((iInter_subset _ j).trans inter_subset_left)
      ((iInter_subset _ i).trans inter_subset_right)
  obtain ⟨O, hO, hfO, hOd⟩ := hs
  choose ξ φ hφ hφO using fun j ↦ exists_isInvariantTube I (f j) (hf j) (hclosed j) (hO j) (hfO j)
  exact ⟨ξ, φ, hφ, fun i j hij ↦ (hOd hij).mono (hφO i) (hφO j)⟩

end Family

end TopComb.StageLocalization
