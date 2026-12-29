module

public import TopComb.TopologicalPach.NoncompactPach
public import TopComb.TopologicalPach.NoncompactDiagonalCharts
public import TopComb.TopologicalPach.DiagonalManifoldDegree

@[expose] public section

/-!
# Degree-one relative diagonal evaluation

The supported diagonal class exists even for noncompact connected
manifolds. Its pointed slice evaluates to one on the mod-two relative
fundamental class along any compact set containing that point.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex Simplicial TauCeti
open Module Set Topology TopologicalSpace
open TopComb.HyperplaneCut TopComb.ConePair TopComb.BorelDimension
open scoped Simplicial

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {B E : Type} [TopologicalSpace B] [T2Space B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E B]

/-- The actual supported diagonal Thom class on an arbitrary connected manifold. -/
theorem exists_noncompact_manifold_diagonal_class [ConnectedSpace B]
    {d : ℕ} (hd : finrank ℝ E = d) (hdpos : 0 < d) :
    ∃ D : (diagPair (TopCat.of B)).singularCohomology coeffTwo F₂ coeffTwo d,
      IsThomClass (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
        (diagonalComplement (TopCat.of B)) D := by
  obtain ⟨x₀⟩ : Nonempty B := inferInstance
  obtain ⟨V,hV⟩ := diagonal_isLocalProduct_noncompact (E := E) x₀
  obtain ⟨g,hg⟩ := exists_pointed_pair_generator x₀ hd
  obtain ⟨D,hD,-⟩ := existsUnique_isThomClass hg hV hdpos
  exact ⟨D,hD⟩

/-- The slice map from the manifold pair relative to the complement of a set
containing the fixed point. -/
def relativePointedSlice (M : TopCat.{0}) {K : Set M} {y : M} (hy : y ∈ K) :
    TopPair.ofSubset Kᶜ ⟶ diagPair M :=
  TopPair.ofSubsetMap (𝟙 M) (compl_subset_compl.2 (singleton_subset_iff.2 hy)) ≫ pointedSlice M y

theorem relativePointedSlice_fst (M : TopCat.{0}) {K : Set M} {y : M} (hy : y ∈ K) :
    TopPair.Hom.fst (relativePointedSlice M hy) = fixingFirst M M y := by
  rw [relativePointedSlice, TopPair.Hom.fst_comp, pointedSlice, TopPair.ofSubsetMap_fst,
    TopPair.ofSubsetMap_fst]
  exact Category.id_comp (fixingFirst M M y)

/-- Relative Kronecker evaluation against any class whose restriction to
the chosen point is nonzero. -/
theorem relative_diagonal_slice_degree {d : ℕ} (hd : finrank ℝ E = d)
    {D : (diagPair (TopCat.of B)).singularCohomology coeffTwo F₂ coeffTwo d}
    (hD : IsThomClass (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
      (diagonalComplement (TopCat.of B)) D)
    {K : Set B} {y : B} (hy : y ∈ K)
    {μ : (localHomology K₂ K d : ModuleCat.{0} F₂)}
    (hμ : localHomologyRestriction K₂ (singleton_subset_iff.2 hy) d μ ≠ 0) :
    (diagPair (TopCat.of B)).singularKronecker F₂ d D
      (TopPair.singularHomologyMap (relativePointedSlice (TopCat.of B) hy) K₂ d μ) = 1 := by
  let A := TopPair.ofSubset ({y}ᶜ : Set (TopCat.of B))
  let e := localHomologySingletonLinearEquiv K₂ hd (LinearEquiv.refl F₂ F₂) y
  let g := A.singularCohomologyDualEquiv (k := F₂) d
  let a := TopPair.singularCohomologyMap (pointedSlice (TopCat.of B) y) d D
  have ha := pointedSlice_class_ne_zero hD y
  have hv := modTwo_linear_eval_one e hμ (g a) (g.map_ne_zero_iff.2 ha)
  have hEval : A.singularKronecker F₂ d a
      (localHomologyRestriction K₂ (singleton_subset_iff.2 hy) d μ) = 1 := by
    simpa only [g, TopPair.singularCohomologyDualEquiv_apply] using hv
  rw [relativePointedSlice, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← TopPair.singularKronecker_naturality]
  rw [localHomologyRestriction_def] at hEval
  exact hEval

/-- The intersection sum of a singular point and a finite representative of a
relative top homology class is one. The only condition on that class is nonzero
restriction to the singular point. -/
theorem relative_diagonal_intersection_degree {d : ℕ} (hd : finrank ℝ E = d)
    {D : (diagPair (TopCat.of B)).singularCohomology coeffTwo F₂ coeffTwo d}
    (hD : IsThomClass (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
      (diagonalComplement (TopCat.of B)) D)
    (u : (diagCochains (TopCat.of B)).cycles d) (hu : (diagCochains (TopCat.of B)).homologyπ d u = D)
    {K : Set B} {μ : (localHomology K₂ K d : ModuleCat.{0} F₂)}
    {Q : SSetPair.{0}} (j : Q ⟶ TopPair.toSSetPair.obj (TopPair.ofSubset (Kᶜ : Set (TopCat.of B))))
    (C : Finset (Q.right _⦋d⦌)) (z : (Q.chainComplex K₂).cycles d)
    (hz : (Q.chainComplexπ K₂).f d (∑ t ∈ C, Q.right.ιChainComplex (R := K₂) t 1) =
      (Q.chainComplex K₂).iCycles d z)
    (hμ : SSetPair.homologyMap j K₂ d ((Q.chainComplex K₂).homologyπ d z) = μ)
    (a : (TopCat.toSSet.obj (TopCat.of B)) _⦋0⦌)
    (ha : TopCat.toSSetObj₀Equiv a ∈ K)
    (hloc : localHomologyRestriction K₂ (singleton_subset_iff.2 ha) d μ ≠ 0) :
    ∑ t ∈ C, intersectionEval (diagonalRepresentative (TopCat.of B) d u)
      ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex a)
      ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex (j.right.app _ t)) = 1 := by
  let M := TopCat.of B
  let P := TopPair.ofSubset (Kᶜ : Set M)
  let y := TopCat.toSSetObj₀Equiv a
  let w := relativePointedSlice M ha
  let j' := j ≫ TopPair.toSSetPair.map w
  let Z := cyclesMap (SSetPair.chainComplexMap j' K₂) d z
  have hZ : ((diagPair M).singularChainComplex K₂).homologyπ d Z =
      TopPair.singularHomologyMap w K₂ d μ := by
    change ((diagPair M).singularChainComplex K₂).homologyπ d
      (cyclesMap (SSetPair.chainComplexMap j' K₂) d z) = _
    rw [← moduleCat_homologyMap_homologyπ]
    change SSetPair.homologyMap j' K₂ d ((Q.chainComplex K₂).homologyπ d z) = _
    rw [SSetPair.homologyMap_comp, ConcreteCategory.comp_apply, hμ]
  have hEval := ConcreteCategory.congr_hom (TopPair.singularKronecker_homologyπ
    (R := K₂) (M := K₂) (diagPair M) F₂ d u) Z
  change (diagPair M).singularKronecker F₂ d ((diagCochains M).homologyπ d u)
    (((diagPair M).singularChainComplex K₂).homologyπ d Z) =
    (show ((diagPair M).singularChainComplex K₂).X d ⟶ K₂ from (diagCochains M).iCycles d u)
      (((diagPair M).singularChainComplex K₂).iCycles d Z) at hEval
  rw [hu,hZ,relative_diagonal_slice_degree hd hD ha hloc] at hEval
  have hZsum : ((diagPair M).singularChainComplex K₂).iCycles d Z =
      ((diagPair M).singularChainComplexπ K₂).f d
        ((SSet.chainComplexMap j'.right K₂).f d (∑ t ∈ C, Q.right.ιChainComplex (R := K₂) t 1)) := by
    rw [moduleCat_iCycles_cyclesMap_apply, ← hz]
    exact (ConcreteCategory.congr_hom
      (congrArg (fun f => f.f d) (SSetPair.chainComplexπ_naturality K₂ j'))
      (∑ t ∈ C, Q.right.ιChainComplex (R := K₂) t 1)).symm
  rw [hZsum, map_sum, map_sum, map_sum] at hEval
  refine (Finset.sum_congr rfl fun t _ => ?_).trans hEval.symm
  rw [intersectionEval_left_vertex]
  have hj : j'.right = j.right ≫ TopCat.toSSet.map (fixingFirst M M y) := by
    change j.right ≫ (TopPair.toSSetPair.map w).right = _
    rw [TopPair.toSSetPair_map_right, relativePointedSlice_fst]
  rw [hj, ← SSet.chainComplexMap_f_comp]
  change diagonalRepresentative M d u
      ((SSet.chainComplexMap (TopCat.toSSet.map (fixingFirst M M y)) K₂).f d
        ((TopCat.toSSet.obj M).ιChainComplex (R := K₂) (j.right.app _ t) 1)) =
    diagonalRepresentative M d u
      ((SSet.chainComplexMap (TopCat.toSSet.map (fixingFirst M M y)) K₂).f d
        ((SSet.chainComplexMap j.right K₂).f d (Q.right.ιChainComplex (R := K₂) t 1)))
  have hh := ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f Q.right (TopCat.toSSet.obj M) j.right K₂ t) 1
  rw [ConcreteCategory.comp_apply] at hh
  exact congrArg (fun c => diagonalRepresentative M d u
    ((SSet.chainComplexMap (TopCat.toSSet.map (fixingFirst M M y)) K₂).f d c)) hh.symm

end TopComb.TopologicalPach
