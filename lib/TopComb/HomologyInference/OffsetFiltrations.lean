module

public import TopComb.HomologyInference.AlphaComplex
public import TopComb.HomologyInference.CechComplex
public import TopComb.HomologyInference.PersistentNerve
public import TopComb.PersistenceModules.PersistentHomology

/-!
# Persistent homology of the offsets of a finite set

Let `S` be a finite set of points of a finite-dimensional normed space `E`. The offsets of `S`, the
unions of the closed balls of radius `r ∈ ℝ` about the points of `S`, are an increasing family.
Their persistent homology is computed by finite simplicial complexes.

* `offsetCechIso`: **the persistent homology of the offsets is isomorphic to the persistent homology
  of the Čech filtration**, with coefficients in an object of a preadditive category.
* `offsetAlphaIso`: in a Euclidean space it is isomorphic to the persistent homology of the
  **alpha filtration**. At every scale the inclusion of the alpha complex in the Čech complex is a
  homotopy equivalence (`exists_homotopyEquiv_alphaFiltration_inclusion`).
* `sublevelOffsetIso`: for nonempty `S` the offsets are the sublevel sets of the distance function
  `x ↦ dist(x, S)`.
* `exists_barcode_equiv`: so the barcodes of the offsets, the Čech filtration and the alpha
  filtration over a field are the same.

**Hausdorff stability.** `bottleneckDist_alphaFiltration_le`: the bottleneck distance of the
barcodes of the alpha filtrations of two finite sets is at most their Hausdorff distance (for Čech
filtrations this is `TopComb.PersistenceModules.bottleneckDist_ambientCech_le`).
`bottleneckDist_infDist_ambientCech_le`: the barcode of the Čech filtration of a finite sample `S`
of a bounded set `X` approximates the barcode of the offsets of `X`, with an error of at most the
Hausdorff distance of `S` and `X`, if the offsets of `X` have finite-dimensional homology.

D. Cohen-Steiner, H. Edelsbrunner and J. Harer, *Stability of persistence diagrams* (2007), prove
the stability for distance functions with tame offsets.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory AlgebraicTopology AbstractSimplicialComplex
open PaperLib.CategoryTheory TopComb.Nerve TopComb.Persistence TopComb.PersistenceModules
open scoped Classical ContinuousMap NNReal ENNReal

universe u v w

namespace TopComb.HomologyInference

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (R : C) (i : ℕ)

/-! ### Offsets of a finite family of points -/

section Metric

variable {M ι : Type u} [PseudoMetricSpace M] (c : ι → M)

/-- The offsets of a family of points increase with the radius. -/
theorem monotone_iUnion_closedBall : Monotone fun r => ⋃ i, closedBall (c i) r :=
  fun _ _ h => iUnion_mono fun _ => closedBall_subset_closedBall h

/-- The offsets of a family of points `c i`, for all radii `r ∈ ℝ`, as a functor: the unions of the
closed balls of radius `r` about the points. -/
abbrev offsetFiltration : ℝ ⥤ TopCat.{u} :=
  filteredSet (fun r => ⋃ i, closedBall (c i) r) (monotone_iUnion_closedBall c)

/-- The persistent homology of the offsets of a family of points. -/
abbrev offsetHomology : ℝ ⥤ C := offsetFiltration c ⋙ (singularHomologyFunctor C i).obj R

/-- Equal filtered complexes have isomorphic persistent homology. -/
def persistentHomologyIsoOfEq {P : Type*} [Preorder P]
    {K L : P → PreAbstractSimplicialComplex ι} (hK : Monotone K) (hL : Monotone L) (h : K = L) :
    persistentHomology K hK C R i ≅ persistentHomology L hL C R i :=
  eqToIso (by subst h; rfl)

end Metric

section Normed

variable {E ι : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite ι] (c : ι → E)

/-- The nerve theorem holds for finitely many closed balls. -/
theorem isNerveCover_closedBall (r : ℝ) :
    IsNerveCover (fun i => closedBall (c i) r) (⋃ i, closedBall (c i) r) :=
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  isNerveCover_of_isCompact_of_convex (fun _ => isCompact_closedBall _ _)
    fun _ => convex_closedBall _ _

/-- The persistent homology of the offsets of a finite family of points is isomorphic to the
persistent homology of the nerves of the closed balls. -/
def offsetNerveIso : offsetHomology C R i c ≅
    persistentHomology (fun r => PreAbstractSimplicialComplex.nerve univ
      fun i => closedBall (c i) r)
      (monotone_nerve fun _ _ h _ => closedBall_subset_closedBall h) C R i :=
  persistentNerveIso C R i (A := fun r i => closedBall (c i) r)
    (fun _ _ h _ => closedBall_subset_closedBall h) (monotone_iUnion_closedBall c)
    (isNerveCover_closedBall c)

/-- **Offsets and Čech complexes.** The persistent homology of the offsets of a finite set `S` in a
finite-dimensional normed space is isomorphic to the persistent homology of its ambient Čech
filtration. -/
def offsetCechIso (S : Set E) [Finite S] :
    offsetHomology C R i (Subtype.val : S → E) ≅
      persistentHomology (ambientCechComplex S univ) (monotone_dowkerComplex _) C R i :=
  offsetNerveIso C R i _ ≪≫ persistentHomologyIsoOfEq C R i _ _
    (funext fun r => (ambientCechComplex_univ_eq_nerve S r).symm)

end Normed

section Euclidean

variable {E ι : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite ι] (c : ι → E)

/-- The nerve theorem holds for the intersections of finitely many closed balls of the same radius
with the Voronoi regions of their centres. -/
theorem isNerveCover_closedBall_inter_voronoiRegion (r : ℝ) :
    IsNerveCover (fun i => closedBall (c i) r ∩ voronoiRegion c i)
      (⋃ i, closedBall (c i) r) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [← iUnion_closedBall_inter_voronoiRegion]
  exact isNerveCover_of_isCompact_of_convex
    (fun i => (isCompact_closedBall _ _).inter_right (isClosed_voronoiRegion c i))
    fun i => (convex_closedBall _ _).inter (convex_voronoiRegion i)

/-- **The alpha complex and the Čech complex.** For every scale `r` the inclusion of the alpha
complex of finitely many points of a Euclidean space in their Čech complex, the nerve of the closed
balls of radius `r`, is a homotopy equivalence. -/
theorem exists_homotopyEquiv_alphaFiltration_inclusion (r : ℝ) :
    ∃ e : Realization (onVertices (alphaFiltration c r)) ≃ₕ
        Realization (onVertices (PreAbstractSimplicialComplex.nerve univ
          fun i => closedBall (c i) r)),
      e.toFun = (onVerticesMap id
        (image_id_mem_nerve fun _ => inter_subset_left)).realizationMap :=
  (exists_homotopyEquiv_inclusion_iff (isNerveCover_closedBall_inter_voronoiRegion c r)
    (isNerveCover_closedBall c r) fun _ => inter_subset_left).1 ⟨.refl _, rfl⟩

/-- **Offsets and alpha complexes.** The persistent homology of the offsets of finitely many points
of a Euclidean space is isomorphic to the persistent homology of their alpha filtration. -/
def offsetAlphaIso : offsetHomology C R i c ≅
    persistentHomology (alphaFiltration c) (monotone_alphaFiltration c) C R i :=
  persistentNerveIso C R i
    (A := fun r i => closedBall (c i) r ∩ voronoiRegion c i)
    (fun _ _ h _ => inter_subset_inter_left _ (closedBall_subset_closedBall h))
    (monotone_iUnion_closedBall c) (isNerveCover_closedBall_inter_voronoiRegion c)

end Euclidean

/-! ### Sublevel sets of the distance function -/

section Sublevel

variable {M : Type u} [PseudoMetricSpace M]

/-- The offsets of a nonempty finite set are the sublevel sets of the distance from the set. -/
theorem infDist_le_iff_mem_iUnion_closedBall {S : Set M} [Finite S] (hS : S.Nonempty) {x : M}
    {r : ℝ} : infDist x S ≤ r ↔ x ∈ ⋃ s : S, closedBall (s : M) r := by
  rw [mem_iUnion]
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := (toFinite S).isCompact.exists_infDist_eq_dist hS x
    exact ⟨⟨s, hs⟩, hx.symm.trans_le h⟩
  · rintro ⟨s, hs⟩
    exact (infDist_le_dist_of_mem s.2).trans hs

/-- The filtration by the sublevel sets of the distance from a nonempty finite set is the filtration
by its offsets. -/
def sublevelOffsetIso {S : Set M} [Finite S] (hS : S.Nonempty) :
    sublevelFiltration (fun x => infDist x S) ≅ offsetFiltration (Subtype.val : S → M) :=
  NatIso.ofComponents fun _ => TopCat.isoOfHomeo
    (Homeomorph.setCongr (ext fun _ => infDist_le_iff_mem_iUnion_closedBall hS))

end Sublevel

/-! ### Barcodes and their stability -/

section Barcodes

variable (k : Type u) [Field k]

/-- **The barcodes agree.** Isomorphic pointwise finite-dimensional persistence modules, as in
`offsetCechIso`, `offsetAlphaIso` and `sublevelOffsetIso`, have the same barcode, up to a bijection
of the indices. Here this is stated for the Čech and the alpha filtration of a finite set in a
Euclidean space. -/
theorem exists_barcode_equiv {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) [Finite S] :
    ∃ σ : BarIndex (homologyModule k (ambientCechComplex S univ) (monotone_dowkerComplex _) i) ≃
        BarIndex (homologyModule k (alphaFiltration (Subtype.val : S → E))
          (monotone_alphaFiltration _) i),
      ∀ a, homologyBarcode k (alphaFiltration (Subtype.val : S → E))
          (monotone_alphaFiltration _) i (σ a) =
        homologyBarcode k (ambientCechComplex S univ) (monotone_dowkerComplex _) i a := by
  have := isPointwiseFinite_homologyModule k
    (monotone_dowkerComplex fun (l : S) (w : (univ : Set E)) => dist (l : E) w) i
    fun _ => toFinite _
  have := isPointwiseFinite_homologyModule k
    (monotone_alphaFiltration (Subtype.val : S → E)) i fun _ => toFinite _
  let e : homologyModule k (ambientCechComplex S univ) (monotone_dowkerComplex _) i ≅
      homologyModule k (alphaFiltration (Subtype.val : S → E)) (monotone_alphaFiltration _) i :=
    (offsetCechIso (ModuleCat.{u} k) (ModuleCat.of k k) i S).symm ≪≫
      offsetAlphaIso (ModuleCat.{u} k) (ModuleCat.of k k) i _
  obtain ⟨σ, hσ⟩ := (intervalDecomposition _).exists_equiv_of_iso (intervalDecomposition _) e
  exact ⟨(Equiv.subtypeUnivEquiv fun a => barcode_nonempty _ a).symm.trans
    (σ.trans (Equiv.subtypeUnivEquiv fun a => barcode_nonempty _ a)), fun a => hσ ⟨a, _⟩⟩

/-- **Hausdorff stability of the barcodes of alpha filtrations.** For two finite subsets of a
Euclidean space, the bottleneck distance of the barcodes of the alpha filtrations is at most the
Hausdorff distance of the sets. -/
theorem bottleneckDist_alphaFiltration_le {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S S' : Set E) [Finite S] [Finite S'] :
    bottleneckDist
      (homologyBarcode k (alphaFiltration (Subtype.val : S → E)) (monotone_alphaFiltration _) i)
      (homologyBarcode k (alphaFiltration (Subtype.val : S' → E)) (monotone_alphaFiltration _) i) ≤
        hausdorffEDist S S' := by
  have hfin (T : Set E) [Finite T] := isPointwiseFinite_homologyModule k
    (monotone_alphaFiltration (Subtype.val : T → E)) i fun _ => toFinite _
  have hfin' (T : Set E) [Finite T] := isPointwiseFinite_homologyModule k
    (monotone_dowkerComplex fun (l : T) (w : (univ : Set E)) => dist (l : E) w) i
    fun _ => toFinite _
  have := hfin S
  have := hfin S'
  have := hfin' S
  have := hfin' S'
  let e (T : Set E) [Finite T] :
      homologyModule k (alphaFiltration (Subtype.val : T → E)) (monotone_alphaFiltration _) i ≅
        homologyModule k (ambientCechComplex T univ) (monotone_dowkerComplex _) i :=
    (offsetAlphaIso (ModuleCat.{u} k) (ModuleCat.of k k) i (Subtype.val : T → E)).symm ≪≫
      offsetCechIso (ModuleCat.{u} k) (ModuleCat.of k k) i T
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨δ, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  obtain ⟨F⟩ := nonempty_interleaving_ambientCech (ModuleCat.{u} k) (ModuleCat.of k k) i univ δ.2
    (by rwa [← ENNReal.ofReal_coe_nnreal] at h1)
  have D := (intervalDecomposition (homologyModule k (alphaFiltration (Subtype.val : S → E))
    (monotone_alphaFiltration _) i)).ofIso (e S)
  have D' := (intervalDecomposition (homologyModule k (alphaFiltration (Subtype.val : S' → E))
    (monotone_alphaFiltration _) i)).ofIso (e S')
  exact (bottleneckDist_le_of_interleaving F D D').trans_lt h2

/-- **The barcode of a sample approximates the barcode of the offsets.** Let `X` be a nonempty
bounded subset of a finite-dimensional normed space whose offsets `{x | dist(x, X) ≤ r}` have
finite-dimensional homology in degree `i`. For a nonempty finite set `S`, the bottleneck distance of
the barcode of the offsets of `X` and the barcode of the Čech filtration of `S` is at most the
Hausdorff distance of `X` and `S`. -/
theorem bottleneckDist_infDist_ambientCech_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X S : Set E} [Finite S] (hX : X.Nonempty)
    (hXb : Bornology.IsBounded X) (hS : S.Nonempty)
    [IsPointwiseFinite (sublevelHomology k (fun x => infDist x X) i)] :
    bottleneckDist (barcode (sublevelHomology k (fun x => infDist x X) i))
      (homologyBarcode k (ambientCechComplex S univ) (monotone_dowkerComplex _) i) ≤
        ENNReal.ofReal (hausdorffDist X S) := by
  have := isPointwiseFinite_homologyModule k
    (monotone_dowkerComplex fun (l : S) (w : (univ : Set E)) => dist (l : E) w) i
    fun _ => toFinite _
  have htop : hausdorffEDist X S ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hX hS hXb (toFinite S).isBounded
  have h (x : E) : |infDist x X - infDist x S| ≤ hausdorffDist X S := by
    rw [abs_le]
    constructor
    · linarith [infDist_le_infDist_add_hausdorffDist (x := x) htop]
    · have := infDist_le_infDist_add_hausdorffDist (x := x) (s := S) (t := X)
        (by rwa [hausdorffEDist_comm])
      rw [hausdorffDist_comm] at this
      linarith
  let e : sublevelHomology k (fun x => infDist x S) i ≅
      homologyModule k (ambientCechComplex S univ) (monotone_dowkerComplex _) i :=
    Functor.isoWhiskerRight (sublevelOffsetIso hS) _ ≪≫
      offsetCechIso (ModuleCat.{u} k) (ModuleCat.of k k) i S
  have : IsPointwiseFinite (sublevelHomology k (fun x => infDist x S) i) := fun r =>
    Module.Finite.equiv (e.app r).toLinearEquiv.symm
  have D := (intervalDecomposition (homologyModule k (ambientCechComplex S univ)
    (monotone_dowkerComplex _) i)).ofIso e.symm
  have F := (sublevelInterleaving hausdorffDist_nonneg h).whiskerRight
    ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k))
  rw [ENNReal.ofReal_eq_coe_nnreal hausdorffDist_nonneg]
  exact bottleneckDist_le_of_interleaving F (intervalDecomposition _) D

end Barcodes

end TopComb.HomologyInference
