module

public import TopologicalFLM.SheetRounding
public import TopologicalFLM.AffineFaceSimplex

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.AffineRounding
open TopComb

open Set Topology CategoryTheory TauCeti Convexity Height Height.DoubleCover
open scoped Simplicial
variable {V : Type} (K : AbstractSimplicialComplex V)

/-- In this neighborhood every vertex of the center stays positive, and
every vertex of maximal weight belongs to the support of the center. -/
def region (x : K.Realization) : Set K.Realization :=
  (⋂ i : {i : V // i ∈ x.val.support}, Stars.star K i.val) ∩
  ⋂ j : {j : V // j ∉ x.val.support}, {y | y.val j.val < y.val (Sheets.Rounding.maxVertex x)}

theorem region_open [Finite V] (x : K.Realization) : IsOpen (region K x) := by
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i => Stars.open_star K i.val
  · apply isOpen_iInter_of_finite
    exact fun j => isOpen_lt ((continuous_apply j.val).comp K.continuous_realization_coe)
      ((continuous_apply _).comp K.continuous_realization_coe)

theorem region_self (x : K.Realization) : x ∈ region K x := by
  have pos := AbstractSimplicialComplex.Realization.pos_of_mem_support K x (Sheets.Rounding.maxVertex_spec x).1
  refine ⟨mem_iInter.mpr (fun i => AbstractSimplicialComplex.Realization.pos_of_mem_support K x i.property),
    mem_iInter.mpr (fun j => ?_)⟩
  change x.val j.val < _
  rw [Finsupp.notMem_support_iff.mp j.property]
  exact pos

theorem region_cover : (⋃ x, region K x) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,region_self K x⟩

theorem round_mem_support {x y z : K.Realization} (hy : y ∈ region K x) (hz : z ∈ region K x) :
    Sheets.Rounding.maxVertex y ∈ z.val.support := by
  have h : Sheets.Rounding.maxVertex y ∈ x.val.support := by
    by_contra no
    exact (not_lt_of_ge ((Sheets.Rounding.maxVertex_spec y).2 (Sheets.Rounding.maxVertex x)))
      (mem_iInter.mp hy.2 ⟨_,no⟩)
  exact Finsupp.mem_support_iff.mpr (show 0 < z.val _ from mem_iInter.mp hz.1 ⟨_,h⟩).ne'

abbrev small := (TopCat.of K.Realization).smallSingularSubcomplex (region K)

def vertex {n : ℕ} (σ : (small K : SSet) _⦋n⦌) (i : Fin (n+1)) : V :=
  Sheets.Rounding.maxVertex (vertexAt σ.val i)

theorem vertex_map {n m : ℕ} (σ : (small K : SSet) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m+1)) :
    vertex K ((small K : SSet).map θ.op σ) i = vertex K σ (θ i) :=
  congrArg Sheets.Rounding.maxVertex (vertexAt_face σ.val θ i)

variable [LinearOrder V]

theorem vertex_in_support {n : ℕ} (σ : (small K : SSet) _⦋n⦌) (z : StdSimplex ℝ (Fin (n+1))) :
    Finset.univ.image (vertex K σ) ⊆ (((TopCat.of K.Realization).toSSetObjEquiv _ σ.val) z).val.support := by
  obtain ⟨x,hx⟩ := (TopCat.mem_smallSingularSubcomplex_iff _ _ σ.val).mp σ.property
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  exact round_mem_support K (hx (mem_range_self (StdSimplex.single i))) (hx (mem_range_self z))

theorem vertices_carried {n : ℕ} (σ : (small K : SSet) _⦋n⦌) : Finset.univ.image (vertex K σ) ∈ K :=
  K.isRelLowerSet_faces.mem_of_le (K.support_mem _) (vertex_in_support K σ (StdSimplex.single 0))
    (Finset.univ_nonempty.image _)

/-- Replace a small simplex by the affine simplex on its rounded vertices. -/
def straighten : (small K : SSet) ⟶ Sing K.Realization where
  app _ := ↾fun σ => Sheets.affine (vertex K σ) (vertices_carried K σ)
  naturality _ _ θ := by
    ext σ
    let τ := (small K : SSet).map θ σ
    have e : (fun i => vertex K σ (θ.unop i)) = vertex K τ := funext fun i => (vertex_map K σ θ.unop i).symm
    have ht : Finset.univ.image (fun i => vertex K σ (θ.unop i)) ∈ K := e ▸ vertices_carried K τ
    change Sheets.affine (vertex K τ) (vertices_carried K τ) =
      (Sing K.Realization).map θ (Sheets.affine (vertex K σ) (vertices_carried K σ))
    exact (show Sheets.affine (vertex K τ) _ = Sheets.affine (fun i => vertex K σ (θ.unop i)) ht by
      congr 1;exact e.symm).trans (Sheets.affine_face _ _ θ.unop ht).symm

theorem straight_support {n : ℕ} (σ : (small K : SSet) _⦋n⦌) (z : StdSimplex ℝ (Fin (n+1))) :
    (((TopCat.of K.Realization).toSSetObjEquiv _ ((straighten K).app _ σ)) z).val.support ⊆
      (((TopCat.of K.Realization).toSSetObjEquiv _ σ.val) z).val.support := by
  change (((TopCat.of K.Realization).toSSetObjEquiv _ (Sheets.affine _ _) z).val).support ⊆ _
  rw [Sheets.affine_weights]
  intro v hv
  apply vertex_in_support K σ z
  by_contra no
  exact (Finsupp.mem_support_iff.mp hv) (Finsupp.mapDomain_of_notMem_range _ _ (by simpa using no))

end TopologicalFLM.Algorithms.AffineRounding
