import RandomThresholds.PruningQuotientCap
import RandomThresholds.PruningUniformCharts
import RandomThresholds.ActualLowerModels

/-! Order-preserving finite relabeling of an actual induced simplicial
chart. The actual simplex-image quotient need not be flag, and the
finite reindexing preserves precisely its old triangles and edges. -/
namespace RandomThresholds
open Finset AbstractSimplicialComplex TriComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (U : Finset (Fin n))

def chartFinEmbedding : Fin U.card ↪o Fin n := U.orderEmbOfFin rfl

def chartFinComplex : AbstractSimplicialComplex (Fin U.card) where
  faces := {s | s.image (chartFinEmbedding U) ∈ K}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨?_,?_⟩
    · exact image_nonempty.mp (K.isRelLowerSet_faces hs).1
    · intro t ht hne
      exact (K.isRelLowerSet_faces hs).2 (image_subset_image ht) (hne.image _)
  singleton_mem v := by change ({v}:Finset _).image _∈K; rw [image_singleton]; exact K.singleton_mem _

theorem chartFinEdge_iff (a b : Fin U.card) :
    (chartFinComplex K U).IsEdge a b ↔ K.IsEdge (chartFinEmbedding U a) (chartFinEmbedding U b) := by
  rw [isEdge_iff,isEdge_iff]
  constructor
  · rintro ⟨s,hs,ha,hb⟩
    exact ⟨s.image _,hs,mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩
  · rintro ⟨s,hs,ha,hb⟩
    let t : Finset (Fin U.card) := {a,b}
    have hne : t.Nonempty := insert_nonempty _ _
    have hsub : t.image (chartFinEmbedding U)⊆s := by
      simp [t,insert_subset_iff,ha,hb]
    exact ⟨t,(K.isRelLowerSet_faces hs).2 hsub (hne.image _),mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _)⟩

theorem chartFinTriangle_iff (a b c : Fin U.card) :
    (chartFinComplex K U).IsTriangle a b c ↔ K.IsTriangle (chartFinEmbedding U a) (chartFinEmbedding U b) (chartFinEmbedding U c) := by
  rw [isTriangle_iff,isTriangle_iff]
  constructor
  · rintro ⟨s,hs,ha,hb,hc⟩
    exact ⟨s.image _,hs,mem_image_of_mem _ ha,mem_image_of_mem _ hb,mem_image_of_mem _ hc⟩
  · rintro ⟨s,hs,ha,hb,hc⟩
    let t : Finset (Fin U.card) := {a,b,c}
    have hne : t.Nonempty := insert_nonempty _ _
    have hsub : t.image (chartFinEmbedding U)⊆s := by
      simp [t,insert_subset_iff,ha,hb,hc]
    exact ⟨t,(K.isRelLowerSet_faces hs).2 hsub (hne.image _),mem_insert_self _ _,
      mem_insert_of_mem (mem_insert_self _ _),mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩

def chartFinVertexEquiv : Fin U.card ≃ ChartV U := (U.orderIsoOfFin rfl).toEquiv

theorem chartFinVertex_val (v : Fin U.card) :
    (chartFinVertexEquiv U v).1=chartFinEmbedding U v := rfl

def chartFinEdgeMap (e : OriginalEdge (chartFinComplex K U)) :
    (originalTriComplex K).ChartE U := by
  let x := chartFinVertexEquiv U e.val.1
  let y := chartFinVertexEquiv U e.val.2
  refine ⟨⟨(x.1,y.1),?_,?_⟩,?_⟩
  · exact (chartFinEmbedding U).strictMono e.property.1
  · exact (chartFinEdge_iff K U _ _).mp e.property.2
  · intro b
    cases b
    · exact x.2
    · exact y.2

def chartFinEdgeInv (e : (originalTriComplex K).ChartE U) :
    OriginalEdge (chartFinComplex K U) := by
  let x : ChartV U := ⟨e.val.val.1,e.property false⟩
  let y : ChartV U := ⟨e.val.val.2,e.property true⟩
  let a := (chartFinVertexEquiv U).symm x
  let b := (chartFinVertexEquiv U).symm y
  have ha : chartFinEmbedding U a=x.val := congrArg Subtype.val ((chartFinVertexEquiv U).apply_symm_apply x)
  have hb : chartFinEmbedding U b=y.val := congrArg Subtype.val ((chartFinVertexEquiv U).apply_symm_apply y)
  refine ⟨(a,b),?_,(chartFinEdge_iff K U a b).mpr ?_⟩
  · apply (chartFinEmbedding U).lt_iff_lt.mp
    rw [ha,hb]; exact e.val.property.1
  · rw [ha,hb]; exact e.val.property.2

def chartFinEdgeEquiv :
    OriginalEdge (chartFinComplex K U) ≃ (originalTriComplex K).ChartE U where
  toFun := chartFinEdgeMap K U
  invFun := chartFinEdgeInv K U
  left_inv e := by
    apply Subtype.ext
    apply Prod.ext <;> exact (chartFinVertexEquiv U).symm_apply_apply _
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> exact congrArg Subtype.val ((chartFinVertexEquiv U).apply_symm_apply _)

def chartFinFaceMap (f : OriginalTriangle (chartFinComplex K U)) :
    (originalTriComplex K).ChartF U := by
  let x := chartFinVertexEquiv U f.val.1
  let y := chartFinVertexEquiv U f.val.2.1
  let z := chartFinVertexEquiv U f.val.2.2
  refine ⟨⟨(x.1,y.1,z.1),(chartFinEmbedding U).strictMono f.property.1,
      (chartFinEmbedding U).strictMono f.property.2.1,
      (chartFinTriangle_iff K U _ _ _).mp f.property.2.2⟩,?_⟩
  intro i b
  fin_cases i <;> cases b
  all_goals first | exact x.2 | exact y.2 | exact z.2

def chartFinFaceInv (f : (originalTriComplex K).ChartF U) :
    OriginalTriangle (chartFinComplex K U) := by
  let x : ChartV U := ⟨f.val.val.1,f.property 0 false⟩
  let y : ChartV U := ⟨f.val.val.2.1,f.property 0 true⟩
  let z : ChartV U := ⟨f.val.val.2.2,f.property 1 true⟩
  let a := (chartFinVertexEquiv U).symm x
  let b := (chartFinVertexEquiv U).symm y
  let c := (chartFinVertexEquiv U).symm z
  have ha : chartFinEmbedding U a=x.val := congrArg Subtype.val ((chartFinVertexEquiv U).apply_symm_apply x)
  have hb : chartFinEmbedding U b=y.val := congrArg Subtype.val ((chartFinVertexEquiv U).apply_symm_apply y)
  have hc : chartFinEmbedding U c=z.val := congrArg Subtype.val ((chartFinVertexEquiv U).apply_symm_apply z)
  refine ⟨(a,b,c),?_,?_,(chartFinTriangle_iff K U a b c).mpr ?_⟩
  · apply (chartFinEmbedding U).lt_iff_lt.mp
    rw [ha,hb]; exact f.val.property.1
  · apply (chartFinEmbedding U).lt_iff_lt.mp
    rw [hb,hc]; exact f.val.property.2.1
  · rw [ha,hb,hc]; exact f.val.property.2.2

def chartFinFaceEquiv :
    OriginalTriangle (chartFinComplex K U) ≃ (originalTriComplex K).ChartF U where
  toFun := chartFinFaceMap K U
  invFun := chartFinFaceInv K U
  left_inv f := by
    apply Subtype.ext
    apply Prod.ext
    · exact (chartFinVertexEquiv U).symm_apply_apply _
    · apply Prod.ext <;> exact (chartFinVertexEquiv U).symm_apply_apply _
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((chartFinVertexEquiv U).apply_symm_apply _)
    · apply Prod.ext <;> exact congrArg Subtype.val ((chartFinVertexEquiv U).apply_symm_apply _)

def chartFinRelabel : (originalTriComplex (chartFinComplex K U)).CellRelabel ((originalTriComplex K).vertexChart U) where
  vertex := chartFinVertexEquiv U
  edge := chartFinEdgeEquiv K U
  face := chartFinFaceEquiv K U
  endpoints e b := by cases b <;> rfl
  boundaries f i := by fin_cases i <;> rfl

#print axioms chartFinRelabel
end
end RandomThresholds

namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (cls : Fin n→Fin n)
variable (U : Finset (Fin n))
variable {V : Type} [LinearOrder V] [Fintype V]
variable {S : PC V} {r : Finset V} {T : BlockTree V} {b : IrredBlock V}
variable {M : Finset (Finset V)} (lab0 : V→Fin n) (lab : V→Fin U.card)

theorem clean_actual_fin_chart_cap
    (h : Represents S r T) (hleaf : LeafIn b T)
    (hclean : ∀ f∈b.sphere,f.card=3→f∉M)
    (hOrig : ∀ f∈S,f.card=3→f∉M→f.image lab0∈G.cliqueComplex)
    (hcoherent : ∀ v∈b.root,(chartFinEmbedding U) (lab v)=cls (lab0 v)) :
    b.root.image lab∈chartFinComplex (actualFlagQuotient G.cliqueComplex cls) U := by
  change (b.root.image lab).image (chartFinEmbedding U)∈actualFlagQuotient G.cliqueComplex cls
  rw [image_image]
  have he : b.root.image ((chartFinEmbedding U) ∘ lab)=b.root.image (fun v=>cls (lab0 v)) :=
    image_congr hcoherent
  rw [he]
  exact clean_actual_quotient_cap G cls lab0 h hleaf hclean hOrig

#print axioms clean_actual_fin_chart_cap
end
end RandomThresholds.PlanarEnumeration
