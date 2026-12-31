import RandomThresholds.LowerThresholdAssembly
import TopComb.Simplicial.EdgePathCocycle
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open AbstractSimplicialComplex TriComplex TopComb

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (cls : Fin n → Fin n)

/-- Actual simplex-image quotient. A two-face is present only if an original
face projects onto it. This is NOT the clique complex of the quotient graph.
Unused class-representative labels are isolated vertices. -/
def actualFlagQuotient : AbstractSimplicialComplex (Fin n) where
  faces := {t | t.Nonempty ∧ (t.card=1 ∨ ∃ σ ∈ K, σ.image cls=t)}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1,?_⟩
    intro t hts htne
    refine ⟨htne,?_⟩
    rcases hs.2 with h | ⟨σ,hσ,hsi⟩
    · left
      have := Finset.card_le_card hts
      have := htne.card_pos
      omega
    · right
      let τ := σ.filter fun a => cls a ∈ t
      have hτne : τ.Nonempty := by
        obtain ⟨v,hv⟩ := htne
        have hv' := hts hv
        rw [← hsi] at hv'
        obtain ⟨a,ha,hav⟩ := mem_image.mp hv'
        exact ⟨a,mem_filter.mpr ⟨ha,hav ▸ hv⟩⟩
      have hτ : τ ∈ K := (K.isRelLowerSet_faces hσ).2 (filter_subset _ _) hτne
      refine ⟨τ,hτ,?_⟩
      ext v
      constructor
      · intro hv
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp ha).2
      · intro hv
        have hv' := hts hv
        rw [← hsi] at hv'
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hv'
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hv⟩,rfl⟩
  singleton_mem v := ⟨singleton_nonempty v,Or.inl (card_singleton v)⟩

theorem actualFlagQuotient_map : IsSimplicialVertexMap K (actualFlagQuotient K cls) cls := by
  intro σ hσ
  refine ⟨σ.image cls,⟨?_,Or.inr ⟨σ,hσ,rfl⟩⟩,?_⟩
  · exact (K.isRelLowerSet_faces hσ).1.image cls
  · intro a ha
    exact mem_image.mpr ⟨a,ha,rfl⟩

/-- Every actual nondegenerate edge in the simplicial quotient has an actual
original edge representative, not merely a spurious projected clique. -/
theorem actualFlagQuotient_edge_lift {a b : Fin n}
    (hab : a≠b) (he : (actualFlagQuotient K cls).IsEdge a b) :
    ∃ u v, K.IsEdge u v ∧ cls u=a ∧ cls v=b := by
  obtain ⟨t,ht,ha,hb⟩ := (actualFlagQuotient K cls).isEdge_iff.mp he
  change t.Nonempty ∧ (t.card=1 ∨ ∃ σ ∈ K, σ.image cls=t) at ht
  rcases ht.2 with h | ⟨σ,hσ,rfl⟩
  · obtain ⟨w,rfl⟩ := card_eq_one.mp h
    exact False.elim (hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm))
  · obtain ⟨u,hu,hu'⟩ := mem_image.mp ha
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hb
    exact ⟨u,v,K.isEdge_iff.mpr ⟨σ,hσ,hu,hv⟩,hu',hv'⟩

/-- Every actual distinct-vertex triangular cell in the simplicial quotient
has a genuine original triangle representative. -/
theorem actualFlagQuotient_triangle_lift {a b c : Fin n}
    (hab : a≠b) (ht : (actualFlagQuotient K cls).IsTriangle a b c) :
    ∃ u v w, K.IsTriangle u v w ∧ cls u=a ∧ cls v=b ∧ cls w=c := by
  obtain ⟨t,ht,ha,hb,hc⟩ := (actualFlagQuotient K cls).isTriangle_iff.mp ht
  change t.Nonempty ∧ (t.card=1 ∨ ∃ σ ∈ K, σ.image cls=t) at ht
  rcases ht.2 with h | ⟨σ,hσ,rfl⟩
  · obtain ⟨w,rfl⟩ := card_eq_one.mp h
    exact False.elim (hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm))
  · obtain ⟨u,hu,hu'⟩ := mem_image.mp ha
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hb
    obtain ⟨w,hw,hw'⟩ := mem_image.mp hc
    exact ⟨u,v,w,K.isTriangle_iff.mpr ⟨σ,hσ,hu,hv,hw⟩,hu',hv',hw'⟩

def squareEdgePath (v : Fin 4 → Fin n)
    (he : ∀ i : Fin 4,K.IsEdge (v i) (v ⟨(i.1+1)%4,by omega⟩)) : K.EdgePath (v 0) (v 0) :=
  .cons (he 0) (.cons (he 1) (.cons (he 2) (.cons (he 3) .nil)))

theorem squareEdgePath_wordClass (v : Fin 4 → Fin n) (hv : Function.Injective v)
    (he : ∀ i : Fin 4,K.IsEdge (v i) (v ⟨(i.1+1)%4,by omega⟩)) :
    originalPathClass K (squareEdgePath K v he) =
      WordClass.mk (originalSquareCycle K v hv he).walk := by
  have h01 : v 0 ≠ v 1 := fun h => (by decide : (0:Fin 4) ≠ 1) (hv h)
  have h12 : v 1 ≠ v 2 := fun h => (by decide : (1:Fin 4) ≠ 2) (hv h)
  have h23 : v 2 ≠ v 3 := fun h => (by decide : (2:Fin 4) ≠ 3) (hv h)
  have h30 : v 3 ≠ v 0 := fun h => (by decide : (3:Fin 4) ≠ 0) (hv h)
  simp only [squareEdgePath,originalPathClass,WordClass.comp_id]
  rw [originalStep_distinct K h01,originalStep_distinct K h12,
    originalStep_distinct K h23,originalStep_distinct K h30]
  simp only [WordClass.comp_mk]
  rfl

/-- An actual square, given as its genuine cyclic vertices and edges. -/
structure FlagSquareData where
  vertices : Fin 4 → Fin n
  injective : Function.Injective vertices
  edges : ∀ i : Fin 4,K.IsEdge (vertices i) (vertices ⟨(i.1+1)%4,by omega⟩)

def FlagSquareData.project (S : FlagSquareData K)
    (hc : Function.Injective (cls ∘ S.vertices)) :
    FlagSquareData (actualFlagQuotient K cls) :=
  ⟨cls ∘ S.vertices,hc,fun i => (actualFlagQuotient_map K cls).isEdge (S.edges i)⟩

def FlagSquareData.cycle (S : FlagSquareData K) :
    (originalTriComplex K).ActualCycle 4 := originalSquareCycle K S.vertices S.injective S.edges

theorem flag_square_project_nontrivial (S : FlagSquareData K)
    (hc : Function.Injective (cls ∘ S.vertices))
    (hn : WordClass.mk ((S.project K cls hc).cycle _).walk ≠
      WordClass.id ((S.project K cls hc).cycle _).base) :
    Nontrivial (FundamentalGroup K.Realization (AbstractSimplicialComplex.vertex K (S.vertices 0))) := by
  let L := actualFlagQuotient K cls
  let SP := S.project K cls hc
  let f := actualFlagQuotient_map K cls
  let p := squareEdgePath K S.vertices S.edges
  let e := K.edgePathGroupMulEquivFundamentalGroup (S.vertices 0)
  refine ⟨⟨e (EdgePathClass.mk p),e (EdgePathClass.id (S.vertices 0)),?_⟩⟩
  intro h
  have H := congrArg (f.edgePathClass) (e.injective h)
  rw [f.edgePathClass_mk] at H
  have hId : f.edgePathClass (EdgePathClass.id (S.vertices 0)) = EdgePathClass.id (cls (S.vertices 0)) := rfl
  rw [hId] at H
  have H' := congrArg (actualToWordClass L) H
  change originalPathClass L (f.edgePath p) = WordClass.id (cls (S.vertices 0)) at H'
  change originalPathClass L (squareEdgePath L SP.vertices SP.edges) = WordClass.id (SP.vertices 0) at H'
  rw [squareEdgePath_wordClass L SP.vertices SP.injective SP.edges] at H'
  exact hn H'

end RandomThresholds
