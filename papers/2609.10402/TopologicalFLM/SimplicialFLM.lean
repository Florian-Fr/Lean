module

public import TopologicalFLM.FacetAction
public import TopologicalFLM.Carrier

/-! Theorem 2 for finite simplicial complexes with a free simplicial involution.
The closed facet simplices play the role of the facets of the CW statement, and
the vertices of the complex play the role of its vertices. -/

@[expose] public section
noncomputable section
open Set Topology
namespace TopologicalFLM.Simplicial
open TopComb

variable {V : Type} {K : AbstractSimplicialComplex V}

/-- The facets of a simplicial complex: its inclusion-maximal faces. -/
abbrev Facet (K : AbstractSimplicialComplex V) := {a : Finset V // a ∈ K ∧ ∀ b ∈ K, a ⊆ b → b = a}

noncomputable instance [Finite V] : Fintype (Facet K) := Fintype.ofFinite _

theorem exists_facet [Finite V] {a : Finset V} (ha : a ∈ K) : ∃ i : Facet K, a ⊆ i.val := by
  obtain ⟨b,hb⟩ := (Set.toFinite {b : Finset V | b ∈ K ∧ a ⊆ b}).exists_maximal ⟨a,ha,subset_rfl⟩
  exact ⟨⟨b,hb.1.1,fun c hc hbc => le_antisymm (hb.2 ⟨hc,hb.1.2.trans hbc⟩ hbc) hbc⟩,hb.1.2⟩

open Algorithms

variable [DecidableEq V] (t : Involution K)

theorem image_image (a : Finset V) : (a.image t.s).image t.s = a := by
  rw [Finset.image_image,t.ss.comp_self,Finset.image_id]

theorem mem_image_iff (a : Finset V) (v : V) : v ∈ a.image t.s ↔ t.s v ∈ a := by
  constructor
  · rintro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    rwa [t.ss w]
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,t.ss v⟩

/-- The involution permutes the facets. -/
def facetMap (i : Facet K) : Facet K :=
  ⟨i.val.image t.s,t.simplicial _ i.property.1,fun c hc hic => by
    have h := i.property.2 _ (t.simplicial c hc) (by
      rw [← image_image t i.val]
      exact Finset.image_subset_image hic)
    rw [← h,image_image]⟩

theorem facetMap_involutive : Function.Involutive (facetMap t) :=
  fun i => Subtype.ext (image_image t i.val)

theorem map_val (x : K.Realization) (v : V) : (t.map x).val v = x.val (t.s v) :=
  congrFun (t.coord x) v

theorem map_involutive : Function.Involutive t.map := fun x =>
  Subtype.ext (Finsupp.ext fun v => by rw [map_val,map_val,t.ss v])

/-- Theorem 2, in particular for a finite simplicial complex with a free simplicial
involution: the vertex count is the number of vertices and the facet count is the
number of maximal faces. Freeness on the realization is the condition `noPair`. -/
theorem simplicialFLM [Fintype V] [Nonempty V] :
    IndexLE t.map ⌊4 * Real.log (Fintype.card V) * Real.log (Fintype.card (Facet K))⌋₊ := by
  classical
  let r := (facetMap_involutive t).toPerm _
  let k (i : Facet K) (v : V) : ℝ := if v ∈ i.val then 1 else 0
  have hk (i : Facet K) (v : V) : k (r i) v = k i (t.s v) := by
    simp only [k,r,Function.Involutive.coe_toPerm,facetMap,mem_image_iff]
  let A : PairedMatrix (Facet K) V :=
    { B := fun i j => k i j - k i (t.s j)
      r := r
      s := t.s
      rr := facetMap_involutive t
      ss := t.ss
      neg_row := by intro i j; rw [hk,hk,t.ss j,neg_sub]
      neg_col := by intro i j; rw [t.ss j,neg_sub]
      bound := by intro i j; dsimp [k]; split_ifs <;> norm_num }
  let F (i : Facet K) : Set K.Realization := {x | ∀ v, v ∉ i.val → x.val v = 0}
  have hc (i : Facet K) : IsClosed (F i) := by
    have he : F i = ⋂ v, {x : K.Realization | v ∉ i.val → x.val v = 0} := by ext; simp [F]
    rw [he]
    refine isClosed_iInter fun v => ?_
    by_cases h : v ∈ i.val
    · simp [h]
    · simpa [h] using isClosed_eq ((continuous_apply v).comp K.continuous_realization_coe)
        continuous_const
  have hcover (x : K.Realization) : ∃ i, x ∈ F i := by
    obtain ⟨i,hi⟩ := exists_facet (K.support_mem x)
    exact ⟨i,fun v hv => Finsupp.notMem_support_iff.mp (fun h => hv (hi h))⟩
  have hperm (i : Facet K) (x : K.Realization) (hx : x ∈ F i) : t.map x ∈ F (A.r i) := by
    intro v hv
    rw [map_val]
    exact hx _ (fun h => hv ((mem_image_iff t _ _).mpr h))
  have hv (x : K.Realization) : ∃ j, ∀ i, x ∈ F i → A.B i j = 1 := by
    obtain ⟨j,hj⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)
    refine ⟨j,fun i hx => ?_⟩
    have hji : j ∈ i.val := by
      by_contra h
      exact Finsupp.mem_support_iff.mp hj (hx j h)
    have hs : t.s j ∉ i.val := t.noPair _ i.property.1 j hji
    simp [A,k,hji,hs]
  obtain ⟨u,hu⟩ := exists_carrier A t.map (map_involutive t) F hc hcover hperm hv
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨i,hi⟩ := exists_facet (K.singleton_mem v)
  have hvi : v ∈ i.val := hi (Finset.mem_singleton_self v)
  have hr : Nontrivial (Facet K) := ⟨⟨r i,i,fun h => by
    have hs : t.s v ∈ (r i).val := (mem_image_iff t _ _).mpr (by rwa [t.ss v])
    rw [h] at hs
    exact t.noPair _ i.property.1 v hvi hs⟩⟩
  have hs : Nontrivial V := ⟨⟨t.s v,v,fun h =>
    t.noPair _ (K.singleton_mem v) v (Finset.mem_singleton_self v) (by simp [h])⟩⟩
  have hi' := simplexEstimate hr hs A 1 zero_lt_one le_rfl
  simpa [targetDim] using hi'.pullback u hu

end TopologicalFLM.Simplicial
