module

public import TopComb.Elser.Blocks

/-! # Transversals of the block-cutpoint tree -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

theorem cohesive_union (ha : G.Cohesive A) (hb : G.Cohesive W) (hx : x ∈ A)
    (hw : x ∈ W) (hn : ¬ G.Cut x) (hs : A ∪ W ⊆ G.v) : G.Cohesive (A ∪ W) := by
  intro z hz u hu v hv
  by_cases he : x = z
  · subst z
    have hc : (G.drop x).Conn := by
      by_contra h
      exact hn ⟨hz,h⟩
    exact hc u (erase_subset_erase _ hs hu) v (erase_subset_erase _ hs hv)
  have h (y) (hy : y ∈ (A ∪ W).erase z) : (G.drop z).Link (G.drop z).e x y := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    rcases mem_union.mp hy with h|h
    · exact ha z hz _ (mem_erase.mpr ⟨he,hx⟩) _ (mem_erase.mpr ⟨hne,h⟩)
    exact hb z hz _ (mem_erase.mpr ⟨he,hw⟩) _ (mem_erase.mpr ⟨hne,h⟩)
  exact (h u hu).symm.trans (h v hv)

theorem pair_cohesive (hy : y ∈ G.nb x) : G.Cohesive {x,y} := by
  intro z _ u hu v hv
  have h (a b) (ha : b ∈ G.nb a) (ha' : a ≠ z) (hb' : b ≠ z) :
      (G.drop z).Link (G.drop z).e a b := by
    obtain ⟨_,e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := mem_filter.mp (nb_drop.mpr ⟨ha,ha',hb'⟩)
    · exact link_edge _ he
    exact (link_edge _ he).symm
  simp only [mem_erase,mem_insert,mem_singleton] at hu hv
  rcases hu with ⟨hu,rfl|rfl⟩ <;> rcases hv with ⟨hv,rfl|rfl⟩
  · exact link_refl _ _ _
  · exact h _ _ hy hu hv
  · exact h _ _ (nb_symm hy) hu hv
  exact link_refl _ _ _

/-- Non-cut vertices of the block. -/
def Graph.core (G : Graph V E) (A : Finset V) := A.filter fun x => ¬ G.Cut x

theorem leaf_side (ha : A ∈ G.leaves) : ∃ x, G.Side x (G.core A) := by
  obtain ⟨_,hb,x,⟨hx,hc⟩,hu⟩ := mem_filter.mp ha
  have he : G.core A = A.erase x := by
    ext y
    simp only [Graph.core,mem_filter,mem_erase]
    exact ⟨fun h => ⟨by rintro rfl; exact h.2 hc,h.1⟩,
      fun h => ⟨h.2,fun c => h.1 (hu y ⟨h.2,c⟩)⟩⟩
  refine ⟨x,⟨hc.1,?_,he.symm ▸ erase_subset_erase x hb.1,?_⟩⟩
  · rw [he,← card_pos,card_erase_of_mem hx]
    have := hb.2.1
    omega
  · intro u h v hv hne
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    have hs := union_subset hb.1
      (insert_subset (hb.1 hm) (singleton_subset_iff.mpr (nb_mem hv)))
    have h' := cohesive_union hb.2.2.1 (pair_cohesive hv) hm (mem_insert_self ..) hn hs
    rw [he]
    exact mem_erase.mpr ⟨hne,hb.2.2.2 _ hs h' subset_union_left (by simp)⟩

theorem distinct_cores (ha : A ∈ G.leaves) (hb : W ∈ G.leaves)
    (hx : x ∈ G.core A) (hw : x ∈ G.core W) : A = W := by
  have a := (mem_filter.mp ha).2.1
  have b := (mem_filter.mp hb).2.1
  have hs := union_subset a.1 b.1
  have h := cohesive_union a.2.2.1 b.2.2.1 (mem_filter.mp hx).1 (mem_filter.mp hw).1
    (mem_filter.mp hx).2 hs
  exact Subset.antisymm (subset_union_left.trans (b.2.2.2 _ hs h subset_union_right))
    (subset_union_right.trans (a.2.2.2 _ hs h subset_union_left))

theorem leaves_le (h : G.Hits U) : #G.leaves ≤ #U := by
  have hh (a : G.leaves) : ∃ x ∈ U, x ∈ G.core a := by
    obtain ⟨_,hs⟩ := leaf_side a.property
    exact h hs
  choose f hf using hh
  have hi : Function.Injective f := fun a b he =>
    Subtype.ext (distinct_cores a.property b.property (hf a).2 (he.symm ▸ (hf b).2))
  have hs : univ.image f ⊆ U := image_subset_iff.mpr fun a _ => (hf a).1
  simpa [card_image_of_injective _ hi] using card_le_card hs

theorem exists_marks (hg : G.Conn) (hc : ∃ z, G.Cut z) :
    ∃ U ⊆ G.v, #U = #G.leaves ∧ G.Hits U := by
  have hh (a : G.leaves) : (G.core a).Nonempty := by
    obtain ⟨_,hs⟩ := leaf_side a.property
    exact hs.ne
  choose f hf using hh
  have hi : Function.Injective f := fun a b he =>
    Subtype.ext (distinct_cores a.property b.property (hf a) (he.symm ▸ hf b))
  refine ⟨univ.image f,image_subset_iff.mpr ?_,by simp [card_image_of_injective _ hi],?_⟩
  · exact fun a _ => (mem_filter.mp a.property).2.1.1 (mem_filter.mp (hf a)).1
  intro x A ha
  obtain ⟨y,B,hb,hs,hm⟩ := side_min ha
  obtain ⟨_,hy,hl⟩ := side_min_leaf hb hg hc hm
  let a : G.leaves := ⟨_,hl⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (hf a)
  exact ⟨_,mem_image_of_mem f (mem_univ a),hs ((mem_insert.mp h₁).resolve_left
    (by intro h; exact h₂ (h.symm ▸ hy)))⟩

end TopComb.Elser
