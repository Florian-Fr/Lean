import RandomThresholds.PlanarEnumerationQuadrangle
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] {v x z w : V} {D : PC V}

/-- Away from the chosen diagonal, the cap adds no face. -/
theorem mem_capped_of_no_diagonal (h : Distinct4 v x z w)
    (hb : D.pseudomanifoldBoundary 2 = quadBoundary v x z w)
    {f : Finset V} (hn : ¬ ({v,x} : Finset V) ⊆ f) :
    f ∈ D ⊔ cap v x z w ↔ f ∈ D := by
  constructor
  · intro hf
    rcases mem_sup.mp hf with hf | hf
    · exact hf
    · exact pseudomanifoldBoundary_le D 2
        (hb.symm ▸ (mem_quadBoundary_iff_cap h).mpr ⟨hf,hn⟩)
  · exact fun hf => mem_sup.mpr (Or.inl hf)

theorem missing_capped_of_no_diagonal (h : Distinct4 v x z w)
    (hb : D.pseudomanifoldBoundary 2 = quadBoundary v x z w)
    {f : Finset V} (hn : ¬ ({v,x} : Finset V) ⊆ f) :
    MissingTriangle (D ⊔ cap v x z w) f ↔ MissingTriangle D f := by
  unfold MissingTriangle
  rw [mem_capped_of_no_diagonal h hb hn]
  have he : simplexBoundary f ≤ D ⊔ cap v x z w ↔ simplexBoundary f ≤ D := by
    constructor
    · intro H s hs
      have hsub := (mem_simplexBoundary.mp hs).2.subset
      exact (mem_capped_of_no_diagonal h hb (fun hh => hn (hh.trans hsub))).mp (H hs)
    · exact fun H s hs => mem_sup.mpr (Or.inl (H hs))
  rw [he]

theorem missing_disk_no_diagonal (h : Distinct4 v x z w)
    (hd : ({v,x} : Finset V) ∉ D) {f : Finset V}
    (hf : MissingTriangle D f) : ¬ ({v,x} : Finset V) ⊆ f := by
  intro hs
  have hss := Finset.ssubset_iff_subset_ne.mpr ⟨hs,by
    intro he; have := congrArg Finset.card he; rw [edge_card h,hf.1] at this; omega⟩
  exact hd (hf.2.1 (mem_simplexBoundary.mpr ⟨by simp,hss⟩))

theorem triangle_boundary_le_of_edges {a b c : V} {K : PC V}
    (hab : ({a,b} : Finset V) ∈ K) (hac : ({a,c} : Finset V) ∈ K)
    (hbc : ({b,c} : Finset V) ∈ K) : simplexBoundary ({a,b,c} : Finset V) ≤ K := by
  intro f hf
  obtain ⟨hne,hss⟩ := mem_simplexBoundary.mp hf
  have hh : a ∉ f ∨ b ∉ f ∨ c ∉ f := by
    by_contra! hh
    exact hss.ne (Subset.antisymm hss.subset
      (insert_subset hh.1 (insert_subset hh.2.1 (singleton_subset_iff.mpr hh.2.2))))
  rcases hh with hh | hh | hh
  · apply (K.isRelLowerSet_faces hbc).2 _ hne
    intro u hu
    have hm := hss.subset hu
    simp only [mem_insert,mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl <;> aesop
  · apply (K.isRelLowerSet_faces hac).2 _ hne
    intro u hu
    have hm := hss.subset hu
    simp only [mem_insert,mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl <;> aesop
  · apply (K.isRelLowerSet_faces hab).2 _ hne
    intro u hu
    have hm := hss.subset hu
    simp only [mem_insert,mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl <;> aesop

theorem extra_neighbor_missing (h : Distinct4 v x z w)
    (hd : ({v,x} : Finset V) ∉ D)
    {u : V} (huv : u ≠ v) (hux : u ≠ x) (huz : u ≠ z) (huw : u ≠ w)
    (hvu : ({v,u} : Finset V) ∈ D) (hxu : ({x,u} : Finset V) ∈ D) :
    MissingTriangle (D ⊔ cap v x z w) {v,x,u} := by
  refine ⟨by simp [h.vx,huv.symm,hux.symm],?_,?_⟩
  · apply triangle_boundary_le_of_edges
    · exact mem_sup.mpr (Or.inr (mem_cap_iff.mpr ⟨by simp,Or.inl (by simp [insert_subset])⟩))
    · exact mem_sup.mpr (Or.inl hvu)
    · exact mem_sup.mpr (Or.inl hxu)
  · intro hm
    rcases mem_sup.mp hm with hm | hm
    · exact hd ((D.isRelLowerSet_faces hm).2 (by simp [insert_subset]) (by simp))
    · have hsub := (mem_cap_iff.mp hm).2
      have hu : u ∈ ({v,x,u} : Finset V) := by simp
      rcases hsub with hh | hh
      · have := hh hu
        simp [huv,hux,huz] at this
      · have := hh hu
        simp [huv,hux,huw] at this

theorem diagonally_rooted_irred_forward (h : Distinct4 v x z w)
    (hb : D.pseudomanifoldBoundary 2 = quadBoundary v x z w)
    (hd : ({v,x} : Finset V) ∉ D)
    (hi : ∀ f, ¬ MissingTriangle (D ⊔ cap v x z w) f) :
    (∀ f, ¬ MissingTriangle D f) ∧
    (∀ u : V, u ≠ v → u ≠ x → ({v,u} : Finset V) ∈ D →
      ({x,u} : Finset V) ∈ D → u = z ∨ u = w) := by
  refine ⟨fun f hf => hi f ((missing_capped_of_no_diagonal h hb (missing_disk_no_diagonal h hd hf)).mpr hf),?_⟩
  intro u huv hux hvu hxu
  by_contra! hn
  exact hi _ (extra_neighbor_missing h hd huv hux hn.1 hn.2 hvu hxu)

theorem diagonally_rooted_irred_backward (h : Distinct4 v x z w)
    (hb : D.pseudomanifoldBoundary 2 = quadBoundary v x z w)
    (hI : ∀ f, ¬ MissingTriangle D f)
    (hN : ∀ u : V, u ≠ v → u ≠ x → ({v,u} : Finset V) ∈ D →
      ({x,u} : Finset V) ∈ D → u = z ∨ u = w) :
    ∀ f, ¬ MissingTriangle (D ⊔ cap v x z w) f := by
  intro f hf
  by_cases hs : ({v,x} : Finset V) ⊆ f
  · have hdiff : (f \ {v,x}).card = 1 := by rw [card_sdiff_of_subset hs,hf.1,edge_card h]
    obtain ⟨u,hu⟩ := card_eq_one.mp hdiff
    have he : f = {v,x,u} := by
      have he' := sdiff_union_of_subset hs
      rw [hu] at he'
      ext a
      rw [← he']
      simp [or_comm]
    have hum : u ∈ f \ {v,x} := by rw [hu]; simp
    have hun := (mem_sdiff.mp hum).2
    have huv : u ≠ v := fun h => hun (by simp [h])
    have hux : u ≠ x := fun h => hun (by simp [h])
    have hvu : ({v,u} : Finset V) ∈ D := by
      apply (mem_capped_of_no_diagonal h hb ?_).mp
      · apply hf.2.1
        apply mem_simplexBoundary.mpr
        refine ⟨by simp,Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩⟩
        · rw [he]; simp [insert_subset]
        · intro he'; have := congrArg Finset.card he'; rw [card_pair huv.symm,hf.1] at this; omega
      · intro hh
        have hx := hh (show x ∈ ({v,x} : Finset V) by simp)
        simp [h.vx.symm,hux.symm] at hx
    have hxu : ({x,u} : Finset V) ∈ D := by
      apply (mem_capped_of_no_diagonal h hb ?_).mp
      · apply hf.2.1
        apply mem_simplexBoundary.mpr
        refine ⟨by simp,Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩⟩
        · rw [he]; simp
        · intro he'; have := congrArg Finset.card he'; rw [card_pair hux.symm,hf.1] at this; omega
      · intro hh
        have hv := hh (show v ∈ ({v,x} : Finset V) by simp)
        simp [h.vx,huv.symm] at hv
    rcases hN u huv hux hvu hxu with hz | hw
    · exact hf.2.2 (mem_sup.mpr (Or.inr (mem_cap_iff.mpr
        ⟨by rw [he]; simp,Or.inl (by rw [he,hz])⟩)))
    · exact hf.2.2 (mem_sup.mpr (Or.inr (mem_cap_iff.mpr
        ⟨by rw [he]; simp,Or.inr (by rw [he,hw])⟩)))
  · exact hI f ((missing_capped_of_no_diagonal h hb hs).mp hf)

#print axioms diagonally_rooted_irred_forward
#print axioms diagonally_rooted_irred_backward
end RandomThresholds.PlanarEnumeration
