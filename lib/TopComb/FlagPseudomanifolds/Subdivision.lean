module

public import TopComb.FlagPseudomanifolds.Cycles

/-! # A subdivision of the cross-polytope graph

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {n d : ℕ} {T S : Finset ι}

/-- Two sets of `d` branch vertices indexed by `T`, with opposite pairs
`i, u i`. Edges within `T` and across the two sets are direct. For the
edges among the `u i`, `B i j` contains the internal vertices of the path. -/
def HasCrossSubdivision (K : PreAbstractSimplicialComplex ι) (d : ℕ) :=
  ∃ (T : Finset ι) (u : ι → ι) (B : ι → ι → Set ι), #T = d ∧
    Set.InjOn u (T : Set ι) ∧ Disjoint T (T.image u) ∧
    (∀ i ∈ T, {i} ∈ K ∧ {u i} ∈ K) ∧
    (∀ i j k l, ({i,j} : Finset ι) ≠ {k,l} → Disjoint (B i j) (B k l)) ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      K.oneSkeleton.Adj i j ∧ K.oneSkeleton.Adj (u i) j ∧
      Disjoint (B i j) (↑(T ∪ T.image u) : Set ι) ∧
      ∃ p : K.oneSkeleton.Walk (u i) (u j), p.IsPath ∧
        ∀ x ∈ p.support, x = u i ∨ x = u j ∨ x ∈ B i j

omit [Fintype ι] in
private theorem extend_pair (hf : K.IsFlag) {v x : ι} (hv : insert v S ∈ K)
    (hx : insert x S ∈ K) (he : {x,v} ∈ K) : insert x (insert v S) ∈ K := by
  refine insert_flag hf hv (vertex_of_mem hx (mem_insert_self _ _)) ?_
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact he
  exact pair_mem hx (mem_insert_self _ _) (mem_insert_of_mem hy)

private theorem avoid (h : ClosedFlag K d) {i j x a : ι} (hi : insert i S ∈ K)
    (he : more K (insert i S) = {j,a}) (hx : x ∈ more K S)
    (hxi : x ≠ i) (hxj : x ≠ j) (hxa : x ≠ a) : {x,i} ∉ K := by
  intro hadj
  have h' : x ∈ more K (insert i S) := mem_more.mpr
    ⟨by simp [hxi,(mem_more.mp hx).1],extend_pair h.flag hi (mem_more.mp hx).2 hadj⟩
  simp [he,hxj,hxa] at h'

/-- Theorem 1.2. The internal nodes of a path between two opposite
vertices miss exactly the two corresponding vertices of the first facet. -/
theorem subdivision (h : ClosedFlag K d) : HasCrossSubdivision K d := by
  obtain ⟨T,ht,_,hc⟩ := h.pure ∅ (.inl rfl)
  obtain ⟨u,hu⟩ := opposites h ht hc
  let bad (x : ι) := T.filter fun v => {x,v} ∉ K
  let B (i j : ι) := {x | x ∉ T ∪ T.image u ∧ bad x = {i,j}}
  refine ⟨T,u,B,hc,hu.inj,?_,?_,?_,?_⟩
  · refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    exact hu.outside i hi hx
  · exact fun i hi => ⟨vertex_of_mem ht hi,
      vertex_of_mem (hu.across _ hi) (mem_insert_self _ _)⟩
  · exact fun _ _ _ _ he => Set.disjoint_left.mpr fun _ h₁ h₂ =>
      he (h₁.2.symm.trans h₂.2)
  intro i hi j hj hij
  refine ⟨oneSkeleton_adj.mpr ⟨hij,pair_mem ht hi hj⟩,
    oneSkeleton_adj.mpr ⟨fun e => hu.outside _ hi (e.symm ▸ hj),hu.mixed hi hj hij⟩,
    Set.disjoint_left.mpr fun _ hx => hx.1,?_⟩
  let S := (T.erase i).erase j
  have hS : #S + 2 = d := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩),card_erase_of_mem hi]
    have := card_le_card (insert_subset hi (singleton_subset_iff.mpr hj))
    rw [card_pair hij] at this
    omega
  have hsi : insert i S = T.erase j := by
    unfold S
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hij,hi⟩)]
  have hsj : insert j S = T.erase i := insert_erase (mem_erase.mpr ⟨hij.symm,hj⟩)
  have hti : insert i S ∈ K :=
    down ht (hsi ▸ erase_subset _ _) (insert_nonempty _ _)
  have htj : insert j S ∈ K :=
    down ht (hsj ▸ erase_subset _ _) (insert_nonempty _ _)
  have hie : more K (insert i S) = {j,u j} := hsi ▸ hu.ridge j hj
  have hje : more K (insert j S) = {i,u i} := hsj ▸ hu.ridge i hi
  obtain ⟨p,hp,hp'⟩ := link_path h hS (j := j) (i := i) (a := u i) (b := u j)
    (mem_more.mpr ⟨notMem_erase _ _,htj⟩)
    (fun e => hu.outside i hi (e.symm ▸ hi))
    (fun e => hu.outside i hi (e.symm ▸ hj)) hie hje
  refine ⟨p,hp,fun x hx => ?_⟩
  by_cases ha : x = u i
  · exact .inl ha
  by_cases hb : x = u j
  · exact .inr (.inl hb)
  obtain ⟨hxs,hxi,hxj⟩ := hp' x hx
  have hxt : x ∉ T := fun hxt => (mem_more.mp hxs).1
    (mem_erase.mpr ⟨hxj,mem_erase.mpr ⟨hxi,hxt⟩⟩)
  have hadj (v) (hv : v ∈ S) : {x,v} ∈ K :=
    pair_mem (mem_more.mp hxs).2 (mem_insert_self _ _) (mem_insert_of_mem hv)
  refine .inr (.inr ⟨?_,?_⟩)
  · intro hxu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_union.mp hxu).resolve_left hxt)
    exact hu.nonedge v hv (hadj v (mem_erase.mpr
      ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨by rintro rfl; contradiction,hv⟩⟩))
  · apply Subset.antisymm
    · intro v hv
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      by_contra hn
      simp at hn
      exact hv' (hadj v (mem_erase.mpr ⟨hn.2,mem_erase.mpr ⟨hn.1,hv⟩⟩))
    · exact insert_subset (mem_filter.mpr ⟨hi,avoid h hti hie hxs hxi hxj hb⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj,avoid h htj hje hxs hxj hxi ha⟩))

end TopComb.FlagPseudomanifolds
