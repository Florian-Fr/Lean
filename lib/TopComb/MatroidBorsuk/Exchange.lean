module

public import TopComb.MatroidBorsuk.Polytope

/-! # Disjoint bases and small rank -/

@[expose] public section

namespace TopComb.MatroidBorsuk

open Set Matroid
open scoped Classical symmDiff

variable {α : Type*} [Fintype α] {M N : Matroid α}

omit [Fintype α] in
/-- All insertions into the same set have pairwise distance two. -/
theorem insert_distance {U : Set α} {x y : α} (hx : x ∉ U) (hy : y ∉ U) (hne : x ≠ y) :
    (insert x U ∆ insert y U).ncard = 2 := by
  have he : insert x U ∆ insert y U = ({x,y} : Set α) := by
    ext z
    simp only [Set.symmDiff_def, mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    by_cases h : z = x
    · subst z
      simp [hx,hne]
    by_cases h' : z = y
    · subst z
      simp [hy,h]
    simp [h,h']
  rw [he, ncard_pair hne]

/-- Removing a fixed element of one basis gives an independent set whose
possible extensions to a basis meet every basis. Each extension is a color.
The map `f` allows the dimension bound to be applied after taking complements. -/
theorem split_of_separated (h : Separated M) (f : Bases M → Bases N)
    (hf : ∀ X Y, distance (f X) (f Y) = distance X Y) : Split M (budget N) := by
  obtain ⟨A,B,hne,hd⟩ := h
  obtain ⟨e,he,_⟩ := Set.not_subset.mp
    (show ¬ A.val ⊆ B.val from fun hsub =>
      hne (Subtype.ext (A.property.eq_of_subset_isBase B.property hsub)))
  let U := A.val \ {e}
  let P := {x | x ∉ U ∧ M.IsBase (insert x U)}
  let g (x : P) : Bases M := ⟨insert x.val U,x.property.2⟩
  have hn : Nat.card P ≤ budget N := by
    refine size_equidistant (fun x => f (g x)) fun x y hxy => ?_
    rw [hf]
    exact insert_distance x.property.1 y.property.1 (fun heq => hxy (Subtype.ext heq))
  have hall (C : Bases M) : ∃ x : P, x.val ∈ C.val := by
    by_cases hc : e ∈ C.val
    · have hi : insert e U = A.val := by
        ext x
        by_cases h : x = e <;> simp [U,h,he]
      exact ⟨⟨e,fun h => h.2 rfl, by rw [hi]; exact A.property⟩,hc⟩
    obtain ⟨x,hx,hx'⟩ := A.property.exchange C.property ⟨he,hc⟩
    exact ⟨⟨x, fun h => hx.2 h.1, hx'⟩, hx.1⟩
  choose c hc using hall
  refine split_of_map hn c fun X Y hxy => ⟨A,B,?_⟩
  rw [distance_of_disjoint hd]
  exact distance_lt_of_meet ⟨(c X).val,hc X,by rw [hxy]; exact hc Y⟩

/-- **Theorem 1.1.** A pair of disjoint bases or a pair of disjoint cobases
suffices for the Borsuk property. -/
theorem disjoint_bases (h : Separated M ∨ Separated M✶) : HasProperty M := by
  apply number_le.mpr
  rcases h with h | h
  · exact split_of_separated h id (fun _ _ => rfl)
  apply split_of_dual
  refine split_of_separated h (complement M).symm ?_
  intro X Y
  rw [← distance_complement, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Theorem 1.2.** In rank at most two, if no pair is disjoint, all
distinct bases are equidistant. -/
theorem small_rank (h : Nontrivial (Bases M)) (hr : rank M ≤ 2) : HasProperty M := by
  by_cases hd : Separated M
  · exact disjoint_bases (.inl hd)
  have hn : Nat.card (Bases M) ≤ budget M := by
    refine size_equidistant id fun A B hne => ?_
    have hm : (A.val ∩ B.val).Nonempty :=
      not_disjoint_iff_nonempty_inter.mp fun hx => hd ⟨A,B,hne,hx⟩
    have h1 := distance_lt_of_meet hm
    have h2 := distance_pos hne
    have h3 := distance_add A B
    change distance A B = 2
    omega
  obtain ⟨A,B,hne⟩ := h.exists_pair_ne
  apply number_le.mpr
  refine split_of_map hn id fun X Y hxy => ⟨A,B,?_⟩
  change X = Y at hxy
  rw [hxy,distance_self]
  exact distance_pos hne

end TopComb.MatroidBorsuk
