module

public import TopComb.Probability.RandomGraph.PentagonPattern
public import TopComb.Simplicial.OrientedChains

@[expose] public section

/-!
# Actual oriented-chain signs of the pentagon

Orient the common prefix C by its increasing order, then adjoin cyclic vertices
in their cyclic order. Deleting the first or last entry of a cyclic triple has
the same sign, even when the cyclic order wraps. These statements concern
actual integer chains in the ordered-face model, not assumed matrix entries.
-/

noncomputable section

open Finset Finsupp TopComb.SetChain
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type*} [LinearOrder V]

/-- Evaluate the boundary of an oriented list ending in a triple on any face
not containing the entire triple. All deletions in the prefix contribute zero. -/
theorem bd_oriented_append_triple_eval (l : List V) (a b c : V) (s : Finset V)
    (hl : (l ++ [a,b,c]).Nodup)
    (hs : ¬ (a ∈ s ∧ b ∈ s ∧ c ∈ s)) :
    (bd ℤ (oriented ℤ (l ++ [a,b,c]))) s =
      (-1 : ℤ)^l.length * oriented ℤ (l++[b,c]) s +
      (-1 : ℤ)^(l.length+1) * oriented ℤ (l++[a,c]) s +
      (-1 : ℤ)^(l.length+2) * oriented ℤ (l++[a,b]) s := by
  rw [bd_oriented ℤ hl, List.length_append]
  change (Finsupp.lapply s : (Finset V →₀ ℤ) →ₗ[ℤ] ℤ)
    (∑ j ∈ range (l.length+3), (-1 : ℤ)^j • oriented ℤ ((l++[a,b,c]).eraseIdx j)) = _
  rw [map_sum,sum_range_add]
  simp only [map_smul,Finsupp.lapply_apply,smul_eq_mul]
  have hzero : ∑ j ∈ range l.length, (-1 : ℤ)^j *
      oriented ℤ ((l++[a,b,c]).eraseIdx j) s = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [List.eraseIdx_append_of_lt_length (mem_range.1 hj)]
    have hne : s ≠ ((l.eraseIdx j)++[a,b,c]).toFinset := by
      intro he
      apply hs
      rw [he]
      simp
    rw [oriented_apply_of_ne ℤ hne,mul_zero]
  rw [hzero,zero_add]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  have he (j : ℕ) : (l++[a,b,c]).eraseIdx (l.length+j) =
      l++([a,b,c].eraseIdx j) := by
    rw [List.eraseIdx_append_of_length_le (by omega),Nat.add_sub_cancel_left]
  rw [he 0,he 1,he 2]
  rfl

/-- The oriented list of a distinguished ridge, with C placed first. -/
def pentagonRidgeList (C : Finset V) (v : Fin 5 → V) (i : Fin 5) : List V :=
  C.sort (· ≤ ·) ++ [v i,v (i+1)]

/-- The oriented list of a distinguished facet, with C placed first. -/
def pentagonFacetList (C : Finset V) (v : Fin 5 → V) (i : Fin 5) : List V :=
  C.sort (· ≤ ·) ++ [v i,v (i+1),v (i+2)]

variable {C : Finset V} {v : Fin 5 → V}

theorem pentagonRidgeList_toFinset (i : Fin 5) :
    (pentagonRidgeList C v i).toFinset = pentagonRidge C v i := by
  simp [pentagonRidgeList,pentagonRidge,pentagonJoin,pentagonPair,List.toFinset_append]

theorem pentagonFacetList_toFinset (i : Fin 5) :
    (pentagonFacetList C v i).toFinset = pentagonFacet C v i := by
  simp [pentagonFacetList,pentagonFacet,pentagonJoin,pentagonTriple,List.toFinset_append]

private theorem pentagon_cyclic_distinct (i : Fin 5) :
    i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2 := by
  have h : ∀ i : Fin 5, i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2 := by decide
  exact h i

theorem pentagonRidgeList_nodup (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) (i : Fin 5) :
    (pentagonRidgeList C v i).Nodup := by
  unfold pentagonRidgeList
  rw [List.nodup_append]
  refine ⟨sort_nodup _ _,by simp [hv.ne (pentagon_cyclic_distinct i).1],?_⟩
  intro a ha b hb
  have ha' : a ∈ C := by simpa using ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl <;> exact fun h => hC _ (h ▸ ha')

theorem pentagonFacetList_nodup (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) (i : Fin 5) :
    (pentagonFacetList C v i).Nodup := by
  unfold pentagonFacetList
  rw [List.nodup_append]
  have h := pentagon_cyclic_distinct i
  refine ⟨sort_nodup _ _,by simp [hv.ne h.1,hv.ne h.2.1,hv.ne h.2.2],?_⟩
  intro a ha b hb
  have ha' : a ∈ C := by simpa using ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl <;> exact fun h => hC _ (h ▸ ha')

/-- Orientation coefficient for a distinguished ridge; it is a unit ±1. -/
def pentagonRidgeSign (C : Finset V) (v : Fin 5 → V) (i : Fin 5) : ℤ :=
  oriented ℤ (pentagonRidgeList C v i) (pentagonRidge C v i)

theorem pentagonRidgeSign_sq (hv : Function.Injective v) (hC : ∀ i, v i ∉ C) (i : Fin 5) :
    pentagonRidgeSign C v i * pentagonRidgeSign C v i = 1 := by
  unfold pentagonRidgeSign
  rw [← pentagonRidgeList_toFinset]
  rcases oriented_apply_toFinset_eq_or ℤ (pentagonRidgeList_nodup hv hC i) with h | h <;> simp [h]

private theorem pentagon_diagonal_pair_ne (i j : Fin 5) :
    pentagonPair j ≠ {i,i+2} := by
  have h : ∀ i j : Fin 5, pentagonPair j ≠ {i,i+2} := by decide
  exact h i j

private theorem pentagonTriple_not_subset_pair (i j : Fin 5) :
    ¬ pentagonTriple i ⊆ pentagonPair j := by
  intro h
  have h' := card_mono h
  rw [card_pentagonTriple,card_pentagonPair] at h'
  omega

/-- The actual boundary coefficient at ridge j, expressed in the increasing-face
basis: only its two incident designated facets contribute, with the common deletion
sign times the ridge orientation coefficient. -/
theorem pentagon_oriented_boundary_entry (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (i j : Fin 5) :
    (bd ℤ (oriented ℤ (pentagonFacetList C v i))) (pentagonRidge C v j) =
      if j=i ∨ j=i+1 then (-1 : ℤ)^C.card * pentagonRidgeSign C v j else 0 := by
  have hnot : ¬ (v i ∈ pentagonRidge C v j ∧ v (i+1) ∈ pentagonRidge C v j ∧
      v (i+2) ∈ pentagonRidge C v j) := by
    intro ⟨h0,h1,h2⟩
    apply pentagonTriple_not_subset_pair i j
    apply (pentagonJoin_subset_iff hv hC _ _).1
    intro x hx
    rcases mem_union.1 hx with hc | hx'
    · exact mem_union_left _ hc
    · obtain ⟨k,hk,rfl⟩ := mem_image.1 hx'
      simp [pentagonTriple] at hk
      rcases hk with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
  have he := bd_oriented_append_triple_eval (C.sort (· ≤ ·)) (v i) (v (i+1)) (v (i+2))
    (pentagonRidge C v j) (pentagonFacetList_nodup hv hC i) hnot
  change (bd ℤ (oriented ℤ (pentagonFacetList C v i))) (pentagonRidge C v j) = _ at he
  rw [he, length_sort]
  have hmid : oriented ℤ (C.sort (· ≤ ·) ++ [v i,v (i+2)]) (pentagonRidge C v j) = 0 := by
    apply oriented_apply_of_ne
    intro hh
    have hh' : pentagonJoin C v (pentagonPair j) = pentagonJoin C v {i,i+2} := by
      simpa [pentagonRidge,pentagonJoin,List.toFinset_append] using hh
    exact pentagon_diagonal_pair_ne i j (subset_antisymm
      ((pentagonJoin_subset_iff hv hC _ _).1 hh'.le)
      ((pentagonJoin_subset_iff hv hC _ _).1 hh'.ge))
  rw [hmid,mul_zero,add_zero,show (C.card+2) = C.card+1+1 by omega,pow_succ,pow_succ]
  have hwrap : ∀ i : Fin 5, i+1+1 = i+2 := by decide
  rw [← hwrap i]
  change (-1 : ℤ)^C.card * oriented ℤ (pentagonRidgeList C v (i+1)) (pentagonRidge C v j) +
    (-1 : ℤ)^C.card * (-1) * (-1) * oriented ℤ (pentagonRidgeList C v i) (pentagonRidge C v j) = _
  have hne : i ≠ i+1 := (pentagon_cyclic_distinct i).1
  have hz {k : Fin 5} (hk : j ≠ k) :
      oriented ℤ (pentagonRidgeList C v k) (pentagonRidge C v j) = 0 := by
    apply oriented_apply_of_ne
    rw [pentagonRidgeList_toFinset]
    exact fun h => hk (pentagonRidge_injective hv hC h)
  by_cases h : j=i
  · subst j
    rw [hz hne]
    simp [pentagonRidgeSign]
  · by_cases h' : j=i+1
    · rw [hz h]
      simp [h',pentagonRidgeSign]
    · rw [hz h,hz h']
      simp [h,h']

/-- Projection onto the oriented distinguished ridge rather than its increasing
vertex orientation. Multiplication by its ±1 orientation coefficient converts the
basis. The two nonzero entries in each column have the same sign. -/
theorem pentagon_oriented_row_projection (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (i j : Fin 5) :
    pentagonRidgeSign C v j *
      (bd ℤ (oriented ℤ (pentagonFacetList C v i))) (pentagonRidge C v j) =
      if j=i ∨ j=i+1 then (-1 : ℤ)^C.card else 0 := by
  rw [pentagon_oriented_boundary_entry hv hC]
  split_ifs
  · rw [← mul_assoc,mul_comm (pentagonRidgeSign C v j),mul_assoc,pentagonRidgeSign_sq hv hC]
    simp
  · simp

/-- A boundary coefficient is zero off the subsets of the underlying simplex. -/
theorem bd_oriented_eval_zero_of_not_subset (l : List V) (s : Finset V)
    (hl : l.Nodup) (hs : ¬ s ⊆ l.toFinset) :
    (bd ℤ (oriented ℤ l)) s = 0 := by
  rw [bd_oriented ℤ hl]
  change (Finsupp.lapply s : (Finset V →₀ ℤ) →ₗ[ℤ] ℤ)
    (∑ j ∈ range l.length, (-1 : ℤ)^j • oriented ℤ (l.eraseIdx j)) = _
  rw [map_sum]
  simp only [map_smul,Finsupp.lapply_apply,smul_eq_mul]
  apply sum_eq_zero
  intro j _
  have hne : s ≠ (l.eraseIdx j).toFinset := by
    intro he
    apply hs
    rw [he]
    intro v hv
    exact List.mem_toFinset.2 (List.eraseIdx_subset (List.mem_toFinset.1 hv))
  rw [oriented_apply_of_ne ℤ hne,mul_zero]

/-- Reorient the pentagon facets by the common deletion sign. Each nonzero
entry of the oriented five-by-five ridge-facet block now equals +1. -/
theorem pentagon_reoriented_row_projection (hv : Function.Injective v)
    (hC : ∀ i, v i ∉ C) (i j : Fin 5) :
    pentagonRidgeSign C v j *
      (bd ℤ ((-1 : ℤ)^C.card • oriented ℤ (pentagonFacetList C v i)))
        (pentagonRidge C v j) = if j=i ∨ j=i+1 then 1 else 0 := by
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,← mul_assoc,
    mul_comm (pentagonRidgeSign C v j),mul_assoc,pentagon_oriented_row_projection hv hC]
  split_ifs
  · rw [← pow_add,← two_mul,pow_mul]
    simp
  · simp

end TopComb.RandomGraph
