module

public import TopComb.Elser.Cancellation

/-! # Removing a marked vertex from the nucleus sum -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

/-- Deletion of a vertex and all its incident edges. -/
def Graph.drop (G : Graph V E) (x : V) : Graph V E where
  v := G.v.erase x
  e := G.e.filter fun a => G.l a ≠ x ∧ G.r a ≠ x
  l := G.l
  r := G.r
  ends := by
    intro a ha
    obtain ⟨h,h₁,h₂⟩ := mem_filter.mp ha
    exact ⟨mem_erase.mpr ⟨h₁,(G.ends _ h).1⟩,mem_erase.mpr ⟨h₂,(G.ends _ h).2⟩⟩

/-- Neighbors, without multiplicity. -/
def Graph.nb (G : Graph V E) (x : V) :=
  G.v.filter fun y => ∃ a ∈ G.e, G.l a = x ∧ G.r a = y ∨ G.r a = x ∧ G.l a = y

theorem nb_r (h : e ∈ G.e) : G.r e ∈ G.nb (G.l e) :=
  mem_filter.mpr ⟨(G.ends _ h).2,e,h,Or.inl ⟨rfl,rfl⟩⟩

theorem nb_l (h : e ∈ G.e) : G.l e ∈ G.nb (G.r e) :=
  mem_filter.mpr ⟨(G.ends _ h).1,e,h,Or.inr ⟨rfl,rfl⟩⟩

theorem nb_not_self (hl : G.Loopless) (x : V) : x ∉ G.nb x := by
  intro h
  obtain ⟨_,a,ha,h⟩ := mem_filter.mp h
  rcases h with ⟨h₁,h₂⟩|⟨h₂,h₁⟩
  all_goals exact hl a ha (h₁.trans h₂.symm)

theorem drop_loopless (h : G.Loopless) (x : V) : (G.drop x).Loopless :=
  fun a ha => h a (mem_filter.mp ha).1

theorem cover_nb (hx : x ∉ W) (h : G.Nucleus W D) : G.nb x ⊆ W := by
  intro y hy
  obtain ⟨_,a,ha,h'⟩ := mem_filter.mp hy
  have := h.2.2.2 _ ha
  rcases h' with ⟨h₁,h₂⟩|⟨h₂,h₁⟩ <;> simp_all

theorem nucleus_drop (hw : G.nb x ⊆ W) :
    G.Nucleus W D ↔ (G.drop x).Nucleus W D := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (mem_filter.mp ha).1⟩,?_⟩
  intro h
  refine ⟨h.1,h.2.1,h.2.2.1,fun a ha => ?_⟩
  by_cases h₁ : G.l a = x
  · exact Or.inr (hw (h₁ ▸ nb_r ha))
  by_cases h₂ : G.r a = x
  · exact Or.inl (hw (h₂ ▸ nb_l ha))
  exact h.2.2.2 a (mem_filter.mpr ⟨ha,h₁,h₂⟩)

theorem weight_drop (hx : x ∉ W) (hw : G.nb x ⊆ W) :
    G.weight W = (G.drop x).weight W := by
  unfold Graph.weight
  refine Eq.trans (sum_subset (powerset_mono.mpr (show (G.drop x).e ⊆ G.e from
    filter_subset _ _)) ?_).symm (sum_congr rfl fun D _ => ?_)
  · intro D hD hn
    apply ite_eq_right
    intro h
    apply hn
    refine mem_powerset.mpr fun a ha => mem_filter.mpr ⟨mem_powerset.mp hD ha,?_,?_⟩
    · exact fun he => hx (he ▸ (h.2.2.1 a ha).1)
    · exact fun he => hx (he ▸ (h.2.2.1 a ha).2)
  · exact ite_congr (propext (nucleus_drop hw)) (fun _ => rfl) (fun _ => rfl)

theorem weight_no {G : Graph V E} {W : Finset V} (h : ∀ D, ¬ G.Nucleus W D) :
    G.weight W = 0 := by simp [Graph.weight,h]

/-- Adding a mark leaves a term on the vertex-deleted graph with its
neighbors marked. -/
theorem beta_insert (hx : x ∈ G.v) (U : Finset V) :
    G.beta (insert x U) = G.beta U + (G.drop x).beta (U ∪ G.nb x) := by
  have he : ∑ W ∈ (G.drop x).v.powerset,
      (if U ∪ G.nb x ⊆ W then (G.drop x).weight W else 0) =
      ∑ W ∈ G.v.powerset, if U ⊆ W ∧ x ∉ W then G.weight W else 0 := by
    refine Eq.trans (sum_congr (s₁ := (G.drop x).v.powerset) rfl ?_)
      (sum_subset (powerset_mono.mpr (erase_subset x G.v)) ?_)
    · intro W hW
      have hn : x ∉ W := fun h => notMem_erase _ _ (mem_powerset.mp hW h)
      by_cases hw : G.nb x ⊆ W
      · simp [hn,union_subset_iff,hw,weight_drop hn hw]
      have hz : G.weight W = 0 := weight_no fun _ h => hw (cover_nb hn h)
      simp [hz,union_subset_iff,hw]
    · intro W hW hn
      exact ite_eq_right fun h => hn (mem_powerset.mpr
        (subset_erase.mpr ⟨mem_powerset.mp hW,h.2⟩))
  have hs : #G.v = #(G.drop x).v + 1 := (card_erase_add_one hx).symm
  have hn : (-1:ℤ)^(#(G.drop x).v+1) = -(-1:ℤ)^(#G.v+1) := by
    rw [hs,pow_succ _ (#(G.drop x).v+1)]
    ring
  unfold Graph.beta
  rw [he,hn,neg_mul,← sub_eq_add_neg,← mul_sub,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun W _ => by
    by_cases h : x ∈ W <;> simp [h,insert_subset_iff]

end TopComb.Elser
