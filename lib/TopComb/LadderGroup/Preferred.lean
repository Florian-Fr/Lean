module

public import TopComb.LadderGroup.Indexed
public import TopComb.LadderGroup.Minimal

/-!
# The preferred family in the indexed presentation

The preferred generators are the letters on the lowest possible
deleted edges in their columns. The cardinal lower bound applies
to any finite family in the indexed group.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.LadderGroup

open SquareBraids

variable {p n : ℕ}

/-- The generators gⱼ in the indexed presentation. -/
def indexedPreferred (p : ℕ) (hn : 2 ≤ n) (j : Index (n-1)) : IndexedGroup p n :=
  (unification p hn).symm (preferred p n j)

theorem indexedPreferred_eq (hn : 2 ≤ n) (hw : n ≤ p ∨ n+3 ≤ 2*p) (j : Index (n-1)) :
    let a := n-p-j.val/2
    let c := n-1-a-j.val
    indexedPreferred p hn j = indexedEps p n (max a c+1) a j.val c := by
  have h := allowed_iff.mp (allowed_base hw j.property.1 j.property.2)
  exact place_apply hn h.2 h.1

theorem indexedArtin_preferred (hn : 2 ≤ n) (hw : n ≤ p ∨ n+5 ≤ 2*p) (j : Index (n-1)) :
    indexedArtin hn hw (indexedPreferred p hn j) = encode (n-p) (right (n-1)) j.val := by
  rw [indexedArtin,indexedPreferred,MulEquiv.trans_apply,MulEquiv.apply_symm_apply,
    toArtin_preferred]

theorem transfer {A B ι : Type*} [Group A] [Group B] (e : A ≃* B)
    {f : ι → A} (h : Subgroup.closure (Set.range f) = ⊤) :
    Subgroup.closure (Set.range (fun i => e (f i))) = ⊤ := by
  change Subgroup.closure (Set.range (e.toMonoidHom ∘ f)) = ⊤
  rw [Set.range_comp,← MonoidHom.map_closure,h,Subgroup.map_top_of_surjective _ e.surjective]

/-- Generation and minimality in Proposition 6.2 for the indexed presentation. -/
theorem indexed_minimality (hn : 2 ≤ n) (hw : n+3 ≤ 2*p) :
    Subgroup.closure (Set.range (indexedPreferred p hn)) = ⊤ ∧
    ∀ (m : ℕ) (f : Fin m → IndexedGroup p n), Subgroup.closure (Set.range f) = ⊤ →
      n-1 ≤ m := by
  refine ⟨transfer (unification p hn).symm (generation_eq hw),?_⟩
  intro m f hf
  exact (minimality hw).2 _ _ (transfer (unification p hn) hf)

end TopComb.LadderGroup
