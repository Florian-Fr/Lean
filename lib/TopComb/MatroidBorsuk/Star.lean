module

public import TopComb.MatroidBorsuk.Exchange

/-! # Matroids with a common set of coloops and one free choice -/

@[expose] public section

namespace TopComb.MatroidBorsuk

open Set Matroid
open scoped Classical

variable {α : Type*} [Fintype α] {C : Set α}

/-- The direct sum of the free matroid on `C` and the uniform rank-one
matroid on its complement, specified by its bases. -/
def star (C : Set α) (h : Cᶜ.Nonempty) : Matroid α :=
  Matroid.ofIsBaseOfFinite finite_univ (fun B => ∃ x ∉ C, B = insert x C)
    (by obtain ⟨x,hx⟩ := h; exact ⟨insert x C,x,hx,rfl⟩)
    (by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ e ⟨he,hen⟩
      have heq : e = x := he.resolve_right fun h => hen (Or.inr h)
      subst e
      have hne : x ≠ y := fun he => hen (Or.inl he)
      have hdel : insert x C \ {x} = C := by
        ext z
        by_cases hz : z = x <;> simp [hz,hx]
      exact ⟨y,⟨Or.inl rfl,fun h => hy (h.resolve_left hne.symm)⟩, y,hy,by rw [hdel]⟩)
    (fun _ _ => subset_univ _)

theorem star_basis {h : Cᶜ.Nonempty} {B : Set α} :
    (star C h).IsBase B ↔ ∃ x ∉ C, B = insert x C := Iff.rfl

theorem star_rank (h : Cᶜ.Nonempty) : rank (star C h) = C.ncard + 1 := by
  let x := h.choose
  have hx := h.choose_spec
  let B : Bases (star C h) := ⟨insert x C,star_basis.mpr ⟨x,hx,rfl⟩⟩
  rw [← card_base B]
  exact ncard_insert_of_notMem hx

theorem star_distance {h : Cᶜ.Nonempty} {A B : Bases (star C h)} (hne : A ≠ B) :
    distance A B = 2 := by
  obtain ⟨x,hx,he⟩ := star_basis.mp A.property
  obtain ⟨y,hy,hf⟩ := star_basis.mp B.property
  unfold distance
  rw [he,hf]
  exact insert_distance hx hy (fun hxy => hne (Subtype.ext
    (by rw [he,hf,hxy])))

/-- Each possible choice outside the common set gives one basis. -/
noncomputable def starEquiv (h : Cᶜ.Nonempty) : ↥Cᶜ ≃ Bases (star C h) := by
  refine Equiv.ofBijective
    (fun x => ⟨insert x.val C,star_basis.mpr ⟨x.val,x.property,rfl⟩⟩) ⟨?_,?_⟩
  · intro x y he
    have hx : x.val ∈ insert y.val C := by
      rw [← (show insert x.val C = insert y.val C from congrArg Subtype.val he)]
      exact mem_insert _ _
    exact Subtype.ext (hx.resolve_right x.property)
  · intro B
    obtain ⟨x,hx,he⟩ := star_basis.mp B.property
    exact ⟨⟨x,hx⟩,Subtype.ext he.symm⟩

theorem star_nontrivial (h : Cᶜ.Nonempty) (hn : 2 ≤ Cᶜ.ncard) :
    Nontrivial (Bases (star C h)) := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_ncard_iff_nontrivial.mp (show 1 < Cᶜ.ncard from hn)
  exact ⟨⟨starEquiv h ⟨x,hx⟩,starEquiv h ⟨y,hy⟩,
    (starEquiv h).injective.ne fun e => hne (congrArg Subtype.val e)⟩⟩

/-- Every part of smaller diameter is a singleton. -/
theorem star_number (h : Cᶜ.Nonempty) (hn : 2 ≤ Cᶜ.ncard) :
    number (star C h) = (Cᶜ.ncard : ℕ∞) := by
  have hn' : Nat.card (Bases (star C h)) = Cᶜ.ncard :=
    (Nat.card_congr (starEquiv h).symm).trans (Nat.card_coe_set_eq _)
  obtain ⟨P,Q,hpq⟩ := (star_nontrivial h hn).exists_pair_ne
  refine le_antisymm (number_le.mpr (split_of_map hn'.le id ?_)) ?_
  · intro A B he
    change A = B at he
    exact ⟨P,Q,by rw [he,distance_self,star_distance hpq]; decide⟩
  · unfold number
    split
    · rename_i he
      obtain ⟨c,hc⟩ := Nat.find_spec he
      have hinj : Function.Injective c := by
        intro A B hEq
        by_contra hne
        obtain ⟨X,Y,hlt⟩ := hc A B hEq
        rw [star_distance hne] at hlt
        rcases eq_or_ne X Y with rfl | hxy
        · rw [distance_self] at hlt
          omega
        · rw [star_distance hxy] at hlt
          omega
      rw [Nat.cast_le, ← hn', ← Nat.card_fin (Nat.find he)]
      exact Nat.card_le_card_of_injective c hinj
    · exact le_top

end TopComb.MatroidBorsuk
