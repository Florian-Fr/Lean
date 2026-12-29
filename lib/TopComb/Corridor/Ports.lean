module

public import TopComb.Corridor.Layer

/-! # Lifting a shared ridge and changing a free color -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor.Layer
open Finset

variable {V : Type} [DecidableEq V] (B : Layer V)

/-- Every facet has a ridge over the entrance. -/
theorem left_sub {A} (h : B.Has A) : ∃ f, paint B.left f ⊆ A := by
  obtain ⟨g,c,rfl⟩ := h
  let f := Function.update g B.x c
  refine ⟨f,?_⟩
  rw [left,paint_insert,paint_eq (g := g) (fun x hx =>
    Function.update_of_ne (show x ≠ B.x from fun he => B.hx (he ▸ hx)) _ _)]
  have he : f B.x = c := Function.update_self ..
  rw [he]
  exact insert_subset_insert _ (subset_insert ..)

theorem right_sub {A} (h : B.Has A) : ∃ f, paint B.right f ⊆ A :=
  B.rev.left_sub (B.rev_has.mpr h)

/-- Each coloring of an entrance ridge extends uniquely at this level. -/
theorem left_unique (f : V → Bool) : ∃! A, B.Has A ∧ paint B.left f ⊆ A := by
  refine ⟨B.face f (f B.x),⟨⟨f,_,rfl⟩,?_⟩,?_⟩
  · rw [left,paint_insert]
    exact insert_subset_insert _ (subset_insert ..)
  rintro _ ⟨⟨g,c,rfl⟩,h⟩
  have he : paint B.core g = paint B.core f := by
    refine paint_eq fun x hx => (B.on_core hx g c _).mp (h ?_)
    exact mem_paint.mpr ⟨mem_insert_of_mem hx,rfl⟩
  have ht := h (mem_paint.mpr ⟨mem_insert_self B.x B.core,rfl⟩)
  rw [face,he,face]
  by_cases hx : B.x = B.y
  · cases c <;> cases e : f B.x <;> simp [mate,hx,insert_comm]
  · have hc : f B.x = c := by simpa [face,hx,B.hx] using ht
    rw [hc]

theorem right_unique (f : V → Bool) : ∃! A, B.Has A ∧ paint B.right f ⊆ A := by
  simpa only [B.rev_has,show B.rev.left = B.right from rfl] using B.rev.left_unique f

private theorem erase_left (f c) :
    ∃ g, (B.face f c).erase (B.y,B.mate c) = paint B.left g := by
  refine ⟨Function.update f B.x c,?_⟩
  have he : paint B.core (Function.update f B.x c) = paint B.core f :=
    paint_eq fun x hx => Function.update_of_ne (show x ≠ B.x from fun e => B.hx (e ▸ hx)) _ _
  rw [left,paint_insert,he,Function.update_self,face,insert_comm]
  exact erase_insert (by simp [B.hy,Ne.symm (B.diff c)])

theorem erase_cases {A} (h : B.Has A) {z} (hz : z ∈ A) :
    (∃ f, A.erase z = paint B.left f) ∨ (∃ f, A.erase z = paint B.right f) ∨
      (z.1 ∈ B.core ∧ z.1 ∉ (A.erase z).image Prod.fst) := by
  obtain ⟨f,c,rfl⟩ := h
  rw [face,mem_insert,mem_insert] at hz
  rcases hz with rfl|rfl|hz
  · right; left
    have he := B.rev.erase_left f (B.mate c)
    have hm : B.rev.mate (B.mate c) = c := by
      simp only [mate,rev,show B.y = B.x ↔ B.x = B.y from eq_comm]
      split <;> simp_all
    rw [hm,B.rev_face] at he
    exact he
  · exact .inl (B.erase_left f c)
  · obtain ⟨x,t⟩ := z
    obtain ⟨hx,rfl⟩ := mem_paint.mp hz
    refine .inr (.inr ⟨hx,fun h => ?_⟩)
    obtain ⟨⟨y,b⟩,hy,he⟩ := mem_image.mp h
    change y = x at he
    subst y
    obtain ⟨hn,hb⟩ := mem_erase.mp hy
    exact hn (Prod.ext rfl ((B.on_core hx _ _ _).mp hb).symm)

theorem internal {A} (h : B.Has A) {z : V × Bool} (hz : z ∈ A)
    (hx : z.1 ∈ B.core) (hn : z.1 ∉ (A.erase z).image Prod.fst) :
    ∃! U, B.Has U ∧ U ≠ A ∧ A.erase z ⊆ U := by
  obtain ⟨x,t⟩ := z
  obtain ⟨f,c,rfl⟩ := h
  have ht := (B.on_core hx _ _ _).mp hz
  let g := Function.update f x (!t)
  let T := B.face f c
  refine ⟨B.face g c,⟨⟨g,c,rfl⟩,?_,?_⟩,?_⟩
  · intro he
    rw [← he] at hz
    have := (B.on_core hx g c _).mp hz
    simp [g] at this
  · intro u hu
    obtain ⟨hu,hf⟩ := mem_erase.mp hu
    simp only [face,mem_insert] at hf ⊢
    rcases hf with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    obtain ⟨y,b⟩ := u
    obtain ⟨hy,rfl⟩ := mem_paint.mp h
    have hne : y ≠ x := by rintro rfl; exact hu (Prod.ext rfl ht)
    simp [g,hy,hne]
  · have form (U) (hU : B.Has U) (hs : T.erase (x,t) ⊆ U) :
        ∃ b, U = insert (x,b) (T.erase (x,t)) := by
      obtain ⟨k,l,rfl⟩ := hU
      have hk : (x,k x) ∈ B.face k l := (B.on_core hx k l _).mpr rfl
      have hn' : (x,k x) ∉ T.erase (x,t) :=
        fun hh => hn (mem_image.mpr ⟨_,hh,rfl⟩)
      refine ⟨k x,(eq_of_subset_of_card_le (insert_subset hk hs) ?_).symm⟩
      rw [card_insert_of_notMem hn',card_erase_add_one hz]
      simp
    intro U hU
    obtain ⟨b,hb⟩ := form U hU.1 hU.2.2
    have hne : b ≠ t := by
      rintro rfl
      exact hU.2.1 (hb.trans (insert_erase hz))
    have hg : T.erase (x,t) ⊆ B.face g c := by
      intro u hu
      have hf := (mem_erase.mp hu).2
      rcases u with ⟨y,b⟩
      have hy : y ≠ x := fun he => hn (mem_image.mpr ⟨_,hu,he⟩)
      simpa [T,face,g,hy] using hf
    obtain ⟨a,ha⟩ := form _ ⟨g,c,rfl⟩ hg
    have he : g x = a := (B.on_core hx g c a).mp (ha ▸ mem_insert_self ..)
    rw [hb,ha,← he]
    have : b = g x := by simp [g]; grind
    rw [this]

end TopComb.Corridor.Layer
