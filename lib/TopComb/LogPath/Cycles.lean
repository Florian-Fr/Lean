module

public import TopComb.LogPath.Sparse

/-!
# Reduction of cycles by sibling edges

A shortest edge of a cycle has a sibling in the cycle. Replacing both
by their parent adds the boundary of one triangle and shortens the cycle.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution TopComb.BigradedReduction
open scoped Classical

namespace TopComb.LogPath

variable {I : Type} {A : Staircase I}

theorem odd_coeff (e : Edge A) : p₁ A (unit e) e.odd = 1 := by
  rw [p₁_unit]
  unfold Edge.odd
  by_cases h : e.j % 2 = 0
  · simp [h,unit,e.ne]
  simp [h,unit,Ne.symm e.ne]

theorem partner {x : Vec (Edge A)} (h : p₁ A x = 0) {e : Edge A} (he : e ∈ x.support) :
    ∃ f ∈ x.support, f ≠ e ∧ (f.left = e.odd ∨ f.right = e.odd) := by
  by_contra hn
  rw [expand x,map_sum] at h
  have hz := DFunLike.congr_fun h e.odd
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem e he,odd_coeff] at hz
  · exact one_ne_zero hz
  intro f hf hne
  have hl : f.left ≠ e.odd := fun heq => hn ⟨f,hf,hne,.inl heq⟩
  have hr : f.right ≠ e.odd := fun heq => hn ⟨f,hf,hne,.inr heq⟩
  rw [p₁_unit]
  simp [unit,hl,hr]

theorem short_incident {e f : Edge A} (hq : e.q ≤ f.q)
    (hi : f.left = e.odd ∨ f.right = e.odd) :
    f.cell = e.cell ∧ f.q = e.q ∧ (f.j = 2*(e.j/2) ∨ f.j = 2*(e.j/2)+1) := by
  rcases hi with h | h
  · have he := congrArg (fun g : A.Gen => g.2.val) h.symm
    change e.odd.2.val = f.j * 2^f.q at he
    rw [Edge.odd_val] at he
    obtain ⟨h₁,h₂⟩ := odd_power hq he
    exact ⟨(congrArg Sigma.fst h).trans e.odd_cell,h₁,.inr h₂⟩
  · have he := congrArg (fun g : A.Gen => g.2.val) h.symm
    change e.odd.2.val = (f.j+1) * 2^f.q at he
    rw [Edge.odd_val] at he
    obtain ⟨h₁,h₂⟩ := odd_power hq he
    exact ⟨(congrArg Sigma.fst h).trans e.odd_cell,h₁,.inl (Nat.succ.inj h₂)⟩

/-- Two children of the same dyadic interval occur in every nonempty cycle. -/
theorem siblings {x : Vec (Edge A)} (h : p₁ A x = 0) (hn : x ≠ 0) :
    ∃ t : Tri A, t.first ∈ x.support ∧ t.second ∈ x.support := by
  obtain ⟨e,he,hm⟩ := Finset.exists_min_image x.support Edge.q
    (Finsupp.support_nonempty_iff.mpr hn)
  obtain ⟨f,hf,hne,hi⟩ := partner h he
  obtain ⟨hc,hq,hj⟩ := short_incident (hm f hf) hi
  have hne' : f.j ≠ e.j := fun heq => hne (Edge.ext hc hq heq)
  have hp : ∃ a ∈ x.support, ∃ b ∈ x.support,
      a.cell = b.cell ∧ a.q = b.q ∧ a.j = 2*(e.j/2) ∧ b.j = 2*(e.j/2)+1 := by
    by_cases hl : e.j = 2*(e.j/2)
    · exact ⟨e,he,f,hf,hc.symm,hq.symm,hl,by omega⟩
    · exact ⟨f,hf,e,he,hc,hq,by omega,by omega⟩
  obtain ⟨a,ha,b,hb,hcell,hl,hia,hib⟩ := hp
  let t : Tri A := ⟨b.cell,b.q,e.j/2,by rw [← half_end,← hib]; exact b.fits⟩
  exact ⟨t,(show a = t.first from Edge.ext hcell hl hia) ▸ ha,
    (show b = t.second from Edge.ext rfl rfl hib) ▸ hb⟩

/-- A single step of the reduction. -/
def merge (x : Vec (Edge A)) (t : Tri A) : Vec (Edge A) := x + p₂ A (unit t)

theorem merge_eq (x : Vec (Edge A)) (t : Tri A) :
    merge x t = x + unit t.first + unit t.second + unit t.parent := by
  rw [merge,p₂_unit,add_assoc x,add_assoc x,add_assoc]

theorem merge_size {x : Vec (Edge A)} {t : Tri A}
    (ha : t.first ∈ x.support) (hb : t.second ∈ x.support) :
    size (merge x t) + 1 ≤ size x := by
  have h : t.second ∈ (x + unit t.first).support := by
    rw [size_toggle _ ha]
    exact Finset.mem_erase.mpr ⟨Ne.symm t.different,hb⟩
  have h₁ := Finset.card_pos.mpr (show x.support.Nonempty from ⟨_,ha⟩)
  have h₂ := Finset.card_pos.mpr (show (x + unit t.first).support.Nonempty from ⟨_,h⟩)
  rw [size_toggle _ ha,Finset.card_erase_of_mem ha] at h₂
  rw [merge_eq]
  have he := size_add (x + unit t.first + unit t.second) (unit t.parent)
  rw [size_unit] at he
  unfold size at he ⊢
  rw [size_toggle _ h,Finset.card_erase_of_mem h,size_toggle _ ha,Finset.card_erase_of_mem ha] at he
  omega

theorem merge_support {x : Vec (Edge A)} {t : Tri A}
    (ha : t.first ∈ x.support) (hb : t.second ∈ x.support) :
    (merge x t).support ⊆ insert t.parent ((x.support.erase t.first).erase t.second) := by
  have h : t.second ∈ (x + unit t.first).support := by
    rw [size_toggle _ ha]
    exact Finset.mem_erase.mpr ⟨Ne.symm t.different,hb⟩
  rw [merge_eq]
  refine Finsupp.support_add.trans ?_
  rw [size_toggle _ h,size_toggle _ ha]
  simp [unit]

theorem merge_grade {x : Vec (Edge A)} {t : Tri A} {i : ℤ} {s : Grade}
    (hx : x ∈ edges A i s) (ha : t.first ∈ x.support) (hb : t.second ∈ x.support) :
    unit t ∈ triangles A i s := by
  have he := (Finsupp.mem_supported K _).mp hx
  have h₁ : t.first.degree = i ∧ t.first.birth ≤ s := he ha
  have h₂ : t.second.degree = i ∧ t.second.birth ≤ s := he hb
  refine unit_mem_piece h₁.1 (sup_le ?_ ?_)
  · rw [← t.first_left]
    exact le_sup_left.trans h₁.2
  · rw [← t.second_right]
    exact le_sup_right.trans h₂.2

end TopComb.LogPath
