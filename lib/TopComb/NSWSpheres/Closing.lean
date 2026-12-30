module

public import TopComb.NSWSpheres.Cap

/-!
# Closing the modified join

The cone over the boundary in §4 of arXiv:2305.03186 is shelled by index
sum. The truncated case uses the opposite facets of the last simplex.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres.Tile

variable {d : ℕ} {x y : Cell d} {i j : Fin d} {n k l : ℤ} {a b : Bool}
    {c : Cell d → Prop} {F G : Tile d}

theorem cap_regular (hn : 0 < n) (hg : Rim n y j a) (hx : Inside n x)
    (hf : End n x i b) (hne : side y j a (-1) ≠ side x i b (-1))
    (hl : capKey (side y j a (-1)) ≤ capKey (side x i b (-1))) :
    Step (Cap n) capKey (side y j a (-1)) (side x i b (-1)) := by
  by_cases he : y = x
  · subst y; exact same_cell_step hn hg (.inl ⟨hx, hf⟩) hne hl
  have hle := (capKey_le hl).elim le_of_lt (fun h => h.1.le)
  have hdiff : ¬ ∀ u, x u ≤ y u := fun h => hle.not_gt (total_lt_of_le h (Ne.symm he))
  push Not at hdiff
  obtain ⟨u, hu⟩ := hdiff
  have hp := (hg.box u).1.trans_lt hu
  have hm : endpt x u true ∉ (side y j a (-1)).face := by
    intro h
    have := pt_mem h
    simp at this; omega
  by_cases hit : u = i
  · subst u
    cases b
    · exact reset_step hn hx.box hp hm
    simp [End] at hf; omega
  have hw : Rim n (shift x u true) i b :=
    .inl ⟨hx.down hp, hf.shift _ (Ne.symm hit)⟩
  refine ⟨_, hw.cap, capKey_lt ?_, _, endpoint_mem_side hit, hm, ?_⟩
  · rw [total_shift, ite_eq_left rfl]; omega
  rw [erase_endpt, side_face]
  exact insert_subset_insert _ (ridge_cross (Ne.symm hit))

theorem cap_corner (hn : 0 < n) (hg : Rim n y j a) (hx : Box n x)
    (he : ¬ Inside n x) (hne : side y j a (-1) ≠ side x i true (-1))
    (hl : capKey (side y j a (-1)) ≤ capKey (side x i true (-1))) :
    Step (Cap n) capKey (side y j a (-1)) (side x i true (-1)) := by
  have top := excluded_max hx he
  have hp : 0 < x i := hn.trans_eq (top i).symm
  rcases hg with ⟨hy, hg⟩ | ⟨hy, hny, rfl⟩
  · have hm : endpt x j false ∉ (side y j a (-1)).face := by
      simpa [endpt, top] using (end_misses_low (k := -1) hn hg)
    by_cases eq : j = i
    · subst j
      exact reset_step hn hx hp hm
    have hw : Rim n (shift x i true) j false := by
      left
      refine ⟨(hx.down hp).block ?_, by simp [End, shift_ne _ _ eq, top]⟩
      rw [total_shift, ite_eq_left rfl]; have := hx.le; omega
    refine ⟨_, hw.cap, capKey_lt ?_, _, endpoint_mem_side eq, hm, ?_⟩
    · rw [total_shift, ite_eq_left rfl]; omega
    rw [erase_endpt, side_face]
    conv_rhs =>
      enter [2]
      unfold ridge
      rw [endpt_ne_shift _ _ _ eq]
    exact insert_subset_insert _ (erase_subset_erase _ (ridge_sub_shift _ _ _))
  have eq := funext fun i => (excluded_max hy hny i).trans (top i).symm
  subst y
  exact same_cell_step hn (.inr ⟨hx, he, rfl⟩) (.inr ⟨hx, he, rfl⟩) hne hl

theorem cap_step (hn : 0 < n) (hg : Cap n G) (hf : Cap n F) (hne : G ≠ F)
    (h : capKey G ≤ capKey F) : Step (Cap n) capKey G F := by
  obtain ⟨y, j, a, rfl, hy⟩ := hg
  obtain ⟨x, i, b, rfl, hx⟩ := hf
  rcases hx with ⟨hxb, he⟩ | ⟨hbox, he, rfl⟩
  · exact cap_regular hn hy hxb he hne h
  exact cap_corner hn hy hbox he hne h

theorem cap_shellable (hd : 1 ≤ d) (hn : 0 < n) :
    (generated (Cap (d := d) n)).IsShellable (2*d-1) :=
  of_priority (r := capKey) hd (Cap.finite n d) fun _ _ => cap_step hn

theorem ridge_present (c : Cell d → Prop) (hx : Inside n x) (hs : ¬ Inside n (shift x i b)) :
    ∃ H : Tile d, H.Valid n c ∧ ridge x i b ⊆ H.face := by
  obtain ⟨k, hb⟩ := hx
  rcases hb.active_or_flat c with h|h
  · exact ⟨side x i b k, ⟨h, fun hg => hs ⟨_, hg.toBlock⟩⟩, subset_insert _ _⟩
  exact ⟨plain x, h, ridge_sub _ _ _⟩

theorem Rim.present (hn : 0 < n) (h : Rim n x i b) (c : Cell d → Prop) :
    ∃ H : Tile d, H.Valid n c ∧ ridge x i b ⊆ H.face := by
  rcases h with ⟨hx, he⟩ | ⟨hx, he, rfl⟩
  · exact ridge_present c hx fun ha => he.outside ha.box
  have hp := hn.trans_eq (excluded_max hx he i).symm
  rw [← ridge_shift]
  apply ridge_present c
  · apply (hx.down hp).block
    rw [total_shift, ite_eq_left rfl]; have := hx.le; omega
  rwa [shift_back]

/-- The generating tiles of the Nevo–Santos–Wilson sphere, Construction 3 in the notation of
arXiv:2305.03186. All choices of the function `c` on diagonal cells are allowed. -/
def closed (n : ℤ) (c : Cell d → Prop) (F : Tile d) := F.Valid n c ∨ Cap n F

/-- The modified join first, then the cone over the boundary. -/
def combined (n : ℤ) (F : Tile d) : Key d ⊕ₗ Lex (ℤ × ℤ) :=
  if (F.tag.map Prod.snd).map Prod.snd = some (-1) then toLex (.inr (capKey F))
  else toLex (.inl (F.key n))

theorem Valid.combined_eq (h : F.Valid n c) : combined n F = toLex (.inl (F.key n)) := by
  rcases F with ⟨x, _ | ⟨i, b, k⟩⟩
  · simp [combined]
  have hk := (side_valid.mp h).1.band.1
  simp [combined, show k ≠ -1 by omega]

theorem Cap.combined_eq (h : Cap n F) : combined n F = toLex (.inr (capKey F)) := by
  obtain ⟨x, i, b, rfl, _⟩ := h
  simp [combined, side]

theorem sphere_step (hn : 0 < n) (hg : closed n c G) (hf : closed n c F)
    (he : G ≠ F) (hl : combined n G ≤ combined n F) :
    Step (closed n c) (combined n) G F := by
  rcases hg with hg | hg <;> rcases hf with hf | hf
  · rw [hg.combined_eq, hf.combined_eq] at hl
    obtain ⟨H, hh, ha, ht⟩ := ball_step hg hf he (by simpa using hl)
    exact ⟨H, .inl hh, by simpa [hh.combined_eq, hf.combined_eq] using ha, ht⟩
  · have hnf : ap (-1) ∉ G.face := by
      intro h
      exact (show ¬ (0 : ℤ) ≤ -1 by decide) (hg.ap_mem h).band.1
    obtain ⟨x, i, b, rfl, hr⟩ := hf
    obtain ⟨H, hh, hs⟩ := hr.present hn c
    refine ⟨H, .inl hh, ?_, _, mem_insert_self _ _, hnf, by rwa [erase_apex]⟩
    rw [hh.combined_eq, hr.cap.combined_eq]
    exact Sum.Lex.inl_lt_inr _ _
  · rw [hg.combined_eq, hf.combined_eq] at hl
    exact (hl.not_gt (Sum.Lex.inl_lt_inr _ _)).elim
  rw [hg.combined_eq, hf.combined_eq] at hl
  obtain ⟨H, hh, ha, ht⟩ := cap_step hn hg hf he (by simpa using hl)
  exact ⟨H, .inr hh, by simpa [hh.combined_eq, hf.combined_eq] using ha, ht⟩

/-- Theorem 1.1 of arXiv:2305.03186, including the truncated corner when
`d + 2` divides `d (n + 1)` in zero-based path coordinates. -/
theorem shellable (hd : 2 ≤ d) (hn : 0 < n) (c : Cell d → Prop) :
    (generated (closed n c)).IsShellable (2*d-1) :=
  of_priority (r := combined n) (by omega)
    ((valid_finite d n c).union (Cap.finite n d)) fun _ _ => sphere_step hn

end TopComb.NSWSpheres.Tile
