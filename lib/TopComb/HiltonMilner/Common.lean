module

public import TopComb.HiltonMilner.Initial

/-!
# Shifting outside the distinguished pair of labels

The two one-sided families and the exceptional sets outside both labels
inherit the shifts on the remaining ground set. Their sizes are preserved.
-/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- Common sets lying inside each exception. -/
def common (A B E : Family) : Family := (A ∩ B).filter (fun t => ∀ e ∈ E, t ⊆ e)

theorem card_common {E : Family} (ha : Uniform V m A) (hb : Uniform V m B)
    (he : Uniform V (m+1) E) (sa : Shifted V A) (sb : Shifted V B) (se : Shifted V E)
    (hq : q ≤ 2) (qa : q ≤ A.card) (qb : q ≤ B.card) (qe : E.card < q) :
    q ≤ (common A B E).card := by
  by_contra! h
  obtain ⟨s,hs,hl⟩ := first_outside ha sa (h.trans_le qa)
  obtain ⟨t,ht,hr⟩ := first_outside hb sb (h.trans_le qb)
  have hp : (common A B E).card ≤ 1 := by omega
  have hh := initial_unique hp (ha.sub hs) (hb.sub ht) ((ha.size hs).trans (hb.size ht).symm)
    hl hr
  subst t
  refine hl.1 (mem_filter.mpr ⟨mem_inter.mpr ⟨hs,ht⟩, fun e hh => ?_⟩)
  apply initial_subset hp (ha.sub hs) (he.sub hh) (by rw [ha.size hs, he.size hh]; omega) hl
  refine ⟨notMem_empty _, fun a ha b hb hne hlt => ?_⟩
  have hm := se a ha b (he.sub hh hb) hlt _ hh hne hb
  have h1 : E.card ≤ 1 := by omega
  have eq := card_le_one.mp h1 _ hm _ hh
  exact (hne (eq ▸ mem_insert_self a (e.erase b))).elim

theorem Shifted.deletion (h : Shifted V F) (hi : i ∉ V) :
    Shifted V (del i F) := by
  intro a ha b hb hlt s hs hna hbs
  obtain ⟨hs,hni⟩ := mem_del.mp hs
  exact mem_del.mpr ⟨h _ ha _ hb hlt _ hs hna hbs,
    by simp [swap, ne_of_mem_of_not_mem ha hi |>.symm, hni]⟩

theorem Shifted.links (h : Shifted V F) (hi : i ∉ V) : Shifted V (link i F) := by
  intro a ha b hb hlt s hs hna hbs
  obtain ⟨hni,hs⟩ := mem_link.mp hs
  have hne := ne_of_mem_of_not_mem ha hi
  have hne' := ne_of_mem_of_not_mem hb hi
  refine mem_link.mpr ⟨by simp [swap, hne.symm, hni], ?_⟩
  have hm := h a ha b hb hlt _ hs (by simp [hne,hna]) (mem_insert_of_mem hbs)
  rwa [swap, erase_insert_of_ne hne'.symm, insert_comm] at hm

theorem shift_outside (hf : Uniform V k F) (hc : Cross F F) (i j : ℕ) :
    ∃ G, Uniform V k G ∧ Cross G G ∧ G.card = F.card ∧
      (del i G).card = (del i F).card ∧ (del j G).card = (del j F).card ∧
      (del j (del i G)).card = (del j (del i F)).card ∧ Shifted ((V.erase i).erase j) G := by
  let p (G : Family) := Uniform V k G ∧ Cross G G ∧ G.card = F.card ∧
    (del i G).card = (del i F).card ∧ (del j G).card = (del j F).card ∧
    (del j (del i G)).card = (del j (del i F)).card
  obtain ⟨G,⟨hg,hd,he,h₁,h₂,h₃⟩,hm⟩ := minimise p (fun G => ∑ s ∈ G, wt s)
    (x := F) ⟨hf,hc,rfl,rfl,rfl,rfl⟩
  refine ⟨G,hg,hd,he,h₁,h₂,h₃,fun a ha b hb hlt => ?_⟩
  by_contra hn
  obtain ⟨haj,hai,ha⟩ := (show a ≠ j ∧ a ≠ i ∧ a ∈ V by simpa using ha)
  obtain ⟨hbj,hbi,_⟩ := (show b ≠ j ∧ b ≠ i ∧ b ∈ V by simpa using hb)
  have x (s : Finset ℕ) := move_iff (s := s) G a b hai.symm hbi.symm
  have y (s : Finset ℕ) := move_iff (s := s) G a b haj.symm hbj.symm
  apply (wt_shift hn hlt).not_ge
  apply hm
  refine ⟨hg.shifted ha b,hd.shifted _ _,(card_shift ..).trans he, ?_, ?_, ?_⟩
  · exact (filter_move G a b (p := fun s => i ∉ s) fun s => not_congr (x s)).trans h₁
  · exact (filter_move G a b (p := fun s => j ∉ s) fun s => not_congr (y s)).trans h₂
  refine Eq.trans ?_ h₃
  simp only [del, filter_filter]
  exact filter_move G a b (p := fun s => i ∉ s ∧ j ∉ s) fun s =>
    and_congr (not_congr (x s)) (not_congr (y s))

end TopComb.HiltonMilner
