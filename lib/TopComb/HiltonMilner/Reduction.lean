module

public import TopComb.HiltonMilner.Boundaries

/-!
# Reduction to a family shifted towards one point

Only the shifts towards the point used to form the two layers are required in
the proofs of Theorems 1 and 5 of arXiv:2411.02513. The reduction stops early
when exactly one (respectively two) sets miss a common point, as the bound in
that case follows directly by counting.
-/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- Every point misses at least `q` members of the family. -/
def Avoid (V : Finset ℕ) (q : ℕ) (F : Family) : Prop :=
  ∀ i ∈ V, q ≤ (del i F).card

private theorem rescue (hf : Uniform V (m+1) F) (hc : Cross F F) (hi : i ∈ V) (hj : j ∈ V)
    (hq : q ≤ 2) (hk : 1 < q → 2 ≤ m) (hr : Avoid V (q+1) F)
    (hbad : (del i (shift i j F)).card < q) :
    ∃ G, Uniform V (m+1) G ∧ Cross G G ∧ F.card ≤ G.card ∧ q ≤ (del i G).card ∧
      ∀ a ∈ V, Stable i a G := by
  have he : (del j (del i F)).card < q := by
    refine (card_le_card ?_).trans_lt hbad
    intro t ht
    obtain ⟨h, hj⟩ := mem_del.mp ht
    obtain ⟨h, hi⟩ := mem_del.mp h
    exact mem_del.mpr ⟨stays h (.inr hj),hi⟩
  obtain ⟨G,hg,hd,eg,ei,ej,ex,hs⟩ := shift_outside hf hc i j
  let W := (V.erase i).erase j
  let A := link i (del j G)
  let B := link j (del i G)
  let E := del j (del i G)
  have hh : E.card < q := ex.trans_lt he
  have eq : (V.erase j).erase i = W := erase_right_comm ..
  have hi' : i ∉ W := by simp [W]
  have hj' : j ∉ W := by simp [W]
  have ha : Uniform W m A := eq ▸ (hg.del j).link i
  have hb : Uniform W m B := (hg.del i).link j
  have hu : Uniform W (m+1) E := (hg.del i).del j
  have hca : q ≤ A.card := by
    have h := card_link_add_del i (del j G)
    rw [show del i (del j G) = E by ext; simp [E,and_right_comm], ej] at h
    change A.card + E.card = _ at h
    have := hr j hj
    omega
  have hcb : q ≤ B.card := by
    have h := card_link_add_del j (del i G)
    change B.card + E.card = _ at h
    have := hr i hi
    omega
  have hcom := card_common ha hb hu ((hs.deletion hj').links hi')
    ((hs.deletion hi').links hj') ((hs.deletion hi').deletion hj') hq hca hcb hh
  let L := (common A B E).image (insert j)
  have hL : L.card = (common A B E).card := by
    apply card_image_of_injOn
    have hj0 (s) (h : s ∈ common A B E) : j ∉ s :=
      (mem_link.mp (mem_inter.mp (mem_filter.mp h).1).2).1
    intro s hs t ht h
    simpa only [erase_insert (hj0 s hs), erase_insert (hj0 t ht)] using congrArg (·.erase j) h
  obtain ⟨hm,hn⟩ := enlarged hg hd i j
  have hp : ∀ t ∈ L, Protected i (G ∪ extra V (m+1) i j G) t := by
    intro t ht
    obtain ⟨s,hm,rfl⟩ := mem_image.mp ht
    exact protect hg hi (fun h => hk (by have : 0 < E.card := card_pos.mpr h; omega)) hm
  obtain ⟨H,hH,hd',eh,he',hs'⟩ := stabilise hm hn hi hp
  exact ⟨H,hH,hd',eg.symm.trans_le ((card_le_card subset_union_left).trans_eq eh),
    hcom.trans (hL.symm.trans_le he'),hs'⟩

/-- The protected-boundary reductions of Lemmas 3 and 6 of arXiv:2411.02513,
in the form needed for splitting into the two layers. -/
theorem reduce_family (hf : Uniform V (m+1) F) (hc : Cross F F) (hv : V.Nonempty)
    (hq : q ≤ 2) (hk : 1 < q → 2 ≤ m) (hr : Avoid V q F) :
    ∃ G i, i ∈ V ∧ Uniform V (m+1) G ∧ Cross G G ∧ F.card ≤ G.card ∧ q ≤ (del i G).card ∧
      ((del i G).card = q ∨ ∀ a ∈ V, Stable i a G) := by
  obtain ⟨i,hi⟩ := hv
  let p (G : Family) := Uniform V (m+1) G ∧ Cross G G ∧ F.card = G.card ∧ Avoid V q G
  obtain ⟨G,⟨hg,hd,he,ha⟩,hmin⟩ := minimise p (fun G => (del i G).card)
    (x := F) ⟨hf,hc,rfl,hr⟩
  by_cases hh : ∃ b ∈ V, (del b G).card = q
  · obtain ⟨b,hb,eb⟩ := hh
    exact ⟨G,b,hb,hg,hd,he.le,ha _ hb,.inl eb⟩
  have hr' : Avoid V (q+1) G := fun b hb =>
    Nat.succ_le_of_lt (lt_of_le_of_ne (ha _ hb) fun e => hh ⟨b,hb,e.symm⟩)
  by_cases hs : ∀ a ∈ V, Stable i a G
  · exact ⟨G,i,hi,hg,hd,he.le,ha _ hi,.inr hs⟩
  push Not at hs
  obtain ⟨j,hj,hn⟩ := hs
  have hb : (del i (shift i j G)).card < q := by
    by_contra! h
    apply (del_towards hn).not_ge
    refine hmin _ ⟨hg.shifted hi j, hd.shifted _ _, he.trans (card_shift ..).symm,
      fun a hv => ?_⟩
    by_cases e : a = i
    · exact e ▸ h
    exact (ha a hv).trans (del_move G j e)
  obtain ⟨H,hu,hcross,hcard,hl,hstable⟩ := rescue hg hd hi hj hq hk hr' hb
  exact ⟨H,i,hi,hu,hcross,he.trans_le hcard,hl,.inr hstable⟩

end TopComb.HiltonMilner
