module

public import TopComb.HypergraphMatching.Average
public import TopComb.HypergraphMatching.Shift

/-! # Deletion and contraction of a distinguished vertex

The induction in Lemma 3.1 of arXiv:1107.5544 retains one of two
families for each color. Deletion keeps the edge size. Contraction
decreases it by one, allowing zero for singleton edges.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

open Finset

variable {α : Type*} [DecidableEq α]
  {V A : Finset α} {G : Finset (Finset α)} {x : α} {k r : ℕ}

/-- Remove a given point from the edges containing it. -/
def link (x : α) (G : Finset (Finset α)) :=
  (G.filter fun e => x ∈ e).image fun e => e.erase x

/-- Remove all edges through a given point. -/
def del (x : α) (G : Finset (Finset α)) := G.filter fun e => x ∉ e

theorem mem_link : A ∈ link x G ↔ x ∉ A ∧ insert x A ∈ G := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨hG,hx⟩ := mem_filter.mp he
    exact ⟨notMem_erase _ _,by rwa [insert_erase hx]⟩
  rintro ⟨hx,hG⟩
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hG,mem_insert_self _ _⟩,erase_insert hx⟩

theorem mem_del : A ∈ del x G ↔ A ∈ G ∧ x ∉ A := mem_filter

theorem card_link (G : Finset (Finset α)) (x : α) :
    #(link x G) = #{e ∈ G | x ∈ e} := by
  apply card_image_iff.mpr
  intro e he f hf h
  have he' := (mem_filter.mp he).2
  have hf' := (mem_filter.mp hf).2
  exact (insert_erase he').symm.trans ((congrArg (insert x) h).trans (insert_erase hf'))

theorem card_split (G : Finset (Finset α)) (x : α) :
    #(link x G) + #(del x G) = #G := by
  rw [card_link]
  exact card_filter_add_card_filter_not _

theorem Uniform.del (h : Uniform V k G) (x : α) :
    Uniform (V.erase x) k (del x G) := by
  intro e he
  obtain ⟨hm,hx⟩ := mem_del.mp he
  exact ⟨fun v hv => mem_erase.mpr ⟨ne_of_mem_of_not_mem hv hx,(h e hm).1 hv⟩,(h e hm).2⟩

theorem Uniform.link (h : Uniform V k G) (x : α) :
    Uniform (V.erase x) (k-1) (link x G) := by
  intro e he
  obtain ⟨hx,hm⟩ := mem_link.mp he
  obtain ⟨hs,hc⟩ := h _ hm
  rw [card_insert_of_notMem hx] at hc
  exact ⟨fun v hv => mem_erase.mpr
    ⟨ne_of_mem_of_not_mem hv hx,hs (mem_insert_of_mem hv)⟩,by omega⟩

theorem ClosedAt.lift (h : ClosedAt x V G) (ha : A ∈ link x G)
    {y : α} (hy : y ∈ V) (hn : y ∉ A) : insert y A ∈ G := by
  obtain ⟨hx,he⟩ := mem_link.mp ha
  rcases eq_or_ne y x with rfl|hne
  · exact he
  simpa [erase_insert hx] using h _ he (mem_insert_self _ _) y hy (by simp [hn,hne])

private theorem star_split {n : ℕ} (hn : k < n) :
    star n k = star (n-1) (k-1) + star (n-1) k := by
  match k with
  | 0 => simp [star]
  | 1 => simp [star]
  | k+2 =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    simp [star,Nat.choose_succ_succ']

theorem reduce_color (hx : x ∈ V) (hk : k < #V) (hu : Uniform V k G)
    (hs : ClosedAt x V G) (h : r * star #V k < #G) :
    ∃ l : ℕ, ∃ H : Finset (Finset α), Uniform (V.erase x) l H ∧
      r * star #(V.erase x) l < #H ∧ l ≤ k ∧ k ≤ l+1 ∧
      (l = k → H ⊆ G) ∧
      (l < k → ∀ e ∈ H, ∀ y ∈ V, y ∉ e → insert y e ∈ G) := by
  rw [star_split hk,mul_add,← card_split G x,← card_erase_of_mem hx] at h
  by_cases hd : r * star #(V.erase x) k < #(del x G)
  · exact ⟨k,del x G,hu.del x,hd,le_rfl,by omega,fun _ _ he => (mem_del.mp he).1,
      fun hh => (hh.false.elim)⟩
  have hl : r * star #(V.erase x) (k-1) < #(link x G) := by omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < #(link x G) by omega)
  have hp := card_pos.mpr (show (insert x e : Finset α).Nonempty from insert_nonempty _ _)
  rw [(hu _ (mem_link.mp he).2).2] at hp
  exact ⟨k-1,link x G,hu.link x,hl,by omega,by omega,fun hh => by omega,
    fun _ _ he _ hy hn => hs.lift he hy hn⟩

end TopComb.HypergraphMatching
