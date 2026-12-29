module

public import TopComb.FlagObstructions.Shedding
public import TopComb.FlagObstructions.Layers
public import TopComb.Morse.Independence

/-!
# Shellings from graph vertex decompositions

In the recursion of arXiv:0810.0311, Lemma 4, shedding permits replacement of the distinguished
vertex in each face. Thus for every pure skeleton the deletion and the link are the corresponding
pure skeleta of the deletion and the link of the independence complex.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike
open TopComb.ShellabilityObstructions TopComb.IndCx

namespace TopComb.FlagObstructions

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {A : Finset V} {v : V}

theorem link_vertex (G : SimpleGraph V) (h : v ∈ A) :
    link (indPre G A) {v} = indPre G (remaining G A v) := by
  apply link_indPre h
  intro y
  rw [mem_remaining,Apart,G.adj_comm]

theorem delete_vertex (G : SimpleGraph V) (A : Finset V) (v : V) :
    subcomplexOn (indPre G A) {v}ᶜ = indPre G (A.erase v) := by
  refine SetLike.ext fun s => ?_
  rw [mem_deletionOn]
  change (_ ∧ _ ∧ _) ∧ _ ↔ _ ∧ s ⊆ A.erase v ∧ _
  rw [subset_erase]
  tauto

private theorem discrete_shellable (h : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    IsNonpureShellable (indPre G A) := by
  rcases A.eq_empty_or_nonempty with he|ha
  · have hbot : indPre G A = ⊥ := by
      refine SetLike.ext fun s => iff_of_false (fun hs => ?_) notMem_bot
      exact hs.1.ne_empty (subset_empty.mp (he ▸ hs.2.1 : s ⊆ ∅))
    rw [hbot]
    exact isNonpureShellable_bot
  exact isNonpureShellable_of_simplex (F := A) ⟨ha,Subset.rfl,h⟩ (fun _ hs => hs.2.1)

private theorem add_independent {S : Finset V} {x : V}
    (hs : S ⊆ A) (hi : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j)
    (hx : x ∈ A) (hn : ∀ s ∈ S, ¬ G.Adj x s) : insert x S ∈ indPre G A := by
  refine ⟨insert_nonempty _ _,insert_subset hx hs,fun u hu0 w hw0 => ?_⟩
  rcases mem_insert.mp hu0 with rfl|hu <;> rcases mem_insert.mp hw0 with rfl|hw
  · exact G.irrefl
  · exact hn _ hw
  · exact fun e => hn _ hu e.symm
  exact hi _ hu _ hw

/-- A shedding vertex lets one exchange it in an independent set for a neighbor. -/
theorem Sheds.replace (h : Sheds G A v) {t : Finset V} (ht : t ∈ indPre G A) (hv : v ∈ t) :
    ∃ u ∈ indPre G A, #u = #t ∧ v ∉ u ∧ t.erase v ⊆ u := by
  have hs : t.erase v ⊆ remaining G A v := by
    intro i hi
    have hi' := mem_of_mem_erase hi
    exact mem_remaining.mpr ⟨ht.2.1 hi',ne_of_mem_erase hi,ht.2.2 i hi' v hv⟩
  have hi (i) (hi : i ∈ t.erase v) (j) (hj : j ∈ t.erase v) :=
    ht.2.2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
  obtain ⟨x,hx,hvx,hn⟩ := h _ hs hi
  have hxt : x ∉ t := fun e => ht.2.2 v hv x e hvx
  refine ⟨_,add_independent ((erase_subset _ _).trans ht.2.1) hi hx hn,?_,?_,subset_insert _ _⟩
  · rw [card_insert_of_notMem (fun e => hxt (mem_of_mem_erase e)),card_erase_add_one hv]
  · simp [hvx.ne]

/-- Lemmas 3 and 4 of arXiv:0810.0311. -/
theorem Decomposable.shellable (h : Decomposable G A) : IsNonpureShellable (indPre G A) := by
  induction h with
  | discrete h => exact discrete_shellable h
  | @shed A v hv hs _ _ ih il =>
    apply isNonpureShellable_of_link (v := v)
    · rwa [isNonpureShellable_restrict_iff_subcomplexOn,delete_vertex]
    · rwa [link_vertex G hv]
    intro s ht hm
    have he : s ∈ link (indPre G A) {v} := ht.1
    rw [mem_link_nonempty,disjoint_singleton_right,union_comm,← insert_eq] at he
    obtain ⟨u,hu,hc,hn,hsub⟩ := hs.replace he.2.2 (mem_insert_self _ _)
    rw [erase_insert he.2.1] at hsub
    have hh := card_le_card (show u ⊆ s from hm.2 (mem_deletionOn.mpr ⟨hu,hn⟩) hsub)
    rw [hc,card_insert_of_notMem he.2.1] at hh
    omega

private theorem discrete_layer (h : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (n : ℕ) :
    IsNonpureShellable (layer (indPre G A) n) := by
  induction A using Finset.strongInduction generalizing n with
  | H A ih =>
    rcases le_or_gt #A n with hl|hl
    · exact shellable_layer_of_top (discrete_shellable h)
        (fun _ hs => (card_le_card hs.2.1).trans hl)
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < #A)
    have hh (B : Finset V) (hb : B ⊂ A) (k) := ih B hb
      (fun x hx y hy => h x (hb.1 hx) y (hb.1 hy)) k
    apply shellable_layer (v := v)
    · rw [delete_vertex]
      exact hh _ (erase_ssubset hv) n
    · rw [link_vertex G hv]
      refine hh _ ⟨fun _ hy => (mem_remaining.mp hy).1,fun e => ?_⟩ _
      exact (mem_remaining.mp (e hv)).2.1 rfl
    intro t ht he hvt
    obtain ⟨x,hx,hxt⟩ := (ssubset_iff_of_subset ht.2.1).mp
      ⟨ht.2.1,fun e => by have := card_le_card e; omega⟩
    have hsub := (erase_subset v t).trans ht.2.1
    have hu : insert x (t.erase v) ⊆ A := insert_subset hx hsub
    refine ⟨_,⟨insert_nonempty _ _,hu,fun y hy z hz => h _ (hu hy) _ (hu hz)⟩,?_,?_,
      subset_insert x (t.erase v)⟩
    · rw [card_insert_of_notMem (fun e => hxt (mem_of_mem_erase e)),card_erase_add_one hvt,he]
    · simp [show v ≠ x from fun e => hxt (e ▸ hvt)]

theorem Decomposable.layer_shellable (h : Decomposable G A) (n : ℕ) :
    IsNonpureShellable (layer (indPre G A) n) := by
  induction h generalizing n with
  | discrete h => exact discrete_layer h n
  | @shed A v hv hs _ _ ih il =>
    apply shellable_layer (v := v)
    · rw [delete_vertex]
      exact ih n
    · rw [link_vertex G hv]
      exact il _
    rintro t ht rfl hvt
    exact hs.replace ht hvt

theorem Decomposable.sequential (R : Type*) [CommRing R] (h : Decomposable G A) :
    Sequential R (indPre G A) := fun n => cm_layer_of_shellable (h.layer_shellable n)

/-- Theorem 1 of R. Woodroofe, arXiv:0810.0311. The induced graph on `A` has only
triangles and pentagons as chordless cycles. Its independence complex is vertex
decomposable, shellable and sequentially Cohen–Macaulay over every commutative ring. -/
theorem Allowed.conclusions (R : Type*) [CommRing R] (h : Allowed G A) :
    Decomposable G A ∧ IsNonpureShellable (indPre G A) ∧ Sequential R (indPre G A) :=
  ⟨h.decomposable,h.decomposable.shellable,h.decomposable.sequential R⟩

end TopComb.FlagObstructions
