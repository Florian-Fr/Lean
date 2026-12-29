module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fintype

/-!
# Pairs of disjoint sets and chains of subsets

Let `Q` be a set with `q` elements and let `p = ⌊q / 2⌋`.

* `exists_disjoint_pairs`: the sets with `p` elements can be arranged in disjoint pairs, except for
  at most one set. So all of them occur in `n` pairs if their number is at most `2 n`.
* `exists_injective_superset`, `exists_injective_disjoint`: distinct supersets with one more
  element, and distinct disjoint sets, by Hall's theorem.
* `exists_chain_map`: every set with at most `p` elements can be extended to a set with `p`
  elements, such that the sets with the same extension form a chain.

If `q` is even, the pairs consist of a set and its complement. If `q` is odd, the first statement
says that the odd graph has a matching that leaves out at most one vertex. This follows from the
lemma of T. Gallai (`IsInseparable.trans`): let every vertex of a finite graph be left out by some
maximum matching. Then the relation that no maximum matching leaves out both of two different
vertices is transitive.

## References

* J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, Monatsh. Math. 73 (1969), 7–30.
* T. Gallai, *Neuer Beweis eines Tutte'schen Satzes*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 8
  (1963), 135–139.
-/

@[expose] public section

open Finset

namespace TopComb.RadonPartitions

/-! ### Maximum matchings -/

section Matching

variable {V : Type*} [Fintype V] [DecidableEq V] {r : V → V → Prop} {f : V → V} {u v t : V}

/-- A matching of the graph with the symmetric relation `r`, as an involution. The fixed points are
the vertices that the matching leaves out. -/
def IsMatchingMap (r : V → V → Prop) (f : V → V) : Prop :=
  Function.Involutive f ∧ ∀ v, f v ≠ v → r v (f v)

/-- The vertices that a matching leaves out. -/
def leftOut (f : V → V) : Finset V := univ.filter fun v ↦ f v = v

omit [Fintype V] [DecidableEq V] in
theorem isMatchingMap_id (r : V → V → Prop) : IsMatchingMap r id :=
  ⟨fun _ ↦ rfl, fun _ h ↦ absurd rfl h⟩

/-- A matching that leaves out the least possible number of vertices. -/
def IsMaxMatchingMap (r : V → V → Prop) (f : V → V) : Prop :=
  IsMatchingMap r f ∧ ∀ g, IsMatchingMap r g → #(leftOut f) ≤ #(leftOut g)

theorem exists_isMaxMatchingMap (r : V → V → Prop) : ∃ f, IsMaxMatchingMap r f := by
  classical
  obtain ⟨f, hf, hmin⟩ := exists_min_image (univ.filter (IsMatchingMap r)) (fun f ↦ #(leftOut f))
    ⟨id, mem_filter.2 ⟨mem_univ _, isMatchingMap_id r⟩⟩
  exact ⟨f, (mem_filter.1 hf).2, fun g hg ↦ hmin g (mem_filter.2 ⟨mem_univ _, hg⟩)⟩

/-- No maximum matching leaves out both of the vertices `u` and `v`, or `u = v`. -/
def IsInseparable (r : V → V → Prop) (u v : V) : Prop :=
  ∀ f, IsMaxMatchingMap r f → f u = u → f v = v → u = v

/-- Adjacent vertices are not both left out by a maximum matching. -/
theorem IsInseparable.of_adj (hr : ∀ {u v}, r u v → r v u) (h : r u v) : IsInseparable r u v := by
  intro f hf hu hv
  by_contra hne
  let g : V → V := fun w ↦ if w = u then v else if w = v then u else f w
  have hinv : ∀ w, f (f w) = w := hf.1.1
  have hg : IsMatchingMap r g := by
    refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
    · have := hinv w
      grind
    · have h1 := hf.1.2 w
      have := hr h
      grind
  have h1 : leftOut g ⊂ leftOut f := by
    refine (ssubset_iff_of_subset fun w hw ↦ ?_).2 ⟨u, ?_, ?_⟩
    · simp only [leftOut, mem_filter, mem_univ, true_and, g] at hw ⊢
      grind
    · simpa [leftOut] using hu
    · simpa [leftOut, g] using Ne.symm hne
  exact absurd (hf.2 g hg) (not_le.2 (card_lt_card h1))

/-- **Gallai's lemma**: let every vertex of a graph be left out by some maximum matching. Then the
relation that no maximum matching leaves out two different vertices `u` and `v` is transitive. -/
theorem IsInseparable.trans (hr : ∀ {u v}, r u v → r v u)
    (hall : ∀ t, ∃ f, IsMaxMatchingMap r f ∧ f t = t)
    (hut : IsInseparable r u t) (htv : IsInseparable r t v) : IsInseparable r u v := by
  classical
  intro M hM hMu hMv
  by_contra huv
  have hMt : M t ≠ t := fun h ↦ huv ((hut M hM hMu h).trans (htv M hM h hMv))
  -- A maximum matching without `t` that has as many edges as possible in common with `M`.
  let common (N : V → V) : Finset V := univ.filter fun w ↦ M w ≠ w ∧ N w = M w
  obtain ⟨N, hN, hmax⟩ := exists_max_image
    (univ.filter fun N ↦ IsMaxMatchingMap r N ∧ N t = t) (fun N ↦ #(common N)) (by
      obtain ⟨f, hf⟩ := hall t
      exact ⟨f, mem_filter.2 ⟨mem_univ _, hf⟩⟩)
  obtain ⟨hN, hNt⟩ := (mem_filter.1 hN).2
  have hNu : N u ≠ u := fun h ↦ hMt (hut N hN h hNt ▸ hMu)
  have hNv : N v ≠ v := fun h ↦ hMt ((htv N hN hNt h).symm ▸ hMv)
  -- There is a second vertex `x` that is left out by `N` and not by `M`.
  obtain ⟨x, hx, hxt⟩ : ∃ x ∈ leftOut N \ leftOut M, x ≠ t := by
    refine exists_mem_ne ?_ t
    have h1 : #(leftOut N) = #(leftOut M) := le_antisymm (hN.2 M hM.1) (hM.2 N hN.1)
    have h2 : 1 < #(leftOut M \ leftOut N) := one_lt_card.2
      ⟨u, by simp [leftOut, hMu, hNu], v, by simp [leftOut, hMv, hNv], huv⟩
    have h3 := card_sdiff_add_card_inter (leftOut N) (leftOut M)
    have h4 := card_sdiff_add_card_inter (leftOut M) (leftOut N)
    rw [inter_comm] at h4
    lia
  simp only [leftOut, mem_sdiff, mem_filter, mem_univ, true_and] at hx
  obtain ⟨hNx, hMx⟩ := hx
  have hMi : ∀ w, M (M w) = w := hM.1.1
  have hNi : ∀ w, N (N w) = w := hN.1.1
  have hrx : r x (M x) := hM.1.2 x hMx
  have hNy : N (M x) ≠ M x := fun h ↦
    hMx (IsInseparable.of_adj hr hrx N hN hNx h).symm
  -- Replace the edge at `y = M x` by the edge between `x` and `y`.
  let N' : V → V := fun w ↦
    if w = x then M x else if w = M x then x else if w = N (M x) then w else N w
  have hN' : IsMatchingMap r N' := by
    refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
    · have h1 := hNi w
      have h2 := hNi (M x)
      grind
    · have h1 := hN.1.2 w
      have h2 := hr hrx
      grind
  have hcard : #(leftOut N') ≤ #(leftOut N) := by
    have h1 : leftOut N' ⊆ insert (N (M x)) ((leftOut N).erase x) := fun w hw ↦ by
      simp only [leftOut, mem_insert, mem_erase, mem_filter, mem_univ, true_and] at hw ⊢
      grind
    have h2 : x ∈ leftOut N := by simpa [leftOut] using hNx
    have h3 := (card_le_card h1).trans (card_insert_le _ _)
    rw [card_erase_of_mem h2] at h3
    have := card_pos.2 ⟨x, h2⟩
    lia
  have hN'max : IsMaxMatchingMap r N' := ⟨hN', fun g hg ↦ hcard.trans (hN.2 g hg)⟩
  have hN't : N' t = t := by grind
  have h1 : common N ⊂ common N' := by
    refine (ssubset_iff_of_subset fun w hw ↦ ?_).2 ⟨x, ?_, ?_⟩
    · simp only [common, mem_filter, mem_univ, true_and, N'] at hw ⊢
      have h2 := hMi w
      have h3 := hNi (M x)
      have h4 := hMi x
      grind
    · simp only [common, mem_filter, mem_univ, true_and, N']
      grind
    · simp only [common, mem_filter, mem_univ, true_and]
      grind
  exact absurd (hmax N' (mem_filter.2 ⟨mem_univ _, hN'max, hN't⟩)) (not_le.2 (card_lt_card h1))

/-- An automorphism of the graph transports maximum matchings. -/
theorem IsMaxMatchingMap.conj (hf : IsMaxMatchingMap r f) (e : Equiv.Perm V)
    (he : ∀ u v, r u v → r (e u) (e v)) : IsMaxMatchingMap r fun v ↦ e (f (e.symm v)) := by
  refine ⟨⟨fun v ↦ ?_, fun v hv ↦ ?_⟩, fun g hg ↦ ?_⟩
  · have := hf.1.1 (e.symm v)
    simp [this]
  · have := he _ _ (hf.1.2 (e.symm v) fun h ↦ hv (by simp [h]))
    rwa [Equiv.apply_symm_apply] at this
  · refine le_trans (le_of_eq ?_) (hf.2 g hg)
    have h : leftOut (fun v ↦ e (f (e.symm v))) = (leftOut f).map e.toEmbedding := by
      ext v
      simp [leftOut, mem_map_equiv, Equiv.eq_symm_apply]
    rw [h, card_map]

/-- If a matching leaves out at most one vertex, then the vertices are covered by `n` pairs, where
`2 n` is at least the number of vertices. -/
theorem exists_representatives (hf : Function.Involutive f) (h1 : #(leftOut f) ≤ 1) {n : ℕ}
    (hn : Fintype.card V ≤ 2 * n) [Nonempty V] :
    ∃ g : Fin n → V, ∀ v, ∃ j, v = g j ∨ v = f (g j) := by
  classical
  let e := Fintype.equivFin V
  let R : Finset V := univ.filter fun v ↦ e v ≤ e (f v)
  have hR : 2 * #R = Fintype.card V + #(leftOut f) := by
    have h2 : #(univ.filter fun v ↦ e (f v) ≤ e v) = #R := by
      refine card_bij' (fun v _ ↦ f v) (fun v _ ↦ f v) ?_ ?_ (fun v _ ↦ hf v) fun v _ ↦ hf v
      · intro v hv
        simpa [R, hf v] using hv
      · intro v hv
        simpa [R, hf v] using hv
    have h3 := card_union_add_card_inter R (univ.filter fun v ↦ e (f v) ≤ e v)
    have h4 : R ∪ univ.filter (fun v ↦ e (f v) ≤ e v) = univ :=
      eq_univ_of_forall fun v ↦ by simpa [R] using le_total (e v) (e (f v))
    have h5 : R ∩ univ.filter (fun v ↦ e (f v) ≤ e v) = leftOut f := by
      ext v
      simp only [R, leftOut, mem_inter, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ e.injective (le_antisymm h.2 h.1), fun h ↦ by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
    rw [h4, h5, h2, card_univ] at h3
    lia
  have hRn : #R ≤ n := by lia
  let e' := R.equivFin
  let v₀ := Classical.arbitrary V
  refine ⟨fun j ↦ if h : (j : ℕ) < #R then e'.symm ⟨j, h⟩ else v₀, fun v ↦ ?_⟩
  have key : ∀ v ∈ R, ∃ j : Fin n, v = if h : (j : ℕ) < #R then (e'.symm ⟨j, h⟩ : V) else v₀ := by
    intro v hv
    refine ⟨⟨e' ⟨v, hv⟩, (e' ⟨v, hv⟩).2.trans_le hRn⟩, ?_⟩
    simp
  rcases le_total (e v) (e (f v)) with h | h
  · obtain ⟨j, hj⟩ := key v (mem_filter.2 ⟨mem_univ _, h⟩)
    exact ⟨j, .inl hj⟩
  · obtain ⟨j, hj⟩ := key (f v) (mem_filter.2 ⟨mem_univ _, by rwa [hf v]⟩)
    refine ⟨j, .inr ?_⟩
    dsimp only
    rw [← hj, hf v]

end Matching

/-! ### Disjoint pairs of sets -/

section Pairs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The sets with `⌊q / 2⌋` elements of a set with `q` elements have a matching by disjoint sets
that leaves out at most one set. -/
theorem exists_isMatchingMap_disjoint (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ f : {s : Finset α // #s = Fintype.card α / 2} → {s : Finset α // #s = Fintype.card α / 2},
      IsMatchingMap (fun s t ↦ Disjoint s.1 t.1) f ∧ #(leftOut f) ≤ 1 := by
  set p := Fintype.card α / 2 with hp
  rcases Nat.even_or_odd' (Fintype.card α) with ⟨k, hk | hk⟩
  · refine ⟨fun s ↦ ⟨s.1ᶜ, by rw [card_compl, s.2]; lia⟩, ⟨fun s ↦ Subtype.ext (compl_compl _),
      fun s _ ↦ disjoint_compl_right⟩, card_le_one.2 fun s hs t ht ↦ ?_⟩
    have key : ∀ s : {s : Finset α // #s = p}, s ∈ leftOut (fun s : {s : Finset α // #s = p} ↦
        ⟨s.1ᶜ, by rw [card_compl, s.2]; lia⟩) → s.1 = ∅ := fun s hs ↦ by
      have h : s.1ᶜ = s.1 := congrArg Subtype.val (mem_filter.1 hs).2
      have h2 := inter_compl s.1
      rwa [h, inter_self] at h2
    exact Subtype.ext ((key s hs).trans (key t ht).symm)
  let r : {s : Finset α // #s = p} → {s : Finset α // #s = p} → Prop := fun s t ↦ Disjoint s.1 t.1
  have hr : ∀ {s t}, r s t → r t s := fun h ↦ h.symm
  obtain ⟨f, hf⟩ := exists_isMaxMatchingMap r
  refine ⟨f, hf.1, ?_⟩
  rcases (leftOut f).eq_empty_or_nonempty with h | ⟨s₀, hs₀⟩
  · simp [h]
  -- Every set is left out by some maximum matching.
  have hall : ∀ t, ∃ f, IsMaxMatchingMap r f ∧ f t = t := by
    intro t
    let e₀ : {x // x ∈ s₀.1} ≃ {x // x ∈ t.1} := Fintype.equivOfCardEq (by simp [s₀.2, t.2])
    let σ : Equiv.Perm α := e₀.extendSubtype
    have hσ : s₀.1.map σ.toEmbedding = t.1 := by
      refine eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [card_map, s₀.2, t.2])
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      exact e₀.extendSubtype_mem y hy
    let e : Equiv.Perm {s : Finset α // #s = p} := σ.finsetCongr.subtypeEquiv fun s ↦ by simp
    have he : e s₀ = t := Subtype.ext hσ
    refine ⟨_, hf.conj e fun s s' h ↦ ?_, ?_⟩
    · exact (disjoint_map σ.toEmbedding).2 h
    · rw [show e.symm t = s₀ by rw [← he, Equiv.symm_apply_apply], (mem_filter.1 hs₀).2, he]
  have hinsep : ∀ m, ∀ s t : {s : Finset α // #s = p}, #(s.1 \ t.1) = m → IsInseparable r s t := by
    intro m
    induction m with
    | zero =>
      intro s t h f _ _ _
      exact Subtype.ext (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h))
        (by rw [s.2, t.2]))
    | succ m ih =>
      intro s t h
      obtain ⟨a, ha⟩ := card_pos.1 (by lia : 0 < #(s.1 \ t.1))
      have h2 : #(t.1 \ s.1) = #(s.1 \ t.1) := card_sdiff_comm (by rw [s.2, t.2])
      obtain ⟨b, hb⟩ := card_pos.1 (by lia : 0 < #(t.1 \ s.1))
      rw [mem_sdiff] at ha hb
      let s' : {s : Finset α // #s = p} := ⟨insert b (s.1.erase a), by
        have := card_pos.2 ⟨a, ha.1⟩
        rw [card_insert_of_notMem fun h ↦ hb.2 (mem_of_mem_erase h), card_erase_of_mem ha.1, s.2]
        have := s.2
        lia⟩
      let c : {s : Finset α // #s = p} := ⟨(insert b s.1)ᶜ, by
        rw [card_compl, card_insert_of_notMem hb.2, s.2]
        lia⟩
      have h3 : r s c := disjoint_compl_right.mono_left (subset_insert _ _)
      have h4 : r c s' := disjoint_compl_left.mono_right (insert_subset_insert _ (erase_subset _ _))
      have h5 : s'.1 \ t.1 = (s.1 \ t.1).erase a := by
        ext x
        simp only [s', mem_sdiff, mem_insert, mem_erase]
        grind
      refine ((IsInseparable.of_adj hr h3).trans hr hall (.of_adj hr h4)).trans hr hall (ih s' t ?_)
      rw [h5, card_erase_of_mem (mem_sdiff.2 ha), h, Nat.add_sub_cancel]
  exact card_le_one.2 fun s hs t ht ↦
    hinsep _ s t rfl f hf (mem_filter.1 hs).2 (mem_filter.1 ht).2

/-- **Disjoint pairs of sets**: let `α` have `q` elements and let `p = ⌊q / 2⌋`. If the number of
sets with `p` elements is at most `2 n`, then all these sets occur in `n` pairs of disjoint sets
with `p` elements. -/
theorem exists_disjoint_pairs {n : ℕ}
    (hn : (Fintype.card α).choose (Fintype.card α / 2) ≤ 2 * n) :
    ∃ A B : Fin n → Finset α, (∀ j, Disjoint (A j) (B j)) ∧
      ∀ s : Finset α, #s = Fintype.card α / 2 → ∃ j, s = A j ∨ s = B j := by
  obtain ⟨f, hf, hf1⟩ := exists_isMatchingMap_disjoint α
  have hcard : Fintype.card {s : Finset α // #s = Fintype.card α / 2} =
      (Fintype.card α).choose (Fintype.card α / 2) := Fintype.card_finset_len _
  have : Nonempty {s : Finset α // #s = Fintype.card α / 2} := Fintype.card_pos_iff.1
    (hcard ▸ Nat.choose_pos (Nat.div_le_self _ _))
  obtain ⟨g, hg⟩ := exists_representatives hf.1 hf1 (hcard.trans_le hn)
  refine ⟨fun j ↦ g j, fun j ↦ if f (g j) = g j then ∅ else f (g j), fun j ↦ ?_, fun s hs ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact disjoint_empty_right _
    · exact hf.2 _ h
  · obtain ⟨j, hj | hj⟩ := hg ⟨s, hs⟩
    · exact ⟨j, .inl (congrArg Subtype.val hj)⟩
    · by_cases h : f (g j) = g j
      · exact ⟨j, .inl (congrArg Subtype.val (hj.trans h))⟩
      · refine ⟨j, .inr ?_⟩
        dsimp only
        rw [ite_eq_right h, ← hj]

/-! ### Extension to sets of half the size -/

/-- **Distinct supersets** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*,
Hilfssatz 1, formula (7.1)): the sets with `k` elements have distinct supersets with `k + 1`
elements if `2 k < q`. -/
theorem exists_injective_superset {k : ℕ} (hk : 2 * k + 1 ≤ Fintype.card α) :
    ∃ f : {s : Finset α // #s = k} → Finset α, Function.Injective f ∧
      ∀ s, s.1 ⊆ f s ∧ #(f s) = k + 1 := by
  classical
  let t : {s : Finset α // #s = k} → Finset (Finset α) := fun s ↦
    univ.filter fun u ↦ s.1 ⊆ u ∧ #u = k + 1
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 fun S ↦ by
    have h := card_mul_le_card_mul (s := S) (t := S.biUnion t) (m := k + 1) (n := k + 1)
      (fun s u ↦ s.1 ⊆ u) (fun s hs ↦ ?_) fun u hu ↦ ?_
    · exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos k)
    · have h1 : (s.1ᶜ).image (fun a ↦ insert a s.1) ⊆ (S.biUnion t).bipartiteAbove
          (fun s u ↦ s.1 ⊆ u) s := fun u hu ↦ by
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
        refine mem_filter.2 ⟨mem_biUnion.2 ⟨s, hs, mem_filter.2
          ⟨mem_univ _, subset_insert _ _, ?_⟩⟩, subset_insert _ _⟩
        rw [card_insert_of_notMem (mem_compl.1 ha), s.2]
      refine le_trans ?_ (card_le_card h1)
      rw [card_image_of_injOn, card_compl, s.2]
      · lia
      · intro a ha b hb hab
        have h2 : a ∈ insert b s.1 := by
          have : insert a s.1 = insert b s.1 := hab
          exact this ▸ mem_insert_self a s.1
        exact (mem_insert.1 h2).resolve_right (mem_compl.1 ha)
    · obtain ⟨s, -, hu⟩ := mem_biUnion.1 hu
      have hu := (mem_filter.1 hu).2.2
      have h1 : ((S.bipartiteBelow (fun s u ↦ s.1 ⊆ u) u).map (Function.Embedding.subtype _)) ⊆
          u.powersetCard k := fun v hv ↦ by
        obtain ⟨s, hs, rfl⟩ := mem_map.1 hv
        exact mem_powersetCard.2 ⟨(mem_filter.1 hs).2, s.2⟩
      have h2 := card_le_card h1
      rwa [card_map, card_powersetCard, hu, Nat.choose_succ_self_right] at h2
  exact ⟨f, hf, fun s ↦ (mem_filter.1 (hft s)).2⟩

/-- **Distinct disjoint sets** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*,
Hilfssatz 1, formula (7.2)): let `a` be one of `q` elements and `2 p ≤ q`. The sets with `p`
elements that contain `a` have distinct disjoint sets with `p` elements. -/
theorem exists_injective_disjoint {p : ℕ} (hp : 2 * p ≤ Fintype.card α) (a : α) :
    ∃ f : {s : Finset α // #s = p ∧ a ∈ s} → Finset α, Function.Injective f ∧
      ∀ s, Disjoint s.1 (f s) ∧ #(f s) = p := by
  classical
  let t : {s : Finset α // #s = p ∧ a ∈ s} → Finset (Finset α) := fun s ↦ s.1ᶜ.powersetCard p
  have ht : ∀ s u, u ∈ t s ↔ Disjoint s.1 u ∧ #u = p := fun s u ↦ by
    rw [mem_powersetCard, subset_compl_comm, le_compl_iff_disjoint_right]
  have hchoose : (Fintype.card α - p - 1).choose (p - 1) ≤ (Fintype.card α - p).choose p := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · simp
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show p + 1 ≤ Fintype.card α - (p + 1) by lia)
      rw [show 0 + p + 1 = p + 1 by lia, hm, show p + 1 + m - 1 = p + m by lia,
        show p + 1 + m = p + m + 1 by lia, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 fun S ↦ by
    have h := card_mul_le_card_mul (s := S) (t := S.biUnion t) (m := (Fintype.card α - p).choose p)
      (n := (Fintype.card α - p - 1).choose (p - 1))
      (fun s u ↦ Disjoint s.1 u) (fun s hs ↦ ?_) fun u hu ↦ ?_
    · refine Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _ hchoose)) ?_
      exact Nat.choose_pos (by lia)
    · have h1 : #(t s) = (Fintype.card α - p).choose p := by
        rw [card_powersetCard, card_compl, s.2.1]
      rw [← h1]
      exact card_le_card fun u hu ↦ mem_filter.2 ⟨mem_biUnion.2 ⟨s, hs, hu⟩, ((ht s u).1 hu).1⟩
    · obtain ⟨s, -, hu⟩ := mem_biUnion.1 hu
      obtain ⟨hsu, hu⟩ := (ht s u).1 hu
      have hau : a ∈ uᶜ := mem_compl.2 (Finset.disjoint_left.1 hsu s.2.2)
      have h1 : ((S.bipartiteBelow (fun s u ↦ Disjoint s.1 u) u).image fun s ↦ s.1.erase a) ⊆
          (uᶜ.erase a).powersetCard (p - 1) := fun v hv ↦ by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
        refine mem_powersetCard.2 ⟨erase_subset_erase a ?_, by rw [card_erase_of_mem s.2.2, s.2.1]⟩
        exact subset_compl_iff_disjoint_right.2 (mem_filter.1 hs).2
      have h2 := card_le_card h1
      rwa [card_image_of_injOn fun s _ s' _ h ↦ ?_, card_powersetCard, card_erase_of_mem hau,
        card_compl, hu] at h2
      have h : s.1.erase a = s'.1.erase a := h
      exact Subtype.ext (by rw [← insert_erase s.2.2, h, insert_erase s'.2.2])
  exact ⟨f, hf, fun s ↦ (ht _ _).1 (hft s)⟩

/-- **Extension to sets of half the size**: let `α` have `q` elements and let `p ≤ q / 2`. The sets
with at most `p` elements can be extended to sets with `p` elements such that any two sets with the
same extension are contained in one another. -/
theorem exists_chain_map {p : ℕ} (hp : 2 * p ≤ Fintype.card α) :
    ∃ Φ : Finset α → Finset α, (∀ s, #s ≤ p → s ⊆ Φ s ∧ #(Φ s) = p) ∧
      ∀ s t, #s ≤ p → #t ≤ p → Φ s = Φ t → s ⊆ t ∨ t ⊆ s := by
  classical
  have h : ∀ k, ∃ f : Finset α → Finset α, k < p →
      (∀ s, #s = k → s ⊆ f s ∧ #(f s) = k + 1) ∧ ∀ s t, #s = k → #t = k → f s = f t → s = t := by
    intro k
    by_cases hk : k < p
    · obtain ⟨f, hf, hf'⟩ := exists_injective_superset (α := α) (k := k) (by lia)
      refine ⟨fun s ↦ if h : #s = k then f ⟨s, h⟩ else ∅, fun _ ↦ ⟨fun s hs ↦ ?_,
        fun s t hs ht hst ↦ ?_⟩⟩
      · simpa [hs] using hf' ⟨s, hs⟩
      · simp only [hs, ht, dite_true] at hst
        exact congrArg Subtype.val (hf hst)
    · exact ⟨id, fun h ↦ absurd h hk⟩
  choose f hf using h
  let ψ : Finset α → Finset α := fun s ↦ f #s s
  have h1 : ∀ m s, #s + m ≤ p → s ⊆ ψ^[m] s ∧ #(ψ^[m] s) = #s + m := by
    intro m
    induction m with
    | zero => exact fun s _ ↦ ⟨subset_rfl, rfl⟩
    | succ m ih =>
      intro s hs
      obtain ⟨h2, h3⟩ := ih s (by lia)
      obtain ⟨h4, h5⟩ := (hf #(ψ^[m] s) (by lia)).1 _ rfl
      rw [Function.iterate_succ_apply']
      exact ⟨h2.trans h4, by rw [h5, h3]; lia⟩
  have h2 : ∀ m s t, #s = #t → #s + m ≤ p → ψ^[m] s = ψ^[m] t → s = t := by
    intro m
    induction m with
    | zero => exact fun s t _ _ h ↦ h
    | succ m ih =>
      intro s t hst hs h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have h3 := (h1 m s (by lia)).2
      have h4 := (h1 m t (by lia)).2
      refine ih s t hst (by lia) ((hf (#s + m) (by lia)).2 _ _ h3 (by lia) ?_)
      simp only [ψ, h3, h4, ← hst] at h
      exact h
  have key : ∀ s t, #s ≤ #t → #t ≤ p → ψ^[p - #s] s = ψ^[p - #t] t → s ⊆ t := by
    intro s t hst ht h
    obtain ⟨h3, h4⟩ := h1 (#t - #s) s (by lia)
    rw [show p - #s = (p - #t) + (#t - #s) by lia, Function.iterate_add_apply] at h
    rwa [h2 (p - #t) _ t (by lia) (by lia) h] at h3
  refine ⟨fun s ↦ ψ^[p - #s] s, fun s hs ↦ ?_, fun s t hs ht h ↦ ?_⟩
  · obtain ⟨h3, h4⟩ := h1 (p - #s) s (by lia)
    exact ⟨h3, by lia⟩
  · rcases le_total #s #t with hst | hst
    · exact .inl (key s t hst ht h)
    · exact .inr (key t s hst hs h.symm)

end Pairs

end TopComb.RadonPartitions
