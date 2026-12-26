module

public import TopComb.Greedoids.BasisGraph
public import TopComb.PolygonComplexes.SimplyConnected

/-!
# Basis complexes of greedoids of rank at most two

The *basis complex* of a greedoid arises from the basis graph by attaching a 2-cell along every
triangle of the first and second kind and along every square.

* `TopComb.Greedoids.isConnBelow_basisComplex_of_rank_le_two`: **the basis complex of a 2-connected
  greedoid of rank at most two is connected and simply connected.**

For the proof in rank two let `B₀ = {x₀, y₀}` be a base such that `{x₀}` and `{y₀}` are feasible.
For a base `B` consider the walks from `B₀` to `B` through a base `{s, p}` with `s ∈ B₀`, `p ∈ B`
and feasible sets `{s}` and `{p}`: the bases in the first part contain `s`, and the bases in the
second part contain `p`. By (G3) there is such a walk for every `p`, and any two of them are
homotopic.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872, p. 1831.
-/

@[expose] public section

open Finset TopComb.PolygonComplexes TauCeti.AbstractSimplicialComplex TopologicalSpace

namespace TopComb.Greedoids

open Greedoid SimpleGraph

variable {E : Type*} [DecidableEq E] [Finite E] {F : Greedoid E}

/-- **The poset of closed cells of the basis complex** of a greedoid: the bases, the edges of the
basis graph, and the circuits in `basisCycles`. The basis complex is the realization of its order
complex. -/
abbrev BasisCell (F : Greedoid E) : Type _ := Cell (basisCycles F)

/-- Homotopies of walks in the basis graph across triangles and squares. -/
local notation:50 p " ∼ " q => WalkHomotopic (CellLoop (basisCycles F)) p q

section RankTwo

variable {a b c d : E} {B C D D' : Base F}

theorem eq_pair (hr : F.rank = 2) (hab : a ≠ b) (ha : a ∈ B.1) (hb : b ∈ B.1) : B.1 = {a, b} :=
  (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.2 hb))
    (by rw [B.2.card, hr, card_pair hab])).symm

theorem base_eq (hr : F.rank = 2) (hab : a ≠ b) (ha : a ∈ B.1) (hb : b ∈ B.1) (ha' : a ∈ C.1)
    (hb' : b ∈ C.1) : B = C :=
  Subtype.ext ((eq_pair hr hab ha hb).trans (eq_pair hr hab ha' hb').symm)

/-- Walks through the bases that contain a feasible element. -/
theorem homotopic_star (hr : F.rank = 2) (ha : F.Feasible {a}) {p q : (basisGraph F).Walk B C}
    (hp : ∀ D ∈ p.support, a ∈ D.1) (hq : ∀ D ∈ q.support, a ∈ D.1) : p ∼ q :=
  homotopic_of_forall_subset ha (by rw [hr, card_singleton])
    (fun D hD => singleton_subset_iff.2 (hp D hD)) fun D hD => singleton_subset_iff.2 (hq D hD)

theorem exists_star (hr : F.rank = 2) (ha : F.Feasible {a}) (hB : a ∈ B.1) (hC : a ∈ C.1) :
    ∃ p : (basisGraph F).Walk B C, ∀ D ∈ p.support, a ∈ D.1 := by
  obtain ⟨p, hp⟩ := exists_walk_forall_subset (B := B) (C := C) ha (by rw [hr, card_singleton])
    (singleton_subset_iff.2 hB) (singleton_subset_iff.2 hC)
  exact ⟨p, fun D hD => singleton_subset_iff.1 (hp D hD)⟩

theorem adj_star (hr : F.rank = 2) (ha : F.Feasible {a}) (hB : a ∈ B.1) (hC : a ∈ C.1)
    (hBC : B ≠ C) : (basisGraph F).Adj B C :=
  basisGraph_adj_of_subset ha (by rw [hr, card_singleton]) (singleton_subset_iff.2 hB)
    (singleton_subset_iff.2 hC) hBC

theorem homotopic_star_edge (hr : F.rank = 2) (ha : F.Feasible {a})
    {p : (basisGraph F).Walk B C} (hp : ∀ D ∈ p.support, a ∈ D.1) (h : (basisGraph F).Adj B C) :
    p ∼ .cons h .nil := by
  refine homotopic_star hr ha hp ?_
  have h1 := hp _ p.start_mem_support
  have h2 := hp _ p.end_mem_support
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro D (rfl | rfl)
  exacts [h1, h2]

theorem mem_star_append {p : (basisGraph F).Walk B C} {q : (basisGraph F).Walk C D}
    (hp : ∀ D ∈ p.support, a ∈ D.1) (hq : ∀ D ∈ q.support, a ∈ D.1) :
    ∀ D ∈ (p.append q).support, a ∈ D.1 := fun D hD =>
  ((Walk.mem_support_append_iff _ _).1 hD).elim (hp D) (hq D)

/-- The homotopy across a triangle of the second kind with the bases `B = {a, b}`, `C = {a, c}`,
`D = {b, c}`. -/
theorem homotopic_secondKind (hr : F.rank = 2) (ha : F.Feasible {a}) (hb : F.Feasible {b})
    (hc : F.Feasible {c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {p : (basisGraph F).Walk B C} {q : (basisGraph F).Walk C D} {t : (basisGraph F).Walk B D}
    (hp : ∀ D ∈ p.support, a ∈ D.1) (hq : ∀ D ∈ q.support, c ∈ D.1)
    (ht : ∀ D ∈ t.support, b ∈ D.1) : p.append q ∼ t := by
  have hB := eq_pair hr hab (hp _ p.start_mem_support) (ht _ t.start_mem_support)
  have hC := eq_pair hr hac (hp _ p.end_mem_support) (hq _ q.start_mem_support)
  have hD := eq_pair hr hbc (ht _ t.end_mem_support) (hq _ q.end_mem_support)
  have h₁ : (basisGraph F).Adj B C := adj_star hr ha (hp _ p.start_mem_support)
    (hp _ p.end_mem_support) fun h => by
      have := h ▸ ht _ t.start_mem_support
      simp [hC, hab.symm, hbc] at this
  have h₂ : (basisGraph F).Adj C D := adj_star hr hc (hq _ q.start_mem_support)
    (hq _ q.end_mem_support) fun h => by
      have := h ▸ hp _ p.end_mem_support
      simp [hD, hab, hac] at this
  have h₃ : (basisGraph F).Adj B D := adj_star hr hb (ht _ t.start_mem_support)
    (ht _ t.end_mem_support) fun h => by
      have := h ▸ hp _ p.start_mem_support
      simp [hD, hab, hac] at this
  refine ((homotopic_star_edge hr ha hp h₁).append (homotopic_star_edge hr hc hq h₂)).trans
    (.trans ?_ (homotopic_star_edge hr hb ht h₃).symm)
  exact homotopic_of_triangle (h₃ := h₃.symm) (.inl ⟨B, C, D, h₁, h₂, h₃.symm,
    .inr ⟨∅, a, b, c, F.feasible_empty, by simp [hr], hB, hC, hD⟩, rfl⟩)

/-- The homotopy across a square with the bases `B = {a, c}`, `C = {a, d}`, `D = {b, d}`,
`D' = {b, c}`. -/
theorem homotopic_basisSquare (hr : F.rank = 2) (ha : F.Feasible {a}) (hb : F.Feasible {b})
    (hc : F.Feasible {c}) (hd : F.Feasible {d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {p : (basisGraph F).Walk B C} {q : (basisGraph F).Walk C D} {p' : (basisGraph F).Walk B D'}
    {q' : (basisGraph F).Walk D' D} (hp : ∀ D ∈ p.support, a ∈ D.1)
    (hq : ∀ D ∈ q.support, d ∈ D.1) (hp' : ∀ D ∈ p'.support, c ∈ D.1)
    (hq' : ∀ D ∈ q'.support, b ∈ D.1) : p.append q ∼ p'.append q' := by
  have hB := eq_pair hr hac (hp _ p.start_mem_support) (hp' _ p'.start_mem_support)
  have hC := eq_pair hr had (hp _ p.end_mem_support) (hq _ q.start_mem_support)
  have hD := eq_pair hr hbd (hq' _ q'.end_mem_support) (hq _ q.end_mem_support)
  have hD' := eq_pair hr hbc (hq' _ q'.start_mem_support) (hp' _ p'.end_mem_support)
  have h₁ : (basisGraph F).Adj B C := adj_star hr ha (hp _ p.start_mem_support)
    (hp _ p.end_mem_support) fun h => by
      have := h ▸ hp' _ p'.start_mem_support
      simp [hC, hac.symm, hcd] at this
  have h₂ : (basisGraph F).Adj C D := adj_star hr hd (hq _ q.start_mem_support)
    (hq _ q.end_mem_support) fun h => by
      have := h ▸ hp _ p.end_mem_support
      simp [hD, hab, had] at this
  have h₃ : (basisGraph F).Adj D' D := adj_star hr hb (hq' _ q'.start_mem_support)
    (hq' _ q'.end_mem_support) fun h => by
      have := h ▸ hp' _ p'.end_mem_support
      simp [hD, hbc.symm, hcd] at this
  have h₄ : (basisGraph F).Adj B D' := adj_star hr hc (hp' _ p'.start_mem_support)
    (hp' _ p'.end_mem_support) fun h => by
      have := h ▸ hp _ p.start_mem_support
      simp [hD', hab, hac] at this
  have hBD : B ≠ D := fun h => by
    have := h ▸ hp _ p.start_mem_support
    simp [hD, hab, had] at this
  have hCD : C ≠ D' := fun h => by
    have := h ▸ hp _ p.end_mem_support
    simp [hD', hab, hac] at this
  refine ((homotopic_star_edge hr ha hp h₁).append (homotopic_star_edge hr hd hq h₂)).trans
    (.trans ?_ ((homotopic_star_edge hr hc hp' h₄).append
      (homotopic_star_edge hr hb hq' h₃)).symm)
  exact homotopic_of_square (h₃ := h₃.symm) (h₄ := h₄.symm) hBD hCD
    (.inr ⟨B, C, D, D', h₁, h₂, h₃.symm, h₄.symm, hBD, hCD,
      ⟨∅, a, b, c, d, F.feasible_empty, by simp [hr], hB, hC, hD, hD'⟩, rfl⟩)

/-- A walk through bases that contain `a` is homotopic to every walk that consists of two parts of
this type. -/
theorem homotopic_star_append (hr : F.rank = 2) {s p : E} {M : Base F} (ha : F.Feasible {a})
    (hs : F.Feasible {s}) (hp : F.Feasible {p}) {w : (basisGraph F).Walk B C}
    {w₁ : (basisGraph F).Walk B M} {w₂ : (basisGraph F).Walk M C} (hw : ∀ D ∈ w.support, a ∈ D.1)
    (hw₁ : ∀ D ∈ w₁.support, s ∈ D.1) (hw₂ : ∀ D ∈ w₂.support, p ∈ D.1) : w ∼ w₁.append w₂ := by
  have haB := hw _ w.start_mem_support
  have haC := hw _ w.end_mem_support
  have hsB := hw₁ _ w₁.start_mem_support
  have hsM := hw₁ _ w₁.end_mem_support
  have hpM := hw₂ _ w₂.start_mem_support
  have hpC := hw₂ _ w₂.end_mem_support
  by_cases has : a = s
  · subst has
    by_cases hap : a = p
    · subst hap
      exact homotopic_star hr ha hw (mem_star_append hw₁ hw₂)
    · obtain rfl := base_eq hr hap hsM hpM haC hpC
      have h : w₂ ∼ .nil := homotopic_star hr hp hw₂ (by simpa using hpM)
      have h' := h.symm.append_left w₁
      rw [Walk.append_nil] at h'
      exact (homotopic_star hr ha hw hw₁).trans h'
  by_cases hap : a = p
  · subst hap
    obtain rfl := base_eq hr has haB hsB hpM hsM
    have h : w₁ ∼ .nil := homotopic_star hr hs hw₁ (by simpa using hsM)
    exact (homotopic_star hr ha hw hw₂).trans (h.symm.append_right w₂)
  by_cases hsp : s = p
  · subst hsp
    obtain rfl := base_eq hr has haB hsB haC hpC
    have h1 : w ∼ .nil := homotopic_star hr ha hw (by simpa using haB)
    exact h1.trans (homotopic_star hr hs (by simpa using hsB) (mem_star_append hw₁ hw₂))
  · exact (homotopic_secondKind hr hs ha hp (Ne.symm has) hsp hap hw₁ hw₂ hw).symm

/-- Two walks that consist of two parts, the first part through bases that contain an element `s`
and the second part through bases that contain an element `p`, are homotopic. -/
theorem homotopic_append_append (hr : F.rank = 2) {s p s' p' : E} {M M' : Base F}
    (hs : F.Feasible {s}) (hp : F.Feasible {p}) (hs' : F.Feasible {s'}) (hp' : F.Feasible {p'})
    {w₁ : (basisGraph F).Walk B M} {w₂ : (basisGraph F).Walk M C}
    {w₁' : (basisGraph F).Walk B M'} {w₂' : (basisGraph F).Walk M' C}
    (hw₁ : ∀ D ∈ w₁.support, s ∈ D.1) (hw₂ : ∀ D ∈ w₂.support, p ∈ D.1)
    (hw₁' : ∀ D ∈ w₁'.support, s' ∈ D.1) (hw₂' : ∀ D ∈ w₂'.support, p' ∈ D.1) :
    w₁.append w₂ ∼ w₁'.append w₂' := by
  by_cases hsp : s = p
  · subst hsp
    exact homotopic_star_append hr hs hs' hp' (mem_star_append hw₁ hw₂) hw₁' hw₂'
  by_cases hsp' : s' = p'
  · subst hsp'
    exact (homotopic_star_append hr hs' hs hp (mem_star_append hw₁' hw₂') hw₁ hw₂).symm
  have hsB := hw₁ _ w₁.start_mem_support
  have hsM := hw₁ _ w₁.end_mem_support
  have hpM := hw₂ _ w₂.start_mem_support
  have hpC := hw₂ _ w₂.end_mem_support
  have hsB' := hw₁' _ w₁'.start_mem_support
  have hsM' := hw₁' _ w₁'.end_mem_support
  have hpM' := hw₂' _ w₂'.start_mem_support
  have hpC' := hw₂' _ w₂'.end_mem_support
  by_cases hss : s = s'
  · subst hss
    obtain ⟨t, ht⟩ := exists_star hr hs hsM hsM'
    have h1 : w₁' ∼ w₁.append t := homotopic_star hr hs hw₁' (mem_star_append hw₁ ht)
    refine .trans (.append_left w₁ ?_) ((Walk.append_assoc w₁ t w₂') ▸ (h1.append_right w₂').symm)
    exact homotopic_star_append hr hp hs hp' hw₂ ht hw₂'
  by_cases hpp : p = p'
  · subst hpp
    obtain ⟨t, ht⟩ := exists_star hr hp hpM hpM'
    have h1 : w₂ ∼ t.append w₂' := homotopic_star hr hp hw₂ (mem_star_append ht hw₂')
    refine (h1.append_left w₁).trans ?_
    rw [Walk.append_assoc]
    exact (homotopic_star_append hr hs' hs hp hw₁' hw₁ ht).symm.append_right w₂'
  by_cases h1 : s = p'
  · subst h1
    obtain rfl := base_eq hr hsp hsM hpM hpC' hpC
    obtain rfl := base_eq hr hss hsB hsB' hpM' hsM'
    exact (homotopic_star_append hr hs hs hp hw₁ hw₁ hw₂).symm.trans
      (homotopic_star_append hr hs hs' hs hw₁ hw₁' hw₂')
  by_cases h2 : s' = p
  · subst h2
    obtain rfl := base_eq hr hsp hsM hpM hsB hsB'
    obtain rfl := base_eq hr hsp' hsM' hpM' hpC hpC'
    exact (homotopic_star_append hr hs' hs hs' hw₁' hw₁ hw₂).symm.trans
      (homotopic_star_append hr hs' hs' hp' hw₁' hw₁' hw₂')
  exact homotopic_basisSquare hr hs hp' hs' hp h1 hss hsp (Ne.symm hsp') (Ne.symm hpp) h2
    hw₁ hw₂ hw₁' hw₂'

end RankTwo

/-- In a 2-connected greedoid of rank at most two all walks in the basis graph with the same ends
are homotopic. -/
theorem homotopic_of_rank_le_two (hF : F.IsKConnected 2) (hr : F.rank ≤ 2) {B C : Base F}
    (p q : (basisGraph F).Walk B C) : p ∼ q := by
  rcases Nat.lt_or_ge F.rank 2 with hr1 | hr2
  · exact homotopic_of_forall_subset F.feasible_empty (by rw [card_empty]; omega)
      (fun _ _ => empty_subset _) fun _ _ => empty_subset _
  replace hr := le_antisymm hr hr2
  obtain ⟨B₀, hB₀, -, hc, hI⟩ := hF F.feasible_empty
  rw [sdiff_empty, card_empty, hr] at hc
  let M₀ : Base F := ⟨B₀, isBase_iff.2 ⟨hB₀, hc.trans hr.symm⟩⟩
  have hM₀ : ∀ s ∈ B₀, F.Feasible {s} := fun s hs =>
    hI _ (empty_subset _) (singleton_subset_iff.2 hs)
  have hex : ∀ (B : Base F), ∀ p ∈ B.1, F.Feasible {p} → ∃ (s : E) (M : Base F)
      (w₁ : (basisGraph F).Walk M₀ M) (w₂ : (basisGraph F).Walk M B), F.Feasible {s} ∧
        (∀ D ∈ w₁.support, s ∈ D.1) ∧ ∀ D ∈ w₂.support, p ∈ D.1 := by
    intro B p hpB hp
    by_cases hp₀ : p ∈ B₀
    · obtain ⟨w, hw⟩ := exists_star (B := M₀) hr hp hp₀ hpB
      exact ⟨p, M₀, .nil, w, hp, by simpa using hp₀, hw⟩
    · obtain ⟨s, hs, hsp, h⟩ := F.exists_insert hB₀ hp (by rw [hc, card_singleton]; norm_num)
      let M : Base F := ⟨insert s {p}, isBase_iff.2 ⟨h, by
        rw [card_pair fun h => hsp (mem_singleton.2 h), hr]⟩⟩
      obtain ⟨w₁, hw₁⟩ := exists_star (B := M₀) (C := M) hr (hM₀ s hs) hs (mem_insert_self _ _)
      obtain ⟨w₂, hw₂⟩ := exists_star (B := M) (C := B) hr hp
        (mem_insert_of_mem (mem_singleton_self p)) hpB
      exact ⟨s, M, w₁, w₂, hM₀ s hs, hw₁, hw₂⟩
  have hpt : ∀ B : Base F, ∃ p ∈ B.1, F.Feasible {p} := fun B =>
    exists_singleton B.2.feasible (card_pos.1 (by rw [B.2.card, hr]; norm_num))
  choose p₀ hp₀ hp₀' using hpt
  choose s M w₁ w₂ hs hw₁ hw₂ using hex
  refine homotopic_of_forall_adj (cellLoop_backtrack _)
    (fun B => (w₁ B (p₀ B) (hp₀ B) (hp₀' B)).append (w₂ B (p₀ B) (hp₀ B) (hp₀' B)))
    (fun B C h => ?_) p q
  have h1 : (B.1 ∩ C.1).card = 1 := by
    have := h.2
    omega
  obtain ⟨x, hx⟩ := card_eq_one.1 h1
  have hxf : F.Feasible {x} := hx ▸ h.1
  obtain ⟨hxB, hxC⟩ := mem_inter.1 (hx ▸ mem_singleton_self x)
  refine ((homotopic_append_append hr (hs _ _ _ _) (hp₀' B) (hs B x hxB hxf) hxf (hw₁ _ _ _ _)
    (hw₂ _ _ _ _) (hw₁ B x hxB hxf) (hw₂ B x hxB hxf)).append_right _).trans ?_
  rw [← Walk.append_assoc]
  refine homotopic_append_append hr (hs _ _ _ _) hxf (hs _ _ _ _) (hp₀' C) (hw₁ _ _ _ _)
    (mem_star_append (hw₂ _ _ _ _) ?_) (hw₁ _ _ _ _) (hw₂ _ _ _ _)
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro D (rfl | rfl)
  exacts [hxB, hxC]

/-- **The basis complex of a 2-connected greedoid of rank at most two is connected and simply
connected.** -/
theorem isConnBelow_basisComplex_of_rank_le_two (hF : F.IsKConnected 2) (hr : F.rank ≤ 2) :
    IsConnBelow 2 (orderComplex (BasisCell F)).Realization :=
  (isConnBelow_two_cell_iff isCycleFamily_basisCycles).2
    ⟨connected_basisGraph hF, fun p q => homotopic_of_rank_le_two hF hr p q⟩

end TopComb.Greedoids
