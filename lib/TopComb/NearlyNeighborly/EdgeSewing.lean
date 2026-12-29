module

public import TopComb.NearlyNeighborly.SewingPolytopes

/-!
# Sewing along two edges and missing faces with four vertices

Let `Γ` be the set of faces, including the empty face, of a simplicial `5`-polytope any two of whose
vertices are joined by an edge. Let `{a, b, c, d}` be a face, and let a new vertex be placed beyond
the facets that contain `a, b` but not both `c` and `d`, and beneath the other facets. The faces of
the new polytope form the set `edgeSew Γ a b c d`. Assume that `{a, b, x}` is a face for every
vertex `x` and that no missing face with four vertices contains `a` and `b`. Then the missing faces
with four vertices of the new polytope can be counted. Call a triangle `t ∈ Γ` *open* for `{a, b}`
if `t ∪ {a, b}` is not a face, but `s ∪ {a, b}` is a face for every edge `s` of `t`. The two
vertices `p, q` for which `{a, b, c, d, p}` and `{a, b, c, d, q}` are facets are the *apexes* of
`{c, d}`.

* `TopComb.NearlyNeighborly.IsUniversalEdge`: the conditions for `a, b`.
* `TopComb.NearlyNeighborly.IsUniversalEdge.edgeSew`: they hold again for `b` and the new vertex.
* `TopComb.NearlyNeighborly.isOpenTriangle_edgeSew_iff`: the open triangles afterwards are the open
  triangles that do not contain `{c, d}`, and `{a, p, q}` if `{a, b, p, q}` is a face.
* `TopComb.NearlyNeighborly.ncard_isMissingFour_edgeSew`: the number of missing faces with four
  vertices increases by the number of open triangles afterwards.
* `TopComb.NearlyNeighborly.IsLinkEdge.edgeSew`, `TopComb.NearlyNeighborly.IsLinkEdge.persist`: the
  edges in the link of `{a, b}` that can be used for the next steps.
* `TopComb.NearlyNeighborly.HasEdgePair.sew_fst`, `TopComb.NearlyNeighborly.HasEdgePair.sew_snd`:
  the conditions for two edges after a sewing along one of them.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Section 6.
-/

@[expose] public section

open Finset Convex TopComb.Leray TopComb.Polytope TopComb.Polytopes

namespace TopComb.NearlyNeighborly

variable {ι : Type*} [DecidableEq ι] {Γ : Set (Finset ι)} {a b c d p q : ι}

/-! ### The complex after the sewing -/

/-- The faces after a new vertex is placed beyond the facets that contain `a, b` but not both `c`
and `d`. -/
def edgeSew (Γ : Set (Finset ι)) (a b c d : ι) : Set (Finset (Option ι)) :=
  {t | eraseNone t ∈ Γ ∧ ({a, b} ⊆ eraseNone t → eraseNone t ∪ {c, d} ∈ Γ) ∧
    (none ∈ t → eraseNone t ∪ {a, b} ∈ Γ ∧ ¬{c, d} ⊆ eraseNone t)}

theorem map_mem_edgeSew {t : Finset ι} : t.map .some ∈ edgeSew Γ a b c d ↔
    t ∈ Γ ∧ ({a, b} ⊆ t → t ∪ {c, d} ∈ Γ) := by
  rw [edgeSew, Set.mem_ofPred_eq, eraseNone_map_some]
  simp

theorem insertNone_mem_edgeSew {t : Finset ι} : insertNone t ∈ edgeSew Γ a b c d ↔
    t ∈ Γ ∧ ({a, b} ⊆ t → t ∪ {c, d} ∈ Γ) ∧ t ∪ {a, b} ∈ Γ ∧ ¬{c, d} ⊆ t := by
  rw [edgeSew, Set.mem_ofPred_eq, eraseNone_insertNone]
  simp

theorem eq_map_or_eq_insertNone (t : Finset (Option ι)) :
    (∃ s : Finset ι, t = s.map .some) ∨ ∃ s : Finset ι, t = insertNone s := by
  by_cases h : none ∈ t
  · exact Or.inr ⟨eraseNone t, by rw [insertNone_eraseNone, insert_eq_of_mem h]⟩
  · exact Or.inl ⟨eraseNone t, by rw [map_some_eraseNone, erase_eq_of_notMem h]⟩

/-- **The conditions for the edge `{a, b}`.** Any two vertices form an edge, `{a, b, x}` is a face
for every vertex `x`, and no missing face with four vertices contains `a` and `b`. -/
structure IsUniversalEdge (Γ : Set (Finset ι)) (a b : ι) : Prop where
  lower : IsLowerSet Γ
  card_le : ∀ t ∈ Γ, #t ≤ 5
  ne : a ≠ b
  pair : ∀ x y, {x, y} ∈ Γ
  triple : ∀ x, {a, b, x} ∈ Γ
  not_missing : ∀ u : Finset ι, #u = 4 → u ∉ Γ → (∀ x ∈ u, u.erase x ∈ Γ) → ¬{a, b} ⊆ u

/-- The missing faces with four vertices. -/
def IsMissingFour (Γ : Set (Finset ι)) (u : Finset ι) : Prop :=
  #u = 4 ∧ u ∉ Γ ∧ ∀ x ∈ u, u.erase x ∈ Γ

/-- The open triangles for the edge `{a, b}`. -/
def IsOpenTriangle (Γ : Set (Finset ι)) (a b : ι) (t : Finset ι) : Prop :=
  #t = 3 ∧ t ∈ Γ ∧ t ∪ {a, b} ∉ Γ ∧ ∀ x ∈ t, t.erase x ∪ {a, b} ∈ Γ

/-- An edge `{c, d}` in the link of `{a, b}` with its two apexes `p, q`. -/
structure IsLinkEdge (Γ : Set (Finset ι)) (a b c d p q : ι) : Prop where
  nodup : [a, b, c, d, p, q].Nodup
  left : {a, b, c, d, p} ∈ Γ
  right : {a, b, c, d, q} ∈ Γ
  eq_or : ∀ x, {a, b, c, d, x} ∈ Γ → x ∈ ({a, b, c, d, p, q} : Finset ι)

theorem IsOpenTriangle.notMem_left {t : Finset ι} (h : IsOpenTriangle Γ a b t) : a ∉ t := by
  intro ha
  have h1 := h.2.2.2 a ha
  refine h.2.2.1 ?_
  convert h1 using 1
  ext z
  simp only [mem_union, mem_erase, mem_insert, mem_singleton]
  tauto

theorem IsOpenTriangle.notMem_right {t : Finset ι} (h : IsOpenTriangle Γ a b t) : b ∉ t := by
  intro hb
  have h1 := h.2.2.2 b hb
  refine h.2.2.1 ?_
  convert h1 using 1
  ext z
  simp only [mem_union, mem_erase, mem_insert, mem_singleton]
  tauto

private theorem pair_subset_iff {x y : ι} {t : Finset ι} : {x, y} ⊆ t ↔ x ∈ t ∧ y ∈ t := by
  rw [insert_subset_iff, singleton_subset_iff]

/-- A set with three elements that contains `c ≠ d` has a third element. -/
private theorem exists_third {t : Finset ι} (ht : #t = 3) (hcd : {c, d} ⊆ t) :
    ∃ x ∈ t, {c, d} ⊆ t.erase x := by
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ t, x ∉ ({c, d} : Finset ι) := by
    by_contra! h
    have := card_le_card (show t ⊆ {c, d} from h)
    have := card_le_two (a := c) (b := d)
    omega
  exact ⟨x, hx, fun y hy => mem_erase.2 ⟨fun h => hxc (h ▸ hy), hcd hy⟩⟩

/-- **Missing faces that contain the new vertex** correspond to the open triangles that do not
contain `{c, d}`. -/
theorem isMissingFour_insertNone_iff (hΓ : IsLowerSet Γ) {t : Finset ι} :
    IsMissingFour (edgeSew Γ a b c d) (insertNone t) ↔ IsOpenTriangle Γ a b t ∧ ¬{c, d} ⊆ t := by
  have herase : ∀ x, (insertNone t).erase (some x) = insertNone (t.erase x) := fun x => by
    ext z
    cases z <;> simp
  have hnone : (insertNone t).erase none = t.map .some := by
    ext z
    cases z <;> simp
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [card_insertNone] at h1
    have h4 := h3 none none_mem_insertNone
    rw [hnone, map_mem_edgeSew] at h4
    have h5 : ∀ x ∈ t, t.erase x ∪ {a, b} ∈ Γ ∧ ¬{c, d} ⊆ t.erase x := fun x hx => by
      have h := h3 (some x) (some_mem_insertNone.2 hx)
      rw [herase, insertNone_mem_edgeSew] at h
      exact h.2.2
    have h6 : ¬{c, d} ⊆ t := fun h => by
      obtain ⟨x, hx, hcd⟩ := exists_third (by omega) h
      exact (h5 x hx).2 hcd
    refine ⟨⟨by omega, h4.1, fun h => h2 ?_, fun x hx => (h5 x hx).1⟩, h6⟩
    exact insertNone_mem_edgeSew.2 ⟨h4.1, h4.2, h, h6⟩
  · rintro ⟨h, hcd⟩
    have ha := h.notMem_left
    have hab : ∀ s ⊆ t, ¬{a, b} ⊆ s := fun s hs h => ha (hs (h (by simp)))
    refine ⟨by rw [card_insertNone, h.1], fun h' => h.2.2.1 (insertNone_mem_edgeSew.1 h').2.2.1, ?_⟩
    intro z hz
    cases z with
    | none =>
      rw [hnone, map_mem_edgeSew]
      exact ⟨h.2.1, fun h' => absurd h' (hab t subset_rfl)⟩
    | some x =>
      have hx := some_mem_insertNone.1 hz
      rw [herase, insertNone_mem_edgeSew]
      exact ⟨hΓ (erase_subset x t) h.2.1, fun h' => absurd h' (hab _ (erase_subset x t)),
        h.2.2.2 x hx, fun h' => hcd (h'.trans (erase_subset x t))⟩

/-- Subsets of explicit sets. -/
local macro "sset" : tactic =>
  `(tactic| first
    | (simp [insert_subset_iff, *]; done)
    | (intro z; simp only [mem_insert, mem_singleton, mem_union, mem_erase]; tauto)
    | grind)

/-- Pairs that are not contained in an explicit set. -/
local macro "nsset" : tactic =>
  `(tactic| (rw [pair_subset_iff]; simp only [mem_insert, mem_singleton]; grind))

/-- The six elements are pairwise different. -/
theorem IsLinkEdge.ne (h : IsLinkEdge Γ a b c d p q) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ p ∧ a ≠ q ∧ b ≠ c ∧ b ≠ d ∧ b ≠ p ∧ b ≠ q ∧ c ≠ d ∧ c ≠ p ∧
      c ≠ q ∧ d ≠ p ∧ d ≠ q ∧ p ≠ q := by
  have := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at this
  tauto

theorem IsUniversalEdge.mem_of_subset (h : IsUniversalEdge Γ a b) {s t : Finset ι} (hs : s ∈ Γ)
    (hts : t ⊆ s) : t ∈ Γ :=
  h.lower hts hs

theorem IsUniversalEdge.six_notMem (h : IsUniversalEdge Γ a b) (he : IsLinkEdge Γ a b c d p q) :
    {a, b, c, d, p, q} ∉ Γ := fun h1 => by
  have h2 := h.card_le _ h1
  have h3 : #({a, b, c, d, p, q} : Finset ι) = 6 := by
    have := List.toFinset_card_of_nodup he.nodup
    simpa using this
  omega

/-- A set with four elements that contains `a ≠ b` has two further elements. -/
private theorem exists_eq_four {u : Finset ι} (hu : #u = 4) (hab : a ≠ b) (h : {a, b} ⊆ u) :
    ∃ x y, x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ u = {a, b, x, y} := by
  obtain ⟨x, y, hxy, hxu⟩ : ∃ x y, x ≠ y ∧ u \ {a, b} = {x, y} := card_eq_two.1 (by
    rw [card_sdiff_of_subset h, hu, card_pair hab])
  refine ⟨x, y, hxy, ?_⟩
  have := pair_subset_iff.1 h
  grind

private theorem erase_map_some (u : Finset ι) (x : ι) :
    (u.map Function.Embedding.some).erase (some x) = (u.erase x).map Function.Embedding.some := by
  rw [map_erase]
  rfl

/-- **Missing faces without the new vertex.** -/
theorem isMissingFour_map_iff (h : IsUniversalEdge Γ a b) (he : IsLinkEdge Γ a b c d p q)
    {u : Finset ι} : IsMissingFour (edgeSew Γ a b c d) (u.map .some) ↔
      IsMissingFour Γ u ∨ ({a, b, p, q} ∈ Γ ∧ u = {a, b, p, q}) := by
  obtain ⟨hab, hac, had, hap, haq, hbc, hbd, hbp, hbq, hcd, hcp, hcq, hdp, hdq, hpq⟩ := he.ne
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [card_map] at h1
    have h4 : ∀ x ∈ u, u.erase x ∈ Γ ∧ ({a, b} ⊆ u.erase x → u.erase x ∪ {c, d} ∈ Γ) :=
      fun x hx => by
        have h5 := h3 (some x) (mem_map_of_mem _ hx)
        rwa [erase_map_some, map_mem_edgeSew] at h5
    rw [map_mem_edgeSew] at h2
    by_cases hu : u ∈ Γ
    · obtain ⟨h5, h6⟩ : {a, b} ⊆ u ∧ u ∪ {c, d} ∉ Γ := by tauto
      obtain ⟨x, y, hxy, hxa, hxb, hya, hyb, rfl⟩ := exists_eq_four h1 hab h5
      have hx := (h4 y (by simp)).2 (by grind)
      have hy := (h4 x (by simp)).2 (by grind)
      have hx := he.eq_or x (h.mem_of_subset hx (by grind))
      have hy := he.eq_or y (h.mem_of_subset hy (by grind))
      have h7 : ¬({a, b, x, y} ∪ {c, d} : Finset ι) ⊆ {a, b, c, d, p} := fun h7 =>
        h6 (h.lower h7 he.left)
      have h8 : ¬({a, b, x, y} ∪ {c, d} : Finset ι) ⊆ {a, b, c, d, q} := fun h7 =>
        h6 (h.lower h7 he.right)
      have h9 : ({a, b, x, y} : Finset ι) = {a, b, p, q} := by grind
      exact Or.inr ⟨h9 ▸ hu, h9⟩
    · exact Or.inl ⟨h1, hu, fun x hx => (h4 x hx).1⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, rfl⟩)
    · have h4 := h.not_missing u h1 h2 h3
      refine ⟨by rw [card_map, h1], fun h5 => h2 (map_mem_edgeSew.1 h5).1, ?_⟩
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hz
      rw [Function.Embedding.some_apply, erase_map_some, map_mem_edgeSew]
      exact ⟨h3 x hx, fun h5 => absurd (h5.trans (erase_subset _ _)) h4⟩
    · refine ⟨by grind [card_map], fun h5 => ?_, ?_⟩
      · exact h.six_notMem he (h.mem_of_subset ((map_mem_edgeSew.1 h5).2 (by grind))
          (by grind))
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_map.1 hz
        rw [Function.Embedding.some_apply, erase_map_some, map_mem_edgeSew]
        refine ⟨h.lower (erase_subset _ _) h1, fun h5 => ?_⟩
        rw [pair_subset_iff] at h5
        have hx' : x = p ∨ x = q := by grind
        rcases hx' with rfl | rfl
        · exact h.mem_of_subset he.right (by grind)
        · exact h.mem_of_subset he.left (by grind)

/-! ### The conditions after the sewing -/

private theorem pair_eq_insertNone (x : ι) : ({some x, none} : Finset (Option ι)) =
    insertNone {x} := by
  ext z
  cases z <;> simp

/-- **The conditions hold again** for `b` and the new vertex. -/
theorem IsUniversalEdge.edgeSew (h : IsUniversalEdge Γ a b) (he : IsLinkEdge Γ a b c d p q) :
    IsUniversalEdge (edgeSew Γ a b c d) (some b) none := by
  obtain ⟨hab, hac, had, hap, haq, hbc, hbd, hbp, hbq, hcd, hcp, hcq, hdp, hdq, hpq⟩ := he.ne
  have hsome : ∀ x, {x} ∈ Γ := fun x => h.mem_of_subset (h.pair x x) (by simp)
  have h4 : {a, b, c, d} ∈ Γ := h.mem_of_subset he.left (by grind)
  have hvx : ∀ x, insertNone {x} ∈ NearlyNeighborly.edgeSew Γ a b c d := fun x =>
    insertNone_mem_edgeSew.2 ⟨hsome x, fun h' => absurd h' (by nsset),
      h.mem_of_subset (h.triple x) (by sset), by nsset⟩
  have hbx : ∀ x, insertNone {b, x} ∈ NearlyNeighborly.edgeSew Γ a b c d := fun x =>
    insertNone_mem_edgeSew.2 ⟨h.pair b x, fun h' => h.mem_of_subset h4 (by
      rw [pair_subset_iff, mem_insert, mem_singleton] at h'
      grind),
      h.mem_of_subset (h.triple x) (by sset), by nsset⟩
  have hlow : IsLowerSet (NearlyNeighborly.edgeSew Γ a b c d) := by
    intro t s hst ht
    obtain ⟨h1, h2, h3⟩ := ht
    have h5 : eraseNone s ⊆ eraseNone t := eraseNone.monotone hst
    refine ⟨h.lower h5 h1, fun h6 => h.lower (union_subset_union_left h5) (h2 (h6.trans h5)),
      fun h6 => ⟨h.lower (union_subset_union_left h5) (h3 (hst h6)).1,
        fun h7 => (h3 (hst h6)).2 (h7.trans h5)⟩⟩
  refine ⟨hlow, fun t ht => ?_, by simp, fun x y => ?_, fun x => ?_, fun u hu h1 h2 h3 => ?_⟩
  · rcases eq_map_or_eq_insertNone t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [card_map]
      exact h.card_le _ (map_mem_edgeSew.1 ht).1
    · obtain ⟨h1, h2, h3, h5⟩ := insertNone_mem_edgeSew.1 ht
      rw [card_insertNone]
      by_cases hs : {a, b} ⊆ s
      · refine (Nat.succ_le_of_lt (card_lt_card ?_)).trans (h.card_le _ (h2 hs))
        exact ssubset_of_subset_not_subset subset_union_left
          fun h6 => h5 (subset_union_right.trans h6)
      · refine (Nat.succ_le_of_lt (card_lt_card ?_)).trans (h.card_le _ h3)
        exact ssubset_of_subset_not_subset subset_union_left
          fun h6 => hs (subset_union_right.trans h6)
  · cases x with
    | none =>
      cases y with
      | none => exact hlow (a := insertNone {a}) (fun z hz => by
          rw [mem_insert, mem_singleton, or_self] at hz
          exact hz ▸ none_mem_insertNone) (hvx a)
      | some y => rw [pair_comm, pair_eq_insertNone]; exact hvx y
    | some x =>
      cases y with
      | none => rw [pair_eq_insertNone]; exact hvx x
      | some y =>
        rw [show ({some x, some y} : Finset (Option ι)) = ({x, y} : Finset ι).map .some by simp,
          map_mem_edgeSew]
        refine ⟨h.pair x y, fun h5 => h.mem_of_subset h4 ?_⟩
        rw [pair_subset_iff, mem_insert, mem_singleton, mem_insert, mem_singleton] at h5
        clear hsome hvx hbx hlow h4 he h
        grind
  · cases x with
    | none => exact hlow (a := insertNone {b, b}) (fun z hz => by cases z <;> simp_all) (hbx b)
    | some x =>
      refine hlow (a := insertNone {b, x}) (fun z hz => ?_) (hbx x)
      cases z <;> simp_all
  · rcases eq_map_or_eq_insertNone u with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have := h3 (show none ∈ _ by simp)
      simp at this
    · have h5 := (isMissingFour_insertNone_iff h.lower).1 ⟨hu, h1, h2⟩
      exact h5.1.notMem_right (some_mem_insertNone.1 (h3 (by simp)))

private theorem erase_middle {x y : ι} (h1 : x ≠ a) (h2 : x ≠ y) :
    ({a, x, y} : Finset ι).erase x = {a, y} := by
  grind

private theorem eq_of_left_mem (h : IsUniversalEdge Γ a b) (he : IsLinkEdge Γ a b c d p q)
    {s : Finset ι} (has : a ∈ s) (hbs : b ∉ s) (h1 : #s = 3)
    (h3 : ¬(insert b s ∈ Γ ∧ ({a, b} ⊆ insert b s → insert b s ∪ {c, d} ∈ Γ) ∧
      insert b s ∪ {a, b} ∈ Γ ∧ ¬{c, d} ⊆ insert b s))
    (h5 : ∀ x ∈ s, insert b (s.erase x) ∈ Γ ∧
      ({a, b} ⊆ insert b (s.erase x) → insert b (s.erase x) ∪ {c, d} ∈ Γ) ∧
      insert b (s.erase x) ∪ {a, b} ∈ Γ ∧ ¬{c, d} ⊆ insert b (s.erase x)) :
    {a, b, p, q} ∈ Γ ∧ s = {a, p, q} := by
  obtain ⟨hab, hac, had, hap, haq, hbc, hbd, hbp, hbq, hcd, hcp, hcq, hdp, hdq, hpq⟩ := he.ne
  obtain ⟨x, y, hxy, hs⟩ := card_eq_two.1 (show #(s.erase a) = 2 by
    rw [card_erase_of_mem has, h1])
  have hs' : s = {a, x, y} := by rw [← insert_erase has, hs]
  have hx : x ∈ s.erase a := by simp [hs]
  have hy : y ∈ s.erase a := by simp [hs]
  rw [mem_erase] at hx hy
  have hxs := hx.2
  have hys := hy.2
  have hxb : x ≠ b := fun h' => hbs (h' ▸ hxs)
  have hyb : y ≠ b := fun h' => hbs (h' ▸ hys)
  obtain ⟨e1, e2⟩ : s.erase x = {a, y} ∧ s.erase y = {a, x} := by
    subst hs'
    refine ⟨erase_middle hx.1 hxy, ?_⟩
    rw [pair_comm x y]
    exact erase_middle hy.1 hxy.symm
  have h6 := h5 a has
  have h7 := h5 x hxs
  have h8 := h5 y hys
  clear h5
  rw [hs] at h6
  rw [e1] at h7
  rw [e2] at h8
  subst hs'
  clear hs e1 e2
  have h7 := h7.2.1 (pair_subset_iff.2 ⟨by simp, by simp⟩)
  have h8 := h8.2.1 (pair_subset_iff.2 ⟨by simp, by simp⟩)
  have hy' := he.eq_or y (h.mem_of_subset h7 (by simp [insert_subset_iff]))
  have hx' := he.eq_or x (h.mem_of_subset h8 (by simp [insert_subset_iff]))
  have h9 : {a, b, x, y} ∈ Γ := h.mem_of_subset h6.2.2.1 (by sset)
  have h10 := h6.2.2.2
  have h11 : {a, b, c, d, x, y} ∉ Γ := fun h' => h3
    ⟨h.mem_of_subset h9 (by sset), fun _ => h.mem_of_subset h' (by sset),
      h.mem_of_subset h9 (by sset), fun h12 => h10 (by
        simp only [pair_subset_iff, mem_insert, mem_singleton] at h12 ⊢
        clear hx' hy' h10 h3 h6
        grind)⟩
  have h12 : ¬({a, b, c, d, x, y} : Finset ι) ⊆ {a, b, c, d, p} := fun h' =>
    h11 (h.lower h' he.left)
  have h13 : ¬({a, b, c, d, x, y} : Finset ι) ⊆ {a, b, c, d, q} := fun h' =>
    h11 (h.lower h' he.right)
  have h14 : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    clear h3 h6 h7 h8 h9 h11 h he
    simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at *
    grind
  rcases h14 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h9, rfl⟩
  · rw [pair_comm x y] at h9
    exact ⟨h9, by rw [pair_comm x y]⟩

/-- **The open triangles after the sewing.** -/
theorem isOpenTriangle_edgeSew_iff (h : IsUniversalEdge Γ a b) (he : IsLinkEdge Γ a b c d p q)
    {t : Finset (Option ι)} : IsOpenTriangle (edgeSew Γ a b c d) (some b) none t ↔
      ∃ s : Finset ι, t = s.map .some ∧
        ((IsOpenTriangle Γ a b s ∧ ¬{c, d} ⊆ s) ∨ ({a, b, p, q} ∈ Γ ∧ s = {a, p, q})) := by
  obtain ⟨hab, hac, had, hap, haq, hbc, hbd, hbp, hbq, hcd, hcp, hcq, hdp, hdq, hpq⟩ := he.ne
  have hun : ∀ s : Finset ι, s.map .some ∪ {some b, none} = insertNone (insert b s) := fun s => by
    ext z
    cases z <;> simp [or_comm]
  constructor
  · intro ht
    rcases eq_map_or_eq_insertNone t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    swap
    · exact absurd none_mem_insertNone ht.notMem_right
    refine ⟨s, rfl, ?_⟩
    have hbs : b ∉ s := fun h' => ht.notMem_left (mem_map_of_mem _ h')
    obtain ⟨h1, h2, h3, h4⟩ := ht
    rw [card_map] at h1
    rw [map_mem_edgeSew] at h2
    rw [hun, insertNone_mem_edgeSew] at h3
    have h5 : ∀ x ∈ s, insertNone (insert b (s.erase x)) ∈ edgeSew Γ a b c d := fun x hx => by
      have := h4 (some x) (mem_map_of_mem _ hx)
      rwa [erase_map_some, hun] at this
    simp only [insertNone_mem_edgeSew] at h5
    by_cases has : a ∈ s
    · exact Or.inr (eq_of_left_mem h he has hbs h1 h3 h5)
    · have h6 : ¬{c, d} ⊆ s := fun h' => by
        obtain ⟨x, hx, hcd'⟩ := exists_third h1 h'
        exact (h5 x hx).2.2.2 (hcd'.trans (subset_insert _ _))
      refine Or.inl ⟨⟨h1, h2.1, fun h' => h3 ?_, fun x hx => ?_⟩, h6⟩
      · exact ⟨h.mem_of_subset h' (by sset), fun h7 => by sset,
          h.mem_of_subset h' (by sset), fun h7 => h6 (by sset)⟩
      · exact h.mem_of_subset (h5 x hx).2.2.1 (by sset)
  · rintro ⟨s, rfl, ⟨ht, hcs⟩ | ⟨h1, rfl⟩⟩
    · have has := ht.notMem_left
      have hbs := ht.notMem_right
      obtain ⟨h1, h2, h3, h4⟩ := ht
      refine ⟨by rw [card_map, h1], map_mem_edgeSew.2 ⟨h2, fun h' =>
        absurd (h' (by simp)) has⟩, ?_, ?_⟩
      · rw [hun, insertNone_mem_edgeSew]
        exact fun h' => h3 (h.mem_of_subset h'.2.2.1 (by sset))
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_map.1 hz
        rw [Function.Embedding.some_apply, erase_map_some, hun, insertNone_mem_edgeSew]
        have h5 := h4 x hx
        exact ⟨h.mem_of_subset h5 (by sset), fun h' => by sset,
          h.mem_of_subset h5 (by sset), fun h' => hcs (by sset)⟩
    · refine ⟨by grind [card_map], map_mem_edgeSew.2 ⟨h.mem_of_subset h1 (by sset),
        fun h' => absurd h' (by nsset)⟩, ?_, ?_⟩
      · rw [hun, insertNone_mem_edgeSew]
        exact fun h' => h.six_notMem he (h.mem_of_subset (h'.2.1 (by sset)) (by sset))
      · have h2 : insertNone {b, p, q} ∈ edgeSew Γ a b c d := insertNone_mem_edgeSew.2
          ⟨h.mem_of_subset h1 (by sset), fun h' => absurd h' (by nsset),
            h.mem_of_subset h1 (by sset), by nsset⟩
        have h3 : insertNone {b, a, q} ∈ edgeSew Γ a b c d := insertNone_mem_edgeSew.2
          ⟨h.mem_of_subset h1 (by sset), fun h' => h.mem_of_subset he.right (by sset),
            h.mem_of_subset h1 (by sset), by nsset⟩
        have h4 : insertNone {b, a, p} ∈ edgeSew Γ a b c d := insertNone_mem_edgeSew.2
          ⟨h.mem_of_subset h1 (by sset), fun h' => h.mem_of_subset he.left (by sset),
            h.mem_of_subset h1 (by sset), by nsset⟩
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_map.1 hz
        rw [Function.Embedding.some_apply, erase_map_some, hun]
        rw [mem_insert, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rwa [erase_insert (by simp [hap, haq])]
        · rwa [erase_middle hap.symm hpq]
        · rwa [pair_comm p x, erase_middle haq.symm hpq.symm]

/-! ### The edges for the next steps -/

/-- The edge `{a, c}` can be used for the next step, with the same apexes. -/
theorem IsLinkEdge.edgeSew (h : IsUniversalEdge Γ a b) (he : IsLinkEdge Γ a b c d p q) :
    IsLinkEdge (edgeSew Γ a b c d) (some b) none (some a) (some c) (some p) (some q) := by
  obtain ⟨hab, hac, had, hap, haq, hbc, hbd, hbp, hbq, hcd, hcp, hcq, hdp, hdq, hpq⟩ := he.ne
  have key : ∀ x, ({some b, none, some a, some c, some x} : Finset (Option ι)) =
      insertNone {b, a, c, x} := fun x => by
    ext z
    cases z <;> simp
  refine ⟨by simp; grind, ?_, ?_, fun x hx => ?_⟩
  · rw [key, insertNone_mem_edgeSew]
    exact ⟨h.mem_of_subset he.left (by sset), fun _ => h.mem_of_subset he.left (by sset),
      h.mem_of_subset he.left (by sset), by nsset⟩
  · rw [key, insertNone_mem_edgeSew]
    exact ⟨h.mem_of_subset he.right (by sset), fun _ => h.mem_of_subset he.right (by sset),
      h.mem_of_subset he.right (by sset), by nsset⟩
  · cases x with
    | none => simp
    | some x =>
      rw [key, insertNone_mem_edgeSew] at hx
      have h1 := he.eq_or x (h.mem_of_subset (hx.2.1 (by sset)) (by sset))
      have h2 : x ≠ d := fun h' => hx.2.2.2 (by sset)
      simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at h1 ⊢
      tauto

/-- An edge whose two triangles do not contain `{c, d}` can still be used. -/
theorem IsLinkEdge.persist {e f r s : ι} (h : IsUniversalEdge Γ a b)
    (he : IsLinkEdge Γ a b c d p q) (h' : IsLinkEdge Γ a b e f r s) (hr : ¬{c, d} ⊆ ({e, f, r} :
      Finset ι)) (hs : ¬{c, d} ⊆ ({e, f, s} : Finset ι)) :
    IsLinkEdge (NearlyNeighborly.edgeSew Γ a b c d) (some b) none (some e) (some f) (some r)
      (some s) := by
  obtain ⟨hab, hac, had, hap, haq, hbc, hbd, hbp, hbq, hcd, hcp, hcq, hdp, hdq, hpq⟩ := he.ne
  obtain ⟨-, hae, haf, har, has, hbe, hbf, hbr, hbs, hef, her, hes, hfr, hfs, hrs⟩ := h'.ne
  have key : ∀ x, ({some b, none, some e, some f, some x} : Finset (Option ι)) =
      insertNone {b, e, f, x} := fun x => by
    ext z
    cases z <;> simp
  refine ⟨by simp; grind, ?_, ?_, fun x hx => ?_⟩
  · rw [key, insertNone_mem_edgeSew]
    exact ⟨h.mem_of_subset h'.left (by sset), fun h1 => absurd h1 (by nsset),
      h.mem_of_subset h'.left (by sset), fun h1 => hr (by sset)⟩
  · rw [key, insertNone_mem_edgeSew]
    exact ⟨h.mem_of_subset h'.right (by sset), fun h1 => absurd h1 (by nsset),
      h.mem_of_subset h'.right (by sset), fun h1 => hs (by sset)⟩
  · cases x with
    | none => simp
    | some x =>
      rw [key, insertNone_mem_edgeSew] at hx
      have h1 := h'.eq_or x (h.mem_of_subset hx.2.2.1 (by sset))
      have h2 : x ≠ a := by
        rintro rfl
        have h3 := hx.2.1 (by sset)
        have h4 := h'.eq_or c (h.mem_of_subset h3 (by sset))
        have h5 := h'.eq_or d (h.mem_of_subset h3 (by sset))
        have h6 := h.card_le _ h3
        have h7 : #({x, b, e, f} : Finset ι) = 4 := by sset
        have h8 : ({x, b, e, f} : Finset ι) ∪ {c, d} ⊆ {b, e, f, x} ∪ {c, d} := by sset
        have h9 := (card_le_card h8).trans h6
        have h10 : ¬(({c, d} : Finset ι) ⊆ {r, s}) := fun h11 => by
          have h12 : Disjoint ({x, b, e, f} : Finset ι) {c, d} := by
            rw [disjoint_left]; grind
          rw [card_union_of_disjoint h12, h7, card_pair hcd] at h9
          omega
        have h11 := pair_subset_iff.not.1 hr
        have h12 := pair_subset_iff.not.1 hs
        have h13 := pair_subset_iff.not.1 h10
        simp only [mem_insert, mem_singleton] at h4 h5 h11 h12 h13
        grind
      simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at h1 ⊢
      tauto

/-- Whether the apexes of an edge form an edge of the link does not change. -/
theorem quadruple_mem_edgeSew_iff {r s : ι} (h : IsUniversalEdge Γ a b)
    (he : IsLinkEdge Γ a b c d p q) (har : a ≠ r) (has : a ≠ s) :
    {some b, none, some r, some s} ∈ edgeSew Γ a b c d ↔
      {a, b, r, s} ∈ Γ ∧ ¬{c, d} ⊆ ({r, s} : Finset ι) := by
  obtain ⟨hab, hac, had, hap, haq, hbc, hbd, hbp, hbq, hcd, hcp, hcq, hdp, hdq, hpq⟩ := he.ne
  rw [show ({some b, none, some r, some s} : Finset (Option ι)) = insertNone {b, r, s} by
    ext z
    cases z <;> simp, insertNone_mem_edgeSew]
  exact ⟨fun h1 => ⟨h.mem_of_subset h1.2.2.1 (by sset), fun h2 => h1.2.2.2 (by sset)⟩,
    fun h1 => ⟨h.mem_of_subset h1.1 (by sset), fun h2 => by sset,
      h.mem_of_subset h1.1 (by sset), fun h2 => h1.2 (by sset)⟩⟩

/-! ### The numbers of missing faces and of open triangles -/

omit [DecidableEq ι] in
private theorem map_some_injective :
    Function.Injective fun s : Finset ι => s.map Function.Embedding.some :=
  map_injective _

omit [DecidableEq ι] in
private theorem insertNone_injective' : Function.Injective fun s : Finset ι => insertNone s :=
  insertNone.injective

/-- **The number of open triangles after the sewing** if the apexes of `{c, d}` are joined by an
edge of the link. -/
theorem ncard_isOpenTriangle_edgeSew [Finite ι] (h : IsUniversalEdge Γ a b)
    (he : IsLinkEdge Γ a b c d p q) (h1 : {a, b, p, q} ∈ Γ) :
    {t | IsOpenTriangle (edgeSew Γ a b c d) (some b) none t}.ncard =
      {s | IsOpenTriangle Γ a b s ∧ ¬{c, d} ⊆ s}.ncard + 1 := by
  have h2 : {t | IsOpenTriangle (edgeSew Γ a b c d) (some b) none t} =
      (fun s : Finset ι => s.map Function.Embedding.some) ''
        insert {a, p, q} {s | IsOpenTriangle Γ a b s ∧ ¬{c, d} ⊆ s} := by
    ext t
    rw [Set.mem_ofPred_eq, isOpenTriangle_edgeSew_iff h he]
    constructor
    · rintro ⟨s, rfl, h3 | ⟨-, h3⟩⟩
      · exact ⟨s, Or.inr h3, rfl⟩
      · exact ⟨s, Or.inl h3, rfl⟩
    · rintro ⟨s, h3 | h3, rfl⟩
      · exact ⟨s, rfl, Or.inr ⟨h1, h3⟩⟩
      · exact ⟨s, rfl, Or.inl h3⟩
  rw [h2, Set.ncard_image_of_injective _ map_some_injective,
    Set.ncard_insert_of_notMem]
  exact fun h3 => IsOpenTriangle.notMem_left h3.1 (by simp)

/-- **The number of open triangles after the sewing** if the apexes of `{c, d}` are not joined by an
edge of the link. -/
theorem ncard_isOpenTriangle_edgeSew' (h : IsUniversalEdge Γ a b)
    (he : IsLinkEdge Γ a b c d p q) (h1 : {a, b, p, q} ∉ Γ) :
    {t | IsOpenTriangle (edgeSew Γ a b c d) (some b) none t}.ncard =
      {s | IsOpenTriangle Γ a b s ∧ ¬{c, d} ⊆ s}.ncard := by
  have h2 : {t | IsOpenTriangle (edgeSew Γ a b c d) (some b) none t} =
      (fun s : Finset ι => s.map Function.Embedding.some) ''
        {s | IsOpenTriangle Γ a b s ∧ ¬{c, d} ⊆ s} := by
    ext t
    rw [Set.mem_ofPred_eq, isOpenTriangle_edgeSew_iff h he]
    constructor
    · rintro ⟨s, rfl, h3 | ⟨h3, -⟩⟩
      · exact ⟨s, h3, rfl⟩
      · exact absurd h3 h1
    · rintro ⟨s, h3, rfl⟩
      exact ⟨s, rfl, Or.inl h3⟩
  rw [h2, Set.ncard_image_of_injective _ map_some_injective]

/-- **The number of missing faces with four vertices** increases by the number of open triangles
after the sewing. -/
theorem ncard_isMissingFour_edgeSew [Finite ι] (h : IsUniversalEdge Γ a b)
    (he : IsLinkEdge Γ a b c d p q) :
    {u | IsMissingFour (edgeSew Γ a b c d) u}.ncard = {u | IsMissingFour Γ u}.ncard +
      {t | IsOpenTriangle (edgeSew Γ a b c d) (some b) none t}.ncard := by
  set B : Set (Finset ι) := {s | IsOpenTriangle Γ a b s ∧ ¬{c, d} ⊆ s}
  have hB : ((fun s : Finset ι => insertNone s) '' B).ncard = B.ncard :=
    Set.ncard_image_of_injective _ insertNone_injective'
  have key : ∀ A : Set (Finset ι), (∀ u : Finset ι,
      IsMissingFour (edgeSew Γ a b c d) (u.map .some) ↔ u ∈ A) →
        {u | IsMissingFour (edgeSew Γ a b c d) u}.ncard = A.ncard + B.ncard := by
    intro A hA
    have h2 : {u | IsMissingFour (edgeSew Γ a b c d) u} =
        (fun s : Finset ι => s.map Function.Embedding.some) '' A ∪
          (fun s : Finset ι => insertNone s) '' B := by
      ext t
      rw [Set.mem_ofPred_eq]
      constructor
      · intro h3
        rcases eq_map_or_eq_insertNone t with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact Or.inl ⟨s, (hA s).1 h3, rfl⟩
        · exact Or.inr ⟨s, (isMissingFour_insertNone_iff h.lower).1 h3, rfl⟩
      · rintro (⟨s, h3, rfl⟩ | ⟨s, h3, rfl⟩)
        · exact (hA s).2 h3
        · exact (isMissingFour_insertNone_iff h.lower).2 h3
    have hdisj : Disjoint ((fun s : Finset ι => s.map Function.Embedding.some) '' A)
        ((fun s : Finset ι => insertNone s) '' B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, -, rfl⟩ ⟨r, -, h3⟩
      have h4 : (none : Option ι) ∈ s.map Function.Embedding.some := by
        rw [← show insertNone r = s.map Function.Embedding.some from h3]
        exact none_mem_insertNone
      simp at h4
    rw [h2, Set.ncard_union_eq hdisj, hB, Set.ncard_image_of_injective _ map_some_injective]
  by_cases h1 : {a, b, p, q} ∈ Γ
  · rw [ncard_isOpenTriangle_edgeSew h he h1, key (insert {a, b, p, q} {u | IsMissingFour Γ u}),
      Set.ncard_insert_of_notMem]
    · change _ + B.ncard = _ + (B.ncard + 1)
      omega
    · exact fun h3 => h3.2.1 h1
    · intro u
      rw [isMissingFour_map_iff h he, Set.mem_insert_iff, or_comm]
      exact or_congr (and_iff_right h1) Iff.rfl
  · rw [ncard_isOpenTriangle_edgeSew' h he h1, key {u | IsMissingFour Γ u}]
    intro u
    rw [isMissingFour_map_iff h he]
    exact or_iff_left fun h3 => h1 h3.1

/-! ### Two edges for the next steps -/

/-- **Two edges of the link of `{a, b}`.** The apexes `p, q` of `{c, d}` are joined by an edge of
the link and the apexes `r, s` of `{e, f}` are not. No open triangle contains `{c, d}`, and `k` open
triangles contain `{e, f}`. The two triangles of the link that contain one of the edges do not
contain the other one, and `{e, f}` is not the edge `{p, q}`. The number of missing faces with four
vertices is `m`, and the number of open triangles is `T`. -/
structure HasEdgePair (Γ : Set (Finset ι)) (a b c d p q e f r s : ι) (m T k : ℕ) : Prop where
  universal : IsUniversalEdge Γ a b
  fst : IsLinkEdge Γ a b c d p q
  snd : IsLinkEdge Γ a b e f r s
  joined : {a, b, p, q} ∈ Γ
  not_joined : {a, b, r, s} ∉ Γ
  not_subset : ¬{c, d} ⊆ ({e, f, r} : Finset ι) ∧ ¬{c, d} ⊆ ({e, f, s} : Finset ι)
  not_subset' : ¬{e, f} ⊆ ({c, d, p} : Finset ι) ∧ ¬{e, f} ⊆ ({c, d, q} : Finset ι) ∧
    ¬{e, f} ⊆ ({p, q} : Finset ι)
  not_open : ∀ t, IsOpenTriangle Γ a b t → ¬{c, d} ⊆ t
  missing : {u | IsMissingFour Γ u}.ncard = m
  openAll : {t | IsOpenTriangle Γ a b t}.ncard = T
  openSnd : {t | IsOpenTriangle Γ a b t ∧ {e, f} ⊆ t}.ncard = k

private theorem pair_subset_map_iff {x y : ι} {t : Finset ι} :
    {some x, some y} ⊆ t.map Function.Embedding.some ↔ {x, y} ⊆ t := by
  simp [insert_subset_iff]

/-- **Sewing along the first edge.** -/
theorem HasEdgePair.sew_fst [Finite ι] {e f r s : ι} {m T k : ℕ}
    (h : HasEdgePair Γ a b c d p q e f r s m T k) :
    HasEdgePair (edgeSew Γ a b c d) (some b) none (some a) (some c) (some p) (some q) (some e)
      (some f) (some r) (some s) (m + (T + 1)) (T + 1) k := by
  have h0 := h.universal
  have hop : {s | IsOpenTriangle Γ a b s ∧ ¬{c, d} ⊆ s} = {t | IsOpenTriangle Γ a b t} := by
    ext t
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h.not_open t h1⟩⟩
  have hT := ncard_isOpenTriangle_edgeSew h0 h.fst h.joined
  rw [hop, h.openAll] at hT
  obtain ⟨hab, hac, had, hap, haq, hbc, hbd, hbp, hbq, hcd, hcp, hcq, hdp, hdq, hpq⟩ := h.fst.ne
  obtain ⟨-, hae, haf, har, has, hbe, hbf, hbr, hbs, hef, her, hes, hfr, hfs, hrs⟩ := h.snd.ne
  refine ⟨h0.edgeSew h.fst, h.fst.edgeSew h0, h.fst.persist h0 h.snd h.not_subset.1 h.not_subset.2,
    ?_, ?_, ?_, ?_, ?_, ?_, hT, ?_⟩
  · exact (quadruple_mem_edgeSew_iff h0 h.fst hap haq).2 ⟨h.joined, by nsset⟩
  · exact fun h1 => h.not_joined ((quadruple_mem_edgeSew_iff h0 h.fst har has).1 h1).1
  · simp [insert_subset_iff, hae, haf, har, has]
  · obtain ⟨h1, h2, h3⟩ := h.not_subset'
    simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton,
      Option.some.injEq] at h1 h2 h3 ⊢
    have := hae.symm
    have := haf.symm
    tauto
  · intro t ht
    obtain ⟨s, rfl, h1 | ⟨-, rfl⟩⟩ := (isOpenTriangle_edgeSew_iff h0 h.fst).1 ht
    · rw [pair_subset_map_iff, pair_subset_iff]
      exact fun h2 => h1.1.notMem_left h2.1
    · rw [pair_subset_map_iff]
      nsset
  · rw [ncard_isMissingFour_edgeSew h0 h.fst, h.missing, hT]
  · rw [← h.openSnd]
    refine (congrArg Set.ncard (Set.ext fun t => ⟨?_, ?_⟩)).trans
      (Set.ncard_image_of_injective _ map_some_injective)
    · rintro ⟨h1, h2⟩
      obtain ⟨s, rfl, h1 | ⟨-, rfl⟩⟩ := (isOpenTriangle_edgeSew_iff h0 h.fst).1 h1
      · exact ⟨s, ⟨h1.1, pair_subset_map_iff.1 h2⟩, rfl⟩
      · rw [pair_subset_map_iff] at h2
        refine absurd ?_ h.not_subset'.2.2
        rw [pair_subset_iff] at h2 ⊢
        simp only [mem_insert, mem_singleton] at h2 ⊢
        have := hae.symm
        have := haf.symm
        tauto
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨(isOpenTriangle_edgeSew_iff h0 h.fst).2 ⟨s, rfl, Or.inl ⟨h1, h.not_open s h1⟩⟩,
        pair_subset_map_iff.2 h2⟩

/-- **Sewing along the second edge.** -/
theorem HasEdgePair.sew_snd [Finite ι] {e f r s : ι} {m T k : ℕ}
    (h : HasEdgePair Γ a b c d p q e f r s m T k) :
    HasEdgePair (edgeSew Γ a b e f) (some b) none (some c) (some d) (some p) (some q) (some a)
      (some e) (some r) (some s) (m + (T - k)) (T - k) 0 := by
  have h0 := h.universal
  have hT : {t | IsOpenTriangle (edgeSew Γ a b e f) (some b) none t}.ncard = T - k := by
    rw [ncard_isOpenTriangle_edgeSew' h0 h.snd h.not_joined, ← h.openAll, ← h.openSnd,
      ← Set.ncard_sdiff (show {t | IsOpenTriangle Γ a b t ∧ {e, f} ⊆ t} ⊆ _ from
        fun t ht => ht.1) (Set.toFinite _)]
    congr 1
    ext t
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    tauto
  obtain ⟨hab, hac, had, hap, haq, hbc, hbd, hbp, hbq, hcd, hcp, hcq, hdp, hdq, hpq⟩ := h.fst.ne
  obtain ⟨-, hae, haf, har, has, hbe, hbf, hbr, hbs, hef, her, hes, hfr, hfs, hrs⟩ := h.snd.ne
  refine ⟨h0.edgeSew h.snd, h.snd.persist h0 h.fst h.not_subset'.1 h.not_subset'.2.1,
    h.snd.edgeSew h0, ?_, ?_, ?_, ?_, ?_, ?_, hT, ?_⟩
  · exact (quadruple_mem_edgeSew_iff h0 h.snd hap haq).2 ⟨h.joined, h.not_subset'.2.2⟩
  · exact fun h1 => h.not_joined ((quadruple_mem_edgeSew_iff h0 h.snd har has).1 h1).1
  · obtain ⟨h1, h2⟩ := h.not_subset
    simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton,
      Option.some.injEq] at h1 h2 ⊢
    have := hac.symm
    have := had.symm
    tauto
  · simp [insert_subset_iff, hac, had, hap, haq]
  · intro t ht
    obtain ⟨s, rfl, h1 | ⟨h1, -⟩⟩ := (isOpenTriangle_edgeSew_iff h0 h.snd).1 ht
    · rw [pair_subset_map_iff]
      exact h.not_open s h1.1
    · exact absurd h1 h.not_joined
  · rw [ncard_isMissingFour_edgeSew h0 h.snd, h.missing, hT]
  · rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    rintro t ⟨h1, h2⟩
    obtain ⟨s, rfl, h1 | ⟨h1, -⟩⟩ := (isOpenTriangle_edgeSew_iff h0 h.snd).1 h1
    · rw [pair_subset_map_iff, pair_subset_iff] at h2
      exact h1.1.notMem_left h2.1
    · exact absurd h1 h.not_joined

end TopComb.NearlyNeighborly
