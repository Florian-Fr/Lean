module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TopComb.Shelling.PartialShellings

/-!
# Perfect matchings of the cover graph along a shelling

Let `F 1, …, F N` be a shelling of the boundary of a cell `x` in the face poset of a regular cell
complex in which the intervals are Eulerian, for instance the boundary of a polytope `x`. For `1 ≤
k < N` the set of the faces of `F 1, …, F k`, with the empty face, has a perfect matching in the
cover graph, and so has the set of all other faces of `x`. In particular the face lattice of `x`
has a perfect matching. This is the matching of a shelling by M. K. Chari, without the statement
on acyclicity.

## Main results

* `TopComb.CellShelling.IsMatched`: sets of vertices of a graph with a perfect matching inside the
  set. `TopComb.CellShelling.isMatched_iff`: these are the sets whose induced graph has a perfect
  matching.
* `TopComb.CellShelling.IsShelling.isMatched_newFaces`: the faces of `F k` that are not faces of an
  earlier cell, for `k < N`.
* `TopComb.CellShelling.IsShelling.isMatched_initial`,
  `TopComb.CellShelling.IsShelling.isMatched_final`: **the faces of an initial part, and all other
  faces.**

## References

* M. K. Chari, *On discrete Morse functions and combinatorial decompositions*, Discrete Math. 217
  (2000), 101–113, Proposition 4.1.
-/

@[expose] public section

open Set SimpleGraph

namespace TopComb.CellShelling

section Graph

variable {V : Type*} {G : SimpleGraph V} {S T : Set V}

/-- The set `S` of vertices has **a perfect matching inside `S`** by edges of the graph `G`: an
involution that maps every element of `S` to an adjacent element of `S` and fixes the other
vertices. -/
def IsMatched (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ τ : V → V, Function.Involutive τ ∧ (∀ v ∈ S, G.Adj v (τ v) ∧ τ v ∈ S) ∧ ∀ v, v ∉ S → τ v = v

theorem IsMatched.union (hS : IsMatched G S) (hT : IsMatched G T) (h : Disjoint S T) :
    IsMatched G (S ∪ T) := by
  classical
  obtain ⟨σ, hσ, hσS, hσf⟩ := hS
  obtain ⟨τ, hτ, hτT, hτf⟩ := hT
  have hST : ∀ v ∈ T, v ∉ S := fun v hv hv' => disjoint_left.1 h hv' hv
  have hτS : ∀ v, v ∉ S → τ v ∉ S := fun v hv => by
    by_cases hvT : v ∈ T
    · exact hST _ (hτT v hvT).2
    · rwa [hτf v hvT]
  refine ⟨fun v => if v ∈ S then σ v else τ v, fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases hvS : v ∈ S
    · simp [hvS, (hσS v hvS).2, hσ v]
    · simp [hvS, hτS v hvS, hτ v]
  · by_cases hvS : v ∈ S
    · simpa [hvS] using ⟨(hσS v hvS).1, .inl (hσS v hvS).2⟩
    · have hvT := hv.resolve_left hvS
      simpa [hvS] using ⟨(hτT v hvT).1, .inr (hτT v hvT).2⟩
  · rw [mem_union, not_or] at hv
    simpa [hv.1] using hτf v hv.2

theorem isMatched_pair {a b : V} (h : G.Adj a b) : IsMatched G {a, b} := by
  classical
  refine ⟨Equiv.swap a b, fun v => Equiv.swap_apply_self a b v, ?_, fun v hv => ?_⟩
  · rintro v (rfl | rfl)
    · simpa using h
    · simpa using h.symm
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hv
    exact Equiv.swap_apply_of_ne_of_ne hv.1 hv.2

/-- If the set of all vertices is matched, the graph has a perfect matching. -/
theorem IsMatched.exists_isPerfectMatching (h : IsMatched G univ) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨τ, hτ, hadj, -⟩ := h
  exact ⟨{ verts := univ
           Adj := fun a b => b = τ a
           adj_sub := fun {a b} h => h ▸ (hadj a (mem_univ a)).1
           edge_vert := fun _ => mem_univ _
           symm := ⟨fun a b h => by rw [h, hτ]⟩ },
    fun v _ => ⟨τ v, rfl, fun _ h => h⟩, fun v => mem_univ v⟩

/-- A set is matched if and only if the graph induced on it has a perfect matching. -/
theorem isMatched_iff :
    IsMatched G S ↔ ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · rintro ⟨τ, hτ, hS, -⟩
    refine ⟨{ verts := univ
              Adj := fun a b => b.1 = τ a.1
              adj_sub := fun {a b} h => by
                rw [induce_adj, h]
                exact (hS a a.2).1
              edge_vert := fun _ => mem_univ _
              symm := ⟨fun a b h => by rw [h, hτ]⟩ }, fun v _ => ⟨⟨τ v, (hS v v.2).2⟩, rfl, ?_⟩,
      fun v => mem_univ v⟩
    exact fun w hw => Subtype.ext hw
  · rintro ⟨M, hM⟩
    have h0 : ∀ v : S, ∃ w, M.Adj v w ∧ ∀ u, M.Adj v u → u = w := fun v => hM.1 (hM.2 v)
    choose σ hσ huniq using h0
    have hσσ : ∀ v, σ (σ v) = v := fun v => (huniq _ _ (hσ v).symm).symm
    refine ⟨fun v => if h : v ∈ S then σ ⟨v, h⟩ else v, fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases hv : v ∈ S
      · simp [hv, hσσ]
      · simp [hv]
    · simpa [hv] using M.adj_sub (hσ ⟨v, hv⟩)
    · simp [hv]

end Graph

variable {P : Type*} [PartialOrder P] [Finite P] {l u v : List P} {a x : P} {ρ : P → ℕ}

omit [Finite P] in
/-- The common faces of a cell `a` of a shelling and the earlier cells lie in facets of `a` that are
faces of earlier cells. -/
theorem IsShelling.exists_covBy_le_partial {K : Set P} (h : IsShelling K (u ++ a :: v)) {b c : P}
    (hb : b ∈ u) (hca : c ≤ a) (hcb : c ≤ b) : ∃ z, z ⋖ a ∧ c ≤ z ∧ ∃ b ∈ u, z ≤ b := by
  have hab := h.not_le hb
  cases h with
  | intro next nodup mem_iff boundary initial =>
    obtain ⟨m₁, m₂, hn, hm⟩ := initial _ _ _ rfl
    have hbd := boundary a ((mem_iff a).1 (by simp))
    rw [hn] at hbd
    obtain ⟨z, hz, hcz⟩ := hm.le ⟨lt_of_le_of_ne hca fun h => hab (h ▸ hcb), b, hb, hcb⟩
    exact ⟨z, hbd.mem_iff_covBy.1 (List.mem_append_left _ hz), hcz, (hm.ge ⟨z, hz, le_rfl⟩).2⟩

/-- The last cell of a shelling of a boundary has no face that is not in an earlier cell, except
itself. -/
theorem IsShelling.newFaces_last (hρ : IsEulerianRank ρ) (h : IsShelling (Iio x) (u ++ [a])) :
    Iic a \ {c | ∃ b ∈ u, c ≤ b} = {a} := by
  have hax : a ⋖ x := h.mem_iff_covBy.1 (by simp)
  ext c
  constructor
  · rintro ⟨hca, hc⟩
    by_contra hne
    obtain ⟨z, hcz, hz⟩ := exists_le_covBy_of_finite (lt_of_le_of_ne hca hne)
    obtain ⟨b, hb, hzb, hba⟩ := hρ.exists_covBy_ne hz hax
    have hbl := h.mem_iff_covBy.2 hb
    rw [List.mem_append, List.mem_singleton] at hbl
    exact hc ⟨b, hbl.resolve_right hba, hcz.trans hzb.le⟩
  · rintro rfl
    exact ⟨mem_Iic.2 le_rfl, fun ⟨b, hb, hab⟩ => h.not_le hb hab⟩

/-- All faces of `x` outside an initial part `u` of a shelling have a perfect matching if this holds
for the sets of the faces that are added by the cells, except the last one. -/
theorem IsShelling.isMatched_of_newFaces (hρ : IsEulerianRank ρ) (h : IsShelling (Iio x) (u ++ v))
    (hv : v ≠ []) (hD : ∀ u a v, l = u ++ a :: v → v ≠ [] →
      IsMatched (hasse P) (Iic a \ {c | ∃ b ∈ u, c ≤ b})) (hl : l = u ++ v) :
    IsMatched (hasse P) (Iic x \ {c | ∃ b ∈ u, c ≤ b}) := by
  induction v generalizing u with
  | nil => exact absurd rfl hv
  | cons a v ih =>
    have hax : a ⋖ x := h.mem_iff_covBy.1 (by simp)
    have hx : x ∉ {c | ∃ b ∈ u, c ≤ b} := by
      rintro ⟨b, hb, hxb⟩
      exact (h.mem_iff_covBy.1 (List.mem_append_left _ hb)).lt.not_ge hxb
    rcases eq_or_ne v [] with rfl | hv'
    · -- the last cell is matched with `x`
      have h1 : Iic x \ {c | ∃ b ∈ u, c ≤ b} = {a, x} := by
        have h2 := h.newFaces_last hρ
        ext c
        constructor
        · rintro ⟨hcx, hc⟩
          rcases eq_or_lt_of_le (mem_Iic.1 hcx) with rfl | hlt
          · simp
          · obtain ⟨b, hcb, hb⟩ := exists_le_covBy_of_finite hlt
            have hbl := h.mem_iff_covBy.2 hb
            rw [List.mem_append, List.mem_singleton] at hbl
            rcases hbl with hbl | rfl
            · exact absurd ⟨b, hbl, hcb⟩ hc
            · exact .inl (h2.le ⟨hcb, hc⟩)
        · rintro (rfl | rfl)
          · exact ⟨hax.le, (h2.ge rfl).2⟩
          · exact ⟨mem_Iic.2 le_rfl, hx⟩
      rw [h1]
      exact isMatched_pair (hasse_adj.2 (.inl hax))
    · have h1 : Iic x \ {c | ∃ b ∈ u, c ≤ b} =
          (Iic a \ {c | ∃ b ∈ u, c ≤ b}) ∪ (Iic x \ {c | ∃ b ∈ u ++ [a], c ≤ b}) := by
        ext c
        simp only [mem_sdiff, mem_Iic, mem_ofPred_eq, mem_union, List.mem_append,
          List.mem_singleton, or_and_right, exists_or, exists_eq_left, not_or]
        have : c ≤ a → c ≤ x := fun h => h.trans hax.le
        tauto
      rw [h1]
      refine (hD u a v hl hv').union (ih (by simpa using h) hv' (by simpa using hl)) ?_
      exact disjoint_left.2 fun c hc hc' => hc'.2 ⟨a, by simp, hc.1⟩

variable [OrderBot P]

/-- **A cell has a facet that is not in an earlier cell**, if it is not the last cell of a shelling
of the boundary of `x`. -/
theorem IsShelling.exists_covBy_forall_not_le (hρ : IsEulerianRank ρ) (h : IsShelling (Iio x) l)
    (hl : l = u ++ a :: v) (hv : v ≠ []) : ∃ z, z ⋖ a ∧ ∀ b ∈ u, ¬ z ≤ b := by
  by_contra! hno
  subst hl
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil v hv
  have hbot : (⊥ : P) < a := by
    refine bot_lt_iff_ne_bot.2 fun h0 => ?_
    have h1 := h.eq_of_le (a := a) (b := b) (by simp) (by simp [hb]) (h0 ▸ bot_le)
    exact (List.nodup_cons.1 (List.nodup_append.1 h.nodup).2.1).1 (h1 ▸ hb)
  obtain ⟨z, -, hz⟩ := exists_le_covBy_of_finite hbot
  obtain ⟨c, hc, -⟩ := hno z hz
  have h1 := (IsShelling.signedCard_append_singleton hρ h bot_le).1 fun z hz _ => hno z hz
  have h2 := IsShelling.signedCard_eq_zero hρ (u := u) (v := a :: v) (y := ⊥) h
    ⟨c, hc, bot_le⟩ ⟨a, by simp, bot_le⟩
  have h3 := IsShelling.signedCard_eq_zero hρ (u := u ++ [a]) (v := v) (y := ⊥)
    (by rwa [List.append_assoc]) ⟨a, by simp, bot_le⟩ ⟨b, hb, bot_le⟩
  rw [h2, h3, zero_add] at h1
  exact pow_ne_zero (ρ a) (by norm_num : (-1 : ℤ) ≠ 0) h1.symm

/-- **The faces that are added by a cell of a shelling.** Let `l` be a shelling of the boundary of
`x` and let `a` be a cell of `l` that is not the last one. The faces of `a` that are not in an
earlier cell have a perfect matching in the cover graph. -/
theorem IsShelling.isMatched_newFaces (hρ : IsEulerianRank ρ) (h : IsShelling (Iio x) l)
    (hl : l = u ++ a :: v) (hv : v ≠ []) :
    IsMatched (hasse P) (Iic a \ {c | ∃ b ∈ u, c ≤ b}) := by
  generalize hK : Iio x = K at h
  induction h generalizing x u a v with
  | @intro K l next nodup mem_iff boundary initial ih =>
    subst hK
    have hsh : IsShelling (Iio x) l := .intro next nodup mem_iff boundary initial
    have ha : a ∈ l := by simp [hl]
    obtain ⟨m₁, m₂, hn, hm⟩ := initial _ _ _ hl
    have hbd := boundary a ((mem_iff a).1 ha)
    rw [hn] at hbd
    have hm₂ : m₂ ≠ [] := by
      rintro rfl
      rw [List.append_nil] at hbd
      obtain ⟨z, hz, hzu⟩ := hsh.exists_covBy_forall_not_le hρ hl hv
      obtain ⟨-, b, hb, hzb⟩ := hm.ge ⟨z, hbd.mem_iff_covBy.2 hz, le_rfl⟩
      exact hzu b hb hzb
    have h1 : Iic a \ {c | ∃ b ∈ u, c ≤ b} = Iic a \ {c | ∃ z ∈ m₁, c ≤ z} := by
      have hau : ∀ b ∈ u, ¬ a ≤ b := fun b hb => (hl ▸ hsh).not_le hb
      ext c
      refine and_congr_right fun hca => not_congr ?_
      rcases eq_or_lt_of_le (mem_Iic.1 hca) with rfl | hlt
      · refine iff_of_false (fun ⟨b, hb, h⟩ => hau b hb h) fun ⟨z, hz, h⟩ => ?_
        exact (hbd.mem_iff_covBy.1 (List.mem_append_left _ hz)).lt.not_ge h
      · exact ⟨fun h => hm.le ⟨hlt, h⟩, fun h => (hm.ge h).2⟩
    rw [h1]
    exact hbd.isMatched_of_newFaces hρ hm₂ (fun u' a' v' h' hv' =>
      ih a ((mem_iff a).1 ha) (hn.trans h') hv' rfl) rfl

/-- **The complement of an initial part of a shelling.** Let `u ++ v` be a shelling of the boundary
of `x` with `v ≠ []`. The faces of `x`, including `x`, that are not in a cell of `u` have a perfect
matching in the cover graph. For `u = []` these are all faces of `x`. -/
theorem IsShelling.isMatched_final (hρ : IsEulerianRank ρ) (h : IsShelling (Iio x) (u ++ v))
    (hv : v ≠ []) : IsMatched (hasse P) (Iic x \ {c | ∃ b ∈ u, c ≤ b}) :=
  h.isMatched_of_newFaces hρ hv (fun _ _ _ hl hv' => h.isMatched_newFaces hρ hl hv') rfl

/-- **An initial part of a shelling.** Let `u ++ v` be a shelling of the boundary of `x` with
`v ≠ []`. The faces of the cells of `u`, with the empty face if `u ≠ []`, have a perfect matching in
the cover graph. -/
theorem IsShelling.isMatched_initial (hρ : IsEulerianRank ρ) (h : IsShelling (Iio x) (u ++ v))
    (hv : v ≠ []) : IsMatched (hasse P) {c | ∃ b ∈ u, c ≤ b} := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact ⟨id, fun _ => rfl, by simp, fun _ _ => rfl⟩
  | append_singleton u a ih =>
    have h' : IsShelling (Iio x) (u ++ a :: v) := by simpa using h
    have h1 : {c | ∃ b ∈ u ++ [a], c ≤ b} =
        {c | ∃ b ∈ u, c ≤ b} ∪ (Iic a \ {c | ∃ b ∈ u, c ≤ b}) := by
      rw [union_sdiff_self]
      ext c
      simp [or_and_right, exists_or]
    rw [h1]
    exact (ih h' (by simp)).union (h'.isMatched_newFaces hρ rfl hv) disjoint_sdiff_right

end TopComb.CellShelling
