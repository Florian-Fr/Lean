module

public import EuclideanRips.Crosspolytope
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# The vertex links of a Rips complex that is a 2-dimensional normal pseudomanifold

Section 6 of arXiv:1602.04131. Let `R(X)` be a Rips complex at scale `1` that is a
2-dimensional normal pseudomanifold and let `v ∈ X`. Faces of `R(X)` have at most three
vertices (`card_le_three`), so no point of `X` is adjacent to all three vertices of a triangle
(`not_adjacent_triangle`), and two adjacent points have exactly two common neighbors
(`card_commonNbrs`). Consequently the graph of `R(X_v)` is 2-regular, triangle-free and
connected: it is a cycle of length at least `4` (`exists_isLinkCycle`).
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex
open TopComb.Pseudomanifold (IsNormalPseudomanifold)

namespace EuclideanRips

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

/-! ### Faces and ridges -/

section Faces

variable {X : Finset E}

/-- Three points of `X` with pairwise distances below `1` form a face. -/
theorem triple_mem_Rips {a b c : E} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b < 1) (hbc : dist b c < 1) (hac : dist a c < 1) :
    ({a, b, c} : Finset E) ∈ Rips X 1 := by
  rw [mem_Rips_iff one_pos]
  refine ⟨insert_nonempty _ _, by simp [insert_subset_iff, ha, hb, hc], ?_⟩
  simp only [mem_insert, mem_singleton]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;>
    simp_all [dist_comm]

variable (hX : IsNormalPseudomanifold (Rips X 1) 2)
include hX

/-- The faces of a 2-dimensional normal pseudomanifold have at most three vertices. -/
theorem card_le_three {s : Finset E} (hs : s ∈ Rips X 1) : s.card ≤ 3 :=
  hX.isWeakPseudomanifold.isPure.card_le hs

/-- No point of `X` outside a triangle of `R(X)` is adjacent to its three vertices. -/
theorem not_adjacent_triangle {a b c x : E} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hx : x ∈ X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hxa : x ≠ a) (hxb : x ≠ b)
    (hxc : x ≠ c) (hab' : dist a b < 1) (hbc' : dist b c < 1) (hac' : dist a c < 1)
    (hxa' : dist x a < 1) (hxb' : dist x b < 1) (hxc' : dist x c < 1) : False := by
  have ht := triple_mem_Rips ha hb hc hab' hbc' hac'
  have h4 := card_le_three hX (insert_mem_Rips ht hx (by simp [hxa', hxb', hxc']))
  rw [card_insert_of_notMem (by simp [hxa, hxb, hxc]), card_eq_three.2
    ⟨a, b, c, hab, hac, hbc, rfl⟩] at h4
  omega

omit hX in
/-- The common neighbors in `X` of two points. -/
def commonNbrs (X : Finset E) (a b : E) : Finset E :=
  X.filter fun c => c ≠ a ∧ c ≠ b ∧ dist c a < 1 ∧ dist c b < 1

omit hX in
@[simp] theorem mem_commonNbrs {a b c : E} :
    c ∈ commonNbrs X a b ↔ c ∈ X ∧ c ≠ a ∧ c ≠ b ∧ dist c a < 1 ∧ dist c b < 1 :=
  mem_filter

omit hX in
/-- The triangles of `R(X)` containing an edge `{a, b}` are the sets `{c, a, b}` with `c` a
common neighbor. -/
theorem incidentFacets_pair {a b : E} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hab' : dist a b < 1) :
    (Rips X 1).incidentFacets 2 {a, b} =
      (fun c => insert c {a, b}) '' (commonNbrs X a b : Set E) := by
  ext σ
  simp only [mem_incidentFacets_iff, Set.mem_image, mem_coe, mem_commonNbrs]
  constructor
  · rintro ⟨hσ, hsub, hcard⟩
    have hss : ({a, b} : Finset E) ⊂ σ := by
      refine ssubset_of_subset_of_ne hsub fun h => ?_
      rw [← h, card_pair hab] at hcard
      omega
    obtain ⟨c, hcσ, hc⟩ := exists_of_ssubset hss
    simp only [mem_insert, mem_singleton, not_or] at hc
    have hR := (mem_Rips_iff one_pos).1 hσ
    refine ⟨c, ⟨hR.2.1 hcσ, hc.1, hc.2, hR.2.2 c hcσ a (hsub (by simp)),
      hR.2.2 c hcσ b (hsub (by simp))⟩, ?_⟩
    refine eq_of_subset_of_card_le (insert_subset hcσ hsub) ?_
    rw [hcard, card_insert_of_notMem (by simp [hc.1, hc.2]), card_pair hab]
  · rintro ⟨c, ⟨hc, hca, hcb, hca', hcb'⟩, rfl⟩
    refine ⟨insert_mem_Rips (pair_mem_Rips_one.2 ⟨ha, hb, hab'⟩) hc (by simp [hca', hcb']),
      subset_insert _ _, ?_⟩
    rw [card_insert_of_notMem (by simp [hca, hcb]), card_pair hab]

/-- In a 2-dimensional normal pseudomanifold `R(X)`, two adjacent points have exactly two
common neighbors: every edge lies in exactly two triangles. -/
theorem card_commonNbrs {a b : E} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hab' : dist a b < 1) : (commonNbrs X a b).card = 2 := by
  have hridge : (Rips X 1).IsRidge 2 {a, b} :=
    isRidge_iff.2 ⟨pair_mem_Rips_one.2 ⟨ha, hb, hab'⟩, card_pair hab⟩
  have hinj : Set.InjOn (fun c => insert c ({a, b} : Finset E)) (commonNbrs X a b : Set E) := by
    intro c hc d hd hcd
    simp only [mem_coe, mem_commonNbrs] at hc hd
    have : c ∈ insert d ({a, b} : Finset E) := by
      simp only at hcd
      rw [← hcd]
      exact mem_insert_self _ _
    simpa [hc.2.1, hc.2.2.1] using this
  have henc : ((Rips X 1).incidentFacets 2 {a, b}).encard = (commonNbrs X a b).card := by
    rw [incidentFacets_pair ha hb hab hab', hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
  have hle := (isWeakPseudomanifold_iff.1 hX.isWeakPseudomanifold).2 hridge
  have hne1 : ((Rips X 1).incidentFacets 2 {a, b}).encard ≠ 1 := fun h =>
    pseudomanifoldBoundary_eq_bot_iff.1 (isClosedWeakPseudomanifold_iff.1 hX.1).2 _
      (isBoundaryRidge_iff.2 ⟨hridge, h⟩)
  obtain ⟨τ, hτ, hsub, hcard⟩ :=
    hX.isWeakPseudomanifold.isPure.exists_coface (isRidge_iff.1 hridge).1
  have hne0 : ((Rips X 1).incidentFacets 2 {a, b}).encard ≠ 0 :=
    Set.encard_ne_zero.2 ⟨τ, mem_incidentFacets_iff.2 ⟨hτ, hsub, hcard⟩⟩
  rw [henc] at hle hne1 hne0
  have : (commonNbrs X a b).card ≤ 2 := by exact_mod_cast hle
  have h1 : (commonNbrs X a b).card ≠ 1 := by exact_mod_cast hne1
  have h0 : (commonNbrs X a b).card ≠ 0 := by exact_mod_cast hne0
  omega

/-- Every edge `{a, b}` of `R(X)` lies in a triangle `{a, b, c}` with `c ≠ w`. -/
theorem exists_commonNbr_ne {a b : E} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hab' : dist a b < 1) (w : E) :
    ∃ c ∈ X, c ≠ w ∧ c ≠ a ∧ c ≠ b ∧ dist c a < 1 ∧ dist c b < 1 := by
  obtain ⟨c, hc, hcw⟩ := exists_mem_ne (s := commonNbrs X a b)
    (by rw [card_commonNbrs hX ha hb hab hab']; norm_num) w
  rw [mem_commonNbrs] at hc
  exact ⟨c, hc.1, hcw, hc.2⟩

end Faces

/-! ### The link graph -/

section LinkGraph

/-- The graph of the Rips complex `R(X_v)` at scale `1` on the vertex set `X_v`. -/
def linkGraph (X : Finset E) (v : E) : SimpleGraph (linkPts X v) where
  Adj a b := a ≠ b ∧ dist (a : E) b < 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {X : Finset E} {v : E}

theorem linkGraph_adj {a b : linkPts X v} :
    (linkGraph X v).Adj a b ↔ a ≠ b ∧ dist (a : E) b < 1 :=
  Iff.rfl

theorem mem_link_singleton_iff (hv : v ∈ X) {x : E} :
    ({x} : Finset E) ∈ link (Rips X 1) {v} ↔ x ∈ linkPts X v := by
  rw [mem_link, mem_linkPts, Finset.disjoint_singleton, Finset.singleton_union,
    singleton_mem_Rips]
  constructor
  · rintro ⟨hx, hxv, h⟩
    exact ⟨hxv, hx, ((mem_Rips_iff one_pos).1 h).2.2 x (by simp) v (by simp)⟩
  · rintro ⟨hxv, hx, h⟩
    exact ⟨hx, hxv, pair_mem_Rips_one.2 ⟨hx, hv, h⟩⟩

theorem linkGraph_reachable_of_reflTransGen {a b : E}
    (h : Relation.ReflTransGen (fun x y => ({x, y} : Finset E) ∈ link (Rips X 1) {v}) a b)
    (ha : a ∈ linkPts X v) : ∃ hb : b ∈ linkPts X v, (linkGraph X v).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl => exact ⟨ha, .rfl⟩
  | tail _ hcd ih =>
    obtain ⟨hc, hreach⟩ := ih
    rename_i c d _
    obtain ⟨hcdR, hdis, hcdv⟩ := mem_link.1 hcd
    have hR := (mem_Rips_iff one_pos).1 hcdv
    have hd : d ∈ linkPts X v := mem_linkPts.2 ⟨fun h => (Finset.disjoint_singleton_right.1 hdis)
      (by simp [h]), hR.2.1 (by simp), hR.2.2 d (by simp) v (by simp)⟩
    refine ⟨hd, hreach.trans ?_⟩
    by_cases hcd' : c = d
    · subst hcd'
      exact .rfl
    · refine SimpleGraph.Adj.reachable ⟨fun h => hcd' (congrArg Subtype.val h), ?_⟩
      exact ((mem_Rips_iff one_pos).1 hcdR).2.2 c (by simp) d (by simp)

variable (hX : IsNormalPseudomanifold (Rips X 1) 2) (hv : v ∈ X)
include hX hv

theorem linkGraph_reachable (a b : linkPts X v) : (linkGraph X v).Reachable a b := by
  have hc := (hX.2.2 {v} (singleton_mem_Rips.2 hv) (by simp)).2 a b
    ((mem_link_singleton_iff hv).2 a.2) ((mem_link_singleton_iff hv).2 b.2)
  obtain ⟨_, h⟩ := linkGraph_reachable_of_reflTransGen hc a.2
  exact h

theorem ncard_neighborSet_linkGraph (a : linkPts X v) :
    ((linkGraph X v).neighborSet a).ncard = 2 := by
  have ha := mem_linkPts.1 a.2
  have himg : Subtype.val '' (linkGraph X v).neighborSet a = (commonNbrs X v a : Set E) := by
    ext x
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, linkGraph_adj, mem_coe,
      mem_commonNbrs]
    constructor
    · rintro ⟨b, ⟨hab, hd⟩, rfl⟩
      have hb := mem_linkPts.1 b.2
      exact ⟨hb.2.1, hb.1, fun h => hab (Subtype.ext h.symm), hb.2.2,
        by rw [dist_comm]; exact hd⟩
    · rintro ⟨hx, hxv, hxa, hxv', hxa'⟩
      exact ⟨⟨x, mem_linkPts.2 ⟨hxv, hx, hxv'⟩⟩,
        ⟨fun h => hxa (congrArg Subtype.val h).symm, by rw [dist_comm]; exact hxa'⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
    card_commonNbrs hX hv ha.2.1 (Ne.symm ha.1) (by rw [dist_comm]; exact ha.2.2)]

theorem isCycles_linkGraph : (linkGraph X v).IsCycles :=
  fun a _ => ncard_neighborSet_linkGraph hX hv a

end LinkGraph

/-! ### Cycles as periodic sequences -/

section Cycle

theorem add_one_mod_eq {m : ℕ} (hm : 0 < m) (i : ℕ) :
    (i + 1) % m = if i % m + 1 = m then 0 else i % m + 1 := by
  rw [Nat.add_mod]
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · rw [Nat.one_mod_eq_one.2 (by omega)]
    have := Nat.mod_lt i hm
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · obtain rfl : m = 1 := by omega
    simp [Nat.mod_one]

theorem add_sub_one_mod_eq {m : ℕ} (hm : 0 < m) (i : ℕ) :
    (i + m - 1) % m = if i % m = 0 then m - 1 else i % m - 1 := by
  have h := add_one_mod_eq hm (i + m - 1)
  rw [show i + m - 1 + 1 = i + m by omega, Nat.add_mod_right] at h
  have := Nat.mod_lt (i + m - 1) hm
  split_ifs at h ⊢ <;> omega

variable {V : Type*} {G : SimpleGraph V} {u : V} {w : G.Walk u u}

theorem getVert_mod_of_le (n : ℕ) (hn : n ≤ w.length) :
    w.getVert (n % w.length) = w.getVert n := by
  rcases hn.lt_or_eq with h | rfl
  · rw [Nat.mod_eq_of_lt h]
  · rw [Nat.mod_self, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]

variable (hw : w.IsCycle)
include hw

theorem getVert_mod_eq_iff_of_isCycle (i j : ℕ) :
    w.getVert (i % w.length) = w.getVert (j % w.length) ↔ i % w.length = j % w.length := by
  have := hw.three_le_length
  refine ⟨fun h => hw.getVert_injOn' ?_ ?_ h, fun h => by rw [h]⟩ <;>
    · simp only [Set.mem_ofPred_eq]
      have := Nat.mod_lt i (by omega : 0 < w.length)
      have := Nat.mod_lt j (by omega : 0 < w.length)
      omega

theorem adj_getVert_mod_of_isCycle (i : ℕ) :
    G.Adj (w.getVert (i % w.length)) (w.getVert ((i + 1) % w.length)) := by
  have hlt := Nat.mod_lt i (by have := hw.three_le_length; omega : 0 < w.length)
  have h : (i % w.length + 1) % w.length = (i + 1) % w.length :=
    (Nat.mod_modEq i w.length).add_right 1
  rw [← h, getVert_mod_of_le _ hlt]
  exact w.adj_getVert_succ hlt

/-- In a graph whose vertices have degree `0` or `2`, the vertices `getVert (i % m)` and
`getVert (j % m)` of a cycle of length `m` are adjacent exactly when `i` and `j` are consecutive
modulo `m`. -/
theorem adj_getVert_mod_iff_of_isCycle (hG : G.IsCycles) (i j : ℕ) :
    G.Adj (w.getVert (i % w.length)) (w.getVert (j % w.length)) ↔
      j % w.length = (i + 1) % w.length ∨ i % w.length = (j + 1) % w.length := by
  have h3 := hw.three_le_length
  have hi := Nat.mod_lt i (by omega : 0 < w.length)
  have hj := Nat.mod_lt j (by omega : 0 < w.length)
  constructor
  · intro h
    have hN := hG ⟨_, h⟩
    have h1 : w.getVert ((i + 1) % w.length) ∈ G.neighborSet (w.getVert (i % w.length)) :=
      adj_getVert_mod_of_isCycle hw i
    have h2 : w.getVert ((i + w.length - 1) % w.length) ∈
        G.neighborSet (w.getVert (i % w.length)) := by
      have := adj_getVert_mod_of_isCycle hw (i + w.length - 1)
      rw [show i + w.length - 1 + 1 = i + w.length by omega, Nat.add_mod_right] at this
      exact this.symm
    have h12 : w.getVert ((i + 1) % w.length) ≠ w.getVert ((i + w.length - 1) % w.length) := by
      rw [Ne, getVert_mod_eq_iff_of_isCycle hw, add_one_mod_eq (by omega),
        add_sub_one_mod_eq (by omega)]
      split_ifs <;> omega
    have hj' : w.getVert (j % w.length) ∈ G.neighborSet (w.getVert (i % w.length)) := h
    obtain ⟨x, y, -, hxy⟩ := Set.ncard_eq_two.1 hN
    rw [hxy] at h1 h2 hj'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 hj'
    have hc : w.getVert (j % w.length) = w.getVert ((i + 1) % w.length) ∨
        w.getVert (j % w.length) = w.getVert ((i + w.length - 1) % w.length) := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases hj' with h3 | h3 <;>
        simp_all
    rw [getVert_mod_eq_iff_of_isCycle hw, getVert_mod_eq_iff_of_isCycle hw] at hc
    rw [add_one_mod_eq (by omega) i, add_one_mod_eq (by omega) j]
    rw [add_one_mod_eq (by omega) i, add_sub_one_mod_eq (by omega)] at hc
    split_ifs at hc ⊢ <;> omega
  · rintro (h | h)
    · rw [h]
      exact adj_getVert_mod_of_isCycle hw i
    · rw [h]
      exact (adj_getVert_mod_of_isCycle hw j).symm

end Cycle

/-! ### The link cycle -/

section LinkCycle

/-- `P` enumerates the vertex set `X_v` of the link of `v` as a cycle of length `m ≥ 4`:
`P` is `m`-periodic, `P i = P j` exactly when `i ≡ j (mod m)`, and two points of `X_v` are
adjacent exactly when they are consecutive. -/
structure IsLinkCycle (X : Finset E) (v : E) (m : ℕ) (P : ℕ → E) : Prop where
  four_le : 4 ≤ m
  periodic : ∀ i, P (i + m) = P i
  mem : ∀ i, P i ∈ linkPts X v
  surj : ∀ x ∈ linkPts X v, ∃ i, P i = x
  eq_iff : ∀ i j, P i = P j ↔ i % m = j % m
  dist_lt_one_iff : ∀ i j, dist (P i) (P j) < 1 ↔
    i % m = j % m ∨ j % m = (i + 1) % m ∨ i % m = (j + 1) % m

variable {X : Finset E} {v : E} (hX : IsNormalPseudomanifold (Rips X 1) 2) (hv : v ∈ X)
include hX hv

/-- Section 6 of arXiv:1602.04131: in a Rips complex that is a 2-dimensional normal
pseudomanifold, the link of a vertex is a cycle of length at least `4`. -/
theorem exists_isLinkCycle : ∃ m P, IsLinkCycle X v m P := by
  obtain ⟨x0, hx0⟩ := (hX.2.2 {v} (singleton_mem_Rips.2 hv) (by simp)).1
  rw [mem_link_singleton_iff hv] at hx0
  have hcyc := isCycles_linkGraph hX hv
  have hn : ((linkGraph X v).neighborSet ⟨x0, hx0⟩).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [ncard_neighborSet_linkGraph hX hv ⟨x0, hx0⟩]; norm_num)
  obtain ⟨w, hw, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := (linkGraph X v).connectedComponentMk ⟨x0, hx0⟩)
    ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 rfl) hn
  have h3 := hw.three_le_length
  have heq : ∀ i j, (w.getVert (i % w.length) : E) = w.getVert (j % w.length) ↔
      i % w.length = j % w.length := fun i j => by
    rw [← getVert_mod_eq_iff_of_isCycle hw i j, Subtype.ext_iff]
  have hdist : ∀ i j, dist (w.getVert (i % w.length) : E) (w.getVert (j % w.length)) < 1 ↔
      i % w.length = j % w.length ∨ j % w.length = (i + 1) % w.length ∨
        i % w.length = (j + 1) % w.length := fun i j => by
    by_cases hij : i % w.length = j % w.length
    · simp [hij]
    · have := adj_getVert_mod_iff_of_isCycle hw hcyc i j
      rw [linkGraph_adj, Ne, getVert_mod_eq_iff_of_isCycle hw] at this
      simp only [hij, not_false_eq_true, true_and, false_or] at this ⊢
      exact this
  refine ⟨w.length, fun i => w.getVert (i % w.length), ?_, fun i => by simp, fun i => by simp,
    ?_, heq, hdist⟩
  · by_contra h4
    have hm : w.length = 3 := by omega
    have hd := fun i j => (hdist i j).2
    have hm' := fun i => mem_linkPts.1 (w.getVert (i % w.length)).2
    simp only [hm] at hd hm' heq
    exact not_adjacent_triangle hX (hm' 0).2.1 (hm' 1).2.1 (hm' 2).2.1 hv
      (by simpa using (heq 0 1).not.2 (by decide))
      (by simpa using (heq 0 2).not.2 (by decide))
      (by simpa using (heq 1 2).not.2 (by decide))
      (Ne.symm (hm' 0).1) (Ne.symm (hm' 1).1) (Ne.symm (hm' 2).1)
      (hd 0 1 (by decide)) (hd 1 2 (by decide)) (hd 0 2 (by decide))
      (by rw [dist_comm]; exact (hm' 0).2.2) (by rw [dist_comm]; exact (hm' 1).2.2)
      (by rw [dist_comm]; exact (hm' 2).2.2)
  · intro x hx
    have hmem : (⟨x, hx⟩ : linkPts X v) ∈ w.toSubgraph.verts := by
      rw [hverts, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact linkGraph_reachable hX hv _ _
    obtain ⟨n, hn, hnle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1
      ((SimpleGraph.Walk.mem_verts_toSubgraph w).1 hmem)
    exact ⟨n, by rw [getVert_mod_of_le n hnle, hn]⟩

end LinkCycle

end EuclideanRips
