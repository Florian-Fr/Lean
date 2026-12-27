module

public import TopComb.Subdivisions.ConvexPolygon

/-!
# The triangles of a triangulated polygon

A binary tree `t` with `m` nodes gives a triangulation of the convex polygon with the vertices
`0, …, m + 1`: the set `chords t 0` consists of its diagonals and of the side `(0, m + 1)`. This
module describes the triangles.

* `TopComb.Polytopes.triangles t a`: the triangles `(i, j, k)` with `i < j < k` of the polygon with
  the vertices `a, …, a + m + 1`. The root of the tree is the triangle at the side `(a, a + m + 1)`.
* `TopComb.Polytopes.mem_triangles_iff`: a triple is a triangle of `t` if and only if its three
  pairs are chords of `t` or sides of the polygon.
* `TopComb.Polytopes.IsChordSet.exists_subset_chords`: every set of noncrossing chords is contained
  in the chords of a tree.
* `TopComb.Subdivisions.treeSubdivision`: the triangulation of a convex polygon given by a tree.
  Every triangulation of the polygon is of this form (`exists_treeSubdivision_eq`), and a triple
  spans a cell if and only if it belongs to `triangles t 0` (`mem_treeSubdivision_iff`).
-/

@[expose] public section

namespace TopComb.Polytopes

open BinaryTree

/-- The triangles of the triangulation of the polygon with the vertices `a, …, a + m + 1` that is
given by a binary tree with `m` nodes. -/
def triangles : BinaryTree Unit → ℕ → Finset (ℕ × ℕ × ℕ)
  | nil, _ => ∅
  | node _ l r, a => insert (a, a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2)
      (triangles l a ∪ triangles r (a + l.numNodes + 1))

theorem le_of_mem_triangles {t : BinaryTree Unit} {a : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ triangles t a) :
    a ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 ≤ a + t.numNodes + 1 := by
  induction t generalizing a with
  | nil => simp [triangles] at hx
  | node _ l r ihl ihr =>
    rw [numNodes]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp only
      omega
    · rcases Finset.mem_union.1 hx with hx | hx
      · have := ihl hx
        omega
      · have := ihr hx
        omega

/-- Sums over the triangles of a tree are computed recursively. -/
theorem sum_triangles_node {M : Type*} [AddCommMonoid M] (F : ℕ × ℕ × ℕ → M) (l r : BinaryTree Unit)
    (a : ℕ) : ∑ x ∈ triangles (node () l r) a, F x =
      F (a, a + l.numNodes + 1, a + l.numNodes + r.numNodes + 2) +
        (∑ x ∈ triangles l a, F x + ∑ x ∈ triangles r (a + l.numNodes + 1), F x) := by
  rw [triangles, Finset.sum_insert, Finset.sum_union]
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    have h1 := le_of_mem_triangles hx
    have h2 := le_of_mem_triangles hx'
    omega
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · have := le_of_mem_triangles h
      simp only at this
      omega
    · have := le_of_mem_triangles h
      simp only at this
      omega

/-- The chord of the root. -/
theorem root_mem_chords {t : BinaryTree Unit} (ht : t.numNodes ≠ 0) (a : ℕ) :
    (a, a + t.numNodes + 1) ∈ chords t a := by
  cases t with
  | nil => exact (ht rfl).elim
  | node _ l r =>
    rw [chords, numNodes]
    refine Finset.mem_insert.2 (.inl (Prod.ext rfl ?_))
    simp only
    omega

/-- **The triangles of a tree** are the triples whose three pairs are chords of the tree or sides of
the polygon. -/
theorem mem_triangles_iff {t : BinaryTree Unit} {a i j k : ℕ} :
    (i, j, k) ∈ triangles t a ↔ i < j ∧ j < k ∧ (i, k) ∈ chords t a ∧
      (j = i + 1 ∨ (i, j) ∈ chords t a) ∧ (k = j + 1 ∨ (j, k) ∈ chords t a) := by
  induction t generalizing a with
  | nil => simp [triangles, chords]
  | node _ l r ihl ihr =>
    have hl (p) (hp : p ∈ chords l a) := (isChordSet_chords l a).1.le p hp
    have hr (p) (hp : p ∈ chords r (a + l.numNodes + 1)) :=
      (isChordSet_chords r (a + l.numNodes + 1)).1.le p hp
    simp only [triangles, chords, Finset.mem_insert, Finset.mem_union, ihl, ihr, Prod.mk.injEq]
    have hlr := fun h => root_mem_chords (t := l) h a
    have hrr := fun h => root_mem_chords (t := r) h (a + l.numNodes + 1)
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
      · refine ⟨by omega, by omega, .inl ⟨rfl, rfl⟩, ?_, ?_⟩
        · by_cases h : l.numNodes = 0
          · exact .inl (by omega)
          · exact .inr (.inr (.inl (hlr h)))
        · by_cases h : r.numNodes = 0
          · exact .inl (by omega)
          · refine .inr (.inr (.inr ?_))
            have := hrr h
            rwa [show i + l.numNodes + 1 + r.numNodes + 1 = i + l.numNodes + r.numNodes + 2 by
              omega] at this
      · exact ⟨h1, h2, .inr (.inl h3), h4.imp_right fun h => .inr (.inl h),
          h5.imp_right fun h => .inr (.inl h)⟩
      · exact ⟨h1, h2, .inr (.inr h3), h4.imp_right fun h => .inr (.inr h),
          h5.imp_right fun h => .inr (.inr h)⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have hl' (p q : ℕ) (hp : (p, q) ∈ chords l a) := hl _ hp
      have hr' (p q : ℕ) (hp : (p, q) ∈ chords r (a + l.numNodes + 1)) := hr _ hp
      simp only at hl' hr'
      rcases h3 with ⟨rfl, rfl⟩ | h3 | h3
      · refine .inl ⟨rfl, ?_, rfl⟩
        rcases h4 with h4 | ⟨-, h4⟩ | h4 | h4 <;> rcases h5 with h5 | ⟨h5, -⟩ | h5 | h5 <;>
          first
          | omega
          | (have := hl' _ _ h4; have := hr' _ _ h5; omega)
          | (have := hl' _ _ h4; have := hl' _ _ h5; omega)
          | (have := hr' _ _ h4; omega)
          | (have := hl' _ _ h4; omega)
          | (have := hr' _ _ h5; omega)
          | (have := hl' _ _ h5; omega)
      · have h6 := hl' _ _ h3
        refine .inr (.inl ⟨h1, h2, h3, h4.imp_right ?_, h5.imp_right ?_⟩)
        · rintro (⟨-, h⟩ | h | h)
          · omega
          · exact h
          · have := hr' _ _ h; omega
        · rintro (⟨-, h⟩ | h | h)
          · omega
          · exact h
          · have := hr' _ _ h; omega
      · have h6 := hr' _ _ h3
        refine .inr (.inr ⟨h1, h2, h3, h4.imp_right ?_, h5.imp_right ?_⟩)
        · rintro (⟨h, -⟩ | h | h)
          · omega
          · have := hl' _ _ h; omega
          · exact h
        · rintro (⟨h, -⟩ | h | h)
          · omega
          · have := hl' _ _ h; omega
          · exact h

/-- Every set of noncrossing chords of a polygon is contained in the set of the chords of a tree. -/
theorem IsChordSet.exists_subset_chords {a b : ℕ} {N : Finset (ℕ × ℕ)} (h : IsChordSet a b N)
    (hab : a < b) : ∃ t : BinaryTree Unit, a + t.numNodes + 1 = b ∧ N ⊆ chords t a := by
  induction hn : b - a using Nat.strong_induction_on generalizing a b N with
  | _ n ih =>
    by_cases hab2 : a + 2 ≤ b
    · obtain ⟨r, har, hrb, hr⟩ := h.exists_apex hab2
      obtain ⟨tl, hl1, hl2⟩ := ih (r - a) (by omega) (h.filter_left r) har rfl
      obtain ⟨tr, hr1, hr2⟩ := ih (b - r) (by omega) (h.filter_right r) hrb rfl
      refine ⟨node () tl tr, by rw [numNodes]; omega, fun p hp => ?_⟩
      rw [chords, hl1, show a + tl.numNodes + tr.numNodes + 2 = b by omega]
      by_cases hpab : p = (a, b)
      · exact Finset.mem_insert.2 (.inl hpab)
      · refine Finset.mem_insert_of_mem (Finset.mem_union.2 ((hr p hp hpab).imp ?_ ?_))
        · exact fun h => hl2 (Finset.mem_filter.2 ⟨hp, h⟩)
        · exact fun h => hr2 (Finset.mem_filter.2 ⟨hp, h⟩)
    · refine ⟨nil, by rw [numNodes]; omega, fun p hp => ?_⟩
      have := h.le p hp
      omega

/-- The diagonals of the `(m + 2)`-gon that belong to a tree. -/
noncomputable def treeDiagonals (m : ℕ) (t : BinaryTree Unit) : Finset (Diagonal (m + 2)) :=
  (chords t 0).subtype _

theorem mem_treeDiagonals {m : ℕ} {t : BinaryTree Unit} {p : Diagonal (m + 2)} :
    p ∈ treeDiagonals m t ↔ p.1 ∈ chords t 0 := Finset.mem_subtype

theorem isDissection_treeDiagonals (m : ℕ) (t : BinaryTree Unit) :
    IsDissection (treeDiagonals m t) := fun p hp q hq =>
  (isChordSet_chords t 0).1.noncrossing p.1 (mem_treeDiagonals.1 hp) q.1 (mem_treeDiagonals.1 hq)

theorem mem_chords_iff_treeDiagonals {m : ℕ} {t : BinaryTree Unit} (ht : t.numNodes = m)
    (hm : 1 ≤ m) {p : ℕ × ℕ} :
    p ∈ chords t 0 ↔ p = (0, m + 1) ∨ ∃ q ∈ treeDiagonals m t, q.1 = p := by
  constructor
  · intro hp
    by_cases h0 : p = (0, m + 1)
    · exact .inl h0
    · have := (isChordSet_chords t 0).1.le p hp
      exact .inr ⟨⟨p, this.2.1, by omega, h0⟩, mem_treeDiagonals.2 hp, rfl⟩
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · have := root_mem_chords (t := t) (by omega) 0
      rwa [ht, zero_add] at this
    · exact mem_treeDiagonals.1 hq

theorem treeDiagonals_injOn {m : ℕ} (hm : 1 ≤ m) :
    Set.InjOn (treeDiagonals m) {t | t.numNodes = m} := fun t ht s hs h => by
  refine chords_injective 0 (Finset.ext fun p => ?_)
  rw [mem_chords_iff_treeDiagonals ht hm, mem_chords_iff_treeDiagonals hs hm, h]

/-- Every dissection of the `(m + 2)`-gon is contained in the set of the diagonals of a tree. -/
theorem IsDissection.exists_subset_treeDiagonals {m : ℕ} {N : Finset (Diagonal (m + 2))}
    (hN : IsDissection N) : ∃ t : BinaryTree Unit, t.numNodes = m ∧ N ⊆ treeDiagonals m t := by
  have h : IsChordSet 0 (m + 1) (N.map (Function.Embedding.subtype _)) := by
    constructor
    · intro p hp
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hp
      exact ⟨Nat.zero_le _, q.2.1, Nat.lt_succ_iff.1 q.2.2.1⟩
    · intro p hp q hq
      obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 hq
      exact hN p' hp' q' hq'
  obtain ⟨t, ht, h⟩ := h.exists_subset_chords (Nat.succ_pos m)
  exact ⟨t, by omega, fun p hp => mem_treeDiagonals.2 (h (Finset.mem_map_of_mem _ hp))⟩

/-- The sets of the diagonals of two trees with `m` nodes are equal if one contains the other. -/
theorem eq_of_treeDiagonals_subset {m : ℕ} {t s : BinaryTree Unit} (ht : t.numNodes = m)
    (hs : s.numNodes = m) (h : treeDiagonals m t ⊆ treeDiagonals m s) : t = s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases t with
    | nil => cases s with
      | nil => rfl
      | node _ l r => simp [numNodes] at hs
    | node _ l r => simp [numNodes] at ht
  refine chords_injective 0 (Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_)
  · rw [mem_chords_iff_treeDiagonals ht hm] at hp
    exact (mem_chords_iff_treeDiagonals hs hm).2 (hp.imp_right fun ⟨q, hq, h'⟩ => ⟨q, h hq, h'⟩)
  · rw [(isChordSet_chords t 0).2, (isChordSet_chords s 0).2, ht, hs]

end TopComb.Polytopes

namespace TopComb.Subdivisions

open TopComb.Polytopes Finset

variable {m : ℕ} {a : Fin (m + 2) → Plane}

/-- The subdivision of a convex polygon by the diagonals of a binary tree. -/
noncomputable def treeSubdivision (a : Fin (m + 2) → Plane) (t : BinaryTree Unit) : Subdivision a :=
  regularSubdivision a (polygonHeight a (treeDiagonals m t))

theorem isRegular_treeSubdivision (a : Fin (m + 2) → Plane) (t : BinaryTree Unit) :
    (treeSubdivision a t).IsRegular := ⟨_, rfl⟩

theorem cellDiagonals_treeSubdivision (ha : IsConvexPolygon a) (t : BinaryTree Unit) :
    cellDiagonals (treeSubdivision a t) = treeDiagonals m t :=
  cellDiagonals_regularSubdivision ha (isDissection_treeDiagonals m t)

/-- **Every triangulation of a convex polygon is given by a binary tree.** -/
theorem exists_treeSubdivision_eq (ha : IsConvexPolygon a) (hm : 1 ≤ m) {T : Subdivision a}
    (hT : T.IsTriangulation) : ∃ t : BinaryTree Unit, t.numNodes = m ∧ treeSubdivision a t = T := by
  obtain ⟨t, ht, h⟩ := (isDissection_cellDiagonals ha T).exists_subset_treeDiagonals
  refine ⟨t, ht, hT.eq_of_le ((le_iff_cellDiagonals ha hm).2 ?_)⟩
  rwa [cellDiagonals_treeSubdivision ha]

theorem isTriangulation_treeSubdivision (ha : IsConvexPolygon a) (hm : 1 ≤ m) {t : BinaryTree Unit}
    (ht : t.numNodes = m) : (treeSubdivision a t).IsTriangulation := by
  obtain ⟨T, hT, hle⟩ := (treeSubdivision a t).exists_isTriangulation_le
  obtain ⟨s, hs, rfl⟩ := exists_treeSubdivision_eq ha hm hT
  rw [le_iff_cellDiagonals ha hm, cellDiagonals_treeSubdivision ha,
    cellDiagonals_treeSubdivision ha] at hle
  rwa [eq_of_treeDiagonals_subset ht hs hle]

/-- **The triangulations of a convex polygon with `m + 2` vertices are the binary trees with `m`
nodes.** -/
theorem bijOn_treeSubdivision (ha : IsConvexPolygon a) (hm : 1 ≤ m) :
    Set.BijOn (treeSubdivision a) {t | t.numNodes = m} {T | T.IsTriangulation} := by
  refine ⟨fun t ht => isTriangulation_treeSubdivision ha hm ht, fun t ht s hs h => ?_,
    fun T hT => exists_treeSubdivision_eq ha hm hT⟩
  refine treeDiagonals_injOn hm ht hs ?_
  rw [← cellDiagonals_treeSubdivision ha, ← cellDiagonals_treeSubdivision ha, h]

/-- If no diagonal of `N` separates two labels of `Q`, then an affine function below the heights of
`N` agrees with them on `Q`. -/
private theorem exists_support (N : Finset (Diagonal (m + 2))) (Q : Finset (Fin (m + 2)))
    (h : ∀ q ∈ N, ∀ i ∈ Q, ∀ j ∈ Q, 0 ≤ orient (a (firstEnd q)) (a (secondEnd q)) (a i) *
      orient (a (firstEnd q)) (a (secondEnd q)) (a j)) :
    ∃ ℓ : Plane →ᵃ[ℝ] ℝ, (∀ i, ℓ (a i) ≤ polygonHeight a N i) ∧
      ∀ i ∈ Q, ℓ (a i) = polygonHeight a N i := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨0, fun _ => le_rfl, fun _ _ => rfl⟩
  | insert q s hq ih =>
    obtain ⟨ℓ, h1, h2⟩ := ih fun q' hq' => h q' (mem_insert_of_mem hq')
    set o := fun i => orient (a (firstEnd q)) (a (secondEnd q)) (a i) with ho
    obtain ⟨ε, hε, hεQ⟩ : ∃ ε : ℝ, |ε| ≤ 1 ∧ ∀ i ∈ Q, ε * o i = |o i| := by
      by_cases h0 : ∀ i ∈ Q, 0 ≤ o i
      · exact ⟨1, by simp, fun i hi => by rw [one_mul, abs_of_nonneg (h0 i hi)]⟩
      · push Not at h0
        obtain ⟨j, hj, hj0⟩ := h0
        refine ⟨-1, by simp, fun i hi => ?_⟩
        rw [neg_one_mul, abs_of_nonpos]
        by_contra H
        exact (mul_neg_of_pos_of_neg (not_le.1 H) hj0).not_ge (h q (mem_insert_self q s) i hi j hj)
    have hadd (i : Fin (m + 2)) : polygonHeight a (insert q s) i = |o i| + polygonHeight a s i :=
      sum_insert hq
    refine ⟨ε • orient (a (firstEnd q)) (a (secondEnd q)) + ℓ, fun i => ?_, fun i hi => ?_⟩
    · rw [hadd]
      refine add_le_add ((le_abs_self _).trans ?_) (h1 i)
      change |ε * _| ≤ _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hε
    · rw [hadd, ← h2 i hi, ← hεQ i hi]
      rfl

/-- A pair of labels is a cell of the triangulation of a tree if and only if it is a side of the
polygon or a chord of the tree. -/
theorem pair_mem_treeSubdivision_iff (ha : IsConvexPolygon a) (hm : 1 ≤ m) {t : BinaryTree Unit}
    (ht : t.numNodes = m) {i j : Fin (m + 2)} (hij : i < j) :
    {i, j} ∈ (treeSubdivision a t).cells ↔ (j : ℕ) = i + 1 ∨ ((i : ℕ), (j : ℕ)) ∈ chords t 0 := by
  have hij' : (i : ℕ) < j := hij
  by_cases h : (j : ℕ) = i + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) = m + 1)
  · refine iff_of_true (ha.side_mem hm _ hij h) (h.imp_right ?_)
    rintro ⟨h1, h2⟩
    exact (mem_chords_iff_treeDiagonals ht hm).2 (.inl (Prod.ext h1 h2))
  · push Not at h
    let p : Diagonal (m + 2) := ⟨((i : ℕ), (j : ℕ)), by change (i : ℕ) + 2 ≤ j; omega, j.2,
      fun h' => h.2 (congrArg Prod.fst h') (congrArg Prod.snd h')⟩
    rw [or_iff_right h.1]
    have h1 : p ∈ cellDiagonals (treeSubdivision a t) ↔ p ∈ treeDiagonals m t := by
      rw [cellDiagonals_treeSubdivision ha]
    rwa [mem_cellDiagonals, mem_treeDiagonals] at h1

/-- **The triangles of a triangulation of a convex polygon** are the triangles of its tree. -/
theorem mem_treeSubdivision_iff (ha : IsConvexPolygon a) (hm : 1 ≤ m) {t : BinaryTree Unit}
    (ht : t.numNodes = m) {i j k : Fin (m + 2)} (hij : i < j) (hjk : j < k) :
    {i, j, k} ∈ (treeSubdivision a t).cells ↔ ((i : ℕ), (j : ℕ), (k : ℕ)) ∈ triangles t 0 := by
  have hT := isTriangulation_treeSubdivision ha hm ht
  have hij' : (i : ℕ) < j := hij
  have hjk' : (j : ℕ) < k := hjk
  have hik := hij.trans hjk
  rw [mem_triangles_iff]
  constructor
  · intro h
    have h1 := (pair_mem_treeSubdivision_iff ha hm ht hij).1
      (hT.mem_of_subset h (by simp [insert_subset_iff]) (insert_nonempty _ _))
    have h2 := (pair_mem_treeSubdivision_iff ha hm ht hjk).1
      (hT.mem_of_subset h (by simp) (insert_nonempty _ _))
    have h3 := (pair_mem_treeSubdivision_iff ha hm ht hik).1
      (hT.mem_of_subset h (by simp [insert_subset_iff]) (insert_nonempty _ _))
    exact ⟨hij, hjk, h3.resolve_left (by omega), h1, h2⟩
  · rintro ⟨-, -, h3, h1, h2⟩
    have hsign (q : Diagonal (m + 2)) (hq : q ∈ treeDiagonals m t) {u v : Fin (m + 2)} (huv : u < v)
        (h : (v : ℕ) = u + 1 ∨ ((u : ℕ), (v : ℕ)) ∈ chords t 0) :
        0 ≤ orient (a (firstEnd q)) (a (secondEnd q)) (a u) *
          orient (a (firstEnd q)) (a (secondEnd q)) (a v) := by
      have hq' := mem_treeDiagonals.1 hq
      refine ha.mul_orient_nonneg q huv ?_ ?_
      · rcases h with h | h
        · rintro ⟨h1, h2, h3⟩
          simp only at h1 h2 h3
          omega
        · exact (isChordSet_chords t 0).1.noncrossing _ hq' _ h
      · rcases h with h | h
        · rintro ⟨h1, h2, h3⟩
          simp only at h1 h2 h3
          omega
        · exact (isChordSet_chords t 0).1.noncrossing _ h _ hq'
    obtain ⟨ℓ, hℓ, hℓQ⟩ := exists_support (a := a) (treeDiagonals m t) {i, j, k}
        fun q hq u hu v hv => by
      have h4 := hsign q hq hij h1
      have h5 := hsign q hq hjk h2
      have h6 := hsign q hq hik (.inr h3)
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first
        | exact mul_self_nonneg _
        | assumption
        | rwa [mul_comm]
    classical
    have hC : univ.filter (fun c => ℓ (a c) = polygonHeight a (treeDiagonals m t) c) ∈
        (treeSubdivision a t).cells :=
      mem_regularSubdivision_iff.2 ⟨⟨i, by simp [hℓQ i (by simp)]⟩, ℓ, hℓ, by simp⟩
    refine hT.mem_of_subset hC (fun c hc => ?_) (insert_nonempty _ _)
    exact mem_filter.2 ⟨mem_univ c, hℓQ c hc⟩

end TopComb.Subdivisions
