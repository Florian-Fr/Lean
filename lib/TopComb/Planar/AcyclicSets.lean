module

public import TopComb.Planar.IteratedFans
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ZMod.Basic

/-!
# Planar digraphs without large acyclic sets

* `TopComb.IsDirectedCycle`, `TopComb.digirth`, `TopComb.IsAcyclicSet`, `TopComb.IsOrientedPlanar`:
  directed cycles in a digraph, the length of a shortest one, sets of vertices that contain no
  directed cycle, and digraphs without loops and pairs of opposite arcs whose underlying graph is
  planar.
* `TopComb.exists_isOrientedPlanar_digirth_acyclicSet`: for all integers `n ≥ g ≥ 3` there is an
  oriented planar graph with `n` vertices and digirth `g` in which the maximum acyclic set has
  `n - ⌊(n - 1) / (g - 1)⌋ = ⌈(n (g - 2) + 1) / (g - 1)⌉` vertices.
* `TopComb.exists_isOrientedPlanar_card_acyclicSet_le_four`,
  `TopComb.not_forall_three_mul_div_five_le_card_acyclicSet`: for `g = 3` this gives an oriented
  planar graph with `7` vertices whose acyclic sets have at most `4` vertices. So a conjecture of
  A. Harutyunyan, by which there is always an acyclic set with `3 n / 5` vertices, does not hold.
* `TopComb.not_forall_mul_le_card_acyclicSet`: the constant `1 / 2` in the question of M. O.
  Albertson, whether there is always an acyclic set with `n / 2` vertices, is best possible.

After K. Knauer, P. Valicov, P. S. Wenger, *Planar digraphs without large acyclic sets*,
arXiv:1504.06726. The digraph with `n` vertices is a part of one infinite digraph
`TopComb.pathChainDigraph`. It is obtained from a vertex by adding directed paths with `m = g - 1`
vertices. The first two vertices `x` and `y` of a path have arcs to the first vertex of the next
path, and there are arcs from the last vertex of the next path to `x` and `y`. A directed cycle
contains all vertices of the last path that it meets, and a vertex before this path.
-/

@[expose] public section

open Set

namespace TopComb

variable {V : Type*}

/-! ### Directed cycles and acyclic sets -/

/-- **Directed cycles** of length `k ≥ 1` in a digraph: the vertices `c i` for `i ∈ ℤ / k` are
different, and there are arcs from `c i` to `c (i + 1)`. -/
structure IsDirectedCycle (D : Digraph V) (k : ℕ) (c : ZMod k → V) : Prop where
  pos : 0 < k
  injective : Function.Injective c
  adj : ∀ i, D.Adj (c i) (c (i + 1))

/-- **The digirth** of a digraph: the length of a shortest directed cycle, and `⊤` if there are no
directed cycles. -/
noncomputable def digirth (D : Digraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ c : ZMod k → V, IsDirectedCycle D k c), (k : ℕ∞)

/-- **Acyclic sets** of a digraph: sets of vertices that contain no directed cycle. -/
def IsAcyclicSet (D : Digraph V) (S : Set V) : Prop :=
  ∀ (k : ℕ) (c : ZMod k → V), IsDirectedCycle D k c → ¬ ∀ i, c i ∈ S

/-- **Oriented planar graphs**: digraphs without loops and without pairs of opposite arcs whose
underlying simple graph is planar. -/
structure IsOrientedPlanar (D : Digraph V) : Prop where
  not_adj : ∀ u v, D.Adj u v → ¬ D.Adj v u
  isPlanarGraph : IsPlanarGraph D.toSimpleGraphInclusive

/-! ### The construction -/

/-- Directed paths with `m` vertices `k * m + 2, …, k * m + m + 1` for `k = 0, 1, …`, together with
arcs from the two vertices of `TopComb.fanBase m k` to the first vertex, and from the last vertex to
these two vertices. -/
def pathChainArc (m u v : ℕ) : Prop :=
  ∃ k, (fanBase m k u ∧ v = k * m + 2) ∨ (u = k * m + m + 1 ∧ fanBase m k v) ∨
    (v = u + 1 ∧ k * m + 2 ≤ u ∧ v ≤ k * m + m + 1)

/-- The digraph on `n` vertices with the arcs `TopComb.pathChainArc` between `1, …, n`. -/
def pathChainDigraph (m n : ℕ) : Digraph (Fin n) where
  Adj u v := pathChainArc m (u + 1) (v + 1)

theorem fanBase_zero_one (m : ℕ) : fanBase m 0 1 := Or.inl ⟨rfl, le_rfl⟩

/-- **Directed cycles contain a path and a vertex before it.** Let `C` be a nonempty finite set of
vertices such that every vertex in `C` has an arc to a vertex in `C` and an arc from a vertex in
`C`. Then `C` contains all vertices of one of the paths, and a smaller vertex. -/
theorem exists_Icc_subset_of_forall_arc {m : ℕ} (hm : 2 ≤ m) {C : Finset ℕ} (hC : C.Nonempty)
    (hout : ∀ u ∈ C, ∃ v ∈ C, pathChainArc m u v) (hin : ∀ v ∈ C, ∃ u ∈ C, pathChainArc m u v) :
    ∃ k, (∀ v, k * m + 2 ≤ v → v ≤ k * m + m + 1 → v ∈ C) ∧ ∃ u ∈ C, u < k * m + 2 := by
  have hmax := C.max'_mem hC
  have hle (v : ℕ) (hv : v ∈ C) : v ≤ C.max' hC := C.le_max' v hv
  obtain ⟨v, hv, k, ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩ := hout _ hmax
  · have := h1.lt hm
    have := hle v hv
    lia
  · rw [h1] at hmax hle
    -- the predecessor of a vertex of the path
    have hpred {v : ℕ} (hv : v ∈ C) (hv' : k * m + 2 ≤ v) :
        ∃ u ∈ C, u < v ∧ (k * m + 2 < v → u + 1 = v) := by
      have h2 := hle v hv
      obtain ⟨u, hu, j, ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, -⟩⟩ := hin v hv
      · have h5 : j < k + 1 := lt_of_mul_lt_mul_right (a := m) (by rw [add_mul]; lia) (by lia)
        have h6 : j * m ≤ k * m := Nat.mul_le_mul_right m (by lia)
        have := h3.lt hm
        exact ⟨u, hu, by lia, by lia⟩
      · have := h4.lt hm
        have := hle u hu
        lia
      · exact ⟨u, hu, by lia, by lia⟩
    have hall (i : ℕ) (hi : i < m) : k * m + m + 1 - i ∈ C := by
      induction i with
      | zero => exact hmax
      | succ i ih =>
        obtain ⟨u, hu, -, h2⟩ := hpred (ih (by lia)) (by lia)
        rwa [show k * m + m + 1 - (i + 1) = u by have := h2 (by lia); lia]
    have hall' (v : ℕ) (h2 : k * m + 2 ≤ v) (h3 : v ≤ k * m + m + 1) : v ∈ C := by
      have := hall (k * m + m + 1 - v) (by lia)
      rwa [show k * m + m + 1 - (k * m + m + 1 - v) = v by lia] at this
    obtain ⟨u, hu, h2, -⟩ := hpred (hall' _ le_rfl (by lia)) le_rfl
    exact ⟨k, hall', u, hu, h2⟩
  · have := hle v hv
    lia

/-- A directed cycle in the digraph on `n` vertices contains all vertices of a path, and a vertex
before it. -/
theorem IsDirectedCycle.exists_path {m n k : ℕ} (hm : 2 ≤ m) {c : ZMod k → Fin n}
    (hc : IsDirectedCycle (pathChainDigraph m n) k c) :
    m + 1 ≤ k ∧ ∃ j, j * m + m + 1 ≤ n ∧
      ∀ v : Fin n, j * m + 1 ≤ v.1 → v.1 ≤ j * m + m → ∃ i, c i = v := by
  have := NeZero.of_pos hc.pos
  let w : ZMod k → ℕ := fun i => c i + 1
  have hw : Function.Injective w := fun i j h => hc.injective (Fin.ext (Nat.succ_injective h))
  obtain ⟨j, h1, u, hu, h2⟩ := exists_Icc_subset_of_forall_arc hm (C := Finset.univ.image w)
    (Finset.univ_nonempty.image w)
    (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro - ⟨i, rfl⟩
      exact ⟨_, ⟨i + 1, rfl⟩, hc.adj i⟩)
    (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro - ⟨i, rfl⟩
      exact ⟨_, ⟨i - 1, rfl⟩, by
        have h := hc.adj (i - 1)
        rwa [sub_add_cancel] at h⟩)
  refine ⟨?_, j, ?_, fun v hv hv' => ?_⟩
  · have h3 : insert u (Finset.Icc (j * m + 2) (j * m + m + 1)) ⊆ Finset.univ.image w := by
      refine Finset.insert_subset hu fun v hv => ?_
      rw [Finset.mem_Icc] at hv
      exact h1 v hv.1 hv.2
    have h4 := Finset.card_le_card h3
    rw [Finset.card_insert_of_notMem (by simp [h2]), Nat.card_Icc,
      Finset.card_image_of_injective _ hw, Finset.card_univ, ZMod.card] at h4
    lia
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h1 (j * m + m + 1) (by lia) le_rfl)
    have := (c i).2
    lia
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h1 (v + 1) (by lia) (by lia))
    exact ⟨i, Fin.ext (Nat.succ_injective hi)⟩

/-- **The directed cycles through one path.** Every path of the digraph on `n` vertices forms a
directed cycle with `m + 1` vertices with each of the two vertices to which it is attached. -/
theorem exists_isDirectedCycle_pathChainDigraph {m n j : ℕ} (hm : 2 ≤ m)
    (hn : j * m + m + 1 ≤ n) (u : Fin n) (hu : fanBase m j (u + 1)) :
    ∃ c : ZMod (m + 1) → Fin n, IsDirectedCycle (pathChainDigraph m n) (m + 1) c ∧
      ∀ i, c i = u ∨ (j * m + 1 ≤ (c i).1 ∧ (c i).1 ≤ j * m + m) := by
  have hu' := hu.lt hm
  let c : Fin (m + 1) → Fin n := fun i => if i.1 = 0 then u else ⟨j * m + i.1, by lia⟩
  have h0 {i : Fin (m + 1)} (hi : i.1 = 0) : c i = u := ite_eq_left hi
  have h1 {i : Fin (m + 1)} (hi : i.1 ≠ 0) : (c i).1 = j * m + i :=
    congrArg Fin.val (ite_eq_right hi)
  have hadj (i : Fin (m + 1)) : pathChainArc m ((c i).1 + 1) ((c (i + 1)).1 + 1) := by
    refine ⟨j, ?_⟩
    by_cases hi : i.1 = m
    · have h2 : (i + 1).1 = 0 := by simp [Fin.val_add, hi]
      rw [h0 h2, h1 (by lia), hi]
      exact Or.inr (Or.inl ⟨rfl, hu⟩)
    · have h2 : (i + 1).1 = i.1 + 1 := Fin.val_add_one_of_lt' (by lia)
      rw [h1 (i := i + 1) (by lia), h2]
      by_cases hi' : i.1 = 0
      · rw [h0 hi', hi']
        exact Or.inl ⟨hu, by lia⟩
      · rw [h1 hi']
        lia
  refine ⟨c, ⟨by lia, fun i i' h => ?_, hadj⟩, fun i => ?_⟩
  · have h := congrArg Fin.val h
    refine Fin.ext (?_ : i.1 = i'.1)
    by_cases hi : i.1 = 0 <;> by_cases hi' : i'.1 = 0
    · rw [hi, hi']
    · rw [h0 hi, h1 hi'] at h
      lia
    · rw [h1 hi, h0 hi'] at h
      lia
    · rw [h1 hi, h1 hi'] at h
      lia
  · by_cases hi : i.1 = 0
    · exact Or.inl (h0 hi)
    · have := i.2
      rw [h1 hi]
      lia

/-- The digirth of the digraph on `n ≥ m + 1` vertices is `m + 1`. -/
theorem digirth_pathChainDigraph {m n : ℕ} (hm : 2 ≤ m) (hn : m + 1 ≤ n) :
    digirth (pathChainDigraph m n) = (m + 1 : ℕ) := by
  refine le_antisymm ?_ (le_iInf₂ fun k ⟨c, hc⟩ => by exact_mod_cast (hc.exists_path hm).1)
  obtain ⟨c, hc, -⟩ := exists_isDirectedCycle_pathChainDigraph (n := n) (j := 0) hm (by lia)
    ⟨0, by lia⟩ (fanBase_zero_one m)
  exact iInf₂_le (m + 1) ⟨c, hc⟩

theorem isOrientedPlanar_pathChainDigraph {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    IsOrientedPlanar (pathChainDigraph m n) := by
  refine ⟨fun u v huv hvu => ?_, ?_⟩
  · have hne : u ≠ v := by
      rintro rfl
      obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1⟩ := huv
      · have := h1.lt hm
        lia
      · have := h2.lt hm
        lia
      · lia
    let c : Fin 2 → Fin n := ![u, v]
    have hc : IsDirectedCycle (pathChainDigraph m n) 2 c := by
      refine ⟨by lia, fun i j h => ?_, fun i => ?_⟩
      · change Fin 2 at i j
        fin_cases i <;> fin_cases j
        exacts [rfl, (hne h).elim, (hne h.symm).elim, rfl]
      · change Fin 2 at i
        fin_cases i
        exacts [huv, hvu]
    have := (hc.exists_path hm).1
    lia
  · have harc {u v : ℕ} (h : pathChainArc m u v) (hne : u ≠ v) : (iteratedFan m).Adj u v := by
      rw [iteratedFan, SimpleGraph.fromRel_adj]
      obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1⟩ := h
      · exact ⟨hne, Or.inl (Or.inr ⟨k, by lia, by lia, Or.inl h1⟩)⟩
      · exact ⟨hne, Or.inr (Or.inr ⟨k, by lia, by lia, Or.inl h2⟩)⟩
      · exact ⟨hne, Or.inl (Or.inr ⟨k, by lia, by lia, Or.inr ⟨h1.1, h1.2.1⟩⟩)⟩
    refine (isPlanarGraph_induce_iteratedFan hm (n + 1)).of_hom
      ⟨fun v => ⟨v.1 + 1, by simp⟩, fun {u v} huv => ?_⟩ fun u v huv => ?_
    · have huv' := (SimpleGraph.fromRel_adj _ u v).1 huv
      have hne : u.1 + 1 ≠ v.1 + 1 := fun h => huv'.1 (Fin.ext (Nat.succ_injective h))
      exact huv'.2.elim (fun h => harc h hne) fun h => (harc h hne.symm).symm
    · have h1 := congrArg Subtype.val huv
      exact Fin.ext (Nat.succ_injective h1)

/-- **Sets that meet all directed cycles through one path.** Let `S` be a finite set of natural
numbers that contains, for every `k < f`, a vertex of the path with the number `k` or all positive
vertices to which this path is attached. Then there are at least `f` elements of `S` up to
`f * m + 1`; if there are exactly `f`, then `S` does not contain all positive vertices to which the
path with the number `f` is attached. -/
theorem le_card_of_forall_path {m : ℕ} (hm : 2 ≤ m) (S : Finset ℕ) (f : ℕ)
    (hS : ∀ k < f, ∀ u, 0 < u → fanBase m k u →
      u ∈ S ∨ ∃ v ∈ S, k * m + 2 ≤ v ∧ v ≤ k * m + m + 1) :
    f ≤ (S.filter (· ≤ f * m + 1)).card ∧ ((S.filter (· ≤ f * m + 1)).card = f →
      ∃ u, 0 < u ∧ fanBase m f u ∧ u ∉ S) := by
  induction f with
  | zero =>
    refine ⟨Nat.zero_le _, fun h => ⟨1, one_pos, fanBase_zero_one m, fun h1 => ?_⟩⟩
    exact Finset.notMem_empty 1 (Finset.card_eq_zero.1 h ▸ Finset.mem_filter.2 ⟨h1, by simp⟩)
  | succ f ih =>
    obtain ⟨ih1, ih2⟩ := ih fun k hk => hS k (by lia)
    have hm' : (f + 1) * m = f * m + m := by ring
    have hsplit : S.filter (· ≤ (f + 1) * m + 1) = S.filter (· ≤ f * m + 1) ∪
        S.filter (fun v => f * m + 2 ≤ v ∧ v ≤ f * m + m + 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, ← and_or_left]
      exact and_congr_right fun _ => by lia
    have hdisj : Disjoint (S.filter (· ≤ f * m + 1))
        (S.filter (fun v => f * m + 2 ≤ v ∧ v ≤ f * m + m + 1)) :=
      Finset.disjoint_filter.2 fun v _ h1 h2 => by lia
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    set T := S.filter (fun v => f * m + 2 ≤ v ∧ v ≤ f * m + m + 1) with hT
    have hb2 : fanBase m (f + 1) (f * m + 2) := Or.inr ⟨f, rfl, Or.inl rfl⟩
    have hb3 : fanBase m (f + 1) (f * m + 3) := Or.inr ⟨f, rfl, Or.inr rfl⟩
    rcases T.eq_empty_or_nonempty with h | h
    · have h1 (v : ℕ) (hv : v ∈ S) : ¬ (f * m + 2 ≤ v ∧ v ≤ f * m + m + 1) := fun h2 =>
        Finset.notMem_empty v (h ▸ Finset.mem_filter.2 ⟨hv, h2⟩)
      have h2 : (S.filter (· ≤ f * m + 1)).card ≠ f := fun h2 => by
        obtain ⟨u, hu, hu', hu''⟩ := ih2 h2
        obtain ⟨v, hv, hv'⟩ := (hS f (by lia) u hu hu').resolve_left hu''
        exact h1 v hv hv'
      exact ⟨by lia, fun _ => ⟨_, by lia, hb2, fun h3 => h1 _ h3 ⟨le_rfl, by lia⟩⟩⟩
    · have h1 := h.card_pos
      refine ⟨by lia, fun h2 => ?_⟩
      by_contra! h3
      have h4 : {f * m + 2, f * m + 3} ⊆ T := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, hT, Finset.mem_filter,
          Finset.mem_filter]
        exact ⟨⟨h3 _ (by lia) hb2, by lia⟩, ⟨h3 _ (by lia) hb3, by lia⟩⟩
      have h5 := Finset.card_le_card h4
      rw [Finset.card_pair (by lia)] at h5
      lia

/-- **The maximum acyclic sets** of the digraph on `n ≥ 1` vertices have
`n - ⌊(n - 1) / m⌋` vertices. -/
theorem isGreatest_card_acyclicSet_pathChainDigraph {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) :
    IsGreatest {k | ∃ S : Finset (Fin n), IsAcyclicSet (pathChainDigraph m n) S ∧ S.card = k}
      (n - (n - 1) / m) := by
  have hf {k : ℕ} (hk : k < (n - 1) / m) : k * m + m + 1 ≤ n := by
    have h1 := (Nat.le_div_iff_mul_le (by lia)).1 (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at h1
    lia
  constructor
  · -- the complement of the set of the first vertices of the paths
    let e : Fin ((n - 1) / m) → Fin n := fun k => ⟨k * m + 1, by have := hf k.2; lia⟩
    have he : Function.Injective e := fun k k' h => Fin.ext <|
      Nat.eq_of_mul_eq_mul_right (show 0 < m by lia) (by simpa [e] using h)
    refine ⟨(Finset.univ.image e)ᶜ, fun k c hc h => ?_, ?_⟩
    · obtain ⟨-, j, hj, h1⟩ := hc.exists_path hm
      have h2 : j < (n - 1) / m := by
        refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by lia)).2 ?_)
        rw [Nat.succ_mul]
        lia
      obtain ⟨i, hi⟩ := h1 (e ⟨j, h2⟩) le_rfl (by simp only [e]; lia)
      have h3 := h i
      rw [hi] at h3
      simp at h3
    · rw [Finset.card_compl, Finset.card_image_of_injective _ he, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
  · rintro - ⟨T, hT, rfl⟩
    have h1 := (le_card_of_forall_path hm (Tᶜ.image fun v => v.1 + 1) ((n - 1) / m)
      fun k hk u hu hu' => ?_).1
    · have h2 := (h1.trans (Finset.card_filter_le _ _)).trans Finset.card_image_le
      rw [Finset.card_compl, Fintype.card_fin] at h2
      have := T.card_le_univ
      rw [Fintype.card_fin] at this
      lia
    · have h2 := hf hk
      have h3 := hu'.lt hm
      obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by lia⟩
      obtain ⟨c, hc, hc'⟩ := exists_isDirectedCycle_pathChainDigraph hm h2 ⟨u, by lia⟩ hu'
      obtain ⟨i, hi⟩ := not_forall.1 (hT _ c hc)
      have hi' : (c i).1 + 1 ∈ Tᶜ.image fun v => v.1 + 1 :=
        Finset.mem_image_of_mem (fun v : Fin n => v.1 + 1) (Finset.mem_compl.2 hi)
      rcases hc' i with h | h
      · rw [h] at hi'
        exact Or.inl hi'
      · exact Or.inr ⟨_, hi', by lia, by lia⟩

/-! ### The theorem -/

/-- The two forms of the number of vertices:
`n - ⌊(n - 1) / (g - 1)⌋ = ⌈(n (g - 2) + 1) / (g - 1)⌉`. -/
theorem sub_div_eq_ceil {n g : ℕ} (hg : 2 ≤ g) (hn : 0 < n) :
    n - (n - 1) / (g - 1) = ⌈((n : ℚ) * (g - 2) + 1) / (g - 1)⌉₊ := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by lia⟩
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by lia⟩
  have hm : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by lia)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  have h1 := Nat.div_add_mod l m
  have h2 := Nat.mod_lt l (show 0 < m by lia)
  set q := l / m
  set r := l % m
  have h3 : q ≤ l := Nat.div_le_self l m
  have h1' : (l : ℚ) = m * q + r := by exact_mod_cast h1.symm
  have h2' : (r : ℚ) + 1 ≤ m := by exact_mod_cast h2
  refine ((Nat.ceil_eq_iff (by lia)).2 ⟨?_, ?_⟩).symm
  · rw [show l + 1 - q - 1 = l - q by lia, Nat.cast_sub h3, lt_div_iff₀ (by push_cast; linarith)]
    push_cast
    nlinarith [r.cast_nonneg (α := ℚ)]
  · rw [Nat.cast_sub (by lia), div_le_iff₀ (by push_cast; linarith)]
    push_cast
    nlinarith

/-- **Planar digraphs without large acyclic sets.** For all integers `n ≥ g ≥ 3` there is an
oriented planar graph with `n` vertices and digirth `g` in which the maximum acyclic set has
`n - ⌊(n - 1) / (g - 1)⌋ = ⌈(n (g - 2) + 1) / (g - 1)⌉` vertices. Theorem 1 of
arXiv:1504.06726. -/
theorem exists_isOrientedPlanar_digirth_acyclicSet {n g : ℕ} (hg : 3 ≤ g) (hn : g ≤ n) :
    n - (n - 1) / (g - 1) = ⌈((n : ℚ) * (g - 2) + 1) / (g - 1)⌉₊ ∧
      ∃ D : Digraph (Fin n), IsOrientedPlanar D ∧ digirth D = g ∧
        IsGreatest {k | ∃ S : Finset (Fin n), IsAcyclicSet D S ∧ S.card = k}
          (n - (n - 1) / (g - 1)) := by
  refine ⟨sub_div_eq_ceil (by lia) (by lia), pathChainDigraph (g - 1) n,
    isOrientedPlanar_pathChainDigraph (by lia) n, ?_,
    isGreatest_card_acyclicSet_pathChainDigraph (by lia) (by lia)⟩
  rw [digirth_pathChainDigraph (by lia) (by lia), Nat.sub_add_cancel (by lia)]

/-- **Digirth three.** For all `n ≥ 3` there is an oriented planar graph with `n` vertices and
digirth `3` in which the maximum acyclic set has `⌈(n + 1) / 2⌉` vertices. The case `g = 3` of
Theorem 1 of arXiv:1504.06726. -/
theorem exists_isOrientedPlanar_digirth_three_acyclicSet {n : ℕ} (hn : 3 ≤ n) :
    ∃ D : Digraph (Fin n), IsOrientedPlanar D ∧ digirth D = 3 ∧
      IsGreatest {k | ∃ S : Finset (Fin n), IsAcyclicSet D S ∧ S.card = k}
        ⌈((n : ℚ) + 1) / 2⌉₊ := by
  obtain ⟨h1, D, hD, hD', h2⟩ := exists_isOrientedPlanar_digirth_acyclicSet le_rfl hn
  refine ⟨D, hD, by exact_mod_cast hD', ?_⟩
  rw [h1] at h2
  norm_num at h2 ⊢
  exact h2

/-- There is an oriented planar graph with `7` vertices whose acyclic sets have at most
`4 < 3 · 7 / 5` vertices. -/
theorem exists_isOrientedPlanar_card_acyclicSet_le_four :
    ∃ D : Digraph (Fin 7), IsOrientedPlanar D ∧ digirth D = 3 ∧
      ∀ S : Finset (Fin 7), IsAcyclicSet D S → S.card ≤ 4 := by
  obtain ⟨-, D, hD, hD', -, h⟩ :=
    exists_isOrientedPlanar_digirth_acyclicSet (n := 7) (g := 3) le_rfl (by lia)
  exact ⟨D, hD, by exact_mod_cast hD', fun S hS => h ⟨S, hS, rfl⟩⟩

/-- **The conjecture of Harutyunyan does not hold**: it is not true that every oriented planar graph
with `n` vertices has an acyclic set with at least `3 n / 5` vertices. Conjecture 1 of
arXiv:1504.06726, disproved there. -/
theorem not_forall_three_mul_div_five_le_card_acyclicSet :
    ¬ ∀ (n : ℕ) (D : Digraph (Fin n)), IsOrientedPlanar D →
      ∃ S : Finset (Fin n), IsAcyclicSet D S ∧ (3 * n / 5 : ℚ) ≤ S.card := by
  intro h
  obtain ⟨D, hD, -, h1⟩ := exists_isOrientedPlanar_card_acyclicSet_le_four
  obtain ⟨S, hS, h2⟩ := h 7 D hD
  have h3 : (S.card : ℚ) ≤ 4 := by exact_mod_cast h1 S hS
  norm_num at h2
  linarith

/-- **The constant `1 / 2` in the question of Albertson is best possible**: for `c > 1 / 2` it is
not true that every oriented planar graph with `n` vertices has an acyclic set with at least `c n`
vertices. -/
theorem not_forall_mul_le_card_acyclicSet {c : ℝ} (hc : 1 / 2 < c) :
    ¬ ∀ (n : ℕ) (D : Digraph (Fin n)), IsOrientedPlanar D →
      ∃ S : Finset (Fin n), IsAcyclicSet D S ∧ c * n ≤ S.card := by
  intro h
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * c - 1))
  have hc' : 0 < 2 * c - 1 := by linarith
  have hk0 : 0 < k := by exact_mod_cast (one_div_pos.2 hc').trans hk
  obtain ⟨-, D, hD, -, -, h1⟩ :=
    exists_isOrientedPlanar_digirth_acyclicSet (n := 2 * k + 1) (g := 3) le_rfl (by lia)
  obtain ⟨S, hS, h2⟩ := h _ D hD
  have h3 : S.card ≤ k + 1 := (h1 ⟨S, hS, rfl⟩).trans (by lia)
  have h3' : (S.card : ℝ) ≤ k + 1 := by exact_mod_cast h3
  rw [div_lt_iff₀ hc'] at hk
  push_cast at h2
  nlinarith

end TopComb
