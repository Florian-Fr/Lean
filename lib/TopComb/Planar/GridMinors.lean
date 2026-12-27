module

public import TopComb.Planar.GridGraphs
public import TopComb.Planar.FiveColorPlane
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Planar graphs are minors of grid graphs

* `TopComb.IsPlanarGraph.exists_forall_isMinorOf_gridGraph`: **every finite planar graph is a minor
  of all sufficiently large grid graphs**.
* `TopComb.connected_gridPointsNear`: let `K` be a nonempty connected subset of `ℝ²`. The points `g`
  of the lattice `ℤ²` such that `δ g` has distance less than `δ` from `K`, in the maximum norm,
  induce a connected subgraph of the grid.

**Proof.** The edges of the graph are drawn as arbitrary continuous curves. Divide the curve of
every edge into three parts. The points of a vertex `v` and the parts of the curves that begin in
this point form a compact connected set `A v`; the middle part of the curve of an edge `e` is a
compact connected set `C e`. The sets `A v` are pairwise disjoint, the sets `C e` are pairwise
disjoint, and `C e` meets `A v` if and only if `v` is an end of `e`. For small `δ` the same holds
for the lattice points near these sets, and `TopComb.isMinorOf_of_connectors` applies. No polygonal
approximation of the curves is used, and the vertices may have any degree.
-/

noncomputable section

open Set Metric Topology unitInterval SimpleGraph

namespace TopComb

/-! ### Lattice points near a connected set -/

/-- The point `δ g` of the plane for a lattice point `g`. -/
def latticePoint (δ : ℝ) (g : ℤ × ℤ) : ℝ × ℝ :=
  (δ * g.1, δ * g.2)

/-- The lattice points `g` such that `δ g` has distance less than `δ` from the set `K`. -/
def gridPointsNear (δ : ℝ) (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) :=
  {g | latticePoint δ g ∈ thickening δ K}

variable {δ : ℝ} {K K' : Set (ℝ × ℝ)}

theorem mem_gridPointsNear {g : ℤ × ℤ} : g ∈ gridPointsNear δ K ↔
    ∃ y ∈ K, |δ * g.1 - y.1| < δ ∧ |δ * g.2 - y.2| < δ := by
  simp only [gridPointsNear, mem_ofPred_eq, mem_thickening_iff, latticePoint, Prod.dist_eq,
    Real.dist_eq, max_lt_iff]

/-- Every point of the plane is near a lattice point. -/
theorem exists_near_latticePoint (hδ : 0 < δ) (y : ℝ × ℝ) :
    ∃ g : ℤ × ℤ, |δ * g.1 - y.1| < δ ∧ |δ * g.2 - y.2| < δ := by
  have key (t : ℝ) : |δ * ⌊t / δ⌋ - t| < δ := by
    have h₁ := Int.floor_le (t / δ)
    have h₂ := Int.lt_floor_add_one (t / δ)
    rw [le_div_iff₀ hδ] at h₁
    rw [div_lt_iff₀ hδ] at h₂
    rw [abs_lt]
    constructor <;> nlinarith
  exact ⟨(⌊y.1 / δ⌋, ⌊y.2 / δ⌋), key _, key _⟩

theorem gridPointsNear_inter_nonempty (hδ : 0 < δ) (h : (K ∩ K').Nonempty) :
    (gridPointsNear δ K ∩ gridPointsNear δ K').Nonempty := by
  obtain ⟨y, hy, hy'⟩ := h
  obtain ⟨g, hg⟩ := exists_near_latticePoint hδ y
  exact ⟨g, mem_gridPointsNear.2 ⟨y, hy, hg⟩, mem_gridPointsNear.2 ⟨y, hy', hg⟩⟩

/-- Two integers with multiples of `δ` near the same number are equal or neighbours. -/
theorem eq_or_adj_of_near {t : ℝ} {i j : ℤ} (hi : |δ * i - t| < δ) (hj : |δ * j - t| < δ) :
    i = j ∨ (hasse ℤ).Adj i j := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt hi
  rw [abs_lt] at hi hj
  have h₁ : (i : ℝ) < j + 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hδ.le]
  have h₂ : (j : ℝ) < i + 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hδ.le]
  have h₁ : i < j + 2 := by exact_mod_cast h₁
  have h₂ : j < i + 2 := by exact_mod_cast h₂
  rw [hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq]
  lia

/-- **Discretization of a connected set**: the lattice points near a nonempty connected set induce a
connected subgraph of the grid. -/
theorem connected_gridPointsNear (hδ : 0 < δ) (hne : K.Nonempty) (hK : IsPreconnected K) :
    ((hasse ℤ □ hasse ℤ).induce (gridPointsNear δ K)).Connected := by
  have hne' : (gridPointsNear δ K).Nonempty :=
    (gridPointsNear_inter_nonempty hδ (hne.mono (subset_inter subset_rfl subset_rfl))).left
  refine connected_induce_iff.2 ⟨hne', fun g hg T hgT hT => ?_⟩
  by_contra hsub
  obtain ⟨g', hg', hgT'⟩ := not_subset.1 hsub
  -- the open sets of the points near lattice points in `T` and near the other ones
  let O : Set (ℤ × ℤ) → Set (ℝ × ℝ) := fun S =>
    ⋃ g ∈ S, {y | |δ * g.1 - y.1| < δ ∧ |δ * g.2 - y.2| < δ}
  have hO (S : Set (ℤ × ℤ)) : IsOpen (O S) := by
    exact isOpen_biUnion fun g _ => (isOpen_lt (by fun_prop) continuous_const).and
      (isOpen_lt (by fun_prop) continuous_const)
  have hcov : K ⊆ O (gridPointsNear δ K ∩ T) ∪ O (gridPointsNear δ K \ T) := by
    intro y hy
    obtain ⟨p, hp⟩ := exists_near_latticePoint hδ y
    have hpK : p ∈ gridPointsNear δ K := mem_gridPointsNear.2 ⟨y, hy, hp⟩
    by_cases hpT : p ∈ T
    · exact Or.inl (mem_biUnion (s := gridPointsNear δ K ∩ T) ⟨hpK, hpT⟩ hp)
    · exact Or.inr (mem_biUnion (s := gridPointsNear δ K \ T) ⟨hpK, hpT⟩ hp)
  have hmeet {p : ℤ × ℤ} {S : Set (ℤ × ℤ)} (hp : p ∈ gridPointsNear δ K) (hpS : p ∈ S) :
      (K ∩ O S).Nonempty := by
    obtain ⟨y, hy, h⟩ := mem_gridPointsNear.1 hp
    exact ⟨y, hy, mem_biUnion hpS h⟩
  obtain ⟨y, hy, h₁, h₂⟩ := hK _ _ (hO _) (hO _) hcov (hmeet hg ⟨hg, hgT⟩) (hmeet hg' ⟨hg', hgT'⟩)
  obtain ⟨p, ⟨hp, hpT⟩, hpy⟩ := mem_iUnion₂.1 h₁
  obtain ⟨q, ⟨hq, hqT⟩, hqy⟩ := mem_iUnion₂.1 h₂
  -- from `p` to `q` in two steps
  have hr : (q.1, p.2) ∈ gridPointsNear δ K := mem_gridPointsNear.2 ⟨y, hy, hqy.1, hpy.2⟩
  have hrT : (q.1, p.2) ∈ T := by
    rcases eq_or_adj_of_near hpy.1 hqy.1 with h | h
    · exact h ▸ hpT
    · exact hT p hp hpT _ hr (boxProd_adj.2 (Or.inl ⟨h, rfl⟩))
  refine hqT ?_
  rcases eq_or_adj_of_near hpy.2 hqy.2 with h | h
  · have : (q.1, p.2) = q := Prod.ext rfl h
    exact this ▸ hrT
  · exact hT _ hr hrT q hq (boxProd_adj.2 (Or.inr ⟨h, rfl⟩))

/-- **Discretization of finitely many compact sets**: for a suitable `δ`, the sets of lattice points
near disjoint members of the family are disjoint. -/
theorem exists_disjoint_gridPointsNear {ι : Type*} [Finite ι] {K : ι → Set (ℝ × ℝ)}
    (hK : ∀ i, IsCompact (K i)) : ∃ δ > 0, ∀ i j, Disjoint (K i) (K j) →
      Disjoint (gridPointsNear δ (K i)) (gridPointsNear δ (K j)) := by
  have key (p : ι × ι) : ∃ δ > 0, Disjoint (K p.1) (K p.2) →
      Disjoint (thickening δ (K p.1)) (thickening δ (K p.2)) := by
    by_cases h : Disjoint (K p.1) (K p.2)
    · obtain ⟨δ, hδ, h'⟩ := h.exists_thickenings (hK _) (hK _).isClosed
      exact ⟨δ, hδ, fun _ => h'⟩
    · exact ⟨1, one_pos, fun h' => (h h').elim⟩
  choose ε hε hd using key
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ p, δ ≤ ε p := by
    rcases isEmpty_or_nonempty (ι × ι) with h | h
    · exact ⟨1, one_pos, fun p => h.elim p⟩
    · obtain ⟨p, hp⟩ := Finite.exists_min ε
      exact ⟨ε p, hε p, hp⟩
  refine ⟨δ, hδ, fun i j hij => ?_⟩
  exact ((hd (i, j) hij).mono (thickening_mono (hδε _) _) (thickening_mono (hδε _) _)).preimage _

/-- The lattice points near a bounded set are bounded. -/
theorem exists_natAbs_le_of_isBounded (hδ : 0 < δ) (hK : Bornology.IsBounded K) :
    ∃ N : ℕ, ∀ g ∈ gridPointsNear δ K, |g.1| ≤ N ∧ |g.2| ≤ N := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R / δ + 1)
  refine ⟨N, fun g hg => ?_⟩
  obtain ⟨y, hy, h₁, h₂⟩ := mem_gridPointsNear.1 hg
  have hy := hR y hy
  have key {i : ℤ} {t : ℝ} (ht : |t| ≤ R) (hi : |δ * i - t| < δ) : |i| ≤ N := by
    have h : δ * |(i : ℝ)| < R + δ := by
      calc δ * |(i : ℝ)| = |δ * i| := by rw [abs_mul, abs_of_pos hδ]
        _ = |(δ * i - t) + t| := by ring_nf
        _ ≤ |δ * i - t| + |t| := abs_add_le _ _
        _ < R + δ := by linarith
    have h' : |(i : ℝ)| < R / δ + 1 := by
      rw [div_add_one hδ.ne', lt_div_iff₀ hδ, mul_comm]
      exact h
    exact_mod_cast h'.le.trans hN
  exact ⟨key ((norm_fst_le y).trans hy) h₁, key ((norm_snd_le y).trans hy) h₂⟩

/-- The square of side `2 N` in the infinite grid is a minor of a finite grid graph. -/
theorem isMinorOf_gridGraph_induce_box (N : ℕ) :
    IsMinorOf ((hasse ℤ □ hasse ℤ).induce {g : ℤ × ℤ | |g.1| ≤ N ∧ |g.2| ≤ N})
      (gridGraph (2 * N + 1) (2 * N + 1)) := by
  have key {i : ℤ} (h : |i| ≤ N) : (i + N).toNat < 2 * N + 1 ∧ ((i + N).toNat : ℤ) = i + N := by
    rw [abs_le] at h
    lia
  refine isMinorOf_of_hom ⟨fun g => (⟨(g.1.1 + N).toNat, (key g.2.1).1⟩,
    ⟨(g.1.2 + N).toNat, (key g.2.2).1⟩), fun {a b} hab => ?_⟩ fun a b hab => ?_
  · have ha := a.2
    have hb := b.2
    have hab : (hasse ℤ □ hasse ℤ).Adj a.1 b.1 := hab
    rw [boxProd_adj, hasse_adj, hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq,
      Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq] at hab
    have h₁ := (key ha.1).2
    have h₂ := (key ha.2).2
    have h₃ := (key hb.1).2
    have h₄ := (key hb.2).2
    rw [gridGraph_adj]
    rw [Fin.ext_iff, Fin.ext_iff]
    dsimp only [RelHom.coeFn_mk]
    lia
  · have h : (a.1.1 + N).toNat = (b.1.1 + N).toNat := congrArg (fun p => p.1.1) hab
    have h' : (a.1.2 + N).toNat = (b.1.2 + N).toNat := congrArg (fun p => p.2.1) hab
    have h₁ := (key a.2.1).2
    have h₂ := (key a.2.2).2
    have h₃ := (key b.2.1).2
    have h₄ := (key b.2.2).2
    exact Subtype.ext (Prod.ext (by lia) (by lia))

/-! ### Compact connected sets for vertices and edges -/

/-- **Graphs given by compact connected sets in the plane.** Let `A w` be pairwise disjoint nonempty
compact connected subsets of `ℝ²` for the vertices `w` of a finite graph `H`, and `C e` pairwise
disjoint nonempty compact connected sets for the edges. If `C e` meets `A w` for the ends `w` of `e`
and is disjoint from the other sets `A w`, then `H` is a minor of a grid graph. -/
theorem exists_isMinorOf_gridGraph {W : Type*} [Finite W] {H : SimpleGraph W}
    {A : W → Set (ℝ × ℝ)} {C : H.edgeSet → Set (ℝ × ℝ)}
    (hA : ∀ w, IsCompact (A w)) (hAc : ∀ w, IsConnected (A w))
    (hC : ∀ e, IsCompact (C e)) (hCc : ∀ e, IsConnected (C e))
    (hAd : Pairwise (Function.onFun Disjoint A)) (hCd : Pairwise (Function.onFun Disjoint C))
    (h₁ : ∀ e : H.edgeSet, ∀ w ∈ e.1, (A w ∩ C e).Nonempty)
    (h₂ : ∀ e : H.edgeSet, ∀ w ∉ e.1, Disjoint (A w) (C e)) :
    ∃ n, IsMinorOf H (gridGraph n n) := by
  have hK : ∀ i, IsCompact (Sum.elim A C i) := by
    rintro (w | e)
    exacts [hA w, hC e]
  obtain ⟨δ, hδ, hd⟩ := exists_disjoint_gridPointsNear hK
  obtain ⟨N, hN⟩ := exists_natAbs_le_of_isBounded hδ (isCompact_iUnion hK).isBounded
  have hsub (i : W ⊕ H.edgeSet) : gridPointsNear δ (Sum.elim A C i) ⊆
      {g : ℤ × ℤ | |g.1| ≤ N ∧ |g.2| ≤ N} := fun g hg =>
    hN g (thickening_subset_of_subset δ (subset_iUnion _ i) hg)
  refine ⟨2 * N + 1, IsMinorOf.trans ?_ (isMinorOf_gridGraph_induce_box N)⟩
  refine isMinorOf_of_connectors (A := fun w => Subtype.val ⁻¹' gridPointsNear δ (A w))
    (C := fun e => Subtype.val ⁻¹' gridPointsNear δ (C e)) (fun w => ?_) (fun e => ?_)
    (fun w w' hw => (hd (.inl w) (.inl w') (hAd hw)).preimage _)
    (fun e e' he => (hd (.inr e) (.inr e') (hCd he)).preimage _) (fun e w hw => ?_)
    fun e w hw => (hd (.inl w) (.inr e) (h₂ e w hw)).preimage _
  · exact connected_induce_induce (hsub (.inl w))
      (connected_gridPointsNear hδ (hAc w).1 (hAc w).2)
  · exact connected_induce_induce (hsub (.inr e))
      (connected_gridPointsNear hδ (hCc e).1 (hCc e).2)
  · obtain ⟨g, hg, hg'⟩ := gridPointsNear_inter_nonempty hδ (h₁ e w hw)
    exact ⟨⟨g, hsub (.inl w) hg⟩, hg, hg'⟩

/-! ### The theorem -/

namespace GraphDrawing

universe u v

variable {V : Type u} {E : Type v} {ends : E → Sym2 V} {X : Type*} [TopologicalSpace X]
  (D : GraphDrawing ends X)

/-- The point of the vertex `v` together with the parts `[0, a]` and `[b, 1]` of the curves of the
edges that begin or end in this point. -/
def star (a b : I) (v : V) : Set X :=
  {D.point v} ∪ ((⋃ e, ⋃ _ : D.arc e 0 = D.point v, D.arc e '' Icc 0 a) ∪
    ⋃ e, ⋃ _ : D.arc e 1 = D.point v, D.arc e '' Icc b 1)

variable {D} {a b : I}

theorem isCompact_star [Finite E] (v : V) : IsCompact (D.star a b v) :=
  isCompact_singleton.union ((isCompact_iUnion fun e => isCompact_iUnion fun _ =>
    isCompact_Icc.image (D.arc e).continuous).union (isCompact_iUnion fun e => isCompact_iUnion
      fun _ => isCompact_Icc.image (D.arc e).continuous))

theorem isConnected_star (v : V) : IsConnected (D.star a b v) := by
  refine ⟨⟨_, Or.inl rfl⟩, isPreconnected_of_forall (D.point v) ?_⟩
  rintro y (rfl | hy | hy)
  · exact ⟨{D.point v}, subset_union_left, rfl, rfl, isPreconnected_singleton⟩
  · obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨_, fun z hz => Or.inr (Or.inl (mem_iUnion₂.2 ⟨e, he, hz⟩)),
      he ▸ mem_image_of_mem _ (left_mem_Icc.2 unitInterval.nonneg'), hy,
      isPreconnected_Icc.image _ (D.arc e).continuous.continuousOn⟩
  · obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨_, fun z hz => Or.inr (Or.inr (mem_iUnion₂.2 ⟨e, he, hz⟩)),
      he ▸ mem_image_of_mem _ (right_mem_Icc.2 unitInterval.le_one'), hy,
      isPreconnected_Icc.image _ (D.arc e).continuous.continuousOn⟩

/-- A point of a star different from its centre lies in the interior of an edge. -/
theorem eq_or_of_mem_star (ha : a < 1) (hb : 0 < b) {v : V} {x : X} (hx : x ∈ D.star a b v) :
    x = D.point v ∨ ∃ e, ∃ t ∈ Ioo (0 : I) 1, D.arc e t = x ∧
      ((t ≤ a ∧ D.arc e 0 = D.point v) ∨ (b ≤ t ∧ D.arc e 1 = D.point v)) := by
  rcases hx with hx | hx | hx
  · exact Or.inl hx
  · obtain ⟨e, he, t, ht, rfl⟩ := mem_iUnion₂.1 hx
    rcases ht.1.eq_or_lt with rfl | h
    · exact Or.inl he
    · exact Or.inr ⟨e, t, ⟨h, ht.2.trans_lt ha⟩, rfl, Or.inl ⟨ht.2, he⟩⟩
  · obtain ⟨e, he, t, ht, rfl⟩ := mem_iUnion₂.1 hx
    rcases ht.2.eq_or_lt with rfl | h
    · exact Or.inl he
    · exact Or.inr ⟨e, t, ⟨hb.trans_le ht.1, h⟩, rfl, Or.inr ⟨ht.1, he⟩⟩

/-- Two points in the interiors of edges are equal only if the edges and the parameters are. -/
theorem eq_and_eq_of_arc_eq {e e' : E} {t t' : I} (ht : t ∈ Ioo (0 : I) 1)
    (ht' : t' ∈ Ioo (0 : I) 1) (h : D.arc e t = D.arc e' t') : e = e' ∧ t = t' := by
  obtain rfl : e = e' := by
    by_contra he
    exact D.arc_ne_arc e e' he t ht t' ht' h
  exact ⟨rfl, D.arc_injOn e ht ht' h⟩

theorem disjoint_star (ha : a < 1) (hb : 0 < b) (hab : a < b) {v v' : V} (hv : v ≠ v') :
    Disjoint (D.star a b v) (D.star a b v') := by
  refine disjoint_left.2 fun x hx hx' => ?_
  rcases eq_or_of_mem_star ha hb hx with rfl | ⟨e, t, ht, rfl, h⟩ <;>
    rcases eq_or_of_mem_star ha hb hx' with h' | ⟨e', t', ht', hx'', h'⟩
  · exact hv (D.point_injective h')
  · exact D.arc_ne_point e' t' ht' v hx''
  · exact D.arc_ne_point e t ht v' h'
  · obtain ⟨rfl, rfl⟩ := eq_and_eq_of_arc_eq ht' ht hx''
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact hv (D.point_injective (h₂.symm.trans h₄))
    · exact absurd (h₃.trans h₁) (not_le.2 hab)
    · exact absurd (h₁.trans h₃) (not_le.2 hab)
    · exact hv (D.point_injective (h₂.symm.trans h₄))

theorem disjoint_star_middle (ha₀ : 0 < a) (hb₁ : b < 1) (hab : a < b) {v : V} {e : E}
    (hv : v ∉ ends e) : Disjoint (D.star a b v) (D.arc e '' Icc a b) := by
  refine disjoint_left.2 ?_
  rintro x hx ⟨t, ht, rfl⟩
  have ht : t ∈ Ioo (0 : I) 1 := ⟨ha₀.trans_le ht.1, ht.2.trans_lt hb₁⟩
  rcases eq_or_of_mem_star (hab.trans hb₁) (ha₀.trans hab) hx with h | ⟨e', t', ht', h, h'⟩
  · exact D.arc_ne_point e t ht v h
  · obtain ⟨rfl, -⟩ := eq_and_eq_of_arc_eq ht' ht h
    exact hv (h'.elim (fun h => mem_ends_of_arc_eq h.2) fun h => mem_ends_of_arc_eq h.2)

theorem star_inter_middle_nonempty (hab : a < b) {v : V} {e : E} (hv : v ∈ ends e) :
    (D.star a b v ∩ D.arc e '' Icc a b).Nonempty := by
  have h : D.point v ∈ (ends e).map D.point := Sym2.mem_map.2 ⟨v, hv, rfl⟩
  rw [← D.arc_ends, Sym2.mem_iff] at h
  rcases h with h | h
  · exact ⟨D.arc e a, Or.inr (Or.inl (mem_iUnion₂.2 ⟨e, h.symm, a, ⟨unitInterval.nonneg', le_rfl⟩,
      rfl⟩)), a, ⟨le_rfl, hab.le⟩, rfl⟩
  · exact ⟨D.arc e b, Or.inr (Or.inr (mem_iUnion₂.2 ⟨e, h.symm, b, ⟨le_rfl, unitInterval.le_one'⟩,
      rfl⟩)), b, ⟨hab.le, le_rfl⟩, rfl⟩

end GraphDrawing

/-- **Every finite planar graph is a minor of a grid graph**, and of all larger grid graphs. The
edges of the drawing may be arbitrary continuous curves. G. M. Ziegler, *Lectures on Polytopes*,
Lemma 4.5. -/
theorem IsPlanarGraph.exists_forall_isMinorOf_gridGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsPlanarGraph G) : ∃ k, ∀ m n, k ≤ m → k ≤ n → IsMinorOf G (gridGraph m n) := by
  obtain ⟨D₀⟩ := hG
  let f := euclideanPlaneHomeomorph.trans Complex.equivRealProdCLM.toHomeomorph
  let D := D₀.map (f : C(_, ℝ × ℝ)) f.injective
  obtain ⟨a, ha₀, ha₁⟩ := exists_between (zero_lt_one : (0 : I) < 1)
  obtain ⟨b, hab, hb₁⟩ := exists_between ha₁
  obtain ⟨k, hk⟩ := exists_isMinorOf_gridGraph (H := G) (A := D.star a b)
    (C := fun e => D.arc e '' Icc a b) D.isCompact_star D.isConnected_star
    (fun e => isCompact_Icc.image (D.arc e).continuous)
    (fun e => (isConnected_Icc hab.le).image _ (D.arc e).continuous.continuousOn)
    (fun v v' hv => D.disjoint_star ha₁ (ha₀.trans hab) hab hv)
    (fun e e' he => disjoint_left.2 (by
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
      exact D.arc_ne_arc e' e (Ne.symm he) t' ⟨ha₀.trans_le ht'.1, ht'.2.trans_lt hb₁⟩ t
        ⟨ha₀.trans_le ht.1, ht.2.trans_lt hb₁⟩ h))
    (fun e v hv => D.star_inter_middle_nonempty hab hv)
    (fun e v hv => D.disjoint_star_middle ha₀ hb₁ hab hv)
  exact ⟨k, fun m n hm hn => hk.trans (isMinorOf_gridGraph_of_le hm hn)⟩

end TopComb
