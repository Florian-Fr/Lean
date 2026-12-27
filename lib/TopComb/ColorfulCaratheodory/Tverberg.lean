module

public import TopComb.ColorfulCaratheodory.Vectors
import TopComb.Convex.ColorfulKirchberger

/-!
# Tverberg partitions with a condition on two points

Let `x i`, `i ∈ ι`, be at least `(r - 1)(d + 1) + 1` points in a real vector space of dimension `d`,
and let `a ≠ b` be two indices.

* `TopComb.exists_constrained_tverberg_partition`: let `G` be a connected graph on two disjoint
  copies of `{1, …, r}` with edges only between the two copies. Then the points can be partitioned
  into `r` classes such that the convex hulls of the classes have a common point, and such that the
  number of the class of `x a` in the first copy and the number of the class of `x b` in the second
  copy are adjacent in `G`. This is Corollary 2.8 of arXiv:2607.06172.
* `TopComb.exists_tverberg_partition_ne`: if `r ≥ 3`, there is a partition into `r` classes with a
  common point of the convex hulls such that `x a` and `x b` are in different classes. This is
  Corollary 2.9 of arXiv:2607.06172.

The proof applies the constrained colorful Carathéodory theorem
`TopComb.exists_constrained_transversal_zero_mem_convexHull` to Sarkaria's lifts of the points in
dimension `(r - 1)(d + 1)`, where the class `i` consists of the `r` lifts of `x i`.

## References

* P. V. M. Blagojević, R. N. Karasev, B. Zsigri, *Cone and constrained colorful Carathéodory
  theorems*, arXiv:2607.06172.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb

/-- If a connected graph is mapped into the graph induced on `S`, and the map is onto `S`, then this
graph is connected. -/
theorem connected_induce_of_forall_mem {W V : Type*} {G : SimpleGraph W} {G' : SimpleGraph V}
    (hG : G.Connected) (f : W → V) (hf : ∀ x y, G.Adj x y → G'.Adj (f x) (f y)) {S : Set V}
    (hS : ∀ x, f x ∈ S) (hS' : ∀ v ∈ S, ∃ x, f x = v) : (G'.induce S).Connected := by
  have := hG.nonempty
  have : Nonempty S := ⟨⟨f (Classical.arbitrary W), hS _⟩⟩
  let g : G →g G'.induce S := ⟨fun x => ⟨f x, hS x⟩, fun {x y} h => hf x y h⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨x, hx⟩ := hS' u u.2
  obtain ⟨y, hy⟩ := hS' v v.2
  have h := (hG.preconnected x y).map g
  rwa [show g x = u from Subtype.ext hx, show g y = v from Subtype.ext hy] at h

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype ι]

/-- **Tverberg's theorem with a condition on two points** (Corollary 2.8 of arXiv:2607.06172). Let
`x i`, `i ∈ ι`, be at least `(r - 1)(d + 1) + 1` points in a real vector space of dimension `d`, and
let `a ≠ b`. Let `G` be a connected graph on two copies of `Fin r` whose edges join elements of
different copies. Then there is a partition of the index set into the classes `{i | c i = j}`,
`j < r`, such that the convex hulls of the points of the `r` classes have a common point and `c a`
in the first copy is adjacent in `G` to `c b` in the second copy. -/
theorem exists_constrained_tverberg_partition {r : ℕ}
    (hι : (r - 1) * (finrank ℝ E + 1) < Fintype.card ι) (x : ι → E) {a b : ι} (hab : a ≠ b)
    (G : SimpleGraph (Fin r ⊕ Fin r)) (hG : G ≤ completeBipartiteGraph (Fin r) (Fin r))
    (hconn : G.Connected) :
    ∃ c : ι → Fin r, (⋂ j, convexHull ℝ (x '' {i | c i = j})).Nonempty ∧
      G.Adj (Sum.inl (c a)) (Sum.inr (c b)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := by
    obtain ⟨v⟩ := hconn.nonempty
    have : 0 < r := by rcases v with v | v <;> exact v.pos
    exact ⟨r - 1, by omega⟩
  have hdim : finrank ℝ (Fin m → E × ℝ) = m * (finrank ℝ E + 1) := by
    rw [Module.finrank_pi_fintype]
    simp
  -- the graph on the lifts of `x a` and `x b`
  let f : Fin (m + 1) ⊕ Fin (m + 1) → ι × Fin (m + 1) := Sum.elim (fun j => (a, j)) fun j => (b, j)
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Prod.ext_iff.1 h).2
    · exact absurd (Prod.ext_iff.1 h).1 hab
    · exact absurd (Prod.ext_iff.1 h).1 hab.symm
    · exact congrArg Sum.inr (Prod.ext_iff.1 h).2
  let G' : SimpleGraph (ι × Fin (m + 1)) := G.map f
  have hG' : ∀ u v, G'.Adj (f u) (f v) ↔ G.Adj u v := fun u v =>
    SimpleGraph.map_adj_apply (f := ⟨f, hf⟩)
  let U : ι → Finset (ι × Fin (m + 1)) := fun i => {v | v.1 = i}
  have hU : ∀ i v, v ∈ U i ↔ v.1 = i := fun i v => by simp [U]
  -- the lifts of `x i` have `0` in their convex hull
  have h0 : ∀ i, (0 : Fin m → E × ℝ) ∈
      convexHull ℝ ((fun v : ι × Fin (m + 1) => sarkariaLift (x v.1) v.2) '' U i) := fun i => by
    refine convexHull_mono ?_ (zero_mem_convexHull_sarkariaLift (m := m) (S := fun _ => {x i})
      (p := x i) fun j => subset_convexHull ℝ _ rfl)
    rintro _ ⟨j, y, rfl, rfl⟩
    exact ⟨(i, j), mem_coe.2 ((hU i _).2 rfl), rfl⟩
  have hbip : G'.IsBipartiteWith (U a : Set (ι × Fin (m + 1))) (U b : Set (ι × Fin (m + 1))) := by
    refine ⟨disjoint_coe.2 (disjoint_left.2 fun v hv hv' =>
      hab (((hU a v).1 hv).symm.trans ((hU b v).1 hv'))), fun v w h' => ?_⟩
    obtain ⟨-, v, w, h, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).1 h'
    have h1 := hG h
    rcases v with v | v <;> rcases w with w | w <;> simp_all [f]
  have hconn' : (G'.induce ((U a : Set (ι × Fin (m + 1))) ∪ (U b : Set (ι × Fin (m + 1))))
      ).Connected := by
    refine connected_induce_of_forall_mem hconn f (fun u v h => (hG' u v).2 h) (fun v => ?_)
      fun v hv => ?_
    · rcases v with v | v
      · exact .inl (mem_coe.2 ((hU a _).2 rfl))
      · exact .inr (mem_coe.2 ((hU b _).2 rfl))
    · rcases hv with hv | hv
      · exact ⟨.inl v.2, Prod.ext ((hU a v).1 hv).symm rfl⟩
      · exact ⟨.inr v.2, Prod.ext ((hU b v).1 hv).symm rfl⟩
  obtain ⟨u, hu, huG, hu0⟩ := exists_constrained_transversal_zero_mem_convexHull
    (fun v : ι × Fin (m + 1) => sarkariaLift (x v.1) v.2) (by rw [hdim]; simpa using hι) U
    (fun i j hij => disjoint_left.2 fun v hv hv' =>
      hij (((hU i v).1 hv).symm.trans ((hU j v).1 hv'))) h0 hab G' hbip hconn'
  have h1 : ∀ i, u i = (i, (u i).2) := fun i => Prod.ext ((hU i _).1 (hu i)) rfl
  refine ⟨fun i => (u i).2, nonempty_iInter_convexHull_of_sarkariaLift (z := x) ?_, ?_⟩
  · have h2 : (fun i => sarkariaLift (m := m) (x i) (u i).2) =
        (fun v : ι × Fin (m + 1) => sarkariaLift (x v.1) v.2) ∘ u := by
      funext i
      rw [Function.comp_apply, (hU i _).1 (hu i)]
    rwa [h2]
  · rw [h1 a, h1 b] at huG
    exact (hG' _ _).1 huG

/-- The graph on two copies of `Fin r` in which different elements of different copies are
adjacent. -/
private def crownGraph (r : ℕ) : SimpleGraph (Fin r ⊕ Fin r) where
  Adj
    | .inl i, .inr j => i ≠ j
    | .inr i, .inl j => i ≠ j
    | _, _ => False
  symm := ⟨by rintro (i | i) (j | j) h <;> first | exact h | exact Ne.symm h⟩
  loopless := ⟨by rintro (i | i) h <;> exact h⟩

private theorem connected_crownGraph {r : ℕ} (hr : 3 ≤ r) : (crownGraph r).Connected := by
  have h3 : ∀ i j : Fin r, ∃ k, k ≠ i ∧ k ≠ j := fun i j => by
    obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset (Fin r)) := by
      by_contra! h
      have h1 := card_le_card (fun k _ => h k : (univ : Finset (Fin r)) ⊆ {i, j})
      have h2 := card_le_two (a := i) (b := j)
      rw [card_univ, Fintype.card_fin] at h1
      omega
    exact ⟨k, by simpa using hk⟩
  have : Nonempty (Fin r ⊕ Fin r) := ⟨.inl ⟨0, by omega⟩⟩
  have hll : ∀ i j, (crownGraph r).Reachable (.inl i) (.inl j) := fun i j => by
    obtain ⟨k, hki, hkj⟩ := h3 i j
    have h1 : (crownGraph r).Adj (.inl i) (.inr k) := hki.symm
    have h2 : (crownGraph r).Adj (.inr k) (.inl j) := hkj
    exact h1.reachable.trans h2.reachable
  have hrl : ∀ i j, (crownGraph r).Reachable (.inr i) (.inl j) := fun i j => by
    obtain ⟨k, hki, -⟩ := h3 i i
    have h1 : (crownGraph r).Adj (.inr i) (.inl k) := hki.symm
    exact h1.reachable.trans (hll k j)
  have h0 : ∀ v, (crownGraph r).Reachable v (.inl ⟨0, by omega⟩) := by
    rintro (i | i)
    · exact hll i _
    · exact hrl i _
  exact ⟨fun u v => (h0 u).trans (h0 v).symm⟩

/-- **Tverberg's theorem with two points in different classes** (Corollary 2.9 of arXiv:2607.06172).
Let `r ≥ 3`, let `x i`, `i ∈ ι`, be at least `(r - 1)(d + 1) + 1` points in a real vector space of
dimension `d`, and let `a ≠ b`. Then there is a partition of the index set into the classes
`{i | c i = j}`, `j < r`, such that the convex hulls of the points of the `r` classes have a common
point and `a`, `b` are in different classes. -/
theorem exists_tverberg_partition_ne {r : ℕ} (hr : 3 ≤ r)
    (hι : (r - 1) * (finrank ℝ E + 1) < Fintype.card ι) (x : ι → E) {a b : ι} (hab : a ≠ b) :
    ∃ c : ι → Fin r, (⋂ j, convexHull ℝ (x '' {i | c i = j})).Nonempty ∧ c a ≠ c b :=
  exists_constrained_tverberg_partition hι x hab (crownGraph r) (by
    rintro (i | i) (j | j) h
    · exact h.elim
    · simp
    · simp
    · exact h.elim) (connected_crownGraph hr)

end TopComb
