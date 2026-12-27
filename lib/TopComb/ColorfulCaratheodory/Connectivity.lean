module

public import TopComb.CohenMacaulay.Matroid
public import TopComb.Leray.Join
public import TopComb.Leray.NonContainment
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Joins and matroid complexes that are not contained in Leray complexes

The results of `TopComb.Leray.NonContainment` compare a complex `C` with Leray properties and a
highly connected complex `X` on a finite set `V`. This module proves the connectivity for the
complexes `X` that occur in the colorful Carathéodory theorems, and states the consequences.

* `TopComb.Leray.acyc_blockJoin_of_lt`, `TopComb.Leray.acyc_familyJoin`: the vanishing of the
  homology of a join in low degrees, for complexes on disjoint sets of vertices of `V`.
* `TopComb.Leray.acyc_induced_indep`: the complex of the independent sets of a matroid induced on
  `W` is homologically `(ρ(W) - 2)`-connected, where `ρ(W)` is the rank of `W`.
* `TopComb.Leray.acyc_transversalComplex`: the same for the partial transversals of disjoint sets
  `U i`, with the number of the sets `U i` that meet `W`.
* `TopComb.Leray.acyc_constrainedComplex`, `TopComb.Leray.acyc_induced_constrainedComplex`: the
  partial transversals for which the pair of the elements of `U a` and `U b` is an edge of a
  connected bipartite graph on `U a ∪ U b`.

Let now `C` be a complex on `V` and `d` a natural number.

* `TopComb.Leray.IsNearPredLeray.exists_indep_notMem`,
  `TopComb.Leray.IsPredLeray.exists_indep_notMem`: if no set `σ` with `ρ(V ∖ σ) < d` is a face of
  `C`, then some independent set is not a face of `C`. Here `C` is `(d - 1)`-Leray, or it is
  near-`(d - 1)`-Leray and the rank is at least `d + 1`.
* `TopComb.Leray.IsPredLeray.exists_transversal_notMem`,
  `TopComb.Leray.IsPredLeray.exists_transversal_notMem_of_pairwise`,
  `TopComb.Leray.IsNearPredLeray.exists_transversal_notMem_of_pairwise`: the corresponding
  statements for transversals.
* `TopComb.Leray.IsNearPredLeray.exists_constrained_transversal_notMem`: let `C` be
  near-`(d - 1)`-Leray, and let `U i` be at least `d + 1` disjoint nonempty sets that are not faces
  of `C`. For every connected bipartite graph on `U a ∪ U b` there is a transversal that is not a
  face of `C` and whose elements in `U a` and `U b` are adjacent.

## References

* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
* A. F. Holmsen, *The intersection of a matroid and an oriented matroid*, Adv. Math. 290 (2016),
  1–14.
* P. V. M. Blagojević, R. N. Karasev, B. Zsigri, *Cone and constrained colorful Carathéodory
  theorems*, arXiv:2607.06172.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain
open scoped Matroid

namespace TopComb.Leray

variable {α ι : Type*} [LinearOrder α] {R : Type*} [CommRing R]

/-! ### Joins on disjoint sets of vertices -/

/-- **The homology of a join in low degrees**, for complexes `X` and `Y` whose vertices lie in a set
`A` and in its complement. If the cycles of `X` on faces with less than `m` vertices and the cycles
of `Y` on faces with less than `n` vertices bound, then the cycles of the join on faces with less
than `m + n` vertices bound. -/
theorem acyc_blockJoin_of_lt {X Y : Set (Finset α)} (hX : IsLowerSet X) (hY : IsLowerSet Y)
    {A : Set α} (hXA : ∀ s ∈ X, (s : Set α) ⊆ A) (hYA : ∀ t ∈ Y, (t : Set α) ⊆ Aᶜ) {m n : ℕ}
    (hm : ∀ k < m, Acyc R X k) (hn : ∀ k < n, Acyc R Y k) {k : ℕ} (hk : k < m + n) :
    Acyc R (blockJoin X Y) k := by
  have := Classical.decPred (· ∈ A)
  let i : α ↪o α ⊕ₗ α := OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inl a))
    fun a b h => Sum.Lex.inl_lt_inl_iff.2 h
  let j : α ↪o α ⊕ₗ α := OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inr a))
    fun a b h => Sum.Lex.inr_lt_inr_iff.2 h
  have hij : ∀ a b, i a < j b := fun a b => Sum.Lex.inl_lt_inr a b
  let f : α → α ⊕ₗ α := fun x => if x ∈ A then i x else j x
  have hf : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp only [f, hx, hy, ite_true, ite_false] at hxy
    · exact i.injective hxy
    · exact absurd hxy (hij x y).ne
    · exact absurd hxy (hij y x).ne'
    · exact j.injective hxy
  have hfX : ∀ s ∈ X, s.map i.toEmbedding = s.image f := fun s hs => by
    rw [map_eq_image]
    exact image_congr fun x hx => by simp [f, hXA s hs hx]
  have hfY : ∀ t ∈ Y, t.map j.toEmbedding = t.image f := fun t ht => by
    rw [map_eq_image]
    exact image_congr fun x hx => by
      have : x ∉ A := hYA t ht hx
      simp [f, this]
  refine (acyc_iff_of_image R hf (T := {v | ∃ s ∈ X, ∃ t ∈ Y,
    s.map i.toEmbedding ∪ t.map j.toEmbedding = v}) fun v => ?_).1
      (acyc_join hij (fun s hs t ht => hX ht hs) (fun s hs t ht => hY ht hs) (fun _ => Iff.rfl)
        hm hn hk)
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨s ∪ t, ⟨s, hs, t, ht, rfl⟩, by
      rw [image_union, hfX s hs, hfY t ht]
      ext x
      simp only [mem_union, mem_image]⟩
  · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨s, hs, t, ht, by
      rw [image_union, hfX s hs, hfY t ht]
      ext x
      simp only [mem_union, mem_image]⟩

/-- The join of the complexes `S i`, `i ∈ J`: the unions of faces `t i ∈ S i`. It is used for
complexes on disjoint sets of vertices. -/
def familyJoin (J : Finset ι) (S : ι → Set (Finset α)) : Set (Finset α) :=
  {s | ∃ t : ι → Finset α, (∀ i ∈ J, t i ∈ S i) ∧ s = J.biUnion t}

theorem isLowerSet_familyJoin (J : Finset ι) {S : ι → Set (Finset α)}
    (hS : ∀ i ∈ J, IsLowerSet (S i)) : IsLowerSet (familyJoin J S) := by
  rintro _ s hs ⟨t, ht, rfl⟩
  refine ⟨fun i => t i ∩ s, fun i hi => hS i hi inter_subset_left (ht i hi), ?_⟩
  rw [← biUnion_inter]
  exact (inter_eq_right.2 hs).symm

theorem familyJoin_insert [DecidableEq ι] {J : Finset ι} {j : ι} (hj : j ∉ J)
    (S : ι → Set (Finset α)) :
    familyJoin (insert j J) S = blockJoin (S j) (familyJoin J S) := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t j, ht j (mem_insert_self j J), J.biUnion t,
      ⟨t, fun i hi => ht i (mem_insert_of_mem hi), rfl⟩, biUnion_insert⟩
  · rintro ⟨s₀, hs₀, _, ⟨t, ht, rfl⟩, rfl⟩
    have h : ∀ i ∈ J, Function.update t j s₀ i = t i := fun i hi =>
      Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _
    refine ⟨Function.update t j s₀, fun i hi => ?_, ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · rwa [Function.update_self]
      · rw [h i hi]
        exact ht i hi
    · rw [biUnion_insert, Function.update_self, biUnion_congr rfl h]

/-- **The homology of a join of several complexes in low degrees.** Let `S i`, `i ∈ J`, be complexes
with vertices in disjoint sets `B i`. If the cycles of `S i` on faces with less than `m i` vertices
bound, then the cycles of the join on faces with less than `∑ i ∈ J, m i` vertices bound. -/
theorem acyc_familyJoin (J : Finset ι) {S : ι → Set (Finset α)} (hS : ∀ i ∈ J, IsLowerSet (S i))
    {B : ι → Set α} (hB : (J : Set ι).PairwiseDisjoint B)
    (hSB : ∀ i ∈ J, ∀ s ∈ S i, (s : Set α) ⊆ B i) {m : ι → ℕ}
    (hm : ∀ i ∈ J, ∀ k < m i, Acyc R (S i) k) {k : ℕ} (hk : k < ∑ i ∈ J, m i) :
    Acyc R (familyJoin J S) k := by
  classical
  induction J using Finset.induction_on generalizing k with
  | empty => simp at hk
  | insert j J hj ih =>
    rw [familyJoin_insert hj]
    rw [sum_insert hj] at hk
    have hJ : ∀ i ∈ J, i ∈ insert j J := fun i hi => mem_insert_of_mem hi
    refine acyc_blockJoin_of_lt (hS j (mem_insert_self j J))
      (isLowerSet_familyJoin J fun i hi => hS i (hJ i hi)) (hSB j (mem_insert_self j J)) ?_
      (hm j (mem_insert_self j J)) (fun k hk => ih (fun i hi => hS i (hJ i hi))
        (hB.subset (by simp)) (fun i hi => hSB i (hJ i hi)) (fun i hi => hm i (hJ i hi)) hk) hk
    rintro _ ⟨t, ht, rfl⟩ x hx hxj
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 (mem_coe.1 hx)
    exact Set.disjoint_left.1 (hB (mem_coe.2 (hJ i hi)) (mem_coe.2 (mem_insert_self j J))
      (ne_of_mem_of_not_mem hi hj)) (hSB i (hJ i hi) _ (ht i hi) hxi) hxj

/-! ### Matroids -/

omit [LinearOrder α] in
theorem isLowerSet_indep (M : Matroid α) : IsLowerSet {s : Finset α | M.Indep s} :=
  fun _ _ hts hs => Matroid.Indep.subset hs (coe_subset.2 hts)

/-- **The complex of the independent sets of a matroid** on a finite set, induced on a set `W`, has
vanishing reduced homology in all degrees at most `ρ(W) - 2`, where `ρ(W)` is the rank of `W`. -/
theorem acyc_induced_indep [Finite α] (M : Matroid α) (W : Finset α) {m : ℕ}
    (hm : (m : ℕ∞) < M.eRk W) : Acyc R (induced {s : Finset α | M.Indep s} W) m := by
  classical
  have hfin : (M ↾ (W : Set α)).Finite := ⟨Set.toFinite _⟩
  obtain ⟨I, hI⟩ := M.exists_isBasis' (W : Set α)
  obtain ⟨B, rfl⟩ : ∃ B : Finset α, (B : Set α) = I := ⟨I.toFinite.toFinset, by simp⟩
  have hB : m < #B := by
    rw [← hI.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard] at hm
    exact_mod_cast hm
  have hBK : B ∈ matroidComplex (M ↾ (W : Set α)) :=
    ⟨card_pos.1 (by omega), hI.indep, hI.subset⟩
  have h := isAcyclicBelow_iff.1
    ((isCohenMacaulay_matroidComplex (M ↾ (W : Set α)) R).isAcyclicBelow hBK) m hB
  have hS : augFaces (matroidComplex (M ↾ (W : Set α))) =
      induced {s : Finset α | M.Indep s} W := by
    ext s
    constructor
    · rintro (rfl | ⟨-, hs⟩)
      · exact ⟨by simp, empty_subset W⟩
      · exact ⟨hs.1, coe_subset.1 hs.2⟩
    · intro hs
      exact s.eq_empty_or_nonempty.imp id fun hne => ⟨hne, hs.1, coe_subset.2 hs.2⟩
  rwa [hS] at h

section Matroid

variable {K : Type*} [Field K] [Fintype α] {C : Set (Finset α)} {d : ℕ}

/-- **The theorem of Kalai, Meshulam and Holmsen on near-Leray complexes and matroids.** Let `C` be
a near-`(d - 1)`-Leray complex over a field on a finite set, and let `M` be a matroid of rank at
least `d + 1`. If no set `σ` whose complement has rank less than `d` is a face of `C`, then some
independent set of `M` is not a face of `C`. This is Theorem 3.2 of arXiv:2607.06172 for matroids.
-/
theorem IsNearPredLeray.exists_indep_notMem (h : IsNearPredLeray K d C) (hC : IsLowerSet C)
    (M : Matroid α) (hr : d < M.eRank)
    (hM : ∀ σ : Finset α, M.eRk ((σ : Set α)ᶜ) < d → σ ∉ C) :
    ∃ σ : Finset α, M.Indep σ ∧ σ ∉ C := by
  refine h.exists_notMem hC (isLowerSet_indep M) ⟨∅, by simp⟩ (fun m hm => ?_)
    fun σ hσ _ m hm => acyc_induced_indep M _ ?_
  · have h1 : induced {s : Finset α | M.Indep s} univ = {s : Finset α | M.Indep s} := by
      ext s
      simp [mem_induced]
    rw [← h1]
    refine acyc_induced_indep M _ (lt_of_le_of_lt (Nat.cast_le.2 hm) ?_)
    rwa [coe_univ, Matroid.eRk_univ_eq]
  · rw [coe_sdiff, coe_univ, ← Set.compl_eq_univ_sdiff]
    exact lt_of_lt_of_le (by exact_mod_cast hm) (not_lt.1 fun h' => hM σ h' hσ)

/-- **The theorem of Kalai and Meshulam on Leray complexes and matroids**, with a bound that
includes the case `d = 0`. Let `C` be a `(d - 1)`-Leray complex over a field on a finite set, and
let `M` be a matroid. If no set `σ` whose complement has rank less than `d` is a face of `C`, then
some independent set of `M` is not a face of `C`. See also
`TopComb.Leray.IsLeray.exists_eRk_compl_le`. -/
theorem IsPredLeray.exists_indep_notMem (h : IsPredLeray K d C) (hC : IsLowerSet C)
    (M : Matroid α) (hM : ∀ σ : Finset α, M.eRk ((σ : Set α)ᶜ) < d → σ ∉ C) :
    ∃ σ : Finset α, M.Indep σ ∧ σ ∉ C := by
  refine h.exists_notMem hC (isLowerSet_indep M) ⟨∅, by simp⟩
    fun σ hσ m hm => acyc_induced_indep M _ ?_
  rw [coe_sdiff, coe_univ, ← Set.compl_eq_univ_sdiff]
  exact lt_of_lt_of_le (by exact_mod_cast hm) (not_lt.1 fun h' => hM σ h' hσ)

end Matroid

/-! ### Transversals -/

section Transversals

variable (U : ι → Finset α)

omit [LinearOrder α] in
/-- The complex of the partial transversals of the sets `U i`: the subsets of the transversals
`{u i}` with `u i ∈ U i`. For disjoint nonempty sets this is the join of the discrete sets `U i`. -/
def transversalComplex : Set (Finset α) :=
  {s | ∃ u : ι → α, (∀ i, u i ∈ U i) ∧ (s : Set α) ⊆ Set.range u}

omit [LinearOrder α] in
/-- The complex of the subsets of the transversals `{u i}`, `u i ∈ U i`, such that `u a` and `u b`
are adjacent in the graph `G`. If the sets `U i` are disjoint and `G` is a bipartite graph between
`U a` and `U b`, where every vertex has a neighbor, this is the join of the graph `G` and the
discrete sets `U i`, `i ≠ a, b`. -/
def constrainedComplex (a b : ι) (G : SimpleGraph α) : Set (Finset α) :=
  {s | ∃ u : ι → α, (∀ i, u i ∈ U i) ∧ G.Adj (u a) (u b) ∧ (s : Set α) ⊆ Set.range u}

omit [LinearOrder α] in
theorem isLowerSet_transversalComplex : IsLowerSet (transversalComplex U) :=
  fun _ _ hts ⟨u, hu, hs⟩ => ⟨u, hu, (coe_subset.2 hts).trans hs⟩

omit [LinearOrder α] in
theorem isLowerSet_constrainedComplex (a b : ι) (G : SimpleGraph α) :
    IsLowerSet (constrainedComplex U a b G) :=
  fun _ _ hts ⟨u, hu, hG, hs⟩ => ⟨u, hu, hG, (coe_subset.2 hts).trans hs⟩

/-- The empty set and the points of `U i` that lie in `W`. -/
private def pointFaces (W : Finset α) (i : ι) : Set (Finset α) := {e | e ⊆ W ∧ ∃ x ∈ U i, e ⊆ {x}}

omit [LinearOrder α] in
private theorem isLowerSet_pointFaces (W : Finset α) (i : ι) : IsLowerSet (pointFaces U W i) :=
  fun _ _ hts ⟨h, x, hx, hs⟩ => ⟨hts.trans h, x, hx, hts.trans hs⟩

private theorem acyc_pointFaces (W : Finset α) (i : ι) :
    ∀ k < (if (U i ∩ W).Nonempty then 1 else 0), Acyc R (pointFaces U W i) k := by
  intro k hk
  split_ifs at hk with h
  · obtain ⟨x, hx⟩ := h
    obtain rfl : k = 0 := by omega
    exact acyc_zero R (w := x) ⟨singleton_subset_iff.2 (mem_inter.1 hx).2, x, (mem_inter.1 hx).1,
      Subset.refl _⟩
  · omega

variable {U}

/-- The partial transversals of the sets `U i`, `i ∈ J`, have vanishing homology below the number of
these sets that meet `W`. -/
private theorem acyc_familyJoin_pointFaces (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (W : Finset α) (J : Finset ι) {k : ℕ} (hk : k < #{i ∈ J | (U i ∩ W).Nonempty}) :
    Acyc R (familyJoin J (pointFaces U W)) k := by
  refine acyc_familyJoin J (fun i _ => isLowerSet_pointFaces U W i) (B := fun i => (U i : Set α))
    (fun i _ j _ hij => disjoint_coe.2 (hU hij)) (fun i _ s hs => ?_)
    (fun i _ => acyc_pointFaces U W i) (by rwa [card_filter] at hk)
  obtain ⟨-, x, hx, hs⟩ := hs
  exact coe_subset.2 (hs.trans (singleton_subset_iff.2 hx))

variable [Fintype ι]

/-- **The partial transversals of disjoint sets** `U i`, induced on a set `W`, have
vanishing reduced homology in the degrees at most `n - 2`, where `n` is the number of the sets
`U i` that meet `W`. -/
theorem acyc_transversalComplex (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (W : Finset α) {k : ℕ} (hk : k < #{i | (U i ∩ W).Nonempty}) :
    Acyc R (induced (transversalComplex U) W) k := by
  classical
  have h : induced (transversalComplex U) W = familyJoin univ (pointFaces U W) := by
    ext s
    constructor
    · rintro ⟨⟨u, hu, hs⟩, hsW⟩
      refine ⟨fun i => s ∩ {u i}, fun i _ => ⟨inter_subset_left.trans hsW, u i, hu i,
        inter_subset_right⟩, ?_⟩
      ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_inter, mem_singleton]
      refine ⟨fun hx => ?_, fun ⟨_, h, _⟩ => h⟩
      obtain ⟨i, hi⟩ := hs hx
      exact ⟨i, hx, hi.symm⟩
    · rintro ⟨t, ht, rfl⟩
      choose htW u hu htu using fun i => ht i (mem_univ i)
      refine ⟨⟨u, hu, fun x hx => ?_⟩, biUnion_subset.2 fun i _ => htW i⟩
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 (mem_coe.1 hx)
      exact ⟨i, (mem_singleton.1 (htu i hi)).symm⟩
  rw [h]
  exact acyc_familyJoin_pointFaces hU W univ hk

/-- The faces of the graph `G` between `U a` and `U b` that lie in `W`. -/
private def edgeFaces (U : ι → Finset α) (a b : ι) (G : SimpleGraph α) (W : Finset α) :
    Set (Finset α) :=
  {e | e ⊆ W ∧ ∃ x ∈ U a, ∃ y ∈ U b, G.Adj x y ∧ e ⊆ {x, y}}

omit [Fintype ι] in
private theorem isLowerSet_edgeFaces (U : ι → Finset α) (a b : ι) (G : SimpleGraph α)
    (W : Finset α) : IsLowerSet (edgeFaces U a b G W) :=
  fun _ _ hts ⟨h, x, hx, y, hy, hG, hs⟩ => ⟨hts.trans h, x, hx, y, hy, hG, hts.trans hs⟩

private theorem induced_constrainedComplex [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (G : SimpleGraph α) (W : Finset α) : induced (constrainedComplex U a b G) W =
      blockJoin (edgeFaces U a b G W) (familyJoin (univ \ {a, b}) (pointFaces U W)) := by
  ext s
  constructor
  · rintro ⟨⟨u, hu, hG, hs⟩, hsW⟩
    refine ⟨s ∩ {u a, u b}, ⟨inter_subset_left.trans hsW, u a, hu a, u b, hu b, hG,
      inter_subset_right⟩, _, ⟨fun i => s ∩ {u i}, fun i _ => ⟨inter_subset_left.trans hsW, u i,
        hu i, inter_subset_right⟩, rfl⟩, ?_⟩
    ext x
    simp only [mem_union, mem_biUnion, mem_sdiff, mem_univ, true_and, mem_inter, mem_singleton,
      mem_insert]
    refine ⟨fun hx => ?_, by tauto⟩
    obtain ⟨i, rfl⟩ := hs hx
    by_cases hi : i = a ∨ i = b
    · exact .inl ⟨hx, hi.imp (congrArg u) (congrArg u)⟩
    · exact .inr ⟨i, hi, hx, rfl⟩
  · rintro ⟨e, ⟨heW, x, hx, y, hy, hG, he⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    have h : ∀ i, ∃ z, z ∈ U i ∧ (i = a → z = x) ∧ (i = b → z = y) ∧
        (i ∈ univ \ {a, b} → t i ⊆ {z}) := by
      intro i
      by_cases hia : i = a
      · subst hia
        exact ⟨x, hx, fun _ => rfl, fun h => absurd h hab, fun h => by simp at h⟩
      by_cases hib : i = b
      · subst hib
        exact ⟨y, hy, fun h => absurd h hia, fun _ => rfl, fun h => by simp at h⟩
      obtain ⟨-, z, hz, htz⟩ := ht i (by simp [hia, hib])
      exact ⟨z, hz, fun h => absurd h hia, fun h => absurd h hib, fun _ => htz⟩
    choose u hu hua hub hut using h
    refine ⟨⟨u, hu, by rwa [hua a rfl, hub b rfl], fun z hz => ?_⟩, union_subset heW
      (biUnion_subset.2 fun i hi => (ht i hi).1)⟩
    rcases mem_union.1 (mem_coe.1 hz) with hz | hz
    · rcases mem_insert.1 (he hz) with rfl | hz
      · exact ⟨a, hua a rfl⟩
      · exact ⟨b, (hub b rfl).trans (mem_singleton.1 hz).symm⟩
    · obtain ⟨i, hi, hz⟩ := mem_biUnion.1 hz
      exact ⟨i, (mem_singleton.1 (hut i hi hz)).symm⟩

omit [LinearOrder α] [Fintype ι] in
/-- In a connected bipartite graph every vertex of the first class has a neighbor. -/
private theorem exists_adj_of_connected {a b : ι} {G : SimpleGraph α}
    (hG : G.IsBipartiteWith (U a : Set α) (U b : Set α))
    (hconn : (G.induce ((U a : Set α) ∪ (U b : Set α))).Connected) (hb : (U b).Nonempty) {x : α}
    (hx : x ∈ U a) : ∃ y ∈ U b, G.Adj x y := by
  obtain ⟨y, hy⟩ := hb
  have hxy : x ≠ y := fun h => Set.disjoint_left.1 hG.disjoint (mem_coe.2 hx) (h ▸ mem_coe.2 hy)
  have : Nontrivial ((U a : Set α) ∪ (U b : Set α) : Set α) :=
    ⟨⟨x, .inl hx⟩, ⟨y, .inr hy⟩, fun h => hxy (congrArg Subtype.val h)⟩
  obtain ⟨z, hz⟩ := hconn.preconnected.exists_adj_of_nontrivial ⟨x, .inl hx⟩
  have hz' : G.Adj x z := hz
  rcases hG.mem_of_adj hz' with h | h
  · exact ⟨z, h.2, hz'⟩
  · exact absurd h.1 (Set.disjoint_left.1 hG.disjoint hx)

/-- The other blocks of the join. -/
private theorem acyc_blockJoin_edgeFaces [DecidableEq ι]
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) {a b : ι} (G : SimpleGraph α)
    (W : Finset α) {m : ℕ} (hm : ∀ k < m, Acyc R (edgeFaces U a b G W) k) {k : ℕ}
    (hk : k < m + #{i ∈ univ \ {a, b} | (U i ∩ W).Nonempty}) :
    Acyc R (blockJoin (edgeFaces U a b G W) (familyJoin (univ \ {a, b}) (pointFaces U W))) k := by
  refine acyc_blockJoin_of_lt (isLowerSet_edgeFaces U a b G W)
    (isLowerSet_familyJoin _ fun i _ => isLowerSet_pointFaces U W i)
    (A := (U a : Set α) ∪ (U b : Set α)) ?_ ?_ hm
    (fun k hk => acyc_familyJoin_pointFaces hU W _ hk) hk
  · rintro s ⟨-, x, hx, y, hy, -, hs⟩ z hz
    rcases mem_insert.1 (hs hz) with rfl | hz
    · exact .inl hx
    · exact .inr (mem_singleton.1 hz ▸ hy)
  · rintro _ ⟨t, ht, rfl⟩ z hz
    obtain ⟨i, hi, hz⟩ := mem_biUnion.1 (mem_coe.1 hz)
    obtain ⟨-, x, hx, htx⟩ := ht i hi
    obtain rfl := mem_singleton.1 (htx hz)
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hi
    rintro (h | h)
    · exact disjoint_left.1 (hU hi.1) hx h
    · exact disjoint_left.1 (hU hi.2) hx h

/-- **The join of a connected bipartite graph and discrete sets.** Let `U i`, `i ∈ ι`, be `r`
disjoint sets and `G` a bipartite graph between `U a` and `U b` that is connected on `U a ∪ U b`. If
the sets `U i` are nonempty, the join of `G` and the sets `U i`, `i ≠ a, b`, is homologically
`(r - 2)`-connected. -/
theorem acyc_constrainedComplex [Finite α] (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hne : ∀ i, (U i).Nonempty) {a b : ι} (hab : a ≠ b) {G : SimpleGraph α}
    (hG : G.IsBipartiteWith (U a : Set α) (U b : Set α))
    (hconn : (G.induce ((U a : Set α) ∪ (U b : Set α))).Connected) {k : ℕ}
    (hk : k < Fintype.card ι) : Acyc R (constrainedComplex U a b G) k := by
  classical
  have := Fintype.ofFinite α
  have h1 : constrainedComplex U a b G = induced (constrainedComplex U a b G) univ := by
    ext s
    simp [mem_induced]
  have hcard : #{i ∈ univ \ {a, b} | (U i ∩ univ).Nonempty} + 2 = Fintype.card ι := by
    rw [filter_true_of_mem fun i _ => by simpa using hne i, ← card_pair hab,
      card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  rw [h1, induced_constrainedComplex hab]
  refine acyc_blockJoin_edgeFaces hU G univ (m := 2) (fun k hk => ?_) (by omega)
  -- the graph is connected
  obtain ⟨r, hr⟩ := hne a
  have hmem : ∀ x y, G.Adj x y → ({x, y} : Finset α) ∈ edgeFaces U a b G univ := by
    intro x y hxy
    rcases hG.mem_of_adj hxy with h | h
    · exact ⟨subset_univ _, x, h.1, y, h.2, hxy, Subset.refl _⟩
    · exact ⟨subset_univ _, y, h.2, x, h.1, hxy.symm, by rw [pair_comm]⟩
  obtain ⟨y, hy, hry⟩ := exists_adj_of_connected hG hconn (hne b) hr
  interval_cases k
  · exact acyc_zero R (w := r) (isLowerSet_edgeFaces U a b G univ (by simp) (hmem r y hry))
  · refine acyc_one_of_reach R (r := r) fun v hv => ?_
    obtain ⟨-, x, hx, y, hy, -, hv⟩ := hv
    have hv' : v ∈ (U a : Set α) ∪ (U b : Set α) := by
      rcases mem_insert.1 (singleton_subset_iff.1 hv) with rfl | h
      · exact .inl hx
      · exact .inr (mem_singleton.1 h ▸ hy)
    have h2 := (SimpleGraph.reachable_iff_reflTransGen _ _).1
      (hconn.preconnected ⟨r, .inl hr⟩ ⟨v, hv'⟩)
    exact h2.lift Subtype.val fun x y hxy => hmem x y hxy

/-- **Induced subcomplexes of the join of a connected bipartite graph and discrete sets.** Let
`U i`, `i ∈ ι`, be `r` disjoint sets and `G` a bipartite graph between `U a` and `U b` that is
connected on `U a ∪ U b`. If every set `U i` meets `W`, then the join of `G` and the sets `U i`,
`i ≠ a, b`, induced on `W`, is homologically `(r - 3)`-connected. -/
theorem acyc_induced_constrainedComplex (hU : Pairwise fun i j => Disjoint (U i) (U j))
    {a b : ι} (hab : a ≠ b) {G : SimpleGraph α}
    (hG : G.IsBipartiteWith (U a : Set α) (U b : Set α))
    (hconn : (G.induce ((U a : Set α) ∪ (U b : Set α))).Connected) {W : Finset α}
    (hW : ∀ i, (U i ∩ W).Nonempty) {k : ℕ} (hk : k + 1 < Fintype.card ι) :
    Acyc R (induced (constrainedComplex U a b G) W) k := by
  classical
  have hcard : #{i ∈ univ \ {a, b} | (U i ∩ W).Nonempty} + 2 = Fintype.card ι := by
    rw [filter_true_of_mem fun i _ => hW i, ← card_pair hab,
      card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  rw [induced_constrainedComplex hab]
  refine acyc_blockJoin_edgeFaces hU G W (m := 1) (fun k hk => ?_) (by omega)
  obtain rfl : k = 0 := by omega
  obtain ⟨x, hx⟩ := hW a
  obtain ⟨hxa, hxW⟩ := mem_inter.1 hx
  obtain ⟨y, hy, hxy⟩ := exists_adj_of_connected hG hconn ((hW b).mono inter_subset_left) hxa
  exact acyc_zero R (w := x) ⟨singleton_subset_iff.2 hxW, x, hxa, y, hy, hxy, by simp⟩

/-! ### Transversals that are not faces of a Leray complex -/

variable {K : Type*} [Field K] [Fintype α] {C : Set (Finset α)} {d : ℕ}

omit [Fintype ι] in
private theorem nonempty_inter_sdiff (hC : IsLowerSet C) {σ s : Finset α}
    (hσ : σ ∈ C) (hs : s ∉ C) : (s ∩ (univ \ σ)).Nonempty := by
  by_contra h
  refine hs (hC (fun x hx => ?_) hσ)
  by_contra hxσ
  exact h ⟨x, by simp [hx, hxσ]⟩

omit [Fintype α] in
private theorem image_notMem (hC : IsLowerSet C) {u : ι → α} {s : Finset α}
    (hs : (s : Set α) ⊆ Set.range u) (hsC : s ∉ C) : univ.image u ∉ C := fun h =>
  hsC (hC (fun x hx => by obtain ⟨i, rfl⟩ := hs hx; exact mem_image_of_mem u (mem_univ i)) h)

/-- If all unions of two of the sets `U i` are not faces of `C`, at most one of the sets `U i` is
contained in a face of `C`. -/
private theorem card_le_card_filter_add_one (hC : IsLowerSet C)
    (hUC : ∀ i j, i ≠ j → U i ∪ U j ∉ C) {σ : Finset α} (hσ : σ ∈ C) :
    Fintype.card ι ≤ #{i | (U i ∩ (univ \ σ)).Nonempty} + 1 := by
  classical
  have h1 : #{i | ¬ (U i ∩ (univ \ σ)).Nonempty} ≤ 1 := by
    refine card_le_one.2 fun i hi j hj => ?_
    by_contra hij
    have h2 := nonempty_inter_sdiff hC hσ (hUC i j hij)
    rw [union_inter_distrib_right, union_nonempty] at h2
    exact h2.elim (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset ι))
    fun i => (U i ∩ (univ \ σ)).Nonempty
  rw [card_univ] at h2
  omega

/-- **Transversals and Leray complexes.** Let `C` be a `(d - 1)`-Leray complex over a field on a
finite set, and let `U i` be at least `d` disjoint nonempty sets that are not faces of `C`. Then
there are elements `u i ∈ U i` such that `{u i}` is not a face of `C`. This is the argument for
Theorem 1.9 of arXiv:2607.06172. -/
theorem IsPredLeray.exists_transversal_notMem (h : IsPredLeray K d C) (hC : IsLowerSet C)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (hne : ∀ i, (U i).Nonempty)
    (hι : d ≤ Fintype.card ι) (hUC : ∀ i, U i ∉ C) :
    ∃ u : ι → α, (∀ i, u i ∈ U i) ∧ univ.image u ∉ C := by
  choose v hv using hne
  obtain ⟨s, ⟨u, hu, hs⟩, hsC⟩ := h.exists_notMem hC (isLowerSet_transversalComplex U)
    ⟨∅, v, hv, by simp⟩ fun σ hσ m hm => acyc_transversalComplex hU _ (by
      rw [filter_true_of_mem fun i _ => nonempty_inter_sdiff hC hσ (hUC i), card_univ]
      omega)
  exact ⟨u, hu, image_notMem hC hs hsC⟩

/-- **Transversals and Leray complexes, with a condition on pairs.** Let `C` be a `(d - 1)`-Leray
complex over a field on a finite set, and let `U i` be at least `d + 1` disjoint nonempty sets such
that `U i ∪ U j` is not a face of `C` for all `i ≠ j`. Then there are elements `u i ∈ U i` such that
`{u i}` is not a face of `C`. This is the argument for Theorem 1.10 of arXiv:2607.06172. -/
theorem IsPredLeray.exists_transversal_notMem_of_pairwise (h : IsPredLeray K d C)
    (hC : IsLowerSet C) (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hne : ∀ i, (U i).Nonempty) (hι : d < Fintype.card ι)
    (hUC : ∀ i j, i ≠ j → U i ∪ U j ∉ C) :
    ∃ u : ι → α, (∀ i, u i ∈ U i) ∧ univ.image u ∉ C := by
  choose v hv using hne
  obtain ⟨s, ⟨u, hu, hs⟩, hsC⟩ := h.exists_notMem hC (isLowerSet_transversalComplex U)
    ⟨∅, v, hv, by simp⟩ fun σ hσ m hm => acyc_transversalComplex hU _ (by
      have := card_le_card_filter_add_one hC hUC hσ
      omega)
  exact ⟨u, hu, image_notMem hC hs hsC⟩

/-- **Transversals and near-Leray complexes, with a condition on pairs.** Let `C` be a
near-`(d - 1)`-Leray complex over a field on a finite set, and let `U i` be at least `d + 1`
disjoint nonempty sets such that `U i ∪ U j` is not a face of `C` for all `i ≠ j`. Then there are
elements `u i ∈ U i` such that `{u i}` is not a face of `C`. This is the argument for Theorem 1.4 of
arXiv:2607.06172. -/
theorem IsNearPredLeray.exists_transversal_notMem_of_pairwise (h : IsNearPredLeray K d C)
    (hC : IsLowerSet C) (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hne : ∀ i, (U i).Nonempty) (hι : d < Fintype.card ι)
    (hUC : ∀ i j, i ≠ j → U i ∪ U j ∉ C) :
    ∃ u : ι → α, (∀ i, u i ∈ U i) ∧ univ.image u ∉ C := by
  choose v hv using hne
  have h1 : transversalComplex U = induced (transversalComplex U) univ := by
    ext s
    simp [mem_induced]
  obtain ⟨s, ⟨u, hu, hs⟩, hsC⟩ := h.exists_notMem hC (isLowerSet_transversalComplex U)
    ⟨∅, v, hv, by simp⟩ (fun m hm => by
      rw [h1]
      refine acyc_transversalComplex hU _ ?_
      rw [filter_true_of_mem fun i _ => by simpa using ⟨v i, hv i⟩, card_univ]
      omega) fun σ hσ _ m hm => acyc_transversalComplex hU _ (by
      have := card_le_card_filter_add_one hC hUC hσ
      omega)
  exact ⟨u, hu, image_notMem hC hs hsC⟩

/-- **Constrained transversals and near-Leray complexes.** Let `C` be a near-`(d - 1)`-Leray complex
over a field on a finite set, and let `U i`, `i ∈ ι`, be at least `d + 1` disjoint nonempty sets
that are not faces of `C`. Let `a ≠ b` and let `G` be a bipartite graph between `U a` and `U b` that
is connected on `U a ∪ U b`. Then there are elements `u i ∈ U i` such that `u a` and `u b` are
adjacent in `G` and `{u i}` is not a face of `C`. This is the argument for Theorem 1.7 of
arXiv:2607.06172. -/
theorem IsNearPredLeray.exists_constrained_transversal_notMem (h : IsNearPredLeray K d C)
    (hC : IsLowerSet C) (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hne : ∀ i, (U i).Nonempty) (hι : d < Fintype.card ι) (hUC : ∀ i, U i ∉ C) {a b : ι}
    (hab : a ≠ b) {G : SimpleGraph α} (hG : G.IsBipartiteWith (U a : Set α) (U b : Set α))
    (hconn : (G.induce ((U a : Set α) ∪ (U b : Set α))).Connected) :
    ∃ u : ι → α, (∀ i, u i ∈ U i) ∧ G.Adj (u a) (u b) ∧ univ.image u ∉ C := by
  classical
  have h0 : (constrainedComplex U a b G).Nonempty := by
    choose v hv using hne
    obtain ⟨y, hy, hxy⟩ := exists_adj_of_connected hG hconn ⟨v b, hv b⟩ (hv a)
    refine ⟨∅, Function.update v b y, fun i => ?_, ?_, by simp⟩
    · rcases eq_or_ne i b with rfl | hi
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hi]
        exact hv i
    · rwa [Function.update_self, Function.update_of_ne hab]
  obtain ⟨s, ⟨u, hu, huG, hs⟩, hsC⟩ := h.exists_notMem hC (isLowerSet_constrainedComplex U a b G)
    h0 (fun m hm => acyc_constrainedComplex hU hne hab hG hconn (by omega))
    fun σ hσ _ m hm => acyc_induced_constrainedComplex hU hab hG hconn
      (fun i => nonempty_inter_sdiff hC hσ (hUC i)) (by omega)
  exact ⟨u, hu, huG, image_notMem hC hs hsC⟩

end Transversals

end TopComb.Leray
