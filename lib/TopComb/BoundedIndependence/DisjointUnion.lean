module

public import TopComb.BoundedIndependence.JoinHomology
public import TopComb.BoundedIndependence.Basic

/-!
# Disjoint unions of graphs and the complexes `Iₙ(G)`

Let `G` be the disjoint union of finite nonempty graphs `G₁, …, Gₘ` with independence numbers
`t₁, …, tₘ`, and let `t = t₁ + ⋯ + tₘ`, which is the independence number of `G`. A set of vertices
contains an independent set of `G` with `t` elements if and only if its part in every `Gᵢ` contains
an independent set with `tᵢ` elements. So the Alexander dual of `I_t(G)` is the join of the
Alexander duals of the complexes `I_{tᵢ}(Gᵢ)`.

* `TopComb.BoundedIndependence.disjointUnion G`: the disjoint union of a family of graphs, with
  `TopComb.BoundedIndependence.indepNum_disjointUnion`;
* `TopComb.BoundedIndependence.acyc_boundedIndepComplex_disjointUnion_iff`: the vanishing of the
  homology of `I_t(G)` in terms of the homology of the complexes `I_{tᵢ}(Gᵢ)`;
* `TopComb.BoundedIndependence.lerayNumber_boundedIndepComplex_disjointUnion`:
  **`L(I_t(G)) = L(I_{t₁}(G₁)) + ⋯ + L(I_{tₘ}(Gₘ)) + m - 1`**.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Section 7.3.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray TopComb.SetChain

namespace TopComb.BoundedIndependence

/-! ### Disjoint sets of vertices without edges between them -/

section Blocks

variable {V ι : Type*} {G : SimpleGraph V} {B : ι → Finset V} {t : ι → ℕ}

/-- The data of a disjoint union inside a graph `G`: the nonempty sets `B i`, `i ∈ s`, are disjoint,
there are no edges between different sets, and `t i` is the independence number of `G[B i]`. -/
structure IsBlockFamily (G : SimpleGraph V) (B : ι → Finset V) (t : ι → ℕ) (s : Finset ι) :
    Prop where
  nonempty : ∀ i ∈ s, (B i).Nonempty
  disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)
  not_adj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y
  card_le : ∀ i ∈ s, ∀ I ⊆ B i, G.IsIndepSet (I : Set V) → #I ≤ t i
  exists_isIndepSet : ∀ i ∈ s, ∃ I ⊆ B i, G.IsIndepSet (I : Set V) ∧ #I = t i

theorem IsBlockFamily.mono {s s' : Finset ι} (h : IsBlockFamily G B t s) (hs : s' ⊆ s) :
    IsBlockFamily G B t s' where
  nonempty i hi := h.nonempty i (hs hi)
  disjoint i hi j hj := h.disjoint i (hs hi) j (hs hj)
  not_adj i hi j hj := h.not_adj i (hs hi) j (hs hj)
  card_le i hi := h.card_le i (hs hi)
  exists_isIndepSet i hi := h.exists_isIndepSet i (hs hi)

variable [DecidableEq V]

/-- Independent sets in the parts have an independent union. -/
theorem IsBlockFamily.isIndepSet_biUnion {s : Finset ι} (h : IsBlockFamily G B t s)
    {I : ι → Finset V} (hI : ∀ i ∈ s, I i ⊆ B i) (hIi : ∀ i ∈ s, G.IsIndepSet (I i : Set V)) :
    G.IsIndepSet (s.biUnion I : Set V) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 (mem_coe.1 hx)
  obtain ⟨j, hj, hyj⟩ := mem_biUnion.1 (mem_coe.1 hy)
  by_cases hij : i = j
  · subst hij
    exact hIi i hi hxi hyj hxy
  · exact h.not_adj i hi j hj hij x (hI i hi hxi) y (hI j hj hyj)

omit [DecidableEq V] in
theorem IsBlockFamily.pairwiseDisjoint {s : Finset ι} (h : IsBlockFamily G B t s)
    {I : ι → Finset V} (hI : ∀ i ∈ s, I i ⊆ B i) : (s : Set ι).PairwiseDisjoint I :=
  fun i hi j hj hij => (h.disjoint i hi j hj hij).mono (hI i hi) (hI j hj)

/-- An independent set in the union of the parts has at most `∑ i, t i` elements. -/
theorem IsBlockFamily.card_le_sum {s : Finset ι} (h : IsBlockFamily G B t s) {I : Finset V}
    (hI : I ⊆ s.biUnion B) (hIi : G.IsIndepSet (I : Set V)) : #I ≤ ∑ i ∈ s, t i := by
  have h1 : I = s.biUnion fun i => I ∩ B i := by
    rw [← inter_biUnion, inter_eq_left.2 hI]
  rw [h1, card_biUnion fun i hi j hj hij =>
    h.pairwiseDisjoint (I := fun i => I ∩ B i) (fun i _ => inter_subset_right) hi hj hij]
  exact sum_le_sum fun i hi =>
    h.card_le i hi _ inter_subset_right (isIndepSet_mono inter_subset_left hIi)

/-- The union of the parts contains an independent set with `∑ i, t i` elements. -/
theorem IsBlockFamily.exists_isIndepSet_biUnion {s : Finset ι} (h : IsBlockFamily G B t s) :
    ∃ I ⊆ s.biUnion B, G.IsIndepSet (I : Set V) ∧ #I = ∑ i ∈ s, t i := by
  classical
  have h1 : ∀ i, ∃ I : Finset V, i ∈ s → I ⊆ B i ∧ G.IsIndepSet (I : Set V) ∧ #I = t i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨I, hI⟩ := h.exists_isIndepSet i hi
      exact ⟨I, fun _ => hI⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose I hI using h1
  refine ⟨s.biUnion I, biUnion_mono fun i hi => (hI i hi).1, h.isIndepSet_biUnion
    (fun i hi => (hI i hi).1) fun i hi => (hI i hi).2.1, ?_⟩
  rw [card_biUnion fun i hi j hj hij =>
    h.pairwiseDisjoint (fun i hi => (hI i hi).1) hi hj hij]
  exact sum_congr rfl fun i hi => (hI i hi).2.2

variable [DecidableEq ι]

/-- The faces of `I_t(G)` for a union of a part and of the union of other parts. -/
theorem IsBlockFamily.mem_iff_insert {s : Finset ι} {j : ι} (hj : j ∉ s)
    (h : IsBlockFamily G B t (insert j s)) {u : Finset V} (hu : u ⊆ B j ∪ s.biUnion B) :
    u ∈ boundedIndepComplex G (∑ i ∈ insert j s, t i) ↔
      u ∩ B j ∈ boundedIndepComplex G (t j) ∨
        u ∩ s.biUnion B ∈ boundedIndepComplex G (∑ i ∈ s, t i) := by
  have hs := h.mono (subset_insert j s)
  have hjs := mem_insert_self j s
  have hdisj : Disjoint (B j) (s.biUnion B) := (disjoint_biUnion_right _ _ _).2 fun i hi =>
    h.disjoint j hjs i (mem_insert_of_mem hi) fun h => hj (h ▸ hi)
  rw [← not_iff_not, not_or]
  simp only [notMem_boundedIndepComplex_iff, subset_inter_iff]
  rw [sum_insert hj]
  constructor
  · rintro ⟨I, hIu, hI, hIc⟩
    have h1 : I ∩ B j ∪ I ∩ s.biUnion B = I := by
      rw [← inter_union_distrib_left, inter_eq_left.2 (hIu.trans hu)]
    have h2 : #(I ∩ B j) + #(I ∩ s.biUnion B) = #I := by
      rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right), h1]
    have hI1 := isIndepSet_mono (inter_subset_left (s₂ := B j)) hI
    have hI2 := isIndepSet_mono (inter_subset_left (s₂ := s.biUnion B)) hI
    have h3 := h.card_le j hjs _ inter_subset_right hI1
    have h4 := hs.card_le_sum inter_subset_right hI2
    exact ⟨⟨_, ⟨inter_subset_left.trans hIu, inter_subset_right⟩, hI1, by omega⟩,
      ⟨_, ⟨inter_subset_left.trans hIu, inter_subset_right⟩, hI2, by omega⟩⟩
  · rintro ⟨⟨I, ⟨hIu, hIB⟩, hI, hIc⟩, ⟨I', ⟨hIu', hIB'⟩, hI', hIc'⟩⟩
    refine ⟨I ∪ I', union_subset hIu hIu', ?_, by
      rw [card_union_of_disjoint (hdisj.mono hIB hIB'), hIc, hIc']⟩
    rw [coe_union, SimpleGraph.IsIndepSet, Set.pairwise_union]
    refine ⟨hI, hI', fun x hx y hy _ => ?_⟩
    obtain ⟨i, hi, hyi⟩ := mem_biUnion.1 (hIB' hy)
    have h1 := h.not_adj j hjs i (mem_insert_of_mem hi) (fun h => hj (h ▸ hi)) x (hIB hx) y hyi
    exact ⟨h1, fun h => h1 h.symm⟩

end Blocks

section Homology

variable {V ι : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} {B : ι → Finset V}
  {t : ι → ℕ} {K : Type*} [Field K]

omit [LinearOrder V] [Fintype V] in
theorem IsBlockFamily.one_le {s : Finset ι} (h : IsBlockFamily G B t s) {i : ι} (hi : i ∈ s) :
    1 ≤ t i := by
  obtain ⟨x, hx⟩ := h.nonempty i hi
  simpa using h.card_le i hi {x} (singleton_subset_iff.2 hx) (by simp [SimpleGraph.IsIndepSet])

/-- The vanishing of the homology for a union of parts without edges between them. -/
theorem IsBlockFamily.acyc_iff {s : Finset ι} (hs : s.Nonempty) (h : IsBlockFamily G B t s)
    {N : ℕ} :
    Acyc K (induced (boundedIndepComplex G (∑ i ∈ s, t i)) (s.biUnion B)) N ↔
      ∀ n : ι → ℕ, ∑ i ∈ s, n i + #s = N + 1 →
        ∃ i ∈ s, Acyc K (induced (boundedIndepComplex G (t i)) (B i)) (n i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing N with
  | singleton j =>
    simp only [sum_singleton, singleton_biUnion, card_singleton, mem_singleton, exists_eq_left,
      add_left_inj]
    exact ⟨fun h n hn => hn ▸ h, fun h => h (fun _ => N) rfl⟩
  | cons j s hj hs ih =>
    rw [cons_eq_insert] at h ⊢
    have hjs := mem_insert_self j s
    have hdisj : Disjoint (B j) (s.biUnion B) := (disjoint_biUnion_right _ _ _).2 fun i hi =>
      h.disjoint j hjs i (mem_insert_of_mem hi) fun h => hj (h ▸ hi)
    have hne : (s.biUnion B).Nonempty := by
      obtain ⟨i, hi⟩ := hs
      obtain ⟨x, hx⟩ := h.nonempty i (mem_insert_of_mem hi)
      exact ⟨x, mem_biUnion.2 ⟨i, hi, hx⟩⟩
    rw [biUnion_insert, acyc_induced_iff_of_mem_iff_or (isLowerSet_boundedIndepComplex G _)
      (isLowerSet_boundedIndepComplex G _) (isLowerSet_boundedIndepComplex G _) hdisj
      (h.nonempty j hjs) hne fun u hu => h.mem_iff_insert hj hu]
    simp only [ih (h.mono (subset_insert j s)), sum_insert hj, card_insert_of_notMem hj]
    constructor
    · intro h1 n hn
      have hpos : 0 < #s := hs.card_pos
      rcases h1 (n j) (∑ i ∈ s, n i + #s - 1) (by omega) with h2 | h2
      · exact ⟨j, hjs, h2⟩
      · obtain ⟨i, hi, h3⟩ := h2 n (by omega)
        exact ⟨i, mem_insert_of_mem hi, h3⟩
    · intro h1 a b hab
      by_cases ha : Acyc K (induced (boundedIndepComplex G (t j)) (B j)) a
      · exact .inl ha
      refine .inr fun n hn => ?_
      have hne : ∀ i ∈ s, i ≠ j := fun i hi h => hj (h ▸ hi)
      have hsum : ∑ i ∈ s, Function.update n j a i = ∑ i ∈ s, n i :=
        sum_congr rfl fun i hi => Function.update_of_ne (hne i hi) _ _
      obtain ⟨i, hi, h2⟩ := h1 (Function.update n j a) (by
        rw [hsum, Function.update_self]
        omega)
      rcases mem_insert.1 hi with rfl | hi
      · rw [Function.update_self] at h2
        exact absurd h2 ha
      · rw [Function.update_of_ne (hne i hi)] at h2
        exact ⟨i, hi, h2⟩

/-- The Leray number for a union of parts without edges between them. -/
theorem IsBlockFamily.lerayNumber_add_one {s : Finset ι} (hs : s.Nonempty)
    (h : IsBlockFamily G B t s) :
    lerayNumber K (induced (boundedIndepComplex G (∑ i ∈ s, t i)) (s.biUnion B)) + 1 =
      ∑ i ∈ s, (lerayNumber K (induced (boundedIndepComplex G (t i)) (B i)) + 1) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp only [sum_singleton, singleton_biUnion]
  | cons j s hj hs ih =>
    rw [cons_eq_insert] at h ⊢
    have hjs := mem_insert_self j s
    have hs' := h.mono (subset_insert j s)
    have hdisj : Disjoint (B j) (s.biUnion B) := (disjoint_biUnion_right _ _ _).2 fun i hi =>
      h.disjoint j hjs i (mem_insert_of_mem hi) fun h => hj (h ▸ hi)
    have hpos : 1 ≤ ∑ i ∈ s, t i := by
      obtain ⟨i, hi⟩ := hs
      exact (hs'.one_le hi).trans (single_le_sum (fun _ _ => Nat.zero_le _) hi)
    rw [biUnion_insert, lerayNumber_eq_of_mem_iff_or (isLowerSet_boundedIndepComplex G _)
      (isLowerSet_boundedIndepComplex G _) (isLowerSet_boundedIndepComplex G _) hdisj
      (empty_mem_boundedIndepComplex (h.one_le hjs)) ?_ (empty_mem_boundedIndepComplex hpos) ?_
      fun u hu => h.mem_iff_insert hj hu, sum_insert hj, ← ih hs']
    · ring
    · obtain ⟨I, hI, hI', hIc⟩ := h.exists_isIndepSet j hjs
      exact notMem_boundedIndepComplex hI hI' hIc.ge
    · obtain ⟨I, hI, hI', hIc⟩ := hs'.exists_isIndepSet_biUnion
      exact notMem_boundedIndepComplex hI hI' hIc.ge

end Homology

/-! ### Disjoint unions -/

section Sigma

variable {ι : Type*} {V : ι → Type*}

/-- The **disjoint union** of the graphs `G i`. Two vertices are adjacent if they are adjacent
vertices of the same graph. -/
def disjointUnion (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj x y := ∃ (i : ι) (a b : V i), (G i).Adj a b ∧ x = ⟨i, a⟩ ∧ y = ⟨i, b⟩
  symm := ⟨fun _ _ ⟨i, a, b, h, hx, hy⟩ => ⟨i, b, a, h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨i, a, b, h, hx, hy⟩ => by
    subst hx
    obtain rfl := sigma_mk_injective hy
    exact (G i).irrefl h⟩

variable {G : ∀ i, SimpleGraph (V i)}

theorem disjointUnion_adj_mk {i : ι} {a b : V i} :
    (disjointUnion G).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (G i).Adj a b := by
  constructor
  · rintro ⟨j, c, d, h, h1, h2⟩
    obtain rfl : i = j := congrArg Sigma.fst h1
    obtain rfl := sigma_mk_injective h1
    obtain rfl := sigma_mk_injective h2
    exact h
  · exact fun h => ⟨i, a, b, h, rfl, rfl⟩

theorem fst_eq_of_disjointUnion_adj {x y : Σ i, V i} (h : (disjointUnion G).Adj x y) :
    x.1 = y.1 := by
  obtain ⟨i, a, b, -, rfl, rfl⟩ := h
  rfl

variable (G) in
/-- The graph `G i` is an induced subgraph of the disjoint union. -/
def disjointUnionEmbedding (i : ι) : G i ↪g disjointUnion G :=
  ⟨⟨Sigma.mk i, sigma_mk_injective⟩, disjointUnion_adj_mk⟩

variable [Fintype ι] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

theorem isBlockFamily_disjointUnion (G : ∀ i, SimpleGraph (V i)) :
    IsBlockFamily (disjointUnion G) (fun i => univ.map (Function.Embedding.sigmaMk i))
      (fun i => (G i).indepNum) univ := by
  have hindep : ∀ (i : ι) (I : Finset (V i)),
      (disjointUnion G).IsIndepSet (I.map (Function.Embedding.sigmaMk i) : Set (Σ i, V i)) ↔
        (G i).IsIndepSet (I : Set (V i)) := fun i I => by
    rw [SimpleGraph.isIndepSet_iff, coe_map,
      (Function.Embedding.sigmaMk i).injective.injOn.pairwise_image]
    exact forall₄_congr fun a _ b _ => imp_congr_right fun _ => not_congr disjointUnion_adj_mk
  have hfst : ∀ {i : ι} {x : Σ i, V i}, x ∈ univ.map (Function.Embedding.sigmaMk i) → x.1 = i := by
    intro i x hx
    obtain ⟨a, -, rfl⟩ := mem_map.1 hx
    rfl
  refine ⟨fun i _ => univ_nonempty.map, fun i _ j _ hij => disjoint_left.2 fun x hx hy => ?_,
    fun i _ j _ hij x hx y hy h => ?_, fun i _ I hI hI' => ?_, fun i _ => ?_⟩
  · exact hij ((hfst hx).symm.trans (hfst hy))
  · exact hij ((hfst hx).symm.trans ((fst_eq_of_disjointUnion_adj h).trans (hfst hy)))
  · obtain ⟨J, -, rfl⟩ := subset_map_iff.1 hI
    rw [card_map]
    exact ((hindep i J).1 hI').card_le_indepNum
  · obtain ⟨J, hJ⟩ := (G i).exists_isNIndepSet_indepNum
    exact ⟨J.map _, map_subset_map.2 (subset_univ J), (hindep i J).2 hJ.isIndepSet, by
      rw [card_map, hJ.card_eq]⟩

omit [∀ i, Nonempty (V i)] in
theorem biUnion_map_sigmaMk [DecidableEq (Σ i, V i)] :
    (univ.biUnion fun i => univ.map (Function.Embedding.sigmaMk i)) = (univ : Finset (Σ i, V i)) :=
  eq_univ_iff_forall.2 fun x => mem_biUnion.2 ⟨x.1, mem_univ _, mem_map.2 ⟨x.2, mem_univ _, rfl⟩⟩

/-- The independence number of a disjoint union is the sum of the independence numbers. -/
theorem indepNum_disjointUnion (G : ∀ i, SimpleGraph (V i)) :
    (disjointUnion G).indepNum = ∑ i, (G i).indepNum := by
  classical
  have h := isBlockFamily_disjointUnion G
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (disjointUnion G).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    exact h.card_le_sum (by rw [biUnion_map_sigmaMk]; exact subset_univ I) hI.isIndepSet
  · obtain ⟨I, -, hI, hIc⟩ := h.exists_isIndepSet_biUnion
    rw [← hIc]
    exact hI.card_le_indepNum

variable [∀ i, LinearOrder (V i)] [LinearOrder (Σ i, V i)] {K : Type*} [Field K]

omit [Fintype ι] [∀ i, Nonempty (V i)] [∀ i, LinearOrder (V i)] in
/-- The part of the complex of the disjoint union in one of the graphs. -/
theorem induced_boundedIndepComplex_disjointUnion (i : ι) (n : ℕ) :
    induced (boundedIndepComplex (disjointUnion G) n) (univ.map (Function.Embedding.sigmaMk i)) =
      Finset.image (Sigma.mk i) '' boundedIndepComplex (G i) n := by
  have h1 : (disjointUnion G).comap (Sigma.mk i) = G i := by
    ext a b
    exact disjointUnion_adj_mk
  have h2 : ∀ s : Finset (V i), s ∈ boundedIndepComplex (G i) n ↔
      s.image (Sigma.mk i) ∈ boundedIndepComplex (disjointUnion G) n := fun s => by
    rw [← mem_boundedIndepComplex_comap_iff sigma_mk_injective, h1]
  ext u
  constructor
  · rintro ⟨h3, h4⟩
    obtain ⟨s, -, rfl⟩ := subset_map_iff.1 h4
    rw [map_eq_image] at h3 ⊢
    exact ⟨s, (h2 s).2 h3, by ext; simp⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(h2 s).1 hs, fun x hx => ?_⟩
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact mem_map.2 ⟨a, mem_univ a, rfl⟩

variable [Nonempty ι]

/-- **The homology for disjoint unions** (Proposition 7.4 of arXiv:1912.12605). Let `G` be the
disjoint union of the finite nonempty graphs `G i`, let `t i` be the independence number of `G i`
and `t = ∑ i, t i`. Here `Acyc K X n` says that the cycles of `X` with `n` vertices bound, that is,
`H̃ₙ₋₁(X; K) = 0`. Then `H̃ₖ(I_t(G)) = 0` if and only if for all numbers `k i` with
`∑ i, k i = k - 2 m + 2`, where `m` is the number of the graphs, there is an `i` with
`H̃_{k i}(I_{t i}(G i)) = 0`. -/
theorem acyc_boundedIndepComplex_disjointUnion_iff (G : ∀ i, SimpleGraph (V i)) {N : ℕ} :
    Acyc K (boundedIndepComplex (disjointUnion G) (∑ i, (G i).indepNum)) N ↔
      ∀ n : ι → ℕ, ∑ i, n i + Fintype.card ι = N + 1 →
        ∃ i, Acyc K (boundedIndepComplex (G i) (G i).indepNum) (n i) := by
  have h := (isBlockFamily_disjointUnion G).acyc_iff (K := K) univ_nonempty (N := N)
  rw [biUnion_map_sigmaMk, show induced (boundedIndepComplex (disjointUnion G)
    (∑ i, (G i).indepNum)) univ = _ from Set.ext fun s => and_iff_left (subset_univ s)] at h
  refine h.trans (forall_congr' fun n => ?_)
  simp only [mem_univ, true_and, card_univ, induced_boundedIndepComplex_disjointUnion]
  refine imp_congr_right fun _ => exists_congr fun i => ?_
  exact acyc_iff_of_image K sigma_mk_injective fun t => by
    refine exists_congr fun s => and_congr_right fun _ => iff_of_eq (congrArg (· = t) ?_)
    ext
    simp

/-- **The Leray number for disjoint unions** (Theorem 7.3 of arXiv:1912.12605). Let `G` be the
disjoint union of `m ≥ 1` finite nonempty graphs `G i`, let `t i` be the independence number of
`G i` and `t = ∑ i, t i`. Then `L(I_t(G)) = ∑ i, L(I_{t i}(G i)) + m - 1` over a field. -/
theorem lerayNumber_boundedIndepComplex_disjointUnion (G : ∀ i, SimpleGraph (V i)) :
    lerayNumber K (boundedIndepComplex (disjointUnion G) (∑ i, (G i).indepNum)) =
      ∑ i, lerayNumber K (boundedIndepComplex (G i) (G i).indepNum) +
        ((Fintype.card ι - 1 : ℕ) : ℕ∞) := by
  have h := (isBlockFamily_disjointUnion G).lerayNumber_add_one (K := K) univ_nonempty
  rw [biUnion_map_sigmaMk, show induced (boundedIndepComplex (disjointUnion G)
    (∑ i, (G i).indepNum)) univ = _ from Set.ext fun s => and_iff_left (subset_univ s)] at h
  have h1 : ∀ i, lerayNumber K (induced (boundedIndepComplex (disjointUnion G) (G i).indepNum)
      (univ.map (Function.Embedding.sigmaMk i))) =
        lerayNumber K (boundedIndepComplex (G i) (G i).indepNum) := fun i => by
    refine iInf_congr fun d => iInf_congr_Prop ?_ fun _ => rfl
    rw [induced_boundedIndepComplex_disjointUnion,
      isLeray_image_iff (f := Sigma.mk i) sigma_mk_injective]
  simp only [h1] at h
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have h2 : (Fintype.card ι : ℕ∞) = ((Fintype.card ι - 1 : ℕ) : ℕ∞) + 1 := by
    have := Fintype.card_pos (α := ι)
    exact_mod_cast (Nat.sub_add_cancel this).symm
  rw [h2, ← add_assoc] at h
  exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).1 h.le)
    ((ENat.add_le_add_iff_right ENat.one_ne_top).1 h.ge)

end Sigma

end TopComb.BoundedIndependence
