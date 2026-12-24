module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import TopComb.Hom.ProductComplex

/-!
# Prodsimplicial flag complexes

The prodsimplicial flag complex `PF(G)` of a simple graph `G` has `G` as its `1`-skeleton, and its
cells are all products of simplices whose `1`-skeleton is an induced subgraph of `G`. A cell is
determined by its set of vertices, so `PF(G)` is described by a family of finite sets of vertices:

* `hammingGraph A`: the `1`-skeleton of the product of the simplices with vertex sets `A i`,
  `i ∈ ι`: two families are adjacent if they differ in exactly one coordinate. It is the box product
  of the complete graphs on the sets `A i`.
* `IsProductCell G S`: the subgraph of `G` induced by the finite set `S` is isomorphic to such a
  `1`-skeleton for finitely many nonempty finite sets.
* `ProductFlagCell G`: the poset of cells of `PF(G)`, the sets `S` with `IsProductCell G S` ordered
  by inclusion. Its elements with one point are the vertices of `G` (`isProductCell_singleton`), and
  those with two points the edges (`isProductCell_pair_iff`).

**Cells inside a cell.** An induced subgraph of a `hammingGraph` that is itself isomorphic to a
`hammingGraph` is a product of subsets of the factors (`mem_range_hammingGraph_embedding_iff`).
Hence the cells of `PF(G)` contained in a cell `S` with factors `A i` are exactly the products of
nonempty subsets of the `A i`, the faces of the product of simplices (`IsProductCell.facesIso`), and
inclusion is the right order.

**Comparison with complexes of products of simplices.** Let `K : ProductComplex V W` with finite
`V`.
* `ProductComplex.skeleton K`: the graph of vertices and edges of `K`.
* `ProductComplex.toProductFlag K : K ↪o ProductFlagCell K.skeleton`: every such complex is a
  subcomplex of the prodsimplicial flag complex of its `1`-skeleton.
* `morphismComplexIso M`: **for complexes of morphisms this is an isomorphism**: `Hom_M` is the
  prodsimplicial flag complex of its `1`-skeleton.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 9.16, p. 138;
  Theorem 18.1, p. 309.
-/

@[expose] public section

open Finset

namespace TopComb

/-! ### The `1`-skeleton of a product of simplices -/

section Hamming

variable {ι κ : Type*}

/-- The `1`-skeleton of the product of the simplices with vertex sets `A i`: two families are
adjacent if they differ in exactly one coordinate. -/
def hammingGraph (A : ι → Type*) : SimpleGraph (∀ i, A i) where
  Adj f g := ∃ i, f i ≠ g i ∧ ∀ j, j ≠ i → f j = g j
  symm := ⟨fun _ _ ⟨i, h, h'⟩ => ⟨i, h.symm, fun j hj => (h' j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ => h rfl⟩

variable {A : ι → Type*} {B : κ → Type*}

theorem hammingGraph_adj {f g : ∀ i, A i} :
    (hammingGraph A).Adj f g ↔ ∃ i, f i ≠ g i ∧ ∀ j, j ≠ i → f j = g j := Iff.rfl

/-- Changing one coordinate gives an adjacent vertex. -/
theorem hammingGraph_adj_update [DecidableEq ι] {f : ∀ i, A i} {i : ι} {a : A i} (h : a ≠ f i) :
    (hammingGraph A).Adj f (Function.update f i a) :=
  ⟨i, by simpa using h.symm, fun j hj => by rw [Function.update_of_ne hj]⟩

/-- Bijections of the index sets and of the factors give an isomorphism of `1`-skeleta. -/
def hammingGraphCongr (e : ι ≃ κ) (e' : ∀ i, A i ≃ B (e i)) :
    hammingGraph A ≃g hammingGraph B where
  toEquiv := e.piCongr e'
  map_rel_iff' := by
    intro f g
    have h (i : ι) : (e.piCongr e' f (e i) = e.piCongr e' g (e i)) ↔ f i = g i := by simp
    simp only [hammingGraph_adj, ne_eq, e.surjective.exists, e.surjective.forall, h,
      e.injective.eq_iff]

/-- Functions of a family with finitely many indices: if `F` does not change under a change of a
coordinate outside `T`, it depends on the coordinates in `T` only. -/
private theorem eq_of_update_eq [Finite κ] [DecidableEq κ] {γ : Type*} (F : (∀ j, B j) → γ)
    (T : Set κ) (hF : ∀ k ∉ T, ∀ x c, F (Function.update x k c) = F x) {x y : ∀ j, B j}
    (h : ∀ k ∈ T, x k = y k) : F x = F y := by
  classical
  have := Fintype.ofFinite κ
  have key (U : Finset κ) : ∀ x : ∀ j, B j, (∀ k, x k ≠ y k → k ∈ U) → (∀ k ∈ T, x k = y k) →
      F x = F y := by
    induction U using Finset.induction_on with
    | empty =>
      intro x hx _
      rw [show x = y from funext fun k => by_contra fun hk => notMem_empty k (hx k hk)]
    | insert k U _ ih =>
      intro x hx hT
      by_cases hk : k ∈ T
      · refine ih x (fun j hj => ?_) hT
        rcases mem_insert.1 (hx j hj) with rfl | hj'
        · exact absurd (hT _ hk) hj
        · exact hj'
      · rw [← hF k hk x (y k)]
        refine ih _ (fun j hj => ?_) fun j hj => ?_
        · rcases eq_or_ne j k with rfl | hjk
          · simp at hj
          · rw [Function.update_of_ne hjk] at hj
            exact (mem_insert.1 (hx j hj)).resolve_left hjk
        · rw [Function.update_of_ne (by rintro rfl; exact hk hj)]
          exact hT j hj
  exact key univ x (fun _ _ => mem_univ _) h

/-- Two families that differ in two coordinates are neither adjacent nor equal. -/
private theorem not_adj_of_ne {u v : ∀ j, B j} {j k : κ} (hkj : k ≠ j) (h₁ : u j ≠ v j)
    (h₂ : u k ≠ v k) : ¬ (hammingGraph B).Adj u v ∧ u ≠ v := by
  refine ⟨?_, fun h => h₁ (congrFun h j)⟩
  rintro ⟨l, _, hl⟩
  have hjl : j = l := by_contra fun h => h₁ (hl j h)
  have hkl : k = l := by_contra fun h => h₂ (hl k h)
  exact hkj (hkl.trans hjl.symm)

/-- Vertices whose images agree outside one coordinate are equal or adjacent. -/
private theorem false_of_line (e : hammingGraph B ↪g hammingGraph A) {u v : ∀ j, B j}
    (h : ¬ (hammingGraph B).Adj u v ∧ u ≠ v) (i : ι) (h' : ∀ l, l ≠ i → e u l = e v l) :
    False := by
  by_cases hi : e u i = e v i
  · exact h.2 (e.injective (funext fun l => by
      rcases eq_or_ne l i with rfl | hl
      exacts [hi, h' l hl]))
  · exact h.1 (e.map_rel_iff.1 ⟨i, hi, h'⟩)

/-- Along an embedding of `1`-skeleta as an induced subgraph, the coordinate that changes when the
coordinate `j` changes does not depend on the vertex. -/
private theorem exists_label [Finite κ] [DecidableEq κ] [∀ j, Nonempty (B j)]
    (e : hammingGraph B ↪g hammingGraph A)
    {j : κ} [Nontrivial (B j)] : ∃ i, ∀ (x : ∀ j, B j) (b : B j) (i' : ι), i' ≠ i →
      e (Function.update x j b) i' = e x i' := by
  classical
  -- `L x i`: the coordinate `i` changes, and no other, when the coordinate `j` of `x` changes
  let L (x : ∀ j, B j) (i : ι) : Prop :=
    ∀ b, b ≠ x j → ∀ i', i' ≠ i → e (Function.update x j b) i' = e x i'
  have adj {x : ∀ j, B j} {k : κ} {b : B k} (h : b ≠ x k) :
      (hammingGraph A).Adj (e x) (e (Function.update x k b)) :=
    e.map_rel_iff.2 (hammingGraph_adj_update h)
  -- existence and uniqueness of the label at every vertex
  have hL (x : ∀ j, B j) : ∃ i, L x i := by
    obtain ⟨b, hb⟩ := exists_ne (x j)
    obtain ⟨i, hi, hi'⟩ := adj hb
    refine ⟨i, fun b' hb' i' hii' => ?_⟩
    rcases eq_or_ne b' b with rfl | hbb
    · exact (hi' i' hii').symm
    · obtain ⟨k, hk, hk'⟩ := adj hb'
      have hadj :
          (hammingGraph A).Adj (e (Function.update x j b)) (e (Function.update x j b')) := by
        have h := adj (x := Function.update x j b) (k := j) (b := b')
          (by rwa [Function.update_self])
        rwa [Function.update_idem] at h
      rcases eq_or_ne k i with rfl | hki
      · exact (hk' i' hii').symm
      · exfalso
        obtain ⟨l, hl, hl'⟩ := hadj
        have h₁ : l = i := by
          by_contra hne
          exact hi ((hk' i hki.symm).trans (hl' i (Ne.symm hne)).symm)
        have h₂ : l = k := by
          by_contra hne
          exact hk ((hi' k hki).trans (hl' k (Ne.symm hne)))
        exact hki (h₂.symm.trans h₁)
  have uniq {x : ∀ j, B j} {i i' : ι} (h : L x i) (h' : L x i') : i = i' := by
    obtain ⟨b, hb⟩ := exists_ne (x j)
    by_contra hne
    refine (adj hb).ne (funext fun l => ?_)
    rcases eq_or_ne l i with rfl | hl
    · exact (h' b hb l hne).symm
    · exact (h b hb l hl).symm
  choose lab hlab using hL
  -- the label does not change under a change of one coordinate
  have hstep (k : κ) (x : ∀ j, B j) (c : B k) : lab (Function.update x k c) = lab x := by
    rcases eq_or_ne c (x k) with rfl | hc
    · rw [Function.update_eq_self]
    rcases eq_or_ne k j with rfl | hkj
    · -- the two ends of an edge in direction `j`
      refine uniq (x := Function.update x k c) (hlab _) fun b _ i' hi' => ?_
      rw [Function.update_idem, hlab x c hc i' hi']
      rcases eq_or_ne b (x k) with rfl | hb
      · rw [Function.update_eq_self]
      · exact hlab x b hb i' hi'
    · -- opposite sides of a square
      obtain ⟨b, hb⟩ := exists_ne (x j)
      set q := Function.update x j b with hq
      set s := Function.update x k c with hs
      set t := Function.update s j b with ht
      have ht' : t = Function.update q k c := Function.update_comm hkj.symm ..|>.symm
      have hsj : s j = x j := Function.update_of_ne hkj.symm ..
      have hqk : q k = x k := Function.update_of_ne hkj ..
      have hqs : ¬ (hammingGraph B).Adj q s ∧ q ≠ s :=
        not_adj_of_ne hkj (by rw [hsj, hq, Function.update_self]; exact hb)
          (by rw [hqk, hs, Function.update_self]; exact hc.symm)
      have hxt : ¬ (hammingGraph B).Adj x t ∧ x ≠ t :=
        not_adj_of_ne hkj (by rw [ht, Function.update_self]; exact hb.symm)
          (by rw [ht, Function.update_of_ne hkj, hs, Function.update_self]; exact hc.symm)
      have hxq := hlab x b hb
      have hst := hlab s b (by rw [hsj]; exact hb)
      obtain ⟨m, hm, hm'⟩ := adj (x := x) (k := k) hc
      obtain ⟨n, hn, hn'⟩ := adj (x := q) (k := k) (b := c) (by rw [hqk]; exact hc)
      rw [← ht'] at hn hn'
      by_contra hne
      -- `x` and `t` differ in the coordinate `m` and in the coordinate `lab s`
      have hmx : m ≠ lab x := by
        rintro rfl
        exact false_of_line e hqs (lab x) fun l hl => (hxq l hl).trans (hm' l hl)
      have hms : m ≠ lab s := by
        rintro rfl
        exact false_of_line e hxt (lab s) fun l hl => (hm' l hl).trans (hst l hl).symm
      have hnx : n ≠ lab x := by
        rintro rfl
        exact false_of_line e hxt (lab x) fun l hl => (hxq l hl).symm.trans (hn' l hl)
      -- hence `n = m`, and then the coordinate `lab x` cannot return to its value
      have h₁ : e s m = e t m := (hst m hms).symm
      have h₂ : e x m = e q m := (hxq m hmx).symm
      have hnm : n = m := by
        by_contra h
        exact hm (h₂.trans ((hn' m (Ne.symm h)).trans h₁.symm))
      have h₃ : e x (lab x) = e t (lab x) :=
        (hm' _ hmx.symm).trans (hst _ (Ne.symm hne)).symm
      have h₄ : e q (lab x) = e t (lab x) := hn' _ hnx.symm
      refine (adj hb).ne (funext fun l => ?_)
      rcases eq_or_ne l (lab x) with rfl | hl
      · exact h₃.trans h₄.symm
      · exact (hxq l hl).symm
  let x₀ : ∀ j, B j := fun j => Classical.arbitrary _
  refine ⟨lab x₀, fun x b i' hi' => ?_⟩
  have hx : lab x = lab x₀ := eq_of_update_eq lab ∅ (fun k _ => hstep k) (by simp)
  rcases eq_or_ne b (x j) with rfl | hb
  · rw [Function.update_eq_self]
  · exact hlab x b hb i' (hx ▸ hi')

/-- **Products of simplices inside a product of simplices.** If the `1`-skeleton of a product of
simplices with finitely many factors is embedded as an induced subgraph in the `1`-skeleton of
another one, then its image is a product of subsets of the factors: it contains every family whose
coordinates are coordinates of points of the image. -/
theorem mem_range_hammingGraph_embedding_iff [Finite κ] [∀ j, Nonempty (B j)]
    (e : hammingGraph B ↪g hammingGraph A) {h : ∀ i, A i} :
    h ∈ Set.range e ↔ ∀ i, ∃ x, e x i = h i := by
  classical
  refine ⟨by rintro ⟨x, rfl⟩ i; exact ⟨x, rfl⟩, fun hh => ?_⟩
  choose y hy using hh
  have hl (j : κ) : ∃ i : Option ι, ∀ _ : Nontrivial (B j), ∃ i', i = some i' ∧
      ∀ (x : ∀ j, B j) (b : B j) (k : ι), k ≠ i' → e (Function.update x j b) k = e x k := by
    by_cases hj : Nontrivial (B j)
    · obtain ⟨i, hi⟩ := exists_label e (j := j)
      exact ⟨some i, fun _ => ⟨i, rfl, hi⟩⟩
    · exact ⟨none, fun h => (hj h).elim⟩
  choose lab hlab using hl
  -- different directions have different labels
  have hinj {j k : κ} [Nontrivial (B j)] [Nontrivial (B k)] (h : lab j = lab k) : j = k := by
    by_contra hjk
    obtain ⟨i, hi, hj⟩ := hlab j inferInstance
    obtain ⟨i', hi', hk⟩ := hlab k inferInstance
    obtain rfl : i = i' := Option.some_injective _ (hi.symm.trans (h.trans hi'))
    let x : ∀ j, B j := fun j => Classical.arbitrary _
    obtain ⟨b, hb⟩ := exists_ne (x j)
    obtain ⟨c, hc⟩ := exists_ne (x k)
    refine false_of_line e (u := Function.update x j b) (v := Function.update x k c)
      (not_adj_of_ne (Ne.symm hjk) (by simpa [Function.update_of_ne hjk] using hb)
        (by simpa [Function.update_of_ne (Ne.symm hjk)] using hc.symm)) i fun l hl => ?_
    rw [hj x b l hl, hk x c l hl]
  let x : ∀ j, B j := fun j => match lab j with
    | some i => y i j
    | none => Classical.arbitrary _
  refine ⟨x, funext fun i => ?_⟩
  rw [← hy i]
  refine eq_of_update_eq (fun x => e x i) {k | Nontrivial (B k) ∧ lab k = some i} ?_ ?_
  · intro k hk x c
    by_cases hn : Nontrivial (B k)
    · obtain ⟨i', hi', hk'⟩ := hlab k hn
      exact hk' x c i fun h => hk ⟨hn, h ▸ hi'⟩
    · have := not_nontrivial_iff_subsingleton.1 hn
      rw [Subsingleton.elim c (x k), Function.update_eq_self]
  · rintro k ⟨_, hk⟩
    simp only [x, hk]

end Hamming

/-! ### The prodsimplicial flag complex -/

section Flag

variable {V : Type*} (G : SimpleGraph V)

/-- A finite set `S` of vertices of `G` is the vertex set of a cell of the prodsimplicial flag
complex if the induced subgraph on `S` is isomorphic to the `1`-skeleton of a product of finitely
many simplices; the factors have the vertex sets `Fin (m i + 1)`. -/
def IsProductCell (S : Finset V) : Prop :=
  ∃ (n : ℕ) (m : Fin n → ℕ),
    Nonempty (G.induce (S : Set V) ≃g hammingGraph fun i : Fin n => Fin (m i + 1))

variable {G}

/-- In `IsProductCell` any finite index set and any finite nonempty sets can be used. -/
theorem isProductCell_of_iso {S : Finset V} {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] (e : G.induce (S : Set V) ≃g hammingGraph A) :
    IsProductCell G S := by
  let f := Finite.equivFin ι
  refine ⟨Nat.card ι, fun k => Nat.card (A (f.symm k)) - 1,
    ⟨e.trans (hammingGraphCongr f fun i => Finite.equivFinOfCardEq ?_)⟩⟩
  have : 0 < Nat.card (A i) := Nat.card_pos
  change Nat.card (A i) = Nat.card (A (f.symm (f i))) - 1 + 1
  rw [f.symm_apply_apply]
  omega

theorem IsProductCell.nonempty {S : Finset V} (h : IsProductCell G S) : S.Nonempty := by
  obtain ⟨n, m, ⟨e⟩⟩ := h
  exact ⟨_, (e.symm fun _ => 0).2⟩

/-- Every vertex of `G` is a cell. -/
theorem isProductCell_singleton (v : V) : IsProductCell G {v} := by
  refine isProductCell_of_iso (ι := Empty) (A := fun _ => Unit)
    { toFun := fun _ i => i.elim
      invFun := fun _ => ⟨v, by simp⟩
      left_inv := fun ⟨w, hw⟩ => Subtype.ext (mem_singleton.1 (mem_coe.1 hw)).symm
      right_inv := fun _ => funext fun i => i.elim
      map_rel_iff' := fun {a b} => ⟨fun ⟨i, _⟩ => i.elim, fun h => (h.ne ?_).elim⟩ }
  exact Subtype.ext ((mem_singleton.1 (mem_coe.1 a.2)).trans
    (mem_singleton.1 (mem_coe.1 b.2)).symm)

/-- The cells with two vertices are the edges of `G`: the graph `G` is the `1`-skeleton of its
prodsimplicial flag complex. -/
theorem isProductCell_pair_iff [DecidableEq V] {v w : V} (hvw : v ≠ w) :
    IsProductCell G {v, w} ↔ G.Adj v w := by
  constructor
  · rintro ⟨n, m, ⟨e⟩⟩
    let v' : (({v, w} : Finset V) : Set V) := ⟨v, by simp⟩
    let w' : (({v, w} : Finset V) : Set V) := ⟨w, by simp⟩
    have hne : e v' ≠ e w' := fun h => hvw (congrArg Subtype.val (e.injective h))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    -- change one coordinate of `v` to that of `w`
    have hadj := hammingGraph_adj_update (f := e v') (i := i) hi.symm
    obtain ⟨u, hu⟩ := e.surjective (Function.update (e v') i (e w' i))
    rw [← hu] at hadj
    have hadj' : G.Adj v u.1 := e.map_rel_iff.1 hadj
    have hu' := u.2
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
    rcases hu' with h | h
    · exact (hadj'.ne h.symm).elim
    · exact h ▸ hadj'
  · intro h
    refine isProductCell_of_iso (ι := Unit) (A := fun _ => (({v, w} : Finset V) : Set V))
      { toFun := fun a _ => a
        invFun := fun f => f ()
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {a b} => ?_ }
    constructor
    · rintro ⟨_, hab, -⟩
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      have hab' : a ≠ b := fun h => hab (Subtype.ext h)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [(hab' rfl).elim, h, h.symm, (hab' rfl).elim]
    · exact fun hab => ⟨(), fun h => hab.ne h, fun j hj => (hj rfl).elim⟩

variable (G) in
/-- The poset of cells of the prodsimplicial flag complex `PF(G)`: the finite sets of vertices whose
induced subgraph is the `1`-skeleton of a product of simplices, ordered by inclusion. -/
abbrev ProductFlagCell : Type _ := {S : Finset V // IsProductCell G S}

/-- The subgraph induced by a product of subsets of the factors of a cell. -/
def inducedBoxIso {S T : Finset V} {ι : Type*} {A : ι → Type*}
    (e : G.induce (S : Set V) ≃g hammingGraph A) (C : ∀ i, NonemptyFinset (A i))
    (hT : ∀ v, v ∈ T ↔ ∃ h : v ∈ S, ∀ i, e ⟨v, h⟩ i ∈ (C i).1) :
    G.induce (T : Set V) ≃g hammingGraph fun i => (C i).1 where
  toFun v i := ⟨e ⟨v.1, ((hT _).1 v.2).1⟩ i, ((hT _).1 v.2).2 i⟩
  invFun f := ⟨(e.symm fun i => (f i).1).1, (hT _).2 ⟨(e.symm fun i => (f i).1).2, fun i => by
    rw [Subtype.coe_eta, e.apply_symm_apply]
    exact (f i).2⟩⟩
  left_inv v := by
    have h : (e.symm (e ⟨v.1, ((hT _).1 v.2).1⟩)).1 = v.1 := by rw [e.symm_apply_apply]
    exact Subtype.ext h
  right_inv f := funext fun i => Subtype.ext <| by simp
  map_rel_iff' := by
    intro v w
    refine Iff.trans ?_ (e.map_rel_iff (a := ⟨v.1, ((hT _).1 v.2).1⟩)
      (b := ⟨w.1, ((hT _).1 w.2).1⟩))
    exact exists_congr fun i => and_congr (not_congr Subtype.ext_iff)
      (forall₂_congr fun j _ => Subtype.ext_iff)

open Classical in
/-- **The faces of a cell of `PF(G)`.** If the subgraph induced by `S` is the `1`-skeleton of the
product of the simplices with vertex sets `A i`, then the cells of `PF(G)` contained in `S` form the
face poset of this product of simplices. The product of the sets `C i ⊆ A i` corresponds to the
set of the vertices of `S` with coordinates in the sets `C i`. -/
noncomputable def IsProductCell.facesIso {S : Finset V} {ι : Type*} [Finite ι] {A : ι → Type*}
    (e : G.induce (S : Set V) ≃g hammingGraph A) :
    (∀ i, NonemptyFinset (A i)) ≃o {T : ProductFlagCell G // T.1 ⊆ S} := by
  let F (C : ∀ i, NonemptyFinset (A i)) : Finset V :=
    S.filter fun v => ∃ h : v ∈ S, ∀ i, e ⟨v, h⟩ i ∈ (C i).1
  have hF (C : ∀ i, NonemptyFinset (A i)) (v : V) :
      v ∈ F C ↔ ∃ h : v ∈ S, ∀ i, e ⟨v, h⟩ i ∈ (C i).1 :=
    mem_filter.trans ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hcell (C : ∀ i, NonemptyFinset (A i)) : IsProductCell G (F C) :=
    have (i : ι) : Nonempty (C i).1 := (C i).2.to_subtype
    isProductCell_of_iso (inducedBoxIso e C (hF C))
  let f (C : ∀ i, NonemptyFinset (A i)) : {T : ProductFlagCell G // T.1 ⊆ S} :=
    ⟨⟨F C, hcell C⟩, filter_subset _ _⟩
  have hle (C D : ∀ i, NonemptyFinset (A i)) : f C ≤ f D ↔ C ≤ D := by
    refine ⟨fun h i a ha => ?_, fun h v hv => ?_⟩
    · let g : ∀ i, A i := Function.update (fun i => (C i).2.choose) i a
      have hg (k : ι) : g k ∈ (C k).1 := by
        rcases eq_or_ne k i with rfl | hk
        · simpa [g] using ha
        · simpa [g, Function.update_of_ne hk] using (C k).2.choose_spec
      have hv : (e.symm g).1 ∈ F C := (hF C _).2 ⟨(e.symm g).2, fun k => by
        rw [Subtype.coe_eta, e.apply_symm_apply]; exact hg k⟩
      obtain ⟨_, h'⟩ := (hF D _).1 (h hv)
      have := h' i
      rw [Subtype.coe_eta, e.apply_symm_apply] at this
      simpa [g] using this
    · obtain ⟨hS, hv⟩ := (hF C v).1 hv
      exact (hF D v).2 ⟨hS, fun i => h i (hv i)⟩
  refine RelIso.ofSurjective ⟨⟨f, fun C D h => le_antisymm ((hle C D).1 h.le) ((hle D C).1 h.ge)⟩,
    hle _ _⟩ ?_
  rintro ⟨⟨T, hT⟩, hTS⟩
  obtain ⟨n, m, ⟨e'⟩⟩ := id hT
  let j : hammingGraph (fun i : Fin n => Fin (m i + 1)) ↪g hammingGraph A :=
    (e'.symm.toEmbedding.trans (SimpleGraph.induceHomOfLE G (coe_subset.2 hTS))).trans
      e.toEmbedding
  have hj (v : V) (hv : v ∈ S) : e ⟨v, hv⟩ ∈ Set.range j ↔ v ∈ T := by
    constructor
    · rintro ⟨x, hx⟩
      have h : (e'.symm x).1 = v := congrArg Subtype.val (e.injective hx)
      exact h ▸ mem_coe.1 (e'.symm x).2
    · intro h
      have h' : (e'.symm (e' ⟨v, h⟩)).1 = v := by rw [e'.symm_apply_apply]
      exact ⟨e' ⟨v, h⟩, congrArg e (Subtype.ext h')⟩
  refine ⟨fun i => ⟨T.attach.image fun v => e ⟨v.1, hTS v.2⟩ i, hT.nonempty.attach.image _⟩,
    Subtype.ext <| Subtype.ext <| Finset.ext fun v => (hF _ v).trans ?_⟩
  constructor
  · rintro ⟨hS, h⟩
    refine (hj v hS).1 ((mem_range_hammingGraph_embedding_iff j).2 fun i => ?_)
    obtain ⟨w, _, hw⟩ := mem_image.1 (h i)
    obtain ⟨x, hx⟩ := (hj w.1 (hTS w.2)).2 w.2
    exact ⟨x, (congrFun hx i).trans hw⟩
  · exact fun hv => ⟨hTS hv, fun i => mem_image.2 ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩⟩

/-- The vertices of the face `∏ C i` of a cell. -/
theorem IsProductCell.mem_facesIso {S : Finset V} {ι : Type*} [Finite ι] {A : ι → Type*}
    (e : G.induce (S : Set V) ≃g hammingGraph A) (C : ∀ i, NonemptyFinset (A i)) {v : V} :
    v ∈ (facesIso e C).1.1 ↔ ∃ h : v ∈ S, ∀ i, e ⟨v, h⟩ i ∈ (C i).1 := by
  classical
  exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

end Flag

/-! ### Complexes of products of simplices as subcomplexes of flag complexes -/

section Skeleton

open ProductComplex

variable {V W : Type*}

/-- The `1`-skeleton of a complex of products of simplices: two vertices are adjacent if they differ
in exactly one coordinate and lie in a common cell. -/
def ProductComplex.skeleton (K : ProductComplex V W) : SimpleGraph K.vertices where
  Adj φ ψ := (hammingGraph fun _ : V => W).Adj φ.1 ψ.1 ∧
    ∃ η ∈ K, φ.1 ∈ sections η ∧ ψ.1 ∈ sections η
  symm := ⟨fun _ _ ⟨h, η, hη, h₁, h₂⟩ => ⟨h.symm, η, hη, h₂, h₁⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem ProductComplex.skeleton_adj {K : ProductComplex V W} {φ ψ : K.vertices} :
    K.skeleton.Adj φ ψ ↔ (hammingGraph fun _ : V => W).Adj φ.1 ψ.1 ∧
      ∃ η ∈ K, φ.1 ∈ sections η ∧ ψ.1 ∈ sections η := Iff.rfl

/-- The `1`-skeleton of a complex of morphisms `Hom_M`: two elements of `M` are adjacent if and only
if they differ in exactly one coordinate. -/
theorem skeleton_morphismComplex_adj {M : Set (V → W)} {φ ψ : (morphismComplex M).vertices} :
    (morphismComplex M).skeleton.Adj φ ψ ↔ (hammingGraph fun _ : V => W).Adj φ.1 ψ.1 := by
  classical
  refine ⟨fun h => h.1, fun h => ⟨h, fun v => ⟨{φ.1 v, ψ.1 v}, insert_nonempty _ _⟩, ?_,
    fun v => mem_insert_self _ _, fun v => mem_insert_of_mem (mem_singleton_self _)⟩⟩
  obtain ⟨v, -, hv⟩ := h
  intro χ hχ
  have hχ' (u : V) : χ u = φ.1 u ∨ χ u = ψ.1 u := by simpa using hχ u
  have hoff {u : V} (hu : u ≠ v) : χ u = φ.1 u := (hχ' u).elim id fun h => h.trans (hv u hu).symm
  rcases hχ' v with h | h
  · have : χ = φ.1 := funext fun u => by
      rcases eq_or_ne u v with rfl | hu
      exacts [h, hoff hu]
    exact this ▸ (vertices_morphismComplex M).le φ.2
  · have : χ = ψ.1 := funext fun u => by
      rcases eq_or_ne u v with rfl | hu
      exacts [h, (hoff hu).trans (hv u hu)]
    exact this ▸ (vertices_morphismComplex M).le ψ.2

variable [Finite V] (K : ProductComplex V W)

/-- The vertices of a cell of `K`, as a finite set of vertices of the `1`-skeleton. -/
noncomputable def ProductComplex.cellVertices (η : K) : Finset K.vertices :=
  ((Set.Finite.pi' fun v => (η.1 v).1.finite_toSet).preimage Subtype.val_injective.injOn).toFinset

@[simp] theorem ProductComplex.mem_cellVertices {η : K} {φ : K.vertices} :
    φ ∈ K.cellVertices η ↔ φ.1 ∈ sections η.1 := Set.Finite.mem_toFinset _

/-- The subgraph of the `1`-skeleton induced by the vertices of a cell `η` is the `1`-skeleton of
the product of the simplices with vertex sets `η v`. -/
noncomputable def ProductComplex.skeletonCellIso (η : K) :
    K.skeleton.induce (K.cellVertices η : Set K.vertices) ≃g hammingGraph fun v => (η.1 v).1 where
  toFun φ v := ⟨φ.1.1 v, K.mem_cellVertices.1 φ.2 v⟩
  invFun f := ⟨⟨fun v => (f v).1, sections_subset_vertices η.2 fun v => (f v).2⟩,
    K.mem_cellVertices.2 fun v => (f v).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro φ ψ
    refine ⟨fun ⟨v, h, h'⟩ => ⟨⟨v, fun h'' => h (Subtype.ext h''), fun u hu =>
      congrArg Subtype.val (h' u hu)⟩, η.1, η.2, K.mem_cellVertices.1 φ.2,
      K.mem_cellVertices.1 ψ.2⟩, ?_⟩
    rintro ⟨⟨v, h, h'⟩, -⟩
    exact ⟨v, fun h'' => h (congrArg Subtype.val h''), fun u hu => Subtype.ext (h' u hu)⟩

/-- **Every complex of products of simplices with finitely many factors is a subcomplex of the
prodsimplicial flag complex of its `1`-skeleton**: a cell is sent to the set of its vertices. -/
noncomputable def ProductComplex.toProductFlag : K ↪o ProductFlagCell K.skeleton :=
  OrderEmbedding.ofMapLEIff (fun η => ⟨K.cellVertices η,
      have (v : V) : Nonempty (η.1 v).1 := (η.1 v).2.to_subtype
      isProductCell_of_iso (K.skeletonCellIso η)⟩) fun η θ => by
    refine Iff.trans ?_ (sections_subset_iff (η := η.1) (θ := θ.1))
    refine ⟨fun h φ hφ => ?_, fun h φ hφ => ?_⟩
    · exact K.mem_cellVertices.1 (h (K.mem_cellVertices.2
        (show (⟨φ, sections_subset_vertices η.2 hφ⟩ : K.vertices).1 ∈ sections η.1 from hφ)))
    · exact K.mem_cellVertices.2 (h (K.mem_cellVertices.1 hφ))

@[simp] theorem ProductComplex.coe_toProductFlag (η : K) :
    (K.toProductFlag η).1 = K.cellVertices η := rfl

/-- **Complexes of morphisms are prodsimplicial flag complexes**: for a set `M` of maps from a
finite set `V` to `W`, the complex `Hom_M` is the prodsimplicial flag complex of its `1`-skeleton.
In particular it is determined by its `1`-skeleton. -/
noncomputable def morphismComplexIso (M : Set (V → W)) :
    morphismComplex M ≃o ProductFlagCell (morphismComplex M).skeleton := by
  classical
  refine RelIso.ofSurjective (morphismComplex M).toProductFlag ?_
  rintro ⟨T, hT⟩
  obtain ⟨n, m, ⟨e⟩⟩ := id hT
  let j : hammingGraph (fun i : Fin n => Fin (m i + 1)) ↪g hammingGraph fun _ : V => W :=
    e.symm.toEmbedding.trans
      ⟨⟨fun φ => φ.1.1, Subtype.val_injective.comp Subtype.val_injective⟩,
        skeleton_morphismComplex_adj.symm⟩
  have hj (φ : V → W) : φ ∈ Set.range j ↔ ∃ h, (⟨φ, h⟩ : (morphismComplex M).vertices) ∈ T := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(e.symm x).1.2, (e.symm x).2⟩
    · rintro ⟨h, hφ⟩
      exact ⟨e ⟨_, hφ⟩, congrArg (fun ψ => ψ.1.1) (e.symm_apply_apply ⟨_, hφ⟩)⟩
  let η : V → NonemptyFinset W := fun v => ⟨T.image fun φ => φ.1 v, hT.nonempty.image _⟩
  have hη (φ : V → W) : φ ∈ sections η ↔ ∃ h, (⟨φ, h⟩ : (morphismComplex M).vertices) ∈ T := by
    rw [← hj, mem_range_hammingGraph_embedding_iff j]
    refine forall_congr' fun v => mem_image.trans ⟨?_, ?_⟩
    · rintro ⟨ψ, hψ, h⟩
      obtain ⟨x, hx⟩ := (hj ψ.1).2 ⟨ψ.2, hψ⟩
      exact ⟨x, (congrFun hx v).trans h⟩
    · rintro ⟨x, hx⟩
      obtain ⟨h, hψ⟩ := (hj _).1 ⟨x, rfl⟩
      exact ⟨_, hψ, hx⟩
  have hηM : η ∈ morphismComplex M := fun φ hφ =>
    (vertices_morphismComplex M).le ((hη φ).1 hφ).1
  refine ⟨⟨η, hηM⟩, Subtype.ext <| Finset.ext fun φ => ?_⟩
  exact (ProductComplex.mem_cellVertices _).trans
    ((hη φ.1).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨φ.2, h⟩⟩)

end Skeleton

end TopComb
