module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Fin.VecNotation
public import TopComb.Hom.Cells
public import TopComb.Hom.ProductFlag

/-!
# Complexes of morphisms are determined by their `1`-skeletons

`TopComb.morphismComplexIso` identifies the complex of morphisms `Hom_M`, for a set `M` of maps from
a finite set, with the prodsimplicial flag complex of its `1`-skeleton. This file has the
consequences:

* `productFlagCellCongr`: isomorphic graphs have isomorphic prodsimplicial flag complexes.
* `morphismComplexCongr`: an isomorphism of the `1`-skeletons of two complexes of morphisms extends
  to an isomorphism of the posets of cells, given on the sets of vertices of cells by the
  isomorphism of graphs (`cellVertices_morphismComplexCongr`). It preserves the dimension of cells
  (`ProductComplex.dim_orderIso`, for every isomorphism of posets of cells).
* `nonempty_skeleton_iso`: an isomorphism of the posets of cells of `Hom_M` and of the
  prodsimplicial flag complex of a graph `G` gives an isomorphism of the `1`-skeleton with `G`.

**Two examples.** Not every prodsimplicial flag complex is a complex of morphisms: the cells of the
prodsimplicial flag complex of a cycle with five vertices are the vertices and the edges
(`isProductCell_cycleGraph_five_iff`), and this hollow pentagon is not isomorphic to a complex of
morphisms (`isEmpty_morphismComplex_iso_pentagon`). For relations `r` with loops the complex
`Hom(r, s)` need not be a prodsimplicial flag complex: for the loop graph `K₁°` and the cycle with
four vertices, with loops at all vertices, it is the hollow square
(`isEmpty_homCells_loopRel_iso_productFlagCell`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 18.1, p. 309, and
  the example of the pentagon, p. 310.
-/

@[expose] public section

open Finset

namespace TopComb

open ProductComplex

/-! ### Isomorphic graphs -/

section Congr

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Isomorphisms of graphs preserve the cells of the prodsimplicial flag complex. -/
theorem IsProductCell.map (e : G ≃g G') {S : Finset V} (h : IsProductCell G S) :
    IsProductCell G' (S.map e.toEquiv.toEmbedding) := by
  obtain ⟨n, m, ⟨f⟩⟩ := h
  have he (v : V') : v ∈ S.map e.toEquiv.toEmbedding ↔ e.symm v ∈ S := by
    rw [mem_map_equiv]
    rfl
  refine ⟨n, m, ⟨RelIso.trans ⟨(e.symm.toEquiv.subtypeEquiv fun v => ?_), ?_⟩ f⟩⟩
  · exact he v
  · intro a b
    exact e.symm.map_rel_iff

/-- **Isomorphic graphs have isomorphic prodsimplicial flag complexes.** -/
def productFlagCellCongr (e : G ≃g G') : ProductFlagCell G ≃o ProductFlagCell G' where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding, S.2.map e⟩
  invFun S := ⟨S.1.map e.symm.toEquiv.toEmbedding, S.2.map e.symm⟩
  left_inv S := Subtype.ext <| by
    change (S.1.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = S.1
    rw [map_map]
    convert map_refl
    ext v
    exact e.symm_apply_apply v
  right_inv S := Subtype.ext <| by
    change (S.1.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = S.1
    rw [map_map]
    convert map_refl
    ext v
    exact e.apply_symm_apply v
  map_rel_iff' := map_subset_map

@[simp] theorem coe_productFlagCellCongr (e : G ≃g G') (S : ProductFlagCell G) :
    (productFlagCellCongr e S).1 = S.1.map e.toEquiv.toEmbedding := rfl

end Congr

/-! ### The dimension of cells -/

section Dim

variable {V W V' W' : Type*} [Fintype V] [Fintype V'] {K : ProductComplex V W}
  {K' : ProductComplex V' W'}

/-- Every cell of positive dimension has a face of codimension one. -/
theorem ProductComplex.exists_lt_dim_add_one {η : V → NonemptyFinset W} (h : dim η ≠ 0) :
    ∃ θ < η, dim θ + 1 = dim η := by
  classical
  obtain ⟨v, -, hv⟩ : ∃ v ∈ univ, #(η v).1 - 1 ≠ 0 := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨w, hw⟩ := (η v).2
  have hcard : #((η v).1.erase w) = #(η v).1 - 1 := card_erase_of_mem hw
  have hne : ((η v).1.erase w).Nonempty := card_pos.1 (by omega)
  let θ : V → NonemptyFinset W := Function.update η v ⟨_, hne⟩
  have hoff (u : V) (hu : u ≠ v) : θ u = η u := Function.update_of_ne hu _ _
  have hv' : (θ v).1 = (η v).1.erase w := by simp [θ]
  have hle : θ ≤ η := by
    intro u
    by_cases hu : u = v
    · subst hu
      change (θ u).1 ⊆ (η u).1
      rw [hv']
      exact erase_subset _ _
    · rw [hoff u hu]
  refine ⟨θ, hle.lt_of_ne fun h => ?_, ?_⟩
  · exact notMem_erase w (η v).1 (hv' ▸ h ▸ hw)
  · have h₁ := add_sum_erase univ (fun u => #(θ u).1 - 1) (mem_univ v)
    have h₂ := add_sum_erase univ (fun u => #(η u).1 - 1) (mem_univ v)
    have h₃ : ∑ u ∈ univ.erase v, (#(θ u).1 - 1) = ∑ u ∈ univ.erase v, (#(η u).1 - 1) :=
      sum_congr rfl fun u hu => by rw [hoff u (ne_of_mem_erase hu)]
    have h₄ : #(θ v).1 = #(η v).1 - 1 := by rw [hv', hcard]
    simp only [dim]
    simp only [h₄, h₃] at h₁
    omega

private theorem dim_le_dim_orderIso (e : K ≃o K') (n : ℕ) :
    ∀ η : K, dim η.1 = n → n ≤ dim (e η).1 := by
  induction n with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ n ih =>
    intro η hη
    obtain ⟨θ, hθ, hd⟩ := exists_lt_dim_add_one (η := η.1) (by omega)
    have h₁ := ih ⟨θ, K.lower hθ.le η.2⟩ (by change dim θ = n; omega)
    have h₂ : e ⟨θ, K.lower hθ.le η.2⟩ < e η := e.lt_iff_lt.2 hθ
    exact h₁.trans_lt (dim_strictMono h₂)

/-- **Isomorphisms of posets of cells preserve the dimension of cells.** -/
theorem ProductComplex.dim_orderIso (e : K ≃o K') (η : K) : dim (e η).1 = dim η.1 := by
  refine le_antisymm ?_ (dim_le_dim_orderIso e _ η rfl)
  have := dim_le_dim_orderIso e.symm _ (e η) rfl
  rwa [e.symm_apply_apply] at this

end Dim

/-! ### Complexes of morphisms with isomorphic `1`-skeletons -/

section Skeleton

variable {V W V' W' : Type*}

/-- **Complexes of morphisms are determined by their `1`-skeletons.** For sets `M` and `M'` of maps
from finite sets, an isomorphism between the `1`-skeletons of `Hom_M` and `Hom_{M'}` gives an
isomorphism of the posets of cells. -/
noncomputable def morphismComplexCongr [Finite V] [Finite V'] {M : Set (V → W)} {M' : Set (V' → W')}
    (e : (morphismComplex M).skeleton ≃g (morphismComplex M').skeleton) :
    morphismComplex M ≃o morphismComplex M' :=
  (morphismComplexIso M).trans ((productFlagCellCongr e).trans (morphismComplexIso M').symm)

/-- The isomorphism of `morphismComplexCongr` is given on the vertices of the cells by the
isomorphism of the `1`-skeletons. -/
theorem cellVertices_morphismComplexCongr [Finite V] [Finite V'] {M : Set (V → W)}
    {M' : Set (V' → W')} (e : (morphismComplex M).skeleton ≃g (morphismComplex M').skeleton)
    (η : morphismComplex M) :
    (morphismComplex M').cellVertices (morphismComplexCongr e η) =
      ((morphismComplex M).cellVertices η).map e.toEquiv.toEmbedding := by
  have h (M : Set (V → W)) (η : morphismComplex M) :
      (morphismComplexIso M η).1 = (morphismComplex M).cellVertices η := rfl
  have h' (θ : morphismComplex M') :
      (morphismComplexIso M' θ).1 = (morphismComplex M').cellVertices θ := rfl
  rw [← h', ← h]
  exact congrArg Subtype.val ((morphismComplexIso M').apply_symm_apply _)

/-- An isomorphism of the poset of cells of a complex of morphisms with that of the prodsimplicial
flag complex of a graph `G` gives an isomorphism of the `1`-skeleton with `G`. -/
theorem nonempty_skeleton_iso {X : Type*} {G : SimpleGraph X} {M : Set (V → W)}
    (E : morphismComplex M ≃o ProductFlagCell G) :
    Nonempty ((morphismComplex M).skeleton ≃g G) := by
  classical
  -- the vertex of `Hom_M` that corresponds to a vertex of `G`
  have hmin (x : X) : ∃ φ : (morphismComplex M).vertices,
      E ⟨vertexCell φ.1, φ.2⟩ = ⟨{x}, isProductCell_singleton x⟩ := by
    have h : IsMin (E.symm ⟨{x}, isProductCell_singleton x⟩) := by
      intro θ hθ
      rw [E.symm_apply_le]
      have h₁ : (E θ).1 ⊆ {x} := (E.le_symm_apply.1 hθ : E θ ≤ _)
      obtain ⟨y, hy⟩ := (E θ).2.nonempty
      exact singleton_subset_iff.2 (mem_singleton.1 (h₁ hy) ▸ hy)
    obtain ⟨φ, hφ⟩ := ProductComplex.isMin_iff.1 h
    have hmem : vertexCell φ ∈ morphismComplex M := hφ ▸ (E.symm _).2
    refine ⟨⟨φ, hmem⟩, ?_⟩
    rw [← E.apply_symm_apply ⟨{x}, isProductCell_singleton x⟩]
    exact congrArg E (Subtype.ext hφ.symm)
  choose f hf using hmin
  have hmem (x : X) (η : morphismComplex M) : (f x).1 ∈ sections η.1 ↔ x ∈ (E η).1 := by
    rw [← vertexCell_le_iff]
    change (⟨vertexCell (f x).1, (f x).2⟩ : morphismComplex M) ≤ η ↔ _
    rw [← E.le_iff_le, hf]
    exact singleton_subset_iff
  have hinj : Function.Injective f := fun x y h => by
    have := congrArg Subtype.val ((hf x).symm.trans ((congrArg (fun φ => E ⟨vertexCell φ.1, φ.2⟩)
      h).trans (hf y)))
    exact singleton_injective this
  have hsurj : Function.Surjective f := fun φ => by
    obtain ⟨x, hx⟩ := (E ⟨vertexCell φ.1, φ.2⟩).2.nonempty
    have := (hmem x ⟨vertexCell φ.1, φ.2⟩).2 hx
    rw [sections_vertexCell] at this
    exact ⟨x, Subtype.ext this⟩
  suffices hadj : ∀ x y, (morphismComplex M).skeleton.Adj (f x) (f y) ↔ G.Adj x y by
    let e : G ≃g (morphismComplex M).skeleton :=
      ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {x y} => hadj x y⟩
    exact ⟨e.symm⟩
  intro x y
  rw [skeleton_morphismComplex_adj]
  constructor
  · -- the edge between the two vertices is a cell
    rintro ⟨v, hv, hoff⟩
    have hne : x ≠ y := fun h => hv (h ▸ rfl)
    let η : V → NonemptyFinset W := fun u => ⟨{(f x).1 u, (f y).1 u}, insert_nonempty _ _⟩
    have hη (χ : V → W) (hχ : χ ∈ sections η) : χ = (f x).1 ∨ χ = (f y).1 := by
      have hχ' (u : V) : χ u = (f x).1 u ∨ χ u = (f y).1 u := by simpa [η] using hχ u
      refine (hχ' v).imp (fun h => funext fun u => ?_) fun h => funext fun u => ?_ <;>
        by_cases hu : u = v
      · exact hu ▸ h
      · exact (hχ' u).elim id fun h => h.trans (hoff u hu).symm
      · exact hu ▸ h
      · exact (hχ' u).elim (fun h => h.trans (hoff u hu)) id
    have hηM : η ∈ morphismComplex M := fun χ hχ => by
      rcases hη χ hχ with rfl | rfl
      exacts [(vertices_morphismComplex M).le (f x).2, (vertices_morphismComplex M).le (f y).2]
    have hset : (E ⟨η, hηM⟩).1 = {x, y} := by
      ext z
      rw [← hmem, mem_insert, mem_singleton]
      refine ⟨fun h => (hη _ h).imp (fun h => hinj (Subtype.ext h)) fun h =>
        hinj (Subtype.ext h), ?_⟩
      rintro (rfl | rfl)
      exacts [fun u => mem_insert_self _ _, fun u => mem_insert_of_mem (mem_singleton_self _)]
    exact (isProductCell_pair_iff hne).1 (hset ▸ (E ⟨η, hηM⟩).2)
  · intro h
    let η := E.symm ⟨{x, y}, (isProductCell_pair_iff h.ne).2 h⟩
    have hη (z : X) : (f z).1 ∈ sections η.1 ↔ z = x ∨ z = y := by
      rw [hmem, E.apply_symm_apply]
      simp
    have hx := (hη x).2 (Or.inl rfl)
    have hy := (hη y).2 (Or.inr rfl)
    obtain ⟨v, hv⟩ : ∃ v, (f x).1 v ≠ (f y).1 v := by
      by_contra! hall
      exact h.ne (hinj (Subtype.ext (funext hall)))
    refine ⟨v, hv, fun u hu => ?_⟩
    -- change the value at `v`
    let χ : V → W := Function.update (f x).1 v ((f y).1 v)
    have hχ : χ ∈ sections η.1 := by
      intro u
      by_cases hu : u = v
      · subst hu
        simpa [χ] using hy u
      · simpa [χ, hu] using hx u
    obtain ⟨z, hz⟩ := hsurj ⟨χ, sections_subset_vertices η.2 hχ⟩
    have hz' : (f z).1 = χ := congrArg Subtype.val hz
    rcases (hη z).1 (hz' ▸ hχ) with rfl | rfl
    · exact (hv (by rw [hz']; simp [χ])).elim
    · rw [hz']
      simp [χ, hu]

end Skeleton

/-! ### The pentagon -/

section Pentagon

/-- Three different vertices of the `1`-skeleton of a product of simplices are the vertices of a
triangle, or there is a cycle of length four. -/
theorem exists_triangle_or_square_hammingGraph {ι : Type*} {A : ι → Type*} {f g h : ∀ i, A i}
    (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) :
    (∃ a b c, (hammingGraph A).Adj a b ∧ (hammingGraph A).Adj b c ∧ (hammingGraph A).Adj a c) ∨
      ∃ a b c d, (hammingGraph A).Adj a b ∧ (hammingGraph A).Adj b c ∧ (hammingGraph A).Adj c d ∧
        (hammingGraph A).Adj d a ∧ a ≠ c ∧ b ≠ d := by
  classical
  by_cases hadj : (hammingGraph A).Adj f g ∧ (hammingGraph A).Adj g h ∧ (hammingGraph A).Adj f h
  · exact Or.inl ⟨f, g, h, hadj⟩
  · -- two vertices that differ in two coordinates
    obtain ⟨p, q, hpq, hnadj⟩ : ∃ p q : ∀ i, A i, p ≠ q ∧ ¬ (hammingGraph A).Adj p q := by
      by_contra! hall
      exact hadj ⟨hall _ _ hfg, hall _ _ hgh, hall _ _ hfh⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hpq
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ p j ≠ q j := by
      by_contra! hall
      exact hnadj ⟨i, hi, hall⟩
    refine Or.inr ⟨p, Function.update p i (q i),
      Function.update (Function.update p i (q i)) j (q j), Function.update p j (q j),
      hammingGraph_adj_update hi.symm, hammingGraph_adj_update ?_,
      (hammingGraph_adj.2 ⟨i, ?_, fun k hk => ?_⟩), (hammingGraph_adj_update hj.symm).symm,
      fun h => hi ?_, fun h => hi ?_⟩
    · rw [Function.update_of_ne hji]
      exact hj.symm
    · simpa [Function.update_of_ne hji.symm] using hi.symm
    · by_cases hkj : k = j
      · subst hkj
        simp
      · simp [Function.update_of_ne hkj, Function.update_of_ne hk]
    · simpa [Function.update_of_ne hji.symm] using congrFun h i
    · simpa [Function.update_of_ne hji.symm] using (congrFun h i).symm

/-- **The hollow pentagon is a prodsimplicial flag complex**: the cells of the prodsimplicial flag
complex of the cycle with five vertices are its vertices and its edges. -/
theorem isProductCell_cycleGraph_five_iff {S : Finset (Fin 5)} :
    IsProductCell (SimpleGraph.cycleGraph 5) S ↔
      (∃ v, S = {v}) ∨ ∃ v w, (SimpleGraph.cycleGraph 5).Adj v w ∧ S = {v, w} := by
  constructor
  · intro hS
    obtain ⟨v, hv⟩ := hS.nonempty
    by_cases h₁ : ∃ w ∈ S, w ≠ v
    swap
    · push Not at h₁
      exact Or.inl ⟨v, eq_singleton_iff_unique_mem.2 ⟨hv, h₁⟩⟩
    obtain ⟨w, hw, hwv⟩ := h₁
    have hSvw : S = {v, w} := by
      refine Subset.antisymm (fun x hx => ?_) (insert_subset hv (singleton_subset_iff.2 hw))
      by_contra hxvw
      rw [mem_insert, mem_singleton, not_or] at hxvw
      obtain ⟨n, m, ⟨e⟩⟩ := hS
      have hne {a b : Fin 5} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
          e ⟨a, ha⟩ ≠ e ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val (e.injective h))
      have hadj {a b : ∀ i : Fin n, Fin (m i + 1)} (h : (hammingGraph _).Adj a b) :
          (SimpleGraph.cycleGraph 5).Adj (e.symm a).1 (e.symm b).1 := e.symm.map_rel_iff.2 h
      have hne' {a b : ∀ i : Fin n, Fin (m i + 1)} (h : a ≠ b) : (e.symm a).1 ≠ (e.symm b).1 :=
        fun h' => h (e.symm.injective (Subtype.ext h'))
      rcases exists_triangle_or_square_hammingGraph (hne hv hw hwv.symm)
        (hne hv hx (Ne.symm hxvw.1)) (hne hw hx (Ne.symm hxvw.2)) with
        ⟨a, b, c, h₁, h₂, h₃⟩ | ⟨a, b, c, d, h₁, h₂, h₃, h₄, h₅, h₆⟩
      · have key : ∀ a b c : Fin 5, (SimpleGraph.cycleGraph 5).Adj a b →
            (SimpleGraph.cycleGraph 5).Adj b c → ¬ (SimpleGraph.cycleGraph 5).Adj a c := by decide
        exact key _ _ _ (hadj h₁) (hadj h₂) (hadj h₃)
      · have key : ∀ a b c d : Fin 5, (SimpleGraph.cycleGraph 5).Adj a b →
            (SimpleGraph.cycleGraph 5).Adj b c → (SimpleGraph.cycleGraph 5).Adj c d →
              (SimpleGraph.cycleGraph 5).Adj d a → a = c ∨ b = d := by decide
        exact (key _ _ _ _ (hadj h₁) (hadj h₂) (hadj h₃) (hadj h₄)).elim (hne' h₅) (hne' h₆)
    subst hSvw
    exact Or.inr ⟨v, w, (isProductCell_pair_iff hwv.symm).1 hS, rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨v, w, h, rfl⟩)
    · exact isProductCell_singleton v
    · exact (isProductCell_pair_iff h.ne).2 h

/-- The `1`-skeleton of a complex of morphisms is not a cycle with five vertices. Every coordinate
that changes along such a cycle changes along at least two edges, and not along two adjacent ones,
since otherwise there would be a triangle. Five edges cannot be distributed in this way. -/
theorem isEmpty_skeleton_iso_cycleGraph_five {V W : Type*} (M : Set (V → W)) :
    IsEmpty ((morphismComplex M).skeleton ≃g SimpleGraph.cycleGraph 5) := by
  refine ⟨fun e => ?_⟩
  let φ : Fin 5 → V → W := fun i => (e.symm i).1
  have hadj (i j : Fin 5) : (hammingGraph fun _ : V => W).Adj (φ i) (φ j) ↔
      (SimpleGraph.cycleGraph 5).Adj i j := by
    rw [← skeleton_morphismComplex_adj]
    exact e.symm.map_rel_iff
  have hinj {i j : Fin 5} (h : φ i = φ j) : i = j := e.symm.injective (Subtype.ext h)
  have h₁ (i : Fin 5) : ∃ v, φ i v ≠ φ (i + 1) v ∧ ∀ u, u ≠ v → φ i u = φ (i + 1) u := by
    refine (hadj _ _).2 ?_
    revert i
    decide
  choose l hl hl' using h₁
  -- adjacent edges have different labels
  have hne (i : Fin 5) : l i ≠ l (i + 1) := by
    intro h
    have hoff (u : V) (hu : u ≠ l i) : φ i u = φ (i + 1 + 1) u :=
      (hl' i u hu).trans (hl' (i + 1) u (h ▸ hu))
    have hnadj : ¬ (SimpleGraph.cycleGraph 5).Adj i (i + 1 + 1) ∧ i ≠ i + 1 + 1 := by
      clear * -
      revert i
      decide
    by_cases h' : φ i (l i) = φ (i + 1 + 1) (l i)
    · refine hnadj.2 (hinj (funext fun u => ?_))
      by_cases hu : u = l i
      exacts [hu ▸ h', hoff u hu]
    · exact hnadj.1 ((hadj _ _).1 ⟨l i, h', hoff⟩)
  -- every label occurs at least twice
  have htwice (i : Fin 5) : l i = l (i + 1) ∨ l i = l (i + 2) ∨ l i = l (i + 3) ∨
      l i = l (i + 4) := by
    by_contra! h
    refine hl i ?_
    have e₁ := hl' (i + 1) (l i) h.1
    have e₂ := hl' (i + 2) (l i) h.2.1
    have e₃ := hl' (i + 3) (l i) h.2.2.1
    have e₄ := hl' (i + 4) (l i) h.2.2.2
    have hs : i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i + 3 ∧ i + 3 + 1 = i + 4 ∧ i + 4 + 1 = i := by
      clear * -
      revert i
      decide
    rw [hs.1] at e₁
    rw [hs.2.1] at e₂
    rw [hs.2.2.1] at e₃
    rw [hs.2.2.2] at e₄
    exact (e₁.trans (e₂.trans (e₃.trans e₄))).symm
  have n₀ : l 0 ≠ l 1 := hne 0
  have n₁ : l 1 ≠ l 2 := hne 1
  have n₂ : l 2 ≠ l 3 := hne 2
  have n₃ : l 3 ≠ l 4 := hne 3
  have n₄ : l 4 ≠ l 0 := hne 4
  have t₀ : l 0 = l 1 ∨ l 0 = l 2 ∨ l 0 = l 3 ∨ l 0 = l 4 := htwice 0
  have t₁ : l 1 = l 2 ∨ l 1 = l 3 ∨ l 1 = l 4 ∨ l 1 = l 0 := htwice 1
  have t₂ : l 2 = l 3 ∨ l 2 = l 4 ∨ l 2 = l 0 ∨ l 2 = l 1 := htwice 2
  have t₃ : l 3 = l 4 ∨ l 3 = l 0 ∨ l 3 = l 1 ∨ l 3 = l 2 := htwice 3
  have t₄ : l 4 = l 0 ∨ l 4 = l 1 ∨ l 4 = l 2 ∨ l 4 = l 3 := htwice 4
  grind

/-- **The hollow pentagon is not a complex of morphisms**: there is no isomorphism between the poset
of cells of a complex `Hom_M` and that of the prodsimplicial flag complex of a cycle with five
vertices. -/
theorem isEmpty_morphismComplex_iso_pentagon {V W : Type*} (M : Set (V → W)) :
    IsEmpty (morphismComplex M ≃o ProductFlagCell (SimpleGraph.cycleGraph 5)) :=
  ⟨fun E => (nonempty_skeleton_iso E).elim (isEmpty_skeleton_iso_cycleGraph_five M).false⟩

end Pentagon

/-! ### A Hom complex for a graph with a loop -/

/-- The cycle with four vertices, with a loop at every vertex. -/
def loopedSquare : Fin 4 → Fin 4 → Prop := fun a b => a = b ∨ (SimpleGraph.cycleGraph 4).Adj a b

instance : DecidableRel loopedSquare := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- **Hom complexes for graphs with loops need not be prodsimplicial flag complexes.** For the loop
graph `K₁°` and the cycle with four vertices, with loops at all vertices, `Hom` is the hollow
square, and the prodsimplicial flag complex of its `1`-skeleton is a full square. -/
theorem isEmpty_homCells_loopRel_iso_productFlagCell :
    IsEmpty (homCells loopRel loopedSquare ≃o
      ProductFlagCell (homCells loopRel loopedSquare).skeleton) := by
  classical
  refine ⟨fun E => ?_⟩
  -- all vertices together form a cell of the flag complex
  have hvert (φ : Unit → Fin 4) : φ ∈ (homCells loopRel loopedSquare).vertices := by
    intro _ _ _ u hu w hw
    rw [NonemptyFinset.mem_single.1 hu, NonemptyFinset.mem_single.1 hw]
    exact Or.inl rfl
  have hfin : Finite (homCells loopRel loopedSquare).vertices := Subtype.finite
  have := Fintype.ofFinite (homCells loopRel loopedSquare).vertices
  let c : Fin 4 ≃ (Fin 2 → Fin 2) :=
    { toFun := ![![0, 0], ![0, 1], ![1, 1], ![1, 0]]
      invFun := fun x => if x 0 = 0 then (if x 1 = 0 then 0 else 1) else (if x 1 = 0 then 3 else 2)
      left_inv := by decide
      right_inv := by decide }
  have hc : ∀ a b : Fin 4, (∃ i, c a i ≠ c b i ∧ ∀ j, j ≠ i → c a j = c b j) ↔
      (SimpleGraph.cycleGraph 4).Adj a b := by decide
  have hskel (φ ψ : (homCells loopRel loopedSquare).vertices) :
      (homCells loopRel loopedSquare).skeleton.Adj φ ψ ↔
        (SimpleGraph.cycleGraph 4).Adj (φ.1 ()) (ψ.1 ()) := by
    constructor
    · rintro ⟨⟨_, hne, -⟩, η, hη, h₁, h₂⟩
      exact (hη () () trivial _ (h₁ ()) _ (h₂ ())).resolve_left hne
    · intro h
      refine ⟨⟨(), h.ne, fun j hj => (hj rfl).elim⟩,
        fun _ => ⟨{φ.1 (), ψ.1 ()}, insert_nonempty _ _⟩,
        ?_, fun _ => mem_insert_self _ _, fun _ => mem_insert_of_mem (mem_singleton_self _)⟩
      intro _ _ _ u hu w hw
      rw [mem_insert, mem_singleton] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      exacts [Or.inl rfl, Or.inr h, Or.inr h.symm, Or.inl rfl]
  have huniv : IsProductCell (homCells loopRel loopedSquare).skeleton univ := by
    refine isProductCell_of_iso (ι := Fin 2) (A := fun _ => Fin 2)
      { toFun := fun φ => c (φ.1.1 ())
        invFun := fun x => ⟨⟨fun _ => c.symm x, hvert _⟩, mem_coe.2 (mem_univ _)⟩
        left_inv := fun φ => Subtype.ext (Subtype.ext (funext fun _ => c.symm_apply_apply _))
        right_inv := fun x => c.apply_symm_apply x
        map_rel_iff' := fun {φ ψ} => (hc _ _).trans (hskel φ.1 ψ.1).symm }
  -- the corresponding cell of the Hom complex would contain all vertices
  let η := E.symm ⟨univ, huniv⟩
  have hη (a : Fin 4) : a ∈ (η.1 ()).1 := by
    have h : (⟨vertexCell fun _ => a, hvert _⟩ : homCells loopRel loopedSquare) ≤ η :=
      E.le_symm_apply.2 (subset_univ _)
    exact h () (mem_singleton_self a)
  have := η.2 () () trivial 0 (hη 0) 2 (hη 2)
  revert this
  decide

end TopComb
