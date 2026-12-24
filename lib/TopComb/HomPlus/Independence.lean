module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TopComb.Connectivity.IJoin
public import TopComb.HomPlus.Defs
public import TopComb.Tverberg.GraphConstraint

/-!
# Independence complexes and the complexes `Hom₊(T, G)`

* `indepComplex r`: the independence complex of a relation `r` on `V`, whose faces are the nonempty
  finite sets without related elements. Elements with a loop are not vertices. For simple graphs
  this is the complex `IndCx.indCx` (`indepComplex_adj`).
* `indepComplex_restrict`: induced subgraphs; `indepComplex_sum`: the independence complex of a
  disjoint union is the join of the independence complexes.
* `homPlus_eq_indepComplex`: `Hom₊(T, G)` is the independence complex of the product `T × ∁G`, where
  `∁G` is the strong complement `LoopGraph.strongCompl`.
* `iJoinPre K`: the join of a family of simplicial complexes `K i`, also if they have vertices that
  are not faces; if they do not, this is `TopComb.iJoin` (`iJoinPre_toPre`).
* `map_homPlus_ne`: `Hom₊(T, K_n)` is the `n`-fold join of the independence complex of `T`.
* `dimension_homPlus`: the dimension of `Hom₊(T, G)` for a finite graph `G` without loops is
  `|V(G)| (dim Ind(T) + 1) - 1`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.1.2,
  pp. 351–352.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {V V' W ι : Type*}

/-! ### The independence complex of a relation -/

/-- The independence complex of a relation `r` on `V`: the nonempty finite sets such that no two
elements, equal or not, are related. -/
def indepComplex (r : V → V → Prop) : PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, ¬ r x y}
  isRelLowerSet_faces := fun {_} hσ => ⟨hσ.1, fun _ hτ hne =>
    ⟨hne, fun x hx y hy => hσ.2 x (hτ hx) y (hτ hy)⟩⟩

theorem mem_indepComplex {r : V → V → Prop} {σ : Finset V} :
    σ ∈ indepComplex r ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, ¬ r x y := Iff.rfl

/-- The vertices of the independence complex are the elements without a loop. -/
theorem singleton_mem_indepComplex {r : V → V → Prop} {x : V} :
    {x} ∈ indepComplex r ↔ ¬ r x x := by simp [mem_indepComplex]

/-- For a simple graph the independence complex of the adjacency relation is the complex
`IndCx.indCx` of the library. -/
theorem indepComplex_adj {V : Type} (T : SimpleGraph V) :
    indepComplex T.Adj = (IndCx.indCx T).toPreAbstractSimplicialComplex := rfl

/-- The independence complex of an induced subgraph is the restriction of the independence complex
to the set of vertices. -/
theorem indepComplex_restrict (r : V → V → Prop) (S : Set V) :
    (indepComplex r).restrict S = indepComplex fun a b : S => r a b := by
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_restrict_iff_map, mem_indepComplex, mem_indepComplex,
    map_nonempty]
  simp

/-- **The independence complex of a disjoint union** is the join of the independence complexes. -/
theorem indepComplex_sum (r : V → V → Prop) (r' : V' → V' → Prop) :
    indepComplex (Sum.LiftRel r r') = (indepComplex r).join (indepComplex r') := by
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_join_iff, mem_indepComplex, mem_indepComplex,
    mem_indepComplex]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · refine σ.toLeft.eq_empty_or_nonempty.imp_right fun hne => ⟨hne, fun x hx y hy hr => ?_⟩
    exact h _ (mem_toLeft.1 hx) _ (mem_toLeft.1 hy) (Sum.LiftRel.inl hr)
  · refine σ.toRight.eq_empty_or_nonempty.imp_right fun hne => ⟨hne, fun x hx y hy hr => ?_⟩
    exact h _ (mem_toRight.1 hx) _ (mem_toRight.1 hy) (Sum.LiftRel.inr hr)
  · rintro _ hx _ hy (hr | hr)
    · rcases h.1 with h | h
      · exact notMem_empty _ (h ▸ mem_toLeft.2 hx)
      · exact h.2 _ (mem_toLeft.2 hx) _ (mem_toLeft.2 hy) hr
    · rcases h.2 with h | h
      · exact notMem_empty _ (h ▸ mem_toRight.2 hx)
      · exact h.2 _ (mem_toRight.2 hx) _ (mem_toRight.2 hy) hr

/-! ### `Hom₊` as an independence complex -/

/-- **`Hom₊(r, s)` is the independence complex of the product of `r` and the strong complement of
`s`**, for relations. -/
theorem homPlus_eq_indepComplex (r : V → V → Prop) (s : W → W → Prop) :
    homPlus r s = indepComplex (prodRel r fun a b => ¬ s a b) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_homPlus, mem_indepComplex]
  simp only [prodRel, not_and, not_not]

/-- **`Hom₊(T, G) = Ind(T × ∁G)`** for graphs `T` and `G`, possibly with loops. -/
theorem homPlus_eq_indepComplex_prod (T : LoopGraph V) (G : LoopGraph W) :
    homPlus T.Adj G.Adj = indepComplex (T.prod G.strongCompl).Adj :=
  homPlus_eq_indepComplex T.Adj G.Adj

/-! ### Joins of families -/

section Join

variable {A : ι → Type*}

/-- The join of a family of simplicial complexes `K i` on `A i`, on `Σ i, A i`: a nonempty finite
set is a face if each of its nonempty fibres is a face. -/
def iJoinPre (K : ∀ i, PreAbstractSimplicialComplex (A i)) :
    PreAbstractSimplicialComplex (Σ i, A i) where
  faces := {σ | σ.Nonempty ∧ ∀ i, fiber σ i = ∅ ∨ fiber σ i ∈ K i}
  isRelLowerSet_faces := fun {σ} hσ => ⟨hσ.1, fun τ hτ hne => ⟨hne, fun i => by
    refine (fiber τ i).eq_empty_or_nonempty.imp_right fun h => ?_
    rcases hσ.2 i with h' | h'
    · exact absurd (h' ▸ h.mono (fiber_mono hτ i)) Finset.not_nonempty_empty
    · exact (K i).isRelLowerSet_faces.mem_of_le h' (fiber_mono hτ i) h⟩⟩

theorem mem_iJoinPre {K : ∀ i, PreAbstractSimplicialComplex (A i)} {σ : Finset (Σ i, A i)} :
    σ ∈ iJoinPre K ↔ σ.Nonempty ∧ ∀ i, fiber σ i = ∅ ∨ fiber σ i ∈ K i := Iff.rfl

/-- If all elements of the sets `A i` are vertices, this is the join `iJoin`. -/
theorem iJoinPre_toPre (K : ∀ i, AbstractSimplicialComplex (A i)) :
    iJoinPre (fun i => (K i).toPreAbstractSimplicialComplex) =
      (iJoin K).toPreAbstractSimplicialComplex := rfl

/-- The join of simplices is a simplex: the complex `J(T, G)` with the vertices `V(T) × V(G)`, up to
the names of the vertices. -/
theorem iJoinPre_top : iJoinPre (fun i => (⊤ : PreAbstractSimplicialComplex (A i))) = ⊤ :=
  SetLike.ext fun σ => mem_iJoinPre.trans
    ⟨fun h => h.1, fun h => ⟨h, fun i => (fiber σ i).eq_empty_or_nonempty⟩⟩

end Join

/-- The exchange of the coordinates, with values in a sigma type: the vertex `(x, i)` goes to the
vertex `x` of the factor with the index `i`. -/
def swapSigma (V ι : Type*) : V × ι ≃ Σ _ : ι, V :=
  (Equiv.prodComm V ι).trans (Equiv.sigmaEquivProd ι V).symm

@[simp] theorem swapSigma_apply (p : V × ι) : swapSigma V ι p = ⟨p.2, p.1⟩ := rfl

/-- **`Hom₊(r, K_ι)` is the join of copies of the independence complex of `r`**, one for each vertex
of the complete graph `K_ι` on the set `ι`. The vertex `(x, i)` corresponds to the vertex `x` in the
copy with the index `i`. -/
theorem map_homPlus_ne [DecidableEq V] [DecidableEq ι] (r : V → V → Prop) :
    (homPlus r fun i j : ι => i ≠ j).map (swapSigma V ι) =
      iJoinPre fun _ : ι => indepComplex r := by
  have key : ∀ τ : Finset (V × ι), τ.image (swapSigma V ι) ∈ (iJoinPre fun _ => indepComplex r) ↔
      τ ∈ homPlus r fun i j : ι => i ≠ j := by
    intro τ
    rw [mem_iJoinPre, mem_homPlus, image_nonempty]
    have hm : ∀ i x, x ∈ fiber (τ.image (swapSigma V ι)) i ↔ (x, i) ∈ τ := fun i x => by
      rw [mem_fiber, ← swapSigma_apply (x, i), mem_image]
      exact (swapSigma V ι).injective.mem_set_image (s := (τ : Set (V × ι)))
    refine and_congr_right fun _ => ⟨fun h p hp q hq hr hpq => ?_, fun h i => ?_⟩
    · obtain ⟨x, i⟩ := p
      obtain ⟨y, j⟩ := q
      obtain rfl : i = j := hpq
      rcases h i with h | h
      · exact notMem_empty x (h ▸ (hm i x).2 hp)
      · exact h.2 x ((hm i x).2 hp) y ((hm i y).2 hq) hr
    · refine (fiber _ i).eq_empty_or_nonempty.imp_right fun hne => ⟨hne, fun x hx y hy hr => ?_⟩
      exact h _ ((hm i x).1 hx) _ ((hm i y).1 hy) hr rfl
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact (key τ).2 hτ
  · intro hσ
    have h : (σ.image (swapSigma V ι).symm).image (swapSigma V ι) = σ := by
      rw [image_image, (swapSigma V ι).self_comp_symm, image_id]
    exact ⟨_, (key _).1 (h.symm ▸ hσ), h⟩

/-! ### Dimension -/

section Dimension

open PreAbstractSimplicialComplex

variable {r : V → V → Prop} {s : W → W → Prop}

/-- If `s` has no loops, every element of `W` occurs in the fibres over an independent set. -/
theorem image_fst_mem_indepComplex [DecidableEq V] [DecidableEq W] [Std.Irrefl s]
    {σ : Finset (V × W)} (hσ : σ ∈ homPlus r s) (w : W) (h : ({p ∈ σ | p.2 = w}).Nonempty) :
    ({p ∈ σ | p.2 = w}).image Prod.fst ∈ indepComplex r := by
  refine ⟨h.image _, fun x hx y hy hr => ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
  rw [mem_filter] at hp hq
  have := (mem_homPlus.1 hσ).2 p hp.1 q hq.1 hr
  rw [hp.2, hq.2] at this
  exact Std.Irrefl.irrefl _ this

/-- If `n` bounds the numbers of elements of the independent sets of `r`, and `s` has no loops, then
the simplices of `Hom₊(r, s)` have at most `|W| n` vertices. -/
theorem card_le_of_mem_homPlus [Fintype W] [Std.Irrefl s] {n : ℕ}
    (hn : ∀ σ ∈ indepComplex r, #σ ≤ n) {σ : Finset (V × W)} (hσ : σ ∈ homPlus r s) :
    #σ ≤ Fintype.card W * n := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_coe.2 (mem_univ _),
    ← smul_eq_mul, Fintype.card]
  refine sum_le_card_nsmul _ _ _ fun w _ => ?_
  rcases ({p ∈ σ | p.2 = w}).eq_empty_or_nonempty with h | h
  · rw [h, card_empty]
    exact Nat.zero_le _
  · refine le_trans (card_image_of_injOn ?_).ge (hn _ (image_fst_mem_indepComplex hσ w h))
    intro p hp q hq hpq
    rw [mem_coe, mem_filter] at hp hq
    exact Prod.ext hpq (hp.2.trans hq.2.symm)

/-- For an independent set `S` of `r`, all elements of `S × W` span a simplex of `Hom₊(r, s)`. -/
theorem product_mem_homPlus [Fintype W] [Nonempty W] {S : Finset V} (hS : S ∈ indepComplex r) :
    S ×ˢ (univ : Finset W) ∈ homPlus r s :=
  mem_homPlus.2 ⟨hS.1.product univ_nonempty, fun p hp q hq h =>
    (hS.2 p.1 (mem_product.1 hp).1 q.1 (mem_product.1 hq).1 h).elim⟩

/-- **The dimension of `Hom₊(T, G)`**: if `s` is a relation without loops on a finite nonempty set
`W` and the independence complex of `r` has the dimension `n`, then `Hom₊(r, s)` has the dimension
`|W| (n + 1) - 1`. -/
theorem dimension_homPlus [Fintype W] [Nonempty W] [Std.Irrefl s] {n : ℕ}
    (h : (indepComplex r).dimension = (n : WithBot ℕ∞)) :
    (homPlus r s).dimension = ((Fintype.card W * (n + 1) - 1 : ℕ) : WithBot ℕ∞) := by
  have hle : ∀ σ ∈ indepComplex r, #σ ≤ n + 1 := fun σ hσ => by
    have := le_dimension hσ
    rw [h] at this
    have h' : #σ - 1 ≤ n := by exact_mod_cast this
    omega
  refine le_antisymm (dimension_le_iff.2 fun σ hσ => ?_) ?_
  · exact_mod_cast Nat.sub_le_sub_right (card_le_of_mem_homPlus hle hσ) 1
  · obtain ⟨S, hS, hc⟩ := exists_face_card_eq_of_dimension_eq h
    have := le_dimension (product_mem_homPlus (s := s) hS)
    rwa [card_product, hc, card_univ, mul_comm] at this

/-- If the independence complex of `r` is empty and `s` has no loops, then `Hom₊(r, s)` is empty:
both dimensions are `-1`. -/
theorem homPlus_eq_bot [Std.Irrefl s] (h : indepComplex r = ⊥) : homPlus r s = ⊥ := by
  classical
  refine eq_bot_iff.2 fun σ hσ => ?_
  obtain ⟨p, hp⟩ := hσ.1
  have := image_fst_mem_indepComplex hσ p.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩
  rw [h] at this
  exact this.elim

/-- If `W` is empty, then `Hom₊(r, s)` is empty. -/
theorem homPlus_of_isEmpty [IsEmpty W] : homPlus r s = ⊥ :=
  eq_bot_iff.2 fun _ hσ => isEmptyElim hσ.1.choose.2

end Dimension

end TopComb
