module

public import TopComb.Hom.Composition
public import TopComb.Hom.Coproduct

/-!
# Combinatorial Algebraic Topology, Section 18.4: Coproducts and compositions

Sections 18.4.1 and 18.4.3. The notation is that of `Chapter18.Section3`: `HomCell T.Adj G.Adj` is
the poset of cells of `Hom(T, G)`, and `HomSp T.Adj G.Adj` is the space. The coproduct of two graphs
is `LoopGraph.sum`, the disjoint union, with the inclusions `sumInl` and `sumInr`.
-/

@[expose] public section

noncomputable section

open Finset TopComb TopComb.ProductComplex TopComb.HomComplex AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex

namespace CombinatorialAlgebraicTopology

/-! ### Section 18.4.1: Coproducts -/

section Coproduct

variable {V V' W W' : Type} [Fintype W] [Fintype W']

/-- **Display (18.5)** (p. 320). `Hom(G ⊔ H, K) ≅ Hom(G, K) × Hom(H, K)`, for the posets of cells
and for the spaces. The isomorphisms are given by the restrictions to `G` and `H`, they are
compatible with the cells of points, and the dimensions of cells add up. -/
theorem display_18_5 (G : LoopGraph V) (H : LoopGraph V') (K : LoopGraph W) :
    ∃ (f : HomCell (G.sum H).Adj K.Adj ≃o HomCell G.Adj K.Adj × HomCell H.Adj K.Adj)
      (F : HomSp (G.sum H).Adj K.Adj ≃ₜ HomSp G.Adj K.Adj × HomSp H.Adj K.Adj),
      (∀ η, f η = (HomCell.comap (sumInl G.Adj H.Adj) η, HomCell.comap (sumInr G.Adj H.Adj) η)) ∧
      (∀ x, F x = (HomSp.comap (sumInl G.Adj H.Adj) x, HomSp.comap (sumInr G.Adj H.Adj) x)) ∧
      (∀ x, f x.cell = ((F x).1.cell, (F x).2.cell)) ∧
      ∀ [Fintype V] [Fintype V'] η, dim η.1 = dim (f η).1.1 + dim (f η).2.1 :=
  ⟨HomCell.sumIso _ _ _, HomSp.sumHomeomorph _ _ _, fun _ => rfl, fun _ => rfl,
    HomSp.cell_sumHomeomorph, HomCell.dim_sumIso⟩

/-- **The second formula of Section 18.4.1** (p. 320). If `G` is connected and has at least one edge
(which may be a loop), then `Hom(G, H) ⊔ Hom(G, K) ≅ Hom(G, H ⊔ K)`, for the posets of cells and for
the spaces. The isomorphisms are given by the maps induced by the inclusions of `H` and `K`. -/
theorem display_18_5_right [DecidableEq W] [DecidableEq W'] (G : LoopGraph V) (H : LoopGraph W)
    (K : LoopGraph W') (hG : ∀ a b, Relation.ReflTransGen G.Adj a b) (hE : ∃ a b, G.Adj a b) :
    (∃ f : HomCell G.Adj H.Adj ⊕ HomCell G.Adj K.Adj ≃o HomCell G.Adj (H.sum K).Adj,
      (∀ η, f (Sum.inl η) = HomCell.map (sumInl H.Adj K.Adj) η) ∧
        ∀ η, f (Sum.inr η) = HomCell.map (sumInr H.Adj K.Adj) η) ∧
    ∃ F : HomSp G.Adj H.Adj ⊕ HomSp G.Adj K.Adj ≃ₜ HomSp G.Adj (H.sum K).Adj,
      (∀ x, F (Sum.inl x) = HomSp.map (sumInl H.Adj K.Adj) x) ∧
        ∀ x, F (Sum.inr x) = HomSp.map (sumInr H.Adj K.Adj) x :=
  have hG' (a b : V) : Relation.EqvGen G.Adj a b :=
    (hG a b).rec (.refl a) fun _ h ih => ih.trans _ _ _ (.rel _ _ h)
  ⟨⟨HomCell.sumTargetIso hG' hE, fun _ => rfl, fun _ => rfl⟩,
    HomSp.sumTargetHomeomorph hG' hE, fun _ => rfl, fun _ => rfl⟩

/-- The hypothesis of the second formula of Section 18.4.1 (p. 320) for a connected graph `G`
without loops: `G` has an edge if and only if it has at least two vertices, that is, `G ≠ K₁`. -/
theorem display_18_5_right_condition (G : SimpleGraph V) (hG : G.Connected) :
    (∃ a b, G.Adj a b) ↔ Nontrivial V := by
  refine ⟨fun ⟨a, b, h⟩ => ⟨a, b, h.ne⟩, fun _ => ?_⟩
  obtain ⟨a⟩ := hG.nonempty
  obtain ⟨b, hb⟩ := hG.preconnected.exists_adj_of_nontrivial a
  exact ⟨a, b, hb⟩

/-- The exclusion of `G = K₁` in the second formula of Section 18.4.1 (p. 320): for `G = H = K = K₁`
the complex `Hom(G, H ⊔ K)` is a segment, and `Hom(G, H) ⊔ Hom(G, K)` consists of two points. -/
theorem display_18_5_right_K1 : let K₁ : LoopGraph Unit := ⊥
    IsEmpty (HomCell K₁.Adj K₁.Adj ⊕ HomCell K₁.Adj K₁.Adj ≃o HomCell K₁.Adj (K₁.sum K₁).Adj) := by
  intro K₁
  refine ⟨fun f => ?_⟩
  have hsub : ∀ x y : HomCell K₁.Adj K₁.Adj, x = y := fun x y =>
    Subtype.ext <| funext fun v => Subtype.ext <|
      ((x.1 v).2.eq_univ).trans ((y.1 v).2.eq_univ).symm
  have hmin (x y : HomCell K₁.Adj K₁.Adj ⊕ HomCell K₁.Adj K₁.Adj) (h : x ≤ y) : x = y := by
    cases x <;> cases y
    · exact congrArg _ (hsub _ _)
    · exact (Sum.not_inl_le_inr h).elim
    · exact (Sum.not_inr_le_inl h).elim
    · exact congrArg _ (hsub _ _)
  let a : HomCell K₁.Adj (K₁.sum K₁).Adj :=
    ⟨fun _ => ⟨{Sum.inl ()}, singleton_nonempty _⟩, fun _ _ h => h.elim⟩
  let b : HomCell K₁.Adj (K₁.sum K₁).Adj :=
    ⟨fun _ => ⟨univ, univ_nonempty⟩, fun _ _ h => h.elim⟩
  have hab : a = b := by
    refine f.symm.injective (hmin _ _ (f.symm.monotone fun v => ?_))
    exact subset_univ _
  have h : Sum.inr () ∈ (a.1 ()).1 := hab ▸ mem_univ _
  exact Sum.inr_ne_inl (mem_singleton.1 h)

end Coproduct

/-! ### Section 18.4.3: Composition of Hom complexes -/

section Composition

/-- **The composition map `ξ`** (pp. 322–323). For cells `α` of `Hom(T, G)` and `β` of `Hom(G, K)`
the sets `ξ(α, β)(v) = ⋃_{x ∈ α(v)} β(x)` form a cell of `Hom(T, K)`, and `ξ` is order-preserving.
On vertices it is the composition of homomorphisms, and it is associative. -/
theorem section_18_4_3 {V W U X : Type*} [DecidableEq W] [DecidableEq U] [DecidableEq X]
    (T : LoopGraph V) (G : LoopGraph W) (K : LoopGraph U) :
    ∃ ξ : HomCell T.Adj G.Adj × HomCell G.Adj K.Adj →o HomCell T.Adj K.Adj,
      (∀ α β v, ((ξ (α, β)).1 v).1 = (α.1 v).1.biUnion fun x => (β.1 x).1) ∧
      (∀ (φ : T.Hom G) (ψ : G.Hom K),
        ξ (HomCell.ofHom φ, HomCell.ofHom ψ) = HomCell.ofHom (ψ.comp φ)) ∧
      ∀ (L : LoopGraph X) (α : HomCell T.Adj G.Adj) (β : HomCell G.Adj K.Adj)
        (γ : HomCell K.Adj L.Adj),
        HomCell.comp (ξ (α, β), γ) = HomCell.comp (α, HomCell.comp (β, γ)) :=
  ⟨HomCell.comp, fun _ _ _ => rfl, fun _ _ => HomCell.ofHom_comp _ _,
    fun _ => HomCell.comp_comp⟩

variable {V W U : Type} [Finite V] [Fintype W] [Fintype U] [DecidableEq U]

/-- **The composition map of spaces** (p. 323), for finite graphs. The projections induce a
homeomorphism `e` from `|Δ(ℱ(Hom(T, G)) × ℱ(Hom(G, K)))|` to the product of the two realizations.
With the identifications of `section_18_3_realization`, the simplicial map `Δ(ξ)` corresponds to a
continuous map `c : Hom(T, G) × Hom(G, K) → Hom(T, K)`. It is homotopic to the map given by the
formula `(x · y)_v (u) = ∑_w x_v(w) y_w(u)`. -/
theorem section_18_4_3_spaces (T : LoopGraph V) (G : LoopGraph W) (K : LoopGraph U)
    [DecidableEq (HomCell T.Adj G.Adj)] [DecidableEq (HomCell G.Adj K.Adj)]
    [DecidableEq (HomCell T.Adj K.Adj)] :
    ∃ e : (orderComplex (HomCell T.Adj G.Adj × HomCell G.Adj K.Adj)).Realization ≃ₜ
        (orderComplex (HomCell T.Adj G.Adj)).Realization ×
          (orderComplex (HomCell G.Adj K.Adj)).Realization,
      (∀ z, e z = ((orderComplexMap OrderHom.fst).realizationMap z,
        (orderComplexMap OrderHom.snd).realizationMap z)) ∧
      ∃ c : C(HomSp T.Adj G.Adj × HomSp G.Adj K.Adj, HomSp T.Adj K.Adj),
        (∀ z, c (HomSp.ofRealization _ _ (e z).1, HomSp.ofRealization _ _ (e z).2) =
          HomSp.ofRealization _ _ ((orderComplexMap HomCell.comp).realizationMap z)) ∧
        ∃ m : C(HomSp T.Adj G.Adj × HomSp G.Adj K.Adj, HomSp T.Adj K.Adj),
          (∀ x y v u, (m (x, y)).pt v u = ∑ w, x.pt v w * y.pt w u) ∧ c.Homotopic m :=
  ⟨Nerve.orderComplexProdHomeomorph _ _, fun _ => rfl, HomSp.compRealization _ _ _,
    HomSp.compRealization_apply, HomSp.comp, HomSp.pt_comp,
    HomSp.compRealization_homotopic_comp⟩

end Composition

end CombinatorialAlgebraicTopology
