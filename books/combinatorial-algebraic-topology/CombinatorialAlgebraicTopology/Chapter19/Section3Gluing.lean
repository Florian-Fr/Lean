module

public import CombinatorialAlgebraicTopology.Chapter19.Section3Bound
public import TopComb.Hom.DisjointUnionTests
public import TopComb.Hom.GraphUnion

/-!
# Chapter 19, Section 3: homology tests for glued graphs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 19.3.4, Proposition 19.19, pp. 345–346.

The graph `G` arises from `G₁` and `G₂` by identifying the vertices `f 0, …, f (t - 1)` of `G₁` with
the vertices `g 0, …, g (t - 1)` of `G₂` (`HomComplex.glueGraph`).
-/

@[expose] public section

open TopComb TopComb.HomComplex SimpleGraph

namespace CombinatorialAlgebraicTopology

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁}
  {G₂ : SimpleGraph V₂} {t : ℕ} {f : Fin t ↪ V₁} {g : Fin t ↪ V₂}

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₂] in
private theorem isFarUnion (hdist : ∀ i j, i < j →
    3 ≤ (glueGraph G₁ G₂ f g).dist (Sum.inl (f i)) (Sum.inl (f j))) :
    IsFarUnion G₁ G₂ (glueGraph G₁ G₂ f g) Function.Embedding.inl (glueInr f g) :=
  isFarUnion_glueGraph fun i j hij => hij.lt_or_gt.elim (hdist i j) fun h =>
    dist_comm (G := glueGraph G₁ G₂ f g) ▸ hdist j i h

/-- **Proposition 19.19, first part** (p. 345). Let `G₁` and `G₂` be finite graphs, let `G₂` have
no triangles, and let `G` arise by identifying `t` different vertices of `G₁` with `t` different
vertices of `G₂`, such that any two of the identified vertices have distance at least `3` in `G`.
Then the homology test with `K₃` gives the same bound for `G` and for `G₁`. -/
theorem proposition_19_19_triangle (h₂ : G₂.CliqueFree 3) (hdist : ∀ i j, i < j →
    3 ≤ (glueGraph G₁ G₂ f g).dist (Sum.inl (f i)) (Sum.inl (f j))) :
    homologyTestBound (⊤ : SimpleGraph (Fin 3)) (glueGraph G₁ G₂ f g) =
      homologyTestBound (⊤ : SimpleGraph (Fin 3)) G₁ :=
  (isFarUnion hdist).homologyTestBound_triangle h₂

/-- **Proof of Proposition 19.19** (p. 345): `Hom(K₃, G) = Hom(K₃, G₁)`. -/
theorem proposition_19_19_hom_triangle (h₂ : G₂.CliqueFree 3) (hdist : ∀ i j, i < j →
    3 ≤ (glueGraph G₁ G₂ f g).dist (Sum.inl (f i)) (Sum.inl (f j))) :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 3)).Adj (glueGraph G₁ G₂ f g).Adj ≃ₜ
      HomSp (⊤ : SimpleGraph (Fin 3)).Adj G₁.Adj) :=
  ⟨((isFarUnion hdist).homeomorphTriangle h₂).symm⟩

private theorem not_colorable_two {V : Type} {G : SimpleGraph V} (h : 3 ≤ G.chromaticNumber) :
    ¬ G.Colorable 2 := fun hc => absurd (h.trans hc.chromaticNumber_le) (by decide)

/-- **Proposition 19.19, second part** (p. 345). Let `G₁` and `G₂` be finite connected graphs with
`χ(G₁), χ(G₂) ≥ 3`, and let `G` arise by identifying `t ≥ 1` different vertices of `G₁` with `t`
different vertices of `G₂`, such that any two of the identified vertices have distance at least `3`
in `G`. Then the homology test with `K₂` gives the bound `3` for `G`. -/
theorem proposition_19_19_edge (ht : 1 ≤ t) (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (hχ₁ : 3 ≤ G₁.chromaticNumber) (hχ₂ : 3 ≤ G₂.chromaticNumber) (hdist : ∀ i j, i < j →
      3 ≤ (glueGraph G₁ G₂ f g).dist (Sum.inl (f i)) (Sum.inl (f j))) :
    homologyTestBound (⊤ : SimpleGraph (Fin 2)) (glueGraph G₁ G₂ f g) = 3 := by
  refine (isFarUnion hdist).homologyTestBound_edge hG₁ hG₂ (not_colorable_two hχ₁)
    (not_colorable_two hχ₂) ?_
  rw [range_inl_inter_range_glueInr]
  exact ⟨_, ⟨0, ht⟩, rfl⟩

/-- **Proposition 19.19** (p. 345), both parts. -/
theorem proposition_19_19 (ht : 1 ≤ t) (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (hχ₁ : 3 ≤ G₁.chromaticNumber) (hχ₂ : 3 ≤ G₂.chromaticNumber) (h₂ : G₂.CliqueFree 3)
    (hdist : ∀ i j, i < j →
      3 ≤ (glueGraph G₁ G₂ f g).dist (Sum.inl (f i)) (Sum.inl (f j))) :
    homologyTestBound (⊤ : SimpleGraph (Fin 3)) (glueGraph G₁ G₂ f g) =
        homologyTestBound (⊤ : SimpleGraph (Fin 3)) G₁ ∧
      homologyTestBound (⊤ : SimpleGraph (Fin 2)) (glueGraph G₁ G₂ f g) = 3 :=
  ⟨proposition_19_19_triangle h₂ hdist, proposition_19_19_edge ht hG₁ hG₂ hχ₁ hχ₂ hdist⟩

/-- **Proof of Proposition 19.19** (pp. 345–346): the group `H̃₀(Hom(K₂, G); ℤ₂)` vanishes and
`H̃₁(Hom(K₂, G); ℤ₂) ≠ 0`. -/
theorem proposition_19_19_homology (ht : 1 ≤ t) (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (hχ₁ : 3 ≤ G₁.chromaticNumber) (hχ₂ : 3 ≤ G₂.chromaticNumber) (hdist : ∀ i j, i < j →
      3 ≤ (glueGraph G₁ G₂ f g).dist (Sum.inl (f i)) (Sum.inl (f j))) :
    PathConnectedSpace (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (glueGraph G₁ G₂ f g).Adj) ∧
      ¬ CategoryTheory.Limits.IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R 1).obj
        (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (glueGraph G₁ G₂ f g).Adj))) := by
  have h := isFarUnion hdist
  have hne : (Set.range (Function.Embedding.inl : V₁ ↪ V₁ ⊕ {w : V₂ // w ∉ Set.range g}) ∩
      Set.range (glueInr f g)).Nonempty := by
    rw [range_inl_inter_range_glueInr]
    exact ⟨_, ⟨0, ht⟩, rfl⟩
  exact ⟨HomSp.pathConnectedSpace_edge (h.connected hG₁ hG₂ hne)
      (h.not_colorable_two (not_colorable_two hχ₁)),
    h.not_isZero_reducedHomology_one hG₁ hG₂ (not_colorable_two hχ₁) (not_colorable_two hχ₂) hne
      Height.F⟩

omit [DecidableEq V₂] in
/-- **The case `t = 0`** of the construction before Proposition 19.19 (p. 345). If no vertices are
identified, `G` is the disjoint union of `G₁` and `G₂`, and the homology test with `K₂` gives the
bound `2`, for all graphs `G₁` and `G₂` with at least one edge. -/
theorem proposition_19_19_disjoint {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (h₁ : ∃ u v, H₁.Adj u v) (h₂ : ∃ u v, H₂.Adj u v) :
    homologyTestBound (⊤ : SimpleGraph (Fin 2)) (H₁ ⊕g H₂) = 2 := by
  obtain ⟨_, _, h₁⟩ := h₁
  obtain ⟨_, _, h₂⟩ := h₂
  refine (homologyTestBound_sum connected_top ⟨0, 1, by simp⟩ ⟨HomSp.ofAdj h₁⟩
    ⟨HomSp.ofAdj h₂⟩).trans ?_
  rw [chromaticNumber_top, Fintype.card_fin]
  rfl

end CombinatorialAlgebraicTopology
