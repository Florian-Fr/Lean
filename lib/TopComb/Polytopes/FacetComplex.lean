module

public import TopComb.Polytope.BoundaryComplex
public import TopComb.Polytopes.CombinatorialPolarity
public import TopComb.Polytopes.FaceFigures
public import TopComb.Polytopes.Facets

/-!
# The complex of the facets of a polytope

The vertices of `facetComplex Q` are the facets of the polytope `Q`, and the faces are the nonempty
sets of facets with a common point. This is the nerve of the facets. If `Q` is combinatorially polar
to a polytope `P` of positive dimension, then it is isomorphic to the boundary complex of `P`.
For a simple polytope `Q` it is the boundary complex of the dual simplicial polytope.

## Main results

* `TopComb.Polytopes.facetComplex`: the complex.
* `TopComb.Polytopes.exists_equiv_map_mem_facetComplex_iff`: the isomorphism with the boundary
  complex of a polar polytope.
* `TopComb.Polytopes.mem_facetComplex_iff_exists_vertex`: facets have a common point if and only if
  they have a common vertex.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Section 2.2.
-/

@[expose] public section

open Set Convex OrderDual

namespace TopComb.Polytopes

section Def

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- **The complex of the facets** of a polytope `Q`: the nonempty finite sets of facets with a
common point. -/
def facetComplex (Q : Set E) : PreAbstractSimplicialComplex {F // IsFacet Q F} where
  faces := {τ | τ.Nonempty ∧ ∃ x, ∀ F ∈ τ, x ∈ F.1}
  isRelLowerSet_faces := fun _ ⟨hne, x, hx⟩ =>
    ⟨hne, fun _ h h' => ⟨h', x, fun F hF => hx F (h hF)⟩⟩

theorem mem_facetComplex {Q : Set E} {τ : Finset {F // IsFacet Q F}} :
    τ ∈ facetComplex Q ↔ τ.Nonempty ∧ ∃ x, ∀ F ∈ τ, x ∈ F.1 := Iff.rfl

/-- Every facet is a vertex of the complex of the facets. -/
theorem singleton_mem_facetComplex {Q : Set E} (F : {F // IsFacet Q F}) :
    {F} ∈ facetComplex Q := by
  obtain ⟨x, hx⟩ := F.2.2.1
  exact ⟨Finset.singleton_nonempty F, x, fun G hG => (Finset.mem_singleton.mp hG) ▸ hx⟩

end Def

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P : Set E} {Q : Set E'}

omit [FiniteDimensional ℝ E'] in
/-- Facets have a common point if and only if they have a common vertex. -/
theorem mem_facetComplex_iff_exists_vertex (hQ : IsPolytope Q)
    {τ : Finset {F // IsFacet Q F}} :
    τ ∈ facetComplex Q ↔ τ.Nonempty ∧ ∃ v ∈ Q.extremePoints ℝ, ∀ F ∈ τ, v ∈ F.1 := by
  refine and_congr_right fun hne => ⟨fun ⟨x, hx⟩ => ?_, fun ⟨v, _, hv⟩ => ⟨v, hv⟩⟩
  have hface := isFace_sInter hQ (S := {F | ∃ h : IsFacet Q F, ⟨F, h⟩ ∈ τ}) fun F hF => hF.1.1
  obtain ⟨F, hF⟩ := hne
  obtain ⟨v, hv, hvG⟩ := Polytope.exists_vertex_of_isFace hQ hface
    ⟨x, F.2.1.subset (hx F hF), fun G ⟨hG, hG'⟩ => hx ⟨G, hG⟩ hG'⟩
  exact ⟨v, hv, fun G hG => hvG.2 G.1 ⟨G.2, hG⟩⟩

/-- **The complex of the facets is the boundary complex of the polar polytope.** Let `P` and `Q` be
combinatorially polar polytopes of positive dimension. There is a bijection of the vertices of `P`
with the facets of `Q` such that sets of vertices of `P` in a proper face correspond to sets of
facets of `Q` with a common point. -/
theorem exists_equiv_map_mem_facetComplex_iff (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hd : 1 ≤ affineDim Q) (h : IsCombinatoriallyPolar P Q) :
    ∃ g : P.extremePoints ℝ ≃ {F // IsFacet Q F}, ∀ T : Finset (P.extremePoints ℝ),
      T.map g.toEmbedding ∈ facetComplex Q ↔
        T.map (Function.Embedding.subtype _) ∈ Polytope.boundaryComplex P := by
  classical
  obtain ⟨e⟩ := h
  let g₀ : P.extremePoints ℝ → {F // IsFacet Q F} := fun v =>
    ⟨(ofDual (e (vertexFace hP v.2))).1, (isFacet_orderIso_dual_iff hP hQ hd e _).mpr
      ⟨v, v.2, rfl⟩⟩
  have hg₀ : Function.Bijective g₀ := by
    constructor
    · intro v w hvw
      have h₁ : ofDual (e (vertexFace hP v.2)) = ofDual (e (vertexFace hP w.2)) :=
        Subtype.ext (congrArg (fun F => F.1) hvw)
      have h₂ := congrArg Subtype.val (e.injective (ofDual.injective h₁))
      exact Subtype.ext (singleton_injective h₂)
    · intro F
      obtain ⟨G, hG⟩ := e.surjective (toDual ⟨F.1, F.2.1⟩)
      obtain ⟨v, hv, hGv⟩ := (isFacet_orderIso_dual_iff hP hQ hd e G).mp (by
        rw [hG]
        exact F.2)
      refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
      have : vertexFace hP hv = G := Subtype.ext hGv.symm
      change (ofDual (e (vertexFace hP hv))).1 = F.1
      rw [this, hG]
      rfl
  refine ⟨Equiv.ofBijective g₀ hg₀, fun T => ?_⟩
  rw [mem_facetComplex, Polytope.mem_boundaryComplex, Finset.map_nonempty, Finset.map_nonempty]
  refine and_congr_right fun hT => ?_
  constructor
  · rintro ⟨x, hx⟩
    have hx' : ∀ v ∈ T, x ∈ (g₀ v).1 := fun v hv => hx _ (Finset.mem_map_of_mem _ hv)
    have hface := isFace_sInter hQ (S := {F | ∃ v ∈ T, F = (g₀ v).1}) (by
      rintro _ ⟨v, _, rfl⟩
      exact (g₀ v).2.1)
    obtain ⟨G, hG⟩ := e.surjective (toDual ⟨_, hface⟩)
    obtain ⟨v₀, hv₀⟩ := hT
    refine ⟨?_, G.1, G.2, fun hGP => ?_, ?_⟩
    · intro y hy
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact v.2
    · have h₁ : G = ⊤ := Subtype.ext hGP
      rw [h₁, map_top] at hG
      have h₂ := congrArg (fun F => (ofDual F).1) hG
      have h₃ : x ∈ (∅ : Set E') := by
        change (∅ : Set E') = _ at h₂
        rw [h₂]
        exact ⟨(g₀ v₀).2.1.subset (hx' v₀ hv₀), by
          rintro _ ⟨v, hv, rfl⟩
          exact hx' v hv⟩
      exact h₃
    · intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      refine (vertexFace_le_iff hP v.2).mp (e.le_iff_le.mp ?_)
      rw [hG]
      exact fun z hz => hz.2 _ ⟨v, hv, rfl⟩
  · rintro ⟨-, G, hG, hGP, hTG⟩
    have hne : (ofDual (e ⟨G, hG⟩)).1.Nonempty := by
      rw [← FaceLattice.ne_bot_iff]
      intro h₀
      have h₁ : e ⟨G, hG⟩ = e ⊤ := by
        rw [map_top]
        exact ofDual.injective h₀
      exact hGP (congrArg Subtype.val (e.injective h₁))
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, fun F hF => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hF
    have h₁ : vertexFace hP v.2 ≤ ⟨G, hG⟩ :=
      (vertexFace_le_iff hP v.2).mpr (hTG (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hv)))
    exact e.monotone h₁ hx

end TopComb.Polytopes
