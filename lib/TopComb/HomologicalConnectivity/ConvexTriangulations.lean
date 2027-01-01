module

public import TopComb.HomologicalConnectivity.CechCohomology
public import TopComb.Homotopy.Cube
public import TopComb.LocalHomology.Balls
public import TopComb.Polytopes.FaceLattice
public import TopComb.SimplicialPolytopes.VertexTriangulation

/-!
# Links in triangulations of compact convex sets

Let `T` be a finite geometric simplicial complex whose space is a nonempty convex set of dimension
`k`.

* `TopComb.nonempty_homeomorph_closedBall_of_convex`: a nonempty compact convex set of dimension `k`
  is homeomorphic to the closed unit ball of `ℝᵏ`;
* `TopComb.isAcyclicBelow_link_of_convex_space`: **the links in `T`**: for every face `σ` of `T`,
  including the empty face, the reduced homology of the link of `σ` vanishes in the degrees below
  `k - |σ|`, with coefficients in any commutative ring.

For any finite geometric simplicial complex `T`:

* `TopComb.isIso_pointCohomologyMap_of_space`: if the reduced simplicial homology of `T` vanishes in
  the degrees below `N`, then the space of `T` has the Čech cohomology of a point in these degrees.

## References

* J. Munkres, *Topological results in combinatorics*, Michigan Math. J. 31 (1984), 113–128.
-/

@[expose] public section

open CategoryTheory Set Metric Module TauCeti PreAbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex

namespace TopComb

/-- **Compact convex sets are balls**: a nonempty compact convex set of dimension `k` is
homeomorphic to the closed unit ball of `ℝᵏ`. -/
theorem nonempty_homeomorph_closedBall_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : Convex ℝ S) (hSc : IsCompact S)
    (hne : S.Nonempty) {k : ℕ} (hk : finrank ℝ (vectorSpan ℝ S) = k) :
    Nonempty (S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  subst hk
  obtain ⟨c, hc⟩ := hne
  let L : EuclideanSpace ℝ (Fin (finrank ℝ (vectorSpan ℝ S))) ≃ₗ[ℝ] vectorSpan ℝ S :=
    LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin
  let ψ : EuclideanSpace ℝ (Fin (finrank ℝ (vectorSpan ℝ S))) →ᵃ[ℝ] E :=
    ((vectorSpan ℝ S).subtype ∘ₗ L.toLinearMap).toAffineMap + AffineMap.const ℝ _ c
  have hψv : ∀ y, ψ y = (L y : E) + c := fun y => rfl
  have hψ : Function.Injective ψ := fun a b h => by
    rw [hψv, hψv, add_left_inj] at h
    exact L.injective (Subtype.ext h)
  have hrange : S ⊆ range ψ := fun x hx => by
    refine ⟨L.symm ⟨x - c, vsub_mem_vectorSpan ℝ hx hc⟩, ?_⟩
    rw [hψv, L.apply_symm_apply, sub_add_cancel]
  have hψc : Continuous ψ := ψ.continuous_of_finiteDimensional
  have hemb : Topology.IsClosedEmbedding ψ := by
    have h1 := (LinearMap.isClosedEmbedding_of_injective (f := (vectorSpan ℝ S).subtype ∘ₗ
      L.toLinearMap) (LinearMap.ker_eq_bot.2 fun a b h => L.injective (Subtype.ext h)))
    exact (Homeomorph.addRight c).isClosedEmbedding.comp h1
  have hconv : Convex ℝ (ψ ⁻¹' S) := hS.affine_preimage ψ
  have hcomp : IsCompact (ψ ⁻¹' S) := hemb.isCompact_preimage hSc
  have hne' : (ψ ⁻¹' S).Nonempty := ⟨0, by
    rw [mem_preimage, hψv, map_zero, ZeroMemClass.coe_zero, zero_add]; exact hc⟩
  have hint : (interior (ψ ⁻¹' S)).Nonempty := by
    rw [hconv.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne']
    refine Submodule.eq_top_of_finrank_eq ?_
    have := Polytopes.affineDim_preimage hψ hrange
    rw [Convex.affineDim, Convex.affineDim] at this
    rw [this, finrank_euclideanSpace_fin]
  obtain ⟨h, -⟩ := exists_homeomorph_closedBall_of_convex hconv hcomp hint
  have : CompactSpace (ψ ⁻¹' S) := isCompact_iff_compactSpace.1 hcomp
  let g : (ψ ⁻¹' S) → S := fun x => ⟨ψ x, x.2⟩
  have hg : Function.Bijective g := ⟨fun x y h => Subtype.ext (hψ (congrArg Subtype.val h)),
    fun ⟨y, hy⟩ => by
      obtain ⟨x, rfl⟩ := hrange hy
      exact ⟨⟨x, hy⟩, rfl⟩⟩
  have e : (ψ ⁻¹' S) ≃ₜ S := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
    ((hψc.comp continuous_subtype_val).subtype_mk _)
  exact ⟨e.symm.trans h⟩

/-- **Links in triangulations of convex sets.** Let `T` be a finite geometric simplicial complex
whose space is a nonempty convex set of dimension `k`. For every face `σ` of `T`, including the
empty face, the reduced homology of the link of `σ` vanishes in the degrees below `k - |σ|`. -/
theorem isAcyclicBelow_link_of_convex_space {R : Type*} [CommRing R] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    {T : Geometry.SimplicialComplex ℝ E} (hT : T.faces.Finite) (hconv : Convex ℝ T.space)
    (hne : T.space.Nonempty) {k : ℕ} (hk : finrank ℝ (vectorSpan ℝ T.space) = k) {σ : Finset E}
    (hσ : σ ∈ augFaces T.toPreAbstractSimplicialComplex) :
    IsAcyclicBelow R (link T.toPreAbstractSimplicialComplex σ) (k + 1 - σ.card) := by
  set K := T.toPreAbstractSimplicialComplex with hK
  have hcomp : IsCompact T.space := (Polytope.Triangulation.isPolytope_space hT hconv).isCompact
  obtain ⟨e⟩ := SimplicialPolytopes.nonempty_poly_homeomorph_space T hT
  obtain ⟨b⟩ := nonempty_homeomorph_closedBall_of_convex hconv hcomp hne hk
  have hKne : K ≠ ⊥ := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨s, hs, -⟩ := T.mem_space_iff.1 hx
    intro h
    exact notMem_bot (h ▸ (show s ∈ K from hs))
  let f : {a : E // ({a} : Finset E) ∈ K} ↪ E := Function.Embedding.subtype _
  have hfin : Finite {a : E // ({a} : Finset E) ∈ K} :=
    (hT.preimage Finset.singleton_injective.injOn).to_subtype
  have h1 : IsCohenMacaulay R K := by
    rw [← PreCx.toCx_map K]
    refine (isCohenMacaulay_map_iff f.injective).2
      (LocalHomology.isCohenMacaulay_of_homeomorph_closedBall (d := k) ?_)
    exact (Nerve.relabelHomeomorph _ f).trans
      ((Nerve.congrHomeomorph (PreCx.toCx_map K)).trans (e.trans b))
  exact (isCohenMacaulay_iff_of_isPure (Polytope.Triangulation.isPure hT hconv hk) hKne).1 h1 σ hσ

/-- **Čech cohomology of the space of a geometric complex.** Let `T` be a finite geometric
simplicial complex whose reduced homology with coefficients in a field `k` vanishes in the degrees
below `N`, including the degree `-1`. Then every space homeomorphic to the space of `T` has the Čech
cohomology of a point in the degrees below `N`. -/
theorem isIso_pointCohomologyMap_of_space {k : Type} [Field k] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : Geometry.SimplicialComplex ℝ E}
    (hT : T.faces.Finite) {N : ℕ} (h : IsAcyclicBelow k T.toPreAbstractSimplicialComplex (N + 1))
    {X : Type} [TopologicalSpace X] (e : T.space ≃ₜ X) {n : ℕ} (hn : n < N) :
    IsIso (Cech.pointCohomologyMap X (Smith.fieldCoeff.{0, 0} k) n) := by
  classical
  obtain ⟨e₀⟩ := SimplicialPolytopes.nonempty_poly_homeomorph_space T hT
  set K := T.toPreAbstractSimplicialComplex with hK
  let f : {a : E // ({a} : Finset E) ∈ K} ↪ E := Function.Embedding.subtype _
  have hfin : Finite {a : E // ({a} : Finset E) ∈ K} :=
    (hT.preimage Finset.singleton_injective.injOn).to_subtype
  obtain ⟨m, g, hg, ⟨e₁⟩⟩ :=
    LocalHomology.exists_relabel (PreCx.toCx K).toPreAbstractSimplicialComplex
  have h1 : IsAcyclicBelow k ((PreCx.toCx K).toPreAbstractSimplicialComplex.map g) (N + 1) := by
    rw [isAcyclicBelow_map_iff hg, ← isAcyclicBelow_map_iff f.injective, PreCx.toCx_map K]
    exact h
  exact isIso_pointCohomologyMap_of_homeomorph h1 (e₁.symm.trans
    ((Nerve.relabelHomeomorph _ f).trans
      ((Nerve.congrHomeomorph (PreCx.toCx_map K)).trans (e₀.trans e)))) hn

end TopComb
