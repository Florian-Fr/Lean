module

public import TopComb.ComplexClasses.PLRealizations
public import TopComb.ConstructibleComplexes.Pseudomanifolds
public import TopComb.LocalHomology.GorensteinStar
public import TopComb.ManifoldFaceNumbers.Manifolds
public import TopComb.StellarMoves.SphereLinks

/-!
# Section 11: recognition of balls and spheres, and links in triangulated spheres

A. Björner, *Topological methods*, items 11.3 and 11.4, p. 1855.

`IsCombinatorialSphere K d` and `IsCombinatorialBall K d` say that the abstract complex `K` is
related to the boundary of a simplex, or to a simplex, by stellar subdivisions and their inverses.
`IsPLSphere d X` and `IsPLBallE d X` say that the subset `X` of a Euclidean space is piecewise
linearly homeomorphic to the boundary of a cube, or to a cube. By 11.3 the two notions agree.
-/

@[expose] public section

open Finset Geometry PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex TopComb
  TopComb.ComplexClasses

namespace TopologicalMethods

/-! ### PL spheres and balls -/

section Geometric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : SimplicialComplex ℝ E} {T : SimplicialComplex ℝ F} {d : ℕ}

/-- **11.3** (p. 1855): the property of being a PL sphere or a PL ball depends only on the abstract
complex. If the abstract complexes of the finite geometric complexes `S` and `T` are isomorphic, the
space of `S` is a PL sphere (PL ball) if and only if the space of `T` is. -/
theorem item_11_3 (hS : S.faces.Finite) (hT : T.faces.Finite) (e : S.vertices ≃ T.vertices)
    (h : ∀ σ, σ ∈ vertexComplex S ↔ σ.map e.toEmbedding ∈ vertexComplex T) :
    (IsPLSphere d S.space ↔ IsPLSphere d T.space) ∧ (IsPLBallE d S.space ↔ IsPLBallE d T.space) :=
  ⟨isPLSphere_space_congr hS hT e h, isPLBall_space_congr hS hT e h⟩

/-- **11.3** (p. 1855), the combinatorial property: the space of a finite geometric complex is a PL
sphere (PL ball) if and only if its abstract complex is a combinatorial sphere (combinatorial
ball). -/
theorem item_11_3_combinatorial [DecidableEq S.vertices] (hS : S.faces.Finite) :
    (IsPLSphere d S.space ↔ IsCombinatorialSphere (vertexComplex S) d) ∧
      (IsPLBallE d S.space ↔ IsCombinatorialBall (vertexComplex S) d) :=
  ⟨isPLSphere_space_iff hS, isPLBall_space_iff hS⟩

end Geometric

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Theorem 11.4** (i) (p. 1855). Let `K` be a constructible complex of dimension `d`. If every
`(d - 1)`-face is contained in exactly two `d`-faces, then `K` is a PL sphere. For `d = 0` the empty
face is the only `(d - 1)`-face. -/
theorem theorem_11_4_i (hK : IsConstructible K (d + 1))
    (h : ∀ ρ ∈ augFaces K, ρ.card = d → {τ | τ ∈ K ∧ ρ ⊆ τ ∧ τ.card = d + 1}.encard = 2) :
    IsCombinatorialSphere K d := by
  simp only [← incidentFacets_def] at h
  exact hK.isCombinatorialSphere h

/-- **Theorem 11.4** (ii) (p. 1855). Let `K` be a constructible complex of dimension `d`. If every
`(d - 1)`-face is contained in one or two `d`-faces, and containment in only one `d`-face occurs,
then `K` is a PL ball. For `d = 0` the empty face is the only `(d - 1)`-face. -/
theorem theorem_11_4_ii (hK : IsConstructible K (d + 1))
    (h : ∀ ρ ∈ augFaces K, ρ.card = d → {τ | τ ∈ K ∧ ρ ⊆ τ ∧ τ.card = d + 1}.encard = 1 ∨
      {τ | τ ∈ K ∧ ρ ⊆ τ ∧ τ.card = d + 1}.encard = 2)
    (h' : ∃ ρ ∈ augFaces K, ρ.card = d ∧ {τ | τ ∈ K ∧ ρ ⊆ τ ∧ τ.card = d + 1}.encard = 1) :
    IsCombinatorialBall K d := by
  simp only [← incidentFacets_def] at h h'
  refine hK.isCombinatorialBall (fun ρ hρ => ?_) (h'.imp fun ρ h => h.2)
  rcases (K.incidentFacets d ρ).eq_empty_or_nonempty with he | ⟨τ, hτ⟩
  · rw [he, Set.encard_empty]
    exact zero_le
  · obtain ⟨hτ, hsub, -⟩ := mem_incidentFacets_iff.1 hτ
    rcases h ρ (augFaces_down τ (.inr hτ) ρ hsub) hρ with h | h
    · exact h.le.trans one_le_two
    · exact h.le

/-- **Theorem 11.4** (p. 1855), the realization: under the conditions of (i) or of (ii) the standard
realization of `K` in `ℝ^ι` is a PL sphere or a PL ball of dimension `d`. -/
theorem theorem_11_4_realization [Fintype ι] :
    (IsCombinatorialSphere K d ↔ IsPLSphere d (realizedCoords K)) ∧
      (IsCombinatorialBall K d ↔ IsPLBallE d (realizedCoords K)) :=
  ⟨StellarMoves.isCombinatorialSphere_iff_isPLSphere, StellarMoves.isCombinatorialBall_iff_isPLBall⟩

/-! ### Links in triangulated spheres and manifolds -/

/-- **After Theorem 11.4** (p. 1855): the links in a triangulation `K` of the `d`-sphere have the
homology of spheres. Let `σ` be a face of dimension `k`. Over every field the reduced homology of
the link of `σ` vanishes below the degree `d - 1 - k`, and in this degree, which is the dimension of
the link, the space of the cycles has dimension one. -/
theorem section_11_link_sphere_homology [Finite ι] {k : Type*} [Field k]
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {σ : Finset ι}
    (hσ : σ ∈ K) : IsAcyclicBelow k (link K σ) (d + 1 - σ.card) ∧
      (∀ τ ∈ link K σ, τ.card ≤ d + 1 - σ.card) ∧ ∀ _ : LinearOrder ι,
        Module.finrank k (cyclesOfCard k (augFaces (link K σ)) (d + 1 - σ.card)) = 1 :=
  have h := LocalHomology.isGorensteinStar_of_homeomorph_sphere (k := k) e
  ⟨(h.2 σ (.inr hσ)).1, fun _ hτ => card_add_card_le_of_mem_link h.1 hτ, (h.2 σ (.inr hσ)).2⟩

/-- **After Theorem 11.4** (p. 1855), manifolds: the links of the nonempty faces in a triangulation
`K` of a closed manifold `M` of dimension `d` have the homology of spheres. The conclusion is that
of `section_11_link_sphere_homology`. -/
theorem section_11_link_manifold_homology {ι : Type} [Finite ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {k : Type*} [Field k] {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (e : Nerve.Poly K ≃ₜ M) {σ : Finset ι}
    (hσ : σ ∈ K) : IsAcyclicBelow k (link K σ) (d + 1 - σ.card) ∧
      (∀ τ ∈ link K σ, τ.card ≤ d + 1 - σ.card) ∧ ∀ _ : LinearOrder ι,
        Module.finrank k (cyclesOfCard k (augFaces (link K σ)) (d + 1 - σ.card)) = 1 := by
  have key : ∀ _ : LinearOrder ι, IsAcyclicBelow k (link K σ) (d + 1 - σ.card) ∧
      (∀ τ ∈ link K σ, τ.card ≤ d + 1 - σ.card) ∧
        Module.finrank k (cyclesOfCard k (augFaces (link K σ)) (d + 1 - σ.card)) = 1 := by
    intro o
    have hdec : ‹DecidableEq ι› = o.toDecidableEq := Subsingleton.elim _ _
    subst hdec
    have h := ManifoldFaceNumbers.isHomologyManifold_of_chartedSpace_ringHom (d := d) k e
    have hle : ∀ τ ∈ link K σ, τ.card ≤ d + 1 - σ.card :=
      fun _ hτ => card_add_card_le_of_mem_link h.1 hτ
    refine ⟨(h.2 σ hσ).1, hle, ?_⟩
    have h₁ := finrank_cyclesOfCard_eq_eulerChar (link_faces_finite σ) hle (h.2 σ hσ).1
    rw [(h.2 σ hσ).2, ← mul_pow] at h₁
    norm_num at h₁
    exact_mod_cast h₁
  obtain ⟨o⟩ := exists_linearOrder ι
  exact ⟨(key o).1, (key o).2.1, fun o => (key o).2.2⟩

/-- **After Theorem 11.4** (p. 1855): if `K` is a PL sphere of dimension `d`, the link of a face `σ`
of dimension `k < d` is a PL sphere of dimension `d - 1 - k`. The number `σ.card` is `k + 1`. -/
theorem section_11_link_PLSphere (h : IsCombinatorialSphere K d) {σ : Finset ι} (hσ : σ ∈ K)
    (hd : σ.card ≤ d) : IsCombinatorialSphere (link K σ) (d - σ.card) :=
  h.isCombinatorialSphere_link hσ hd

end TopologicalMethods
