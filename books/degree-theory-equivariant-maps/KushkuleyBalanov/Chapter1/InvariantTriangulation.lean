module

public import KushkuleyBalanov.Chapter1.RegularCut
public import TopComb.EquivariantTriangulation.CWStructure

/-!
# Chapter 1. Invariant triangulations of the free part

Lemma 1.18 (p. 27) of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*: for a smooth action of a finite group on a closed smooth manifold that is free
off a closed invariant set `K`, the complement of an arbitrarily small open invariant neighbourhood
of `K` is a compact smooth manifold with boundary with a finite invariant triangulation.

The manifold with boundary is a regular sublevel (`lemma_1_18_regular_cut`). The
triangulation is the restriction of an equivariant triangulation of the whole manifold in which the
regular sublevel is a subcomplex
(`TopComb.EquivariantTriangulation.exists_equivariant_triangulation`).

* `lemma_1_18_triangulation`: the invariant triangulation, in every dimension of the manifold.
* `lemma_1_18`: the statement of the book, for manifolds of positive dimension.
* `exists_invariant_triangulation`: the closed manifold itself has a finite invariant triangulation.
* `nonempty_gCWComplex`: the closed manifold is a `G`-CW complex.
-/

@[expose] public section

open Module Set TauCeti TopComb.EquivariantTriangulation
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {E M G : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (τ : G →* Equiv.Perm M)

/-- A finite invariant triangulation of an invariant subset `N` of `M`: a finite simplicial complex
in the space of maps from `G` to `ℝᵐ`, whose set of faces is invariant under the translations by the
elements of `G`, and an equivariant homeomorphism from its space to `N`. If a vertex and its image
under an element of `G` belong to one face, they are equal. -/
def HasFiniteInvariantTriangulation (N : Set M) : Prop :=
  ∃ (m : ℕ) (C : Geometry.SimplicialComplex ℝ (G → Fin m → ℝ)) (T : C.space ≃ₜ N)
    (hC : ∀ g : G, ∀ x ∈ C.space, shift g x ∈ C.space), C.faces.Finite ∧
    (∀ g : G, ∀ s ∈ C.faces, ∃ t ∈ C.faces, (t : Set (G → Fin m → ℝ)) = shift g '' s) ∧
    (∀ g : G, ∀ s ∈ C.faces, ∀ v ∈ s, shift g v ∈ s → shift g v = v) ∧
    ∀ (g : G) (x : C.space), (T ⟨shift g x, hC g x x.2⟩ : M) = τ g (T x)

variable {τ} in
omit [ChartedSpace E M] in
/-- If the action on `N` is free, a simplex of an invariant triangulation is disjoint from its
translates by the elements of `G` other than the unit. -/
theorem HasFiniteInvariantTriangulation.disjoint_of_free {N : Set M}
    (h : HasFiniteInvariantTriangulation τ N) (hfree : ∀ x ∈ N, ∀ g, τ g x = x → g = 1) :
    ∃ (m : ℕ) (C : Geometry.SimplicialComplex ℝ (G → Fin m → ℝ)) (T : C.space ≃ₜ N)
      (hC : ∀ g : G, ∀ x ∈ C.space, shift g x ∈ C.space), C.faces.Finite ∧
      (∀ g : G, ∀ s ∈ C.faces, ∃ t ∈ C.faces, (t : Set (G → Fin m → ℝ)) = shift g '' s) ∧
      (∀ g : G, g ≠ 1 → ∀ s ∈ C.faces,
        Disjoint (convexHull ℝ (s : Set (G → Fin m → ℝ))) (shift g '' convexHull ℝ s)) ∧
      ∀ (g : G) (x : C.space), (T ⟨shift g x, hC g x x.2⟩ : M) = τ g (T x) := by
  classical
  obtain ⟨m, C, T, hC, hf, hs, hr, hT⟩ := h
  refine ⟨m, C, T, hC, hf, hs, fun g hg s hsC => ?_, hT⟩
  obtain ⟨t, ht, hts⟩ := hs g s hsC
  have h1 : shift g '' convexHull ℝ (s : Set (G → Fin m → ℝ)) = convexHull ℝ (t : Set _) := by
    rw [hts]
    exact LinearMap.image_convexHull (shiftRepresentation G (Fin m → ℝ) g) (s : Set _)
  have hst : (s : Set (G → Fin m → ℝ)) ∩ t = ∅ := by
    refine eq_empty_of_forall_notMem fun w ⟨hws, hwt⟩ => hg ?_
    rw [hts] at hwt
    obtain ⟨v, hv, rfl⟩ := hwt
    have hv' : v ∈ C.space := C.convexHull_subset_space hsC (subset_convexHull ℝ _ hv)
    have h2 := hT g ⟨v, hv'⟩
    refine hfree (T ⟨v, hv'⟩) (T ⟨v, hv'⟩).2 g (h2.symm.trans ?_)
    exact congrArg (fun y => (T y : M)) (Subtype.ext (hr g s hsC v hv hws))
  rw [h1, disjoint_iff_inter_eq_empty, ← subset_empty_iff]
  refine (C.inter_subset_convexHull hsC ht).trans ?_
  rw [hst, convexHull_empty]

variable [Finite G] [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))

include hτ in
/-- A regular sublevel of a smooth invariant function has a finite invariant triangulation. -/
theorem hasFiniteInvariantTriangulation_sublevel {f : M → ℝ} {a : ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hr : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (he : ∀ g x, f (τ g x) = f x) :
    HasFiniteInvariantTriangulation τ {x | f x ≤ a} := by
  have := Fintype.ofFinite G
  let : MulAction G M := MulAction.compHom M τ
  exact exists_equivariant_triangulation_sublevel (G := G) hτ hf he
    fun z hz => isRegularPoint_iff.1 (hr.isRegularPoint hz)

include hτ in
/-- **Closed manifolds.** A closed smooth manifold with a smooth action of a finite group has a
finite invariant triangulation. -/
theorem exists_invariant_triangulation : HasFiniteInvariantTriangulation τ (univ : Set M) := by
  have h := hasFiniteInvariantTriangulation_sublevel τ hτ (f := fun _ => 0) (a := 1)
    contMDiff_const (isRegularValue_of_notMem_range (by simp)) fun _ _ => rfl
  have hu : {x : M | (fun _ => (0 : ℝ)) x ≤ 1} = univ := eq_univ_of_forall fun _ => zero_le_one
  rwa [hu] at h

include hτ in
/-- **Closed manifolds as `G`-CW complexes.** A closed smooth manifold with a smooth action of a
finite group is a `G`-CW complex. -/
theorem nonempty_gCWComplex [TopologicalSpace G] [DiscreteTopology G] :
    letI := MulAction.compHom M τ
    Nonempty (TopComb.GCWComplex G (univ : Set M)) := by
  let : MulAction G M := MulAction.compHom M τ
  exact nonempty_gCWComplex_of_smooth hτ

variable {K W : Set M} (hc : IsClosed K) (hK : ∀ g x, x ∈ K → τ g x ∈ K)
  (ho : IsOpen W) (hKW : K ⊆ W)

include hτ hc hK ho hKW in
/-- **Lemma 1.18, triangulation** (p. 27). Every neighbourhood of `K` contains an open invariant
neighbourhood `U` of `K` such that the complement of `U` is compact and has a finite invariant
triangulation. -/
theorem lemma_1_18_triangulation :
    ∃ U : Set M, IsOpen U ∧ (∀ g x, x ∈ U → τ g x ∈ U) ∧ K ⊆ U ∧ closure U ⊆ W ∧
      IsCompact Uᶜ ∧ HasFiniteInvariantTriangulation τ Uᶜ := by
  obtain ⟨f, a, hf, hr, he, hlt, hgt⟩ := exists_invariant_regular_cut τ hτ hc hK ho hKW
  have hU : {x | a < f x}ᶜ = {x | f x ≤ a} := by ext x; simp
  have hop : IsOpen {x | a < f x} := isOpen_lt continuous_const hf.continuous
  refine ⟨{x | a < f x}, hop, fun g x hx => by rwa [mem_ofPred_eq, he], hlt, fun x hx => ?_,
    hop.isClosed_compl.isCompact, ?_⟩
  · by_contra h
    have h1 : a ≤ f x := closure_minimal (fun x h => le_of_lt (show a < f x from h))
      (isClosed_le continuous_const hf.continuous) hx
    exact (hgt x h).not_ge h1
  · rw [hU]
    exact hasFiniteInvariantTriangulation_sublevel τ hτ hf hr he

include hτ hc hK ho hKW in
/-- **Lemma 1.18** (p. 27). Let a finite group `G` act smoothly on a closed smooth manifold `M`,
freely off the closed invariant set `K`. Every neighbourhood of `K` contains an open invariant
neighbourhood `U` of `K` such that the complement of `U` is a compact smooth manifold with boundary,
smoothly included in `M`, on which `G` acts freely, and which has a finite invariant triangulation.
-/
theorem lemma_1_18 {n : ℕ} (hn : finrank ℝ E = n + 1)
    (hfree : ∀ x ∉ K, ∀ g, τ g x = x → g = 1) :
    ∃ U : Set M, IsOpen U ∧ (∀ g x, x ∈ U → τ g x ∈ U) ∧ K ⊆ U ∧ closure U ⊆ W ∧
      IsCompact Uᶜ ∧ (∀ x ∈ Uᶜ, ∀ g, τ g x = x → g = 1) ∧
      (∃ _ : ChartedSpace (EuclideanHalfSpace (n + 1)) ↥Uᶜ,
        IsManifold (𝓡∂ (n + 1)) ∞ ↥Uᶜ ∧
        ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ (Subtype.val : ↥Uᶜ → M)) ∧
      HasFiniteInvariantTriangulation τ Uᶜ := by
  obtain ⟨f, a, hf, hr, he, hop, hKU, hcl, hco, hfr, hcs, hm, hi, -⟩ :=
    lemma_1_18_regular_cut τ hτ hc hK ho hKW hn hfree
  have hU : {x | f x ≤ a} = {x | a < f x}ᶜ := by ext x; simp
  have ht := hasFiniteInvariantTriangulation_sublevel τ hτ hf hr he
  have hch : ∃ _ : ChartedSpace (EuclideanHalfSpace (n + 1)) {x | f x ≤ a},
      IsManifold (𝓡∂ (n + 1)) ∞ {x | f x ≤ a} ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ (Subtype.val : {x | f x ≤ a} → M) := ⟨hcs, hm, hi⟩
  rw [hU] at hco ht hch
  exact ⟨{x | a < f x}, hop, fun g x hx => by rwa [mem_ofPred_eq, he], hKU, hcl, hco,
    fun x hx => hfr x (not_lt.1 hx), hch, ht⟩

end KushkuleyBalanov
