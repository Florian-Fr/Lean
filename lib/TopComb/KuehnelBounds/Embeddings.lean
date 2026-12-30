module

public import TopComb.DavisComplex.HomologyManifold
public import TopComb.EmbeddedComplexes.PLEmbedding
public import TopComb.KuehnelBounds.Subcomplexes
public import TopComb.ManifoldFaceNumbers.Examples

/-!
# Kühnel's bound for piecewise linear embeddings in manifolds

W. Kühnel conjectured that if the `m`-skeleton of the simplex with `r` vertices embeds in a closed
manifold `M` of dimension `2 m`, then `binom (r - m - 2) (m + 1) ≤ (2m+1 choose m+1) b_m(M)`. For
`m = 1` this is the inequality of P. J. Heawood. This module proves the inequality for piecewise
linear embeddings in closed piecewise linear manifolds, with the Betti number `b_m` over a field of
characteristic two. The manifold need not be connected, orientable, or highly connected.

## Main declarations

* `TopComb.KuehnelBounds.exists_isClosedManifold_of_isPLOn`: a finite complex with a piecewise
  linear embedding in a closed piecewise linear manifold `X` is isomorphic to a subcomplex of a
  triangulation of `X` (K. Adiprasito and Z. Patáková).
* `TopComb.KuehnelBounds.choose_le_middle_of_isPLOn`: **Kühnel's bound** for piecewise linear
  embeddings; `TopComb.KuehnelBounds.choose_le_middle_of_skeleton` for the `m`-skeleton of the
  simplex with vertices `0, …, n`, in the form `binom (n - m - 1) (m + 1) ≤ (2m+1 choose m+1) b_m`.
* `TopComb.KuehnelBounds.faceCount_le_middle_of_isPLOn`: the face numbers of a complex with a
  piecewise linear embedding in `X` satisfy `f_m ≤ (m + 2) f_{m-1} + (2m+1 choose m) b_m`.

A closed piecewise linear manifold is given as a compact polyhedron `X` with a triangulation that is
a closed combinatorial manifold (`TopComb.StellarMoves.IsClosedManifold`).

## The proof

By the theorem of Adiprasito and Patáková some triangulation of `X` contains the complex as a
subcomplex, without subdivision. The embedding is changed in this step. The inequality for
subcomplexes of triangulations is `TopComb.KuehnelBounds.choose_le_middle`. It was stated by
Adiprasito, and the proof in this library uses the Lefschetz property in characteristic two of
S. Papadakis and V. Petrotou.

## References

* W. Kühnel, *Manifolds in the skeletons of convex polytopes, tightness, and generalized Heawood
  inequalities*, in: Polytopes: Abstract, Convex and Computational, Kluwer, 1994, 241–247.
* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454, Remark
  4.9.
* K. Adiprasito, Z. Patáková, *A higher-dimensional version of Fáry's theorem*, arXiv:2404.12265.
* S. A. Papadakis, V. Petrotou, *The characteristic 2 anisotropicity of simplicial spheres*,
  arXiv:2012.09815.
-/

@[expose] public section

open PreAbstractSimplicialComplex Geometry Set Module TopComb.StellarMoves
  TopComb.EmbeddedComplexes TopComb.ManifoldFaceNumbers

namespace TopComb.KuehnelBounds

/-! ### Triangulations that contain a given complex -/

section Triangulation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : PreAbstractSimplicialComplex ι} {m : ℕ}

/-- Closed combinatorial manifolds of positive dimension are closed homology manifolds over every
field. -/
theorem isHomologyManifold_of_isClosedManifold {V : Type*} [Finite V] [DecidableEq V]
    (k : Type) [Field k] {K : PreAbstractSimplicialComplex V} (hK : IsClosedManifold K (m + 1)) :
    ManifoldFaceNumbers.IsHomologyManifold k K (m + 1) := by
  refine isHomologyManifold_of_link fun v hv => ?_
  refine DavisComplex.isGorensteinStar_of_isCombinatorialSphere ?_
  rcases isCombinatorialManifold_succ_iff.1 hK.isCombinatorialManifold hv with h | h
  · exact h
  · -- a ball as a link belongs to a vertex of the boundary
    have : ({v} : Finset V) ∈ PreAbstractSimplicialComplex.manifoldBoundary K := by
      refine PreAbstractSimplicialComplex.mem_manifoldBoundary_iff.2 ⟨hv, fun τ hτ hτv => ?_⟩
      rw [(Finset.subset_singleton_iff.1 hτv).resolve_left hτ.ne_empty]
      exact ⟨_, h⟩
    rw [hK.manifoldBoundary_eq_bot] at this
    exact this.elim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- **Complexes embedded in closed manifolds** (K. Adiprasito and Z. Patáková, arXiv:2404.12265,
Theorem 2). Let `X` be a compact polyhedron with a triangulation that is a closed combinatorial
`m`-manifold, and let `T` be a finite simplicial complex with a piecewise linear embedding
`f : |T| → X`. Then a complex isomorphic to `T` is a subcomplex of a triangulation `N` of `X` that
is a closed combinatorial `m`-manifold. No subdivision of `T` is needed. -/
theorem exists_isClosedManifold_of_isPLOn {K : SimplicialComplex ℝ E} {X : Set E}
    (hK : Triangulates K X) (hM : IsClosedManifold K.toPreAbstractSimplicialComplex m)
    {f : (ι → ℝ) → E} (hf : TauCeti.IsPLOn f (realizedCoords T))
    (hinj : InjOn f (realizedCoords T)) (hX : MapsTo f (realizedCoords T) X) :
    ∃ (c : ℕ) (φ : Fin c ↪ ι ⊕ ℕ) (N : PreAbstractSimplicialComplex (Fin c)),
      IsClosedManifold N m ∧ Nonempty (Nerve.Poly N ≃ₜ X) ∧ T.map Sum.inl ≤ N.map φ := by
  have hT : Triangulates (unitRealization T) (realizedCoords T) :=
    ⟨finite_faces_map (Set.toFinite _) _, space_unitRealization T⟩
  -- a triangulation of `X` in which the image is a subcomplex
  obtain ⟨K', hK', hL, -⟩ := IsCompactPolyhedron.exists_triangulation (X := X) ⟨K, hK⟩
    (ι := Unit) (M := Empty) (F := E) (Y := fun _ => f '' realizedCoords T)
    (fun _ => hT.isCompactPolyhedron.image hf) (fun _ => hX.image_subset) (f := Empty.elim)
    (fun i => i.elim)
  have hM' : IsClosedManifold K'.toPreAbstractSimplicialComplex m :=
    (isClosedManifold_iff_of_stellarEquivalentUpToRelabeling
      ((sameStellarType_iff hK.1 hK'.1).1
        (sameStellarType_of_plEquiv hK hK' (PLEquiv.refl X)))).1 hM
  have h1 : PLHomeomorphic T
      (subcomplexIn K' (f '' realizedCoords T)).toPreAbstractSimplicialComplex :=
    (sameStellarType_unitRealization T).plHomeomorphic.trans
      (sameStellarType_of_plEquiv hT (hL ()) (PLEquiv.ofInjOn hT.isCompactPolyhedron hf
        hinj)).plHomeomorphic
  obtain ⟨N, hN, hKN, hTN⟩ :=
    exists_isClosedManifold_of_plHomeomorphic (Set.toFinite _) h1 hM' (subcomplexIn_le _ _)
  -- finitely many vertices
  obtain ⟨V, N₀, rfl⟩ := exists_map_val_eq hN.finite_faces
  let e := V.equivFin
  let φ : Fin V.card ↪ ι ⊕ ℕ := ⟨fun i => (e.symm i : ι ⊕ ℕ),
    Subtype.val_injective.comp e.symm.injective⟩
  have hφ : (N₀.map e).map φ = N₀.map Subtype.val := by
    rw [PreAbstractSimplicialComplex.map_map]
    exact congrArg N₀.map (funext fun x => by simp [φ])
  have hN₁ : IsClosedManifold (N₀.map e) m :=
    (isClosedManifold_map_iff e.injective).2 ((isClosedManifold_map_iff Subtype.val_injective).1 hN)
  refine ⟨V.card, φ, N₀.map e, hN₁, ?_, hφ ▸ hTN⟩
  -- the polyhedron
  obtain ⟨_, ⟨e₁⟩⟩ := hK'.nonempty_plEquiv
  have h2 : PLHomeomorphic (vertexComplex K') K'.toPreAbstractSimplicialComplex :=
    map_vertexComplex K' ▸
      PLHomeomorphic.relabeling (vertexComplex K') ⟨Subtype.val, Subtype.val_injective⟩
  have h3 : PLHomeomorphic (N₀.map e) (N₀.map Subtype.val) :=
    (PLHomeomorphic.relabeling N₀ e.toEmbedding).symm.trans
      (PLHomeomorphic.relabeling N₀ ⟨Subtype.val, Subtype.val_injective⟩)
  obtain ⟨e₂⟩ := PLHomeomorphic.nonempty_plEquiv ((h3.trans hKN.symm).trans h2.symm)
  exact ⟨LocalHomology.isEmbedding_poly_coe.toHomeomorph.trans (e₂.trans e₁).toHomeomorph⟩

end Triangulation

/-! ### Kühnel's bound -/

section Bound

open CategoryTheory AlgebraicTopology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : PreAbstractSimplicialComplex ι} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {f : (ι → ℝ) → E}

/-- **Kühnel's bound for piecewise linear embeddings.** Let `X` be a closed piecewise linear
manifold of dimension `2 m ≥ 2`, given as a compact polyhedron with a triangulation `K` that is a
closed combinatorial manifold. Let `T` be a finite simplicial complex and `W` a set of `r` vertices
such that all subsets of `W` with `m + 1` elements are faces of `T`. If `T` has a piecewise linear
embedding in `X`, then `binom (r - m - 2) (m + 1) ≤ (2m+1 choose m+1) dim H_m(X; F)` for every field
`F` of characteristic two. -/
theorem choose_le_middle_of_isPLOn (F : Type) [Field F] [CharP F 2] (hm : m ≠ 0)
    (hK : Triangulates K X) (hM : IsClosedManifold K.toPreAbstractSimplicialComplex (2 * m))
    (hf : TauCeti.IsPLOn f (realizedCoords T)) (hinj : InjOn f (realizedCoords T))
    (hX : MapsTo f (realizedCoords T) X) {W : Finset ι}
    (hW : ∀ σ ⊆ W, σ.card = m + 1 → σ ∈ T) :
    (W.card - m - 2).choose (m + 1) ≤ (2 * m + 1).choose (m + 1) *
      finrank F (((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj
        (TopCat.of X)) := by
  rcases lt_or_ge W.card (m + 1) with hc | hc
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  obtain ⟨c, φ, N, hN, ⟨e⟩, hTN⟩ := exists_isClosedManifold_of_isPLOn hK hM hf hinj hX
  -- all faces with vertices in `W` are faces of `N`
  have key : ∀ σ ⊆ W, σ.card = m + 1 → ∃ ρ ∈ N, ρ.image φ = σ.image Sum.inl := fun σ hσ hc =>
    mem_map_iff.1 (hTN (mem_map_iff.2 ⟨σ, hW σ hσ hc, rfl⟩))
  have hrange : ∀ w ∈ W, ∃ i, φ i = Sum.inl w := by
    intro w hw
    obtain ⟨σ, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq
      (Finset.singleton_subset_iff.2 hw) (by simp) hc
    obtain ⟨ρ, -, hρ⟩ := key σ h2 h3
    have : (Sum.inl w : ι ⊕ ℕ) ∈ ρ.image φ :=
      hρ ▸ Finset.mem_image_of_mem _ (Finset.singleton_subset_iff.1 h1)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, hi⟩
  let W' : Finset (Fin c) := Finset.univ.filter fun i => ∃ w ∈ W, φ i = Sum.inl w
  have hW' : W'.image φ = W.image Sum.inl := by
    ext x
    simp only [W', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨w, hw, hi⟩, rfl⟩
      exact ⟨w, hw, hi.symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, hi⟩ := hrange w hw
      exact ⟨i, ⟨w, hw, hi⟩, hi⟩
  have hcard : W'.card = W.card := by
    rw [← Finset.card_image_of_injective W' φ.injective, hW',
      Finset.card_image_of_injective W Sum.inl_injective]
  have hfaces : ∀ σ ⊆ W', σ.card = m + 1 → σ ∈ N := by
    intro σ hσ hc
    obtain ⟨τ, hτ, hτσ⟩ := Finset.subset_image_iff.1 (hW' ▸ Finset.image_subset_image (f := φ) hσ)
    have h1 : τ.card = m + 1 := by
      rw [← Finset.card_image_of_injective τ (Sum.inl_injective (β := ℕ)), hτσ,
        Finset.card_image_of_injective σ φ.injective, hc]
    obtain ⟨ρ, hρ, hρτ⟩ := key τ hτ h1
    rwa [← Finset.image_injective φ.injective (hρτ.trans hτσ)]
  have hne : N ≠ ⊥ := by
    rintro rfl
    obtain ⟨σ, h1, h2⟩ := Finset.exists_subset_card_eq (hcard ▸ hc)
    exact (hfaces σ h1 h2).elim
  have hHM : IsHomologyManifold F N (2 * m) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    exact isHomologyManifold_of_isClosedManifold F hN
  rw [finrank_singularHomology_poly F hne e, ite_eq_right hm, add_zero, ← hcard]
  exact choose_le_middle hm hHM hne hfaces

/-- **Kühnel's bound for the `m`-skeleton of a simplex.** If a complex on the vertices `0, …, n` that
contains all sets of `m + 1` vertices, for example the `m`-skeleton of the `n`-simplex, has a
piecewise linear embedding in a closed piecewise linear manifold `X` of dimension `2 m ≥ 2`, then
`binom (n - m - 1) (m + 1) ≤ (2m+1 choose m+1) dim H_m(X; F)` for every field `F` of characteristic
two. -/
theorem choose_le_middle_of_skeleton (F : Type) [Field F] [CharP F 2] (hm : m ≠ 0) {n : ℕ}
    {T : PreAbstractSimplicialComplex (Fin (n + 1))} {f : (Fin (n + 1) → ℝ) → E}
    (hK : Triangulates K X) (hM : IsClosedManifold K.toPreAbstractSimplicialComplex (2 * m))
    (hf : TauCeti.IsPLOn f (realizedCoords T)) (hinj : InjOn f (realizedCoords T))
    (hX : MapsTo f (realizedCoords T) X)
    (hT : ∀ σ : Finset (Fin (n + 1)), σ.card = m + 1 → σ ∈ T) :
    (n - m - 1).choose (m + 1) ≤ (2 * m + 1).choose (m + 1) *
      finrank F (((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj
        (TopCat.of X)) := by
  have h := choose_le_middle_of_isPLOn F hm hK hM hf hinj hX (W := Finset.univ) fun σ _ => hT σ
  rwa [Finset.card_univ, Fintype.card_fin, show n + 1 - m - 2 = n - m - 1 by omega] at h

/-- **Face numbers of embedded complexes.** Let `T` be a finite simplicial complex with a piecewise
linear embedding in a closed piecewise linear manifold `X` of dimension `2 m ≥ 2`. Then
`f_m ≤ (m + 2) f_{m-1} + (2m+1 choose m) dim H_m(X; F)` for every field `F` of characteristic
two. -/
theorem faceCount_le_middle_of_isPLOn (F : Type) [Field F] [CharP F 2] (hm : m ≠ 0)
    (hK : Triangulates K X) (hM : IsClosedManifold K.toPreAbstractSimplicialComplex (2 * m))
    (hf : TauCeti.IsPLOn f (realizedCoords T)) (hinj : InjOn f (realizedCoords T))
    (hX : MapsTo f (realizedCoords T) X) :
    T.faceCount m ≤ (m + 2) * T.faceCount (m - 1) + (2 * m + 1).choose m *
      finrank F (((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj
        (TopCat.of X)) := by
  obtain ⟨c, φ, N, hN, ⟨e⟩, hTN⟩ := exists_isClosedManifold_of_isPLOn hK hM hf hinj hX
  -- the subcomplex of `N` isomorphic to `T`
  let T' : PreAbstractSimplicialComplex (Fin c) := Nerve.comap φ (T.map Sum.inl)
  have hT' : T'.map φ = T.map Sum.inl := by
    refine SetLike.ext fun σ => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.1 h
      have hτ : τ.map φ ∈ T.map Sum.inl := hτ
      rwa [Finset.map_eq_image] at hτ
    · obtain ⟨τ, -, rfl⟩ := mem_map_iff.1 (hTN h)
      refine mem_map_iff.2 ⟨τ, ?_, rfl⟩
      change τ.map φ ∈ T.map Sum.inl
      rwa [Finset.map_eq_image]
  have hle : T' ≤ N := by
    intro σ hσ
    have hσ : σ.map φ ∈ T.map Sum.inl := hσ
    obtain ⟨τ, hτ, h⟩ := mem_map_iff.1 (hTN hσ)
    rw [Finset.map_eq_image] at h
    rwa [← Finset.image_injective φ.injective h]
  have hcount : ∀ j, T'.faceCount j = T.faceCount j := fun j => by
    rw [← FaceNumbers.faceCount_map T' φ j, hT']
    exact FaceNumbers.faceCount_map T ⟨Sum.inl, Sum.inl_injective⟩ j
  rw [← hcount, ← hcount]
  by_cases hne : N = ⊥
  · have h0 : T'.faceCount m = 0 := by
      rw [faceCount_def, Set.ncard_eq_zero (Set.toFinite _)]
      exact Set.eq_empty_of_forall_notMem fun σ hσ =>
        (hne ▸ hle hσ.1 : σ ∈ (⊥ : PreAbstractSimplicialComplex (Fin c))).elim
    omega
  have hHM : IsHomologyManifold F N (2 * m) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    exact isHomologyManifold_of_isClosedManifold F hN
  rw [finrank_singularHomology_poly F hne e, ite_eq_right hm, add_zero]
  exact faceCount_le_middle hm hHM hne hle

end Bound

end TopComb.KuehnelBounds
