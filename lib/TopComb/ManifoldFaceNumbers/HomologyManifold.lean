module

public import TopComb.FaceRingLocalCohomology.TypeOne
public import TopComb.GTheorem.Generic
public import TopComb.ManifoldFaceNumbers.KleeFormula

/-!
# Closed homology manifolds

A finite complex `K` of dimension `d` is a closed homology manifold over the field `k` if the links
of its nonempty faces are homology spheres over `k`.

* `TopComb.ManifoldFaceNumbers.IsHomologyManifold`: the definition, by the reduced homology below
  the dimension and the Euler characteristics of the links.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.isGorensteinStar_link`: the links of the nonempty
  faces are Gorenstein* complexes.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.isBuchsbaum`,
  `TopComb.ManifoldFaceNumbers.IsHomologyManifold.isSemiEulerian`: homology manifolds are Buchsbaum
  and semi-Eulerian.
* `TopComb.ManifoldFaceNumbers.isHomologyManifold_of_chartedSpace`: **triangulations of topological
  manifolds without boundary** on a finite set of vertices are closed homology manifolds over every
  field.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TopComb.ManifoldFaceNumbers

section Definition

variable {ι : Type*} [DecidableEq ι] {k : Type*} [Field k] {K : PreAbstractSimplicialComplex ι}
  {d : ℕ}

variable (k K d) in
/-- **Closed homology manifolds.** The complex `K` has dimension at most `d`, and for every nonempty
face `σ` the link has the reduced homology over `k` of a sphere of dimension `d - |σ|`: the reduced
homology vanishes below this degree, and the Euler characteristic is that of the sphere. -/
def IsHomologyManifold : Prop :=
  (∀ σ ∈ K, σ.card ≤ d + 1) ∧ ∀ σ ∈ K, IsAcyclicBelow k (link K σ) (d + 1 - σ.card) ∧
    1 - (link K σ).eulerChar = (-1) ^ (d + 1 - σ.card)

/-- Gorenstein* complexes are closed homology manifolds. -/
theorem _root_.TopComb.IsGorensteinStar.isHomologyManifold [Finite ι]
    (h : IsGorensteinStar k K d) : IsHomologyManifold k K d :=
  have h' := isGorensteinStar_iff_eulerChar.mp h
  ⟨h'.1, fun σ hσ => h'.2 σ (.inr hσ)⟩

namespace IsHomologyManifold

/-- The links of the nonempty faces of a homology manifold are Gorenstein*. -/
theorem isGorensteinStar_link [Finite ι] (h : IsHomologyManifold k K d) {σ : Finset ι} (hσ : σ ∈ K)
    {e : ℕ} (he : σ.card + e = d) : IsGorensteinStar k (link K σ) e := by
  refine isGorensteinStar_iff_eulerChar.mpr ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have := card_add_card_le_of_mem_link h.1 hτ
    omega
  · obtain ⟨hdis, hτσ⟩ := (mem_augFaces_link (.inr hσ)).mp hτ
    have hne : (σ ∪ τ).Nonempty := (K.isRelLowerSet_faces hσ).1.mono Finset.subset_union_left
    rw [link_link hdis.symm]
    rw [Finset.union_comm] at hτσ
    have h1 := h.2 _ ((mem_augFaces_of_nonempty hne).mp hτσ)
    rwa [Finset.card_union_of_disjoint hdis.symm,
      show d + 1 - (σ.card + τ.card) = e + 1 - τ.card by omega] at h1

theorem isPure [Finite ι] (h : IsHomologyManifold k K d) : K.IsPure d := by
  refine isPure_iff.mpr fun ρ hρ => ?_
  obtain ⟨σ, hρσ, hσ⟩ := (Set.toFinite K.faces).exists_le_maximal hρ
  have hσK : σ ∈ K := hσ.prop
  refine ⟨σ, hσK, hρσ, le_antisymm (h.1 σ hσK) ?_⟩
  by_contra! hlt
  obtain ⟨v, hv⟩ := ((h.2 σ hσK).1.mono (by omega : 1 ≤ d + 1 - σ.card)).exists_mem
  obtain ⟨-, hdis, hv⟩ := mem_link.mp hv
  have := hσ.le_of_ge hv (Finset.subset_union_right)
  exact Finset.disjoint_singleton_left.mp hdis (this (by simp))

theorem isBuchsbaum [Finite ι] (h : IsHomologyManifold k K d) : IsBuchsbaum k K := by
  by_cases hK : K = ⊥
  · subst hK
    exact isBuchsbaum_bot
  · exact (isBuchsbaum_iff_of_isPure h.isPure hK).mpr fun σ hσ => (h.2 σ hσ).1

theorem isSemiEulerian (h : IsHomologyManifold k K d) : IsSemiEulerian K (d + 1) :=
  ⟨h.1, fun σ hσ => (h.2 σ hσ).2⟩

/-- The property is preserved by extensions of the field. -/
theorem ringHom {k' : Type*} [Field k'] [Finite ι] (h : IsHomologyManifold k K d) (φ : k →+* k') :
    IsHomologyManifold k' K d := by
  refine ⟨h.1, fun σ hσ => ⟨?_, (h.2 σ hσ).2⟩⟩
  exact (isBuchsbaum_iff_of_isPure h.isPure (fun hK => notMem_bot (hK ▸ hσ))).mp
    ⟨⟨d, h.isPure⟩, fun σ hσ τ hτ => (h.isBuchsbaum.2 σ hσ τ hτ).ringHom φ⟩ σ hσ

/-- In a homology manifold of dimension `d ≥ 1` each face with `d` vertices is in two facets. -/
theorem ncard_facets [Finite ι] (h : IsHomologyManifold k K d) (hd : d ≠ 0) {σ : Finset ι}
    (hσ : σ ∈ augFaces K) (hc : σ.card = d) :
    {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = d + 1}.ncard = 2 := by
  have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hσK := (mem_augFaces_of_nonempty hne).mp hσ
  have h1 := GTheorem.ncard_facets_of_isGorensteinStar
    (h.isGorensteinStar_link hσK (e := 0) (by omega)) empty_mem_augFaces Finset.card_empty
  rw [← h1]
  refine Set.ncard_congr (fun τ _ => τ \ σ) ?_ ?_ ?_
  · rintro τ ⟨hτ, hs, hcτ⟩
    have hc' : (τ \ σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hs]
      omega
    have hne' : (τ \ σ).Nonempty := Finset.card_pos.mp (hc' ▸ one_pos)
    refine ⟨mem_link.mpr ⟨(mem_augFaces_of_nonempty hne').mp
      (augFaces_down _ (.inr hτ) _ Finset.sdiff_subset), Finset.sdiff_disjoint, ?_⟩,
      Finset.empty_subset _, hc'⟩
    rwa [Finset.sdiff_union_of_subset hs]
  · rintro τ τ' ⟨-, hs, -⟩ ⟨-, hs', -⟩ heq
    rw [← Finset.sdiff_union_of_subset hs, ← Finset.sdiff_union_of_subset hs']
    exact congrArg (· ∪ σ) heq
  · rintro ρ ⟨hρ, -, hcρ⟩
    obtain ⟨-, hdis, hρ⟩ := mem_link.mp hρ
    refine ⟨ρ ∪ σ, ⟨hρ, Finset.subset_union_right, ?_⟩, Finset.union_sdiff_cancel_right hdis⟩
    rw [Finset.card_union_of_disjoint hdis]
    omega

end IsHomologyManifold

/-- The property is reflected by injective maps of the vertices. -/
theorem isHomologyManifold_of_map {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (h : IsHomologyManifold k (K.map f) d) :
    IsHomologyManifold k K d := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · rw [← Finset.card_image_of_injective σ hf]
    exact h.1 _ (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
  · have h1 := h.2 _ (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    have hchi : (link (K.map f) (σ.image f)).eulerChar = (link K σ).eulerChar := by
      have := reducedEulerChar_map_of_injective (K := link K σ) hf
      rw [reducedEulerChar_def, reducedEulerChar_def, map_link f hf] at this
      linarith
    rwa [hchi, ← map_link f hf, isAcyclicBelow_map_iff hf,
      Finset.card_image_of_injective _ hf] at h1

end Definition

/-! ### Triangulated manifolds -/

section Topology

open CategoryTheory CategoryTheory.Limits TopComb.LocalHomology TauCeti

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] {d : ℕ}

private theorem isHomologyManifold_of_poly {ι : Type} [Finite ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι}
    (h : ∀ x : Nerve.Poly K, ∀ i, i ≠ d → IsZero (localHomology (ModuleCat.of k k) {x} i))
    (h' : ∀ x : Nerve.Poly K,
      Module.finrank k (localHomology (ModuleCat.of k k) {x} d : ModuleCat.{0} k) = 1) :
    IsHomologyManifold k K d := by
  by_cases hK : K = ⊥
  · subst hK
    exact ⟨fun _ h => (notMem_bot h).elim, fun _ h => (notMem_bot h).elim⟩
  have := Fintype.ofFinite ι
  obtain ⟨d', hd, hσ⟩ := (FaceRing.eq_bot_or_exists_card_eq K).resolve_left hK
  obtain ⟨x, hx⟩ := (localHomology_dimension (R := k) hd hσ (Homeomorph.refl _)).2
  obtain rfl : d' = d := by
    by_contra hne
    exact hx (h x d' hne)
  have hloc := (isLocallyAcyclicBelow_iff (R := k) (K := K) (Homeomorph.refl _)).mp
    fun x i (hi : i < d') => h x i hi.ne
  refine ⟨hd, fun σ hσ => ⟨hloc σ hσ, ?_⟩⟩
  obtain ⟨x, rfl⟩ := exists_support_eq hσ
  have h1 := finrank_localHomology_eq k hd x (hloc _ hσ)
  rw [h' x] at h1
  push_cast at h1
  have hs : ((-1 : ℤ) ^ (d' + 1 - x.1.1.support.card)) *
      (-1) ^ (d' + 1 - x.1.1.support.card) = 1 := by
    rw [← mul_pow]
    simp
  linear_combination (-(-1 : ℤ) ^ (d' + 1 - x.1.1.support.card)) * h1 -
    (1 - (link K x.1.1.support).eulerChar) * hs

variable {ι : Type*} [Finite ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- **Triangulations of homology manifolds.** Let `X` be a space such that for all points `x` the
local homology `H_i(X, X ∖ {x}; k)` is zero for `i ≠ d` and one-dimensional for `i = d`. Then every
triangulation of `X` on a finite set of vertices is a closed homology manifold. -/
theorem isHomologyManifold_of_localHomology
    (h : ∀ x : X, ∀ i, i ≠ d → IsZero (localHomology (ModuleCat.of k k) {x} i))
    (h' : ∀ x : X,
      Module.finrank k (localHomology (ModuleCat.of k k) {x} d : ModuleCat.{0} k) = 1)
    (e : Nerve.Poly K ≃ₜ X) : IsHomologyManifold k K d := by
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := exists_relabel K
  let g : X ≃ₜ Nerve.Poly (K.map f) := e.symm.trans e'
  exact isHomologyManifold_of_map hf (isHomologyManifold_of_poly
    (fun y i hi => (h (g.symm y) i hi).of_iso (isoOfHomeomorph _ g.symm y i))
    fun y => (isoOfHomeomorph (ModuleCat.of k k) g.symm y d).toLinearEquiv.finrank_eq.trans
      (h' (g.symm y)))

/-- **Triangulated manifolds.** Let `X` be a topological manifold of dimension `d` without boundary.
Every triangulation of `X` on a finite set of vertices is a closed homology manifold over every
field. -/
theorem isHomologyManifold_of_chartedSpace [T1Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] (e : Nerve.Poly K ≃ₜ X) :
    IsHomologyManifold k K d :=
  isHomologyManifold_of_localHomology (fun x _ => isZero_of_chartedSpace x)
    (fun x => (localHomologySingletonLinearEquiv
      (ModuleCat.of k k) (E := EuclideanSpace ℝ (Fin d)) finrank_euclideanSpace_fin
        (LinearEquiv.refl k k) x).finrank_eq.trans (Module.finrank_self k)) e

end Topology

end TopComb.ManifoldFaceNumbers
