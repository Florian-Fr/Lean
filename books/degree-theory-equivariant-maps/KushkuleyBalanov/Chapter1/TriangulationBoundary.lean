module

public import KushkuleyBalanov.Chapter1.InvariantTriangulation
public import TopComb.Index.RegularDomain.Double
public import TopComb.Index.RegularDomain.Cut

/-!
# Chapter 1. Invariant triangulations of the free part: manifolds with boundary

Lemma 1.18 (p. 27) of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*, for a smooth action of a finite group on a compact smooth manifold `X` with
boundary that is free off a closed invariant set `K`. The case of closed manifolds is
`KushkuleyBalanov.lemma_1_18`.

The set `K` may meet the boundary of `X`. The complement of the neighbourhood `U` is a smooth
manifold with boundary without corners: the neighbourhood is chosen such that its complement
`{h ≥ 0}` meets the boundary of `X` only in points at which the two boundaries are tangent.

* `lemma_1_18_boundary`: the statement of the book for manifolds with boundary.
* `exists_invariant_triangulation_boundary`: a compact smooth manifold with boundary with a smooth
  action of a finite group has a finite invariant triangulation.
-/

@[expose] public section

open Module Set TopComb
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {n : ℕ} {X G : Type*} [Group G] [Finite G] [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡∂ (n + 1)) ∞ X] (τ : G →* Equiv.Perm X)
  (hτ : ∀ g, ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (τ g))

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
include hτ in
/-- An invariant regular domain has a finite invariant triangulation. -/
theorem hasFiniteInvariantTriangulation_regularDomain {h : X → ℝ} (hh : IsRegularDomain n h)
    (he : ∀ g x, h (τ g x) = h x) : HasFiniteInvariantTriangulation τ {x | 0 ≤ h x} := by
  have := Fintype.ofFinite G
  let : MulAction G X := MulAction.compHom X τ
  exact hh.exists_equivariant_triangulation (G := G) hτ he

variable {K W : Set X} (hc : IsClosed K) (hK : ∀ g x, x ∈ K → τ g x ∈ K)
  (ho : IsOpen W) (hKW : K ⊆ W)

include hτ hc hK ho hKW in
/-- **Lemma 1.18 for manifolds with boundary** (p. 27). Let a finite group `G` act smoothly on a
compact smooth manifold `X` with boundary, freely off the closed invariant set `K`. Every
neighbourhood of `K` contains an open invariant neighbourhood `U` of `K` such that the complement of
`U` is a compact smooth manifold with boundary, smoothly included in `X` by an immersion, on which
`G` acts freely, and which has a finite invariant triangulation. -/
theorem lemma_1_18_boundary (hfree : ∀ x ∉ K, ∀ g, τ g x = x → g = 1) :
    ∃ U : Set X, IsOpen U ∧ (∀ g x, x ∈ U → τ g x ∈ U) ∧ K ⊆ U ∧ closure U ⊆ W ∧
      IsCompact Uᶜ ∧ (∀ x ∈ Uᶜ, ∀ g, τ g x = x → g = 1) ∧
      (∃ _ : ChartedSpace (EuclideanHalfSpace (n + 1)) ↥Uᶜ,
        IsManifold (𝓡∂ (n + 1)) ∞ ↥Uᶜ ∧
        ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (Subtype.val : ↥Uᶜ → X) ∧
        ∀ y : ↥Uᶜ, Function.Injective
          (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Subtype.val : ↥Uᶜ → X) y)) ∧
      HasFiniteInvariantTriangulation τ Uᶜ := by
  let act : MulAction G X := MulAction.compHom X τ
  obtain ⟨h, hh, he, hneg, hcl⟩ := exists_invariant_regularDomain (G := G) hτ hc hK ho hKW
  have hop : IsOpen {x | h x < 0} := isOpen_lt hh.contMDiff.continuous continuous_const
  have hU : {x | 0 ≤ h x} = {x | h x < 0}ᶜ := by ext x; simp
  have ht := hasFiniteInvariantTriangulation_regularDomain τ hτ hh he
  have hch : ∃ _ : ChartedSpace (EuclideanHalfSpace (n + 1)) {x | 0 ≤ h x},
      IsManifold (𝓡∂ (n + 1)) ∞ {x | 0 ≤ h x} ∧
      ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (Subtype.val : {x | 0 ≤ h x} → X) ∧
      ∀ y : {x | 0 ≤ h x}, Function.Injective
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Subtype.val : {x | 0 ≤ h x} → X) y) := by
    obtain ⟨cs, hs⟩ := hh.exists_chartedSpace
    exact ⟨cs, hs.isManifold, hs.contMDiff_val, hs.injective_mfderiv⟩
  rw [hU] at ht hch
  refine ⟨{x | h x < 0}, hop, fun g x hx => ?_, hneg, hcl, hop.isClosed_compl.isCompact,
    fun x hx => hfree x fun hxK => hx (hneg x hxK), hch, ht⟩
  have h1 : h (τ g x) = h x := he g x
  rwa [mem_ofPred_eq, h1]

include hτ in
/-- **Compact manifolds with boundary.** A compact smooth manifold with boundary with a smooth
action of a finite group has a finite invariant triangulation. -/
theorem exists_invariant_triangulation_boundary :
    HasFiniteInvariantTriangulation τ (univ : Set X) := by
  let act : MulAction G X := MulAction.compHom X τ
  obtain ⟨h, hh, he, -, hcl⟩ := exists_invariant_regularDomain (G := G) hτ (K := ∅) (W := ∅)
    isClosed_empty (fun _ _ hx => hx) isOpen_empty (empty_subset _)
  have ht := hasFiniteInvariantTriangulation_regularDomain τ hτ hh he
  have hu : {x | 0 ≤ h x} = univ :=
    eq_univ_of_forall fun x =>
    show 0 ≤ h x from not_lt.1 fun hx => hcl (subset_closure hx)
  rwa [hu] at ht

end KushkuleyBalanov
