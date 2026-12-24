module

public import TopComb.BurnsideRingLie.Components

/-!
# Chapter IV, Section 7: the components of the spectrum of the Burnside ring

T. tom Dieck, *Transformation Groups*, IV (7.4) and (7.5), pp. 267–268, for a compact Lie group `G`.
The notation is the one of `ChapterIV/Section4Lie.lean` and `ChapterIV/Section7Lie.lean`.

* `q(H, p)` is `LieBurnsideRing.primeAt (H) p`; it depends only on the conjugacy class of `H`, and
  `q` is the map on `ψ(G) × Spec ℤ`.
* `Π`, the image in `ψ(G)` of the space of the perfect subgroups, is `perfectClasses G`.
* `t` is `LieBurnsideRing.toPerfectClasses G`, and `u` is `LieBurnsideRing.componentsMap G`, a map
  from the space `π₀ Spec A(G)` of the components, Mathlib's `ConnectedComponents`, to `Π`.
-/

@[expose] public section

open TopComb TopologicalSpace

namespace TomDieck

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The closed quotient map** `q : S(G) × Spec ℤ → Spec A(G)`, `(H, (p)) ↦ q(H, p)` (p. 267). -/
theorem quotientMap_IV_7 :
    let q := fun y : SubgroupSpace G × PrimeSpectrum ℤ => LieBurnsideRing.primeAt (.mk y.1) y.2
    IsClosedMap q ∧ Topology.IsQuotientMap q := by
  have h₁ : Topology.IsQuotientMap
      (Prod.map (SubgroupClassSpace.mk (G := G)) (id : PrimeSpectrum ℤ → PrimeSpectrum ℤ)) :=
    (SubgroupClassSpace.isOpenQuotientMap_mk.prodMap .id).isQuotientMap
  have h₂ := (LieBurnsideRing.isQuotientMap_primeMap G).comp h₁
  have h₃ : IsProperMap (SubgroupClassSpace.mk (G := G)) :=
    SubgroupClassSpace.continuous_mk.isProperMap
  exact ⟨(LieBurnsideRing.isClosedMap_primeMap G).comp (h₃.prodMap isProperMap_id).isClosedMap, h₂⟩

/-- **Proposition IV(7.4)**: the map `r : S(G) × Spec ℤ → Π`, `(H, (p)) ↦ (H_s)`, factors over `q`
and induces a continuous surjective map `t : Spec A(G) → Π` with `t(q(H, p)) = (H_s)`. -/
theorem proposition_IV_7_4 :
    ∃ t : PrimeSpectrum (LieBurnsideRing G) → perfectClasses G, Continuous t ∧
      Function.Surjective t ∧ ∀ (H : SubgroupSpace G) (p : PrimeSpectrum ℤ),
        (t (LieBurnsideRing.primeAt (.mk H) p) : SubgroupClassSpace G) = .mk H.solvableResidual :=
  ⟨LieBurnsideRing.toPerfectClasses G, LieBurnsideRing.continuous_toPerfectClasses G,
    LieBurnsideRing.surjective_toPerfectClasses G, fun H p =>
      LieBurnsideRing.toPerfectClasses_primeAt (.mk H) p⟩

/-- **Theorem IV(7.5)**: there is exactly one map `u : π₀ Spec A(G) → Π` with `u ∘ π₀ = t`, where
`π₀` is the projection of `Spec A(G)` onto its space of components, and `u` is a homeomorphism. -/
theorem theorem_IV_7_5 :
    ∃ u : ConnectedComponents (PrimeSpectrum (LieBurnsideRing G)) ≃ₜ perfectClasses G,
      (∀ x, u (ConnectedComponents.mk x) = LieBurnsideRing.toPerfectClasses G x) ∧
      ∀ v : ConnectedComponents (PrimeSpectrum (LieBurnsideRing G)) → perfectClasses G,
        (∀ x, v (ConnectedComponents.mk x) = LieBurnsideRing.toPerfectClasses G x) → v = u :=
  ⟨LieBurnsideRing.componentsHomeomorph G, fun _ => rfl, LieBurnsideRing.componentsMap_unique⟩

end TomDieck
