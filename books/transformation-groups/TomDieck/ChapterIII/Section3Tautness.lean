module

public import TopComb.AlexanderSpanier.RelativeTautness

/-!
# Chapter III, Section 3: tautness for Alexander–Spanier cohomology

T. tom Dieck, *Transformation Groups*, III.(3.15), Exercise 3, p. 197: an inclusion `A ⊆ X` of
`G`-spaces, `G` a compact Lie group, is taut with respect to `H*_G`, defined with Alexander–Spanier
cohomology, in each of the following cases.

* (i) `A` is compact and `X` is Hausdorff: `exercise_III_3_15_3_i`;
* (ii) `A` is closed and `X` is paracompact Hausdorff: `exercise_III_3_15_3_ii`;
* (iii) `X` is metrizable: `exercise_III_3_15_3_iii`;
* (iv) `A` is a `G`-retract of a `G`-neighbourhood of `A` in `X`: `exercise_III_3_15_3_iv`.

Here `G` is an arbitrary compact Hausdorff topological group, in (iv) an arbitrary compact
topological group, and `H*_G(X; M) = H̄*((EG × X)/G; M)`, where `H̄*` is Alexander–Spanier
cohomology, defined by the functions `X^{n+1} → M` modulo the functions that vanish near the
diagonal, and `EG` is Milnor's infinite join. Both forms of tautness are stated:
`colim_V H*_G(V) ≅ H*_G(A)` and, as in Definition (3.5), `colim_V H*_G(X, V) ≅ H*_G(X, A)`.
-/

@[expose] public section

open TopComb TopComb.AlexanderSpanier Topology

namespace TomDieck

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {M : Type*} [AddCommGroup M] (R : Type*) [CommRing R] [Module R M]

/-- **Exercise (3.15), 3 (i)** (p. 197): a compact invariant subspace `A` of a Hausdorff `G`-space
`X` is taut with respect to equivariant Alexander–Spanier cohomology. -/
theorem exercise_III_3_15_3_i [T2Space G] [T2Space X] (A : SubMulAction G X)
    (hA : IsCompact (A : Set X)) : IsTaut M R A ∧ IsRelTaut M R A :=
  have h := isTaut_of_isCompact R A hA
  ⟨h, h.isRelTaut⟩

/-- **Exercise (3.15), 3 (ii)** (p. 197): a closed invariant subspace `A` of a paracompact Hausdorff
`G`-space `X` is taut with respect to equivariant Alexander–Spanier cohomology. -/
theorem exercise_III_3_15_3_ii [T2Space G] [ParacompactSpace X] [T2Space X] (A : SubMulAction G X)
    (hA : IsClosed (A : Set X)) : IsTaut M R A ∧ IsRelTaut M R A :=
  have h := isTaut_of_isClosed R A hA
  ⟨h, h.isRelTaut⟩

/-- **Exercise (3.15), 3 (iii)** (p. 197): every invariant subspace `A` of a metrizable `G`-space
`X` is taut with respect to equivariant Alexander–Spanier cohomology. -/
theorem exercise_III_3_15_3_iii [T2Space G] [TopologicalSpace.MetrizableSpace X]
    (A : SubMulAction G X) : IsTaut M R A ∧ IsRelTaut M R A :=
  have h := isTaut_of_metrizable R A
  ⟨h, h.isRelTaut⟩

/-- **Exercise (3.15), 3 (iv)** (p. 197): if there is an equivariant retraction `r : N → A` of an
invariant neighbourhood `N` of `A` in `X`, then `A` is taut with respect to equivariant
Alexander–Spanier cohomology. The space `X` is arbitrary. -/
theorem exercise_III_3_15_3_iv (A N : SubMulAction G X) (hN : (N : Set X) ∈ 𝓝ˢ (A : Set X))
    (r : EquivariantMap G N A) (hr : ∀ (a : A) (h : a.1 ∈ N), r ⟨a.1, h⟩ = a) :
    IsTaut M R A ∧ IsRelTaut M R A :=
  have h := isTaut_of_retraction R A N hN r hr
  ⟨h, h.isRelTaut⟩

end TomDieck
