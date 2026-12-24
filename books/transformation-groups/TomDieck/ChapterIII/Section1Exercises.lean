module

public import TopComb.BorelFreeModules.LerayHirschBasis
public import TopComb.Cohomology.BorelInvariantCollapse
public import TopComb.FiniteSkeletonModels.ContractibleComplex

/-!
# Chapter III, Section 1: Exercises (1.19)

T. tom Dieck, *Transformation Groups*, III.(1.19), p. 183.

Exercise 2, for finite groups: `exercise_III_1_19_2` gives a contractible free `G`-complex with
finitely many cells in every dimension; for an arbitrary discrete group the same construction gives
a contractible free `G`-complex.

Exercise 3 asks for a detailed proof of Proposition (1.18), p. 182. We take a discrete group `G`,
coefficients in a field `k` and a `G`-space `X` (`A = ∅`) with finite dimensional cohomology
groups. `X_G = EG ×_G X` is the Borel construction, `j : X → X_G` the inclusion of the fibre and
`p : X_G → BG` the projection, and `H*_G(X; k) = H*(X_G; k)` is a module over `H*(BG; k)` through
`p^*` (`TopComb.pullbackModule`).

* `exercise_III_1_19_3_basis`: homogeneous classes `x_ν` of `H*_G(X; k)` such that `(j^* x_ν)` is a
  basis of `H*(X; k)` form a basis of `H*_G(X; k)` over `H*(BG; k)`.
* `exercise_III_1_19_3_free`: if `X` is totally nonhomologous to zero in `X_G`, such classes
  exist, and `H*_G(X; k)` is a free `H*(BG; k)`-module.
* `exercise_III_1_19_3_cyclic`: for `G = ℤ/p` and `k = 𝔽_p`, `X` is totally nonhomologous to zero
  in `X_G` if and only if `G` acts trivially on `H*(X; k)` and the spectral sequence of
  `X_G → BG`, in the model given by the periodic resolution of `ℤ/p`, collapses.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti TopComb Module

namespace TomDieck

/-- **Exercise (1.19), 2** (p. 183), for a finite group `G`: there is a model of `EG`, a
contractible space with a free action of `G`, which is a `G`-complex with finite skeleta. All cells
are free cells `G × Dⁿ`, there are finitely many in every dimension, and the skeleta are compact. -/
theorem exercise_III_1_19_2 (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : ContinuousSMul G E)
      (K : GCWComplex G (Set.univ : Set E)), ContractibleSpace E ∧
        (∀ (g : G) (x : E), g • x = x → g = 1) ∧ (∀ n j, K.isotropy n j = ⊥) ∧
          ∀ n, Finite (K.cell n) ∧ IsCompact (K.skeleton n) := by
  obtain ⟨E, hE₁, hE₂, hE₃, K, hE, hfree, hK, hfin⟩ := exists_contractible_free_complex G
  exact ⟨E, hE₁, hE₂, hE₃, K, hE, hfree, hK, hfin inferInstance⟩

section Basis

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {k : Type} [Field k]

/-- **Exercise (1.19), 3** (p. 183), Proposition (1.18)(iii) (p. 182): let `Hᵖ(X; k)` be finite
dimensional for all `p`. Homogeneous classes `x p i ∈ Hᵖ_G(X; k)` whose restrictions to the fibre
form a `k`-basis of `Hᵖ(X; k)` for every `p` are a basis of `H*_G(X; k)` as a module over
`H*(BG; k)`. -/
theorem exercise_III_1_19_3_basis {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (x : ∀ p, ι p → CohomologyGroup k (TopCat.of (borelSpace G X)) p)
    (hX : ∀ p, Module.Finite k (CohomologyGroup k (TopCat.of X) p))
    (hx : ∀ p, LinearIndependent k
        (fun i ↦ cohomologyMap (K := k) (TopCat.ofHom (borelFiberIncl G X)) p (x p i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        cohomologyMap (K := k) (TopCat.ofHom (borelFiberIncl G X)) p (x p i))) :
    letI := pullbackModule (K := k) (TopCat.ofHom (borelBaseProj G X))
    ∃ b : Basis (Σ p, ι p) (CohomologyRing k (TopCat.of (classifyingSpace G)))
        (CohomologyRing k (TopCat.of (borelSpace G X))),
      ∀ s, b s = cohomologyOf s.1 (x s.1 s.2) :=
  exists_basis_borelCohomologyRing x hX hx

/-- **Exercise (1.19), 3** (p. 183), Proposition (1.18)(iii) (p. 182): if `X` is totally
nonhomologous to zero in `X_G`, then `H*_G(X; k)` is a free `H*(BG; k)`-module, with a basis of
`dim Hᵖ(X; k)` classes in every degree `p` which restrict to a basis of `H*(X; k)`. -/
theorem exercise_III_1_19_3_free
    (hX : ∀ p, Module.Finite k (CohomologyGroup k (TopCat.of X) p))
    (h : ∀ p, Function.Surjective
      (cohomologyMap (K := k) (TopCat.ofHom (borelFiberIncl G X)) p)) :
    letI := pullbackModule (K := k) (TopCat.ofHom (borelBaseProj G X))
    Module.Free (CohomologyRing k (TopCat.of (classifyingSpace G)))
        (CohomologyRing k (TopCat.of (borelSpace G X))) ∧
      ∃ (x : ∀ p, Fin (finrank k (CohomologyGroup k (TopCat.of X) p)) →
            CohomologyGroup k (TopCat.of (borelSpace G X)) p)
        (b : Basis (Σ p, Fin (finrank k (CohomologyGroup k (TopCat.of X) p)))
          (CohomologyRing k (TopCat.of (classifyingSpace G)))
          (CohomologyRing k (TopCat.of (borelSpace G X)))),
        (∀ s, b s = cohomologyOf s.1 (x s.1 s.2)) ∧ ∀ p, ∃ β : Basis
          (Fin (finrank k (CohomologyGroup k (TopCat.of X) p))) k
          (CohomologyGroup k (TopCat.of X) p),
          ∀ i, β i = cohomologyMap (TopCat.ofHom (borelFiberIncl G X)) p (x p i) :=
  ⟨free_borelCohomologyRing hX h, exists_basis_borelCohomologyRing_of_surjective hX h⟩

end Basis

section Cyclic

open BorelCyclicDegrees Volovikov.Periodicity

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]
  [ContinuousConstSMul (Cg p) X]

/-- **Exercise (1.19), 3** (p. 183), Proposition (1.18)(i), (ii) (p. 182), for `G = ℤ/p` and
coefficients `𝔽_p`: `X` is totally nonhomologous to zero in `X_G` if and only if `G` acts trivially
on `H*(X)` and the spectral sequence of `X_G → BG` collapses. The spectral sequence is that of the
double complex of the periodic resolution of `ℤ/p` with values in the cochains of `EG × X`. -/
theorem exercise_III_1_19_3_cyclic :
    (∀ i, Function.Surjective (fiberRestriction p X i)) ↔
      (∀ i, invariants p (TopCat.of X) i = ⊤) ∧ CyclicCollapse p (Total p X) :=
  surjective_iff_cyclicCollapse p X

end Cyclic

end TomDieck
