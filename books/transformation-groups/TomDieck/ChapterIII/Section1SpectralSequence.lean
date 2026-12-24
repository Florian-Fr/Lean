module

public import TopComb.SerrePages.Borel
public import TopComb.SerrePages.PageRepresentatives

/-!
# Chapter III, Section 1: the Leray–Serre spectral sequence for coefficients in a ring

T. tom Dieck, *Transformation Groups*, III.(1.16)–(1.19), pp. 181–183, for a discrete group `G`, a
pair `(X, A)` of a `G`-space `X` and an invariant subset `A`, and cohomology with coefficients in a
commutative ring `k`.

`BG` is the orbit space of Milnor's countable join `EG`, `(X_G, A_G)` is the Borel construction, and
`jₑ : (X, A) → (X_G, A_G)`, `x ↦ [e, x]`, is the inclusion of the fibre for `e ∈ EG`. The pair
`(X, A)` is *totally nonhomologous to zero* in `(X_G, A_G)` if
`jₑ^* : H*_G(X, A; k) → H*(X, A; k)` is surjective. The Leray–Serre spectral sequence is the
spectral sequence of the restrictions of the relative singular cochains of `(X_G, A_G)` to the parts
over the skeleta of `BG` (`TopComb.SerrePages.borelTower`); its pages are numbered from `1`.

* `unnumbered_III_1_p182_pages`: the pages `E_r` and the differentials `d_r`, `r ≥ 1`, by relative
  cochains of `(X_G, A_G)`; for `r = 1` this is `E₁` as relative cohomology of the parts over
  successive skeleta, with `d₁` induced by the coboundary;
* `unnumbered_III_1_p182_secondPage`: `E₂^{0,q}` is the module `H^q(X, A; k)^G` of the invariant
  classes, `k` a commutative ring;
* `equation_III_1_16_ring`: (1.16) for a commutative ring;
* `proposition_III_1_17_ring`: Proposition (1.17) for a commutative ring, without a finiteness
  hypothesis;
* `exercise_III_1_19_3_principal`, `exercise_III_1_19_3_principal_basis`,
  `exercise_III_1_19_3_principal_free`: Proposition (1.18) for a principal ideal domain `k`, where
  `H_*(X, A; k)` is finitely generated in every degree;
* `exercise_III_1_19_3_converse_ring`: (ii) ⇒ (i) of (1.18) for a commutative ring.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb Module AlgebraicTopology

namespace TomDieck

section Ring

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X) {k : Type} [CommRing k]

variable (k) in
/-- The relative singular cochains `C*(X_G, A_G; k)`. -/
abbrev borelCochains_III_1 :=
  (TopPair.ofSubset (borelRange A)).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)

omit [ContinuousConstSMul G X] in
/-- **The pages of the Leray–Serre spectral sequence** (p. 182) by cochains. Let `Fᵖ` be the
relative singular cochains of `(X_G, A_G)` that vanish on the part over the `(p - 1)`-skeleton of
`BG`. For `r ≥ 1` there are surjective homomorphisms `φ` from
`{x ∈ Cⁿ(X_G, A_G; k) | x ∈ Fᵖ, d x ∈ Fᵖ⁺ʳ}` onto `E_r^{p,n-p}`, with `φ x = 0` if and only if
`x - d w ∈ Fᵖ⁺¹` for some `w ∈ Fᵖ⁻ʳ⁺¹`, and `d_r (φ x) = φ (d x)`. For `r = 1`: `E₁^{p,q}` is the
cohomology of degree `p + q` of the relative cochains of the part over the `p`-skeleton that vanish
over the `(p - 1)`-skeleton, and `d₁` is induced by the coboundary. -/
theorem unnumbered_III_1_p182_pages (r : ℤ) (hr : 1 ≤ r) :
    ∃ φ : ∀ (p : ℤ) (n : ℕ), (SerrePages.borelTower A k).pageCochains r p n →ₗ[k]
        ((SerrePages.borelTower A k).spectralSequence.page r hr).X (p, (n : ℤ) - p),
      (∀ p n, Function.Surjective (φ p n)) ∧
      (∀ (p : ℤ) (n : ℕ) x, φ p n x = 0 ↔ ∃ w : (borelCochains_III_1 A k).X (n - 1),
        ((SerrePages.borelTower A k).res (p - r)).f (n - 1) w = 0 ∧
          ((SerrePages.borelTower A k).res p).f n
            (x.1 - (borelCochains_III_1 A k).d (n - 1) n w) = 0) ∧
      ∀ (p : ℤ) (n : ℕ) x, ((SerrePages.borelTower A k).spectralSequence.page r hr).d
          (p, (n : ℤ) - p) (p + r, ((n + 1 : ℕ) : ℤ) - (p + r)) (φ p n x) =
        φ (p + r) (n + 1) ⟨(borelCochains_III_1 A k).d n (n + 1) x.1,
          (SerrePages.borelTower A k).d_mem_pageCochains x.2⟩ :=
  (SerrePages.borelTower A k).exists_pageHom r hr

/-- **The column `E₂^{0,*}`** (p. 182): `E₂^{0,q} = H⁰(BG; H^q(X, A; k)) = H^q(X, A; k)^G`. There
is an isomorphism `ε` of `E₂^{0,q}` with the submodule of the classes `u ∈ H^q(X, A; k)` with
`l_g^* u = u` for all `g ∈ G`. It is the map of the book: if a relative cochain `x` of `(X_G, A_G)`
of degree `q` has a coboundary that vanishes over the one-skeleton of `BG`, it represents an element
`φ x` of `E₂^{0,q}`, every element is of this form, and `ε (φ x)` is the restriction to the fibre of
the class of `x` over the one-skeleton. -/
theorem unnumbered_III_1_p182_secondPage (q : ℕ) :
    ∃ (φ : (SerrePages.borelTower A k).edgeCochains q →ₗ[k]
        ((SerrePages.borelTower A k).spectralSequence.page 2).X (0, (q : ℤ)))
      (ε : ((SerrePages.borelTower A k).spectralSequence.page 2).X (0, (q : ℤ)) ≃ₗ[k]
        SerrePages.invariantClasses A k q),
      Function.Surjective φ ∧
        ∀ x, ε (φ x) =
          SerrePages.fiberRestriction A k q ((SerrePages.borelTower A k).edgeClass q x) :=
  SerrePages.exists_secondPageEquiv_borelTower A q

/-- The invariant classes: `u ∈ H^q(X, A; k)^G` if and only if `l_g^* u = u` for all `g ∈ G`. -/
theorem unnumbered_III_1_p182_invariants {q : ℕ}
    (u : PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) q) :
    u ∈ SerrePages.invariantClasses A k q ↔
      ∀ g : G, TopPair.singularCohomologyMap (smulPairMap A g) q u = u :=
  Iff.rfl

/-- **(1.16)** (p. 182) for a commutative ring `k`: the image of the restriction
`jₑ^* : Hᵖ_G(X, A; k) → Hᵖ(X, A; k)` to the fibre consists of invariant classes. In particular, `G`
acts trivially on `H*(X, A; k)` if `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`. -/
theorem equation_III_1_16_ring (e : universalGSpace G) {p : ℕ}
    (w : PairCohomology.Group k (borelPair A) p) (g : G) :
    TopPair.singularCohomologyMap (smulPairMap A g) p
        (TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p w) =
      TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p w :=
  SerrePages.isInvariantClass_fiber A e w g

/-- **Proposition (1.17)** (p. 182) for a commutative ring `k`: `(X, A)` is totally nonhomologous to
zero in `(X_G, A_G)` if and only if `G` acts trivially on `H*(X, A; k)` and `E₂^{0,*}` consists of
permanent cocycles, that is, all differentials `d_r`, `r ≥ 2`, vanish on `E_r^{0,*}`. -/
theorem proposition_III_1_17_ring (e : universalGSpace G) :
    (∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) ↔
    (∀ p (u : PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p) (g : G),
        TopPair.singularCohomologyMap (smulPairMap A g) p u = u) ∧
      (SerrePages.borelTower A k).ColumnDegenerates 0 :=
  SerrePages.surjective_fiber_iff_columnDegenerates A e

/-- **Exercise (1.19), 3** (p. 183), (ii) ⇒ (i) of Proposition (1.18) for a commutative ring `k`,
without a hypothesis on `H*(X, A; k)`: if `G` acts trivially on `H*(X, A; k)` and the Leray–Serre
spectral sequence of `(X_G, A_G) → BG` degenerates, `(X, A)` is totally nonhomologous to zero in
`(X_G, A_G)`. -/
theorem exercise_III_1_19_3_converse_ring (e : universalGSpace G)
    (hG : ∀ p (u : PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p)
      (g : G), TopPair.singularCohomologyMap (smulPairMap A g) p u = u)
    (hE : (SerrePages.borelTower A k).Degenerates) (p : ℕ) :
    Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p) :=
  (proposition_III_1_17_ring A e).2 ⟨hG, hE.column 0⟩ p

end Ring

section Principal

open IntegralLerayHirsch

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X) {k : Type} [CommRing k] [IsDomain k]
  [IsPrincipalIdealRing k]

/-- **Exercise (1.19), 3** (p. 183), Proposition (1.18)(i), (ii) (p. 182), for a principal ideal
domain `k`: let `Hᵖ(X, A; k)` be free and finitely generated and let `H_p(X, A; k)` be finitely
generated for all `p`. Then `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)` if and only if
`G` acts trivially on `H*(X, A; k)` and the Leray–Serre spectral sequence of `(X_G, A_G) → BG`
degenerates. -/
theorem exercise_III_1_19_3_principal
    (hX : HasFiniteHomology (F := TopCat.of X) k (A : Set X))
    (hfree : ∀ p, Module.Free k
      (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p))
    (hfin : ∀ p, Module.Finite k
      (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p))
    (e : universalGSpace G) :
    (∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) ↔
    (∀ p (u : PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p) (g : G),
        TopPair.singularCohomologyMap (smulPairMap A g) p u = u) ∧
      (SerrePages.borelTower A k).Degenerates :=
  SerrePages.surjective_fiber_iff_degenerates A hX hfree hfin e

/-- **Exercise (1.19), 3** (p. 183), Proposition (1.18)(iii) (p. 182), for a principal ideal domain
`k`: let `H_*(X, A; k)` be finitely generated in every degree. Homogeneous classes
`x p i ∈ Hᵖ_G(X, A; k)`, finitely many in every degree, whose restrictions to the fibre form a
`k`-basis of `Hᵖ(X, A; k)` for every `p` are a basis of `H*_G(X, A; k)` as a module over
`H*(BG; k)`, `a · y = p^* a ⌣ y`. -/
theorem exercise_III_1_19_3_principal_basis {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (hX : HasFiniteHomology (F := TopCat.of X) k (A : Set X))
    (x : ∀ p, ι p → PairCohomology.Group k (borelPair A) p) (e : universalGSpace G)
    (hx : ∀ p : ℕ,
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (x p i)) ∧
        ⊤ ≤ Submodule.span k (Set.range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (x p i))) :
    letI := SerrePages.pairPullbackModule (K := k) (P := borelPair A)
      (Y := TopCat.of (classifyingSpace G)) (TopCat.ofHom (borelBaseProj G X))
    ∃ b : Basis (Σ p, ι p) (CohomologyRing k (TopCat.of (classifyingSpace G)))
        (PairCohomology.Total k (borelPair A)),
      ∀ s, b s = PairCohomology.of s.1 (x s.1 s.2) :=
  SerrePages.exists_basis_borelPair A hX x e hx

/-- **Exercise (1.19), 3** (p. 183), Proposition (1.18)(iii) (p. 182), for a principal ideal domain
`k`: let `Hᵖ(X, A; k)` be free and finitely generated and let `H_p(X, A; k)` be finitely generated
for all `p`. If `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`, then `H*_G(X, A; k)` is a
free `H*(BG; k)`-module, with a basis of `rank Hᵖ(X, A; k)` classes in every degree `p` that
restrict to a basis of `H*(X, A; k)`. -/
theorem exercise_III_1_19_3_principal_free
    (hX : HasFiniteHomology (F := TopCat.of X) k (A : Set X))
    (hfree : ∀ p, Module.Free k
      (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p))
    (hfin : ∀ p, Module.Finite k
      (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p))
    (e : universalGSpace G)
    (h : ∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) :
    letI := SerrePages.pairPullbackModule (K := k) (P := borelPair A)
      (Y := TopCat.of (classifyingSpace G)) (TopCat.ofHom (borelBaseProj G X))
    Module.Free (CohomologyRing k (TopCat.of (classifyingSpace G)))
        (PairCohomology.Total k (borelPair A)) ∧
      ∃ (x : ∀ p, Fin (finrank k (PairCohomology.Group k
            (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p)) →
              PairCohomology.Group k (borelPair A) p)
        (b : Basis (Σ p, Fin (finrank k (PairCohomology.Group k
            (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p)))
          (CohomologyRing k (TopCat.of (classifyingSpace G)))
          (PairCohomology.Total k (borelPair A))),
        (∀ s, b s = PairCohomology.of s.1 (x s.1 s.2)) ∧ ∀ p, ∃ β : Basis
          (Fin (finrank k (PairCohomology.Group k
            (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p))) k
              (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p),
          ∀ i, β i = TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (x p i) := by
  let _ := SerrePages.pairPullbackModule (K := k) (P := borelPair A)
    (Y := TopCat.of (classifyingSpace G)) (TopCat.ofHom (borelBaseProj G X))
  obtain ⟨x, b, h₁, h₂⟩ := SerrePages.exists_basis_borelPair_of_surjective A hX hfree hfin e h
  exact ⟨Module.Free.of_basis b, x, b, h₁, h₂⟩

end Principal

end TomDieck
