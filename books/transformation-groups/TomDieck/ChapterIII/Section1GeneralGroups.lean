module

public import TopComb.SerreGeneralGroups.Convergence
public import TopComb.SerreGeneralGroups.TensorForm

/-!
# Chapter III, Section 1: the Leray–Serre spectral sequence for topological groups

T. tom Dieck, *Transformation Groups*, III.(1.16)–(1.18), pp. 182–183, for a topological group `G`,
a pair `(X, A)` of a `G`-space `X` and an invariant subset `A`, and cohomology with coefficients in
a commutative ring `k`. For discrete groups see also `TomDieck.ChapterIII.Section1SpectralSequence`
and `TomDieck.ChapterIII.Section1SecondPage`.

`EG` is Milnor's countable join `MilnorJoin G`, `BG = EG/G` is `MilnorJoin.Base G`,
`(X_G, A_G) = (EG ×_G X, EG ×_G A)` is `JoinBorel.pair A`, and `jₑ : (X, A) → (X_G, A_G)`,
`x ↦ [e, x]`, is the inclusion of the fibre for `e ∈ EG` (`JoinBorel.fiberAt A e`). The pair
`(X, A)` is *totally nonhomologous to zero* in `(X_G, A_G)` if
`jₑ^* : H*_G(X, A; k) → H*(X, A; k)` is surjective.

The Leray–Serre spectral sequence of `(X_G, A_G) → BG` is defined by a filtration of the singular
cochains of `(X_G, A_G)`: `Fᵖ` consists of the cochains that vanish on the singular simplices whose
image in `BG` lies in the `(p - 1)`-skeleton of the singular complex of `BG`, that is, factors
through a singular simplex of dimension less than `p` (`JoinBorel.serreTower A k`).

* `unnumbered_III_1_p182_pages_topological`, `unnumbered_III_1_p182_convergence`: the pages by
  cochains, and convergence to `H*_G(X, A; k)`;
* `unnumbered_III_1_p182_secondPage_components`: `E₂^{0,q} ≅ H^q(X, A; k)^{π₀(G)}`, with the
  restriction to the fibre as edge homomorphism;
* `unnumbered_III_1_p182_secondPage_topological`, `unnumbered_III_1_p182_secondPage_connected`,
  `unnumbered_III_1_p182_tensor_topological`: `E₂^{p,q}` for trivial action;
* `equation_III_1_16_topological`, `proposition_III_1_17_topological`,
  `proposition_III_1_18_topological`, `proposition_III_1_18_topological_basis`,
  `proposition_III_1_18_topological_free`: (1.16), (1.17) and (1.18);
* `unnumbered_III_1_p183_degenerates`, `unnumbered_III_1_p183_surjective`,
  `unnumbered_III_1_p183_free`: the example of p. 183, cohomology in even degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb Module AlgebraicTopology TensorProduct

namespace TomDieck

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (A : SubMulAction G X)
  {k : Type} [CommRing k]

/-! ### The spectral sequence -/

variable (k) in
/-- The relative singular cochains `C*(X_G, A_G; k)` for a topological group. -/
abbrev joinBorelCochains_III_1 :=
  (JoinBorel.pair A).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)

/-- **The pages of the Leray–Serre spectral sequence** (p. 182) by cochains, for a topological group
`G`. Let `Fᵖ` be the relative singular cochains of `(X_G, A_G)` that vanish over the
`(p - 1)`-skeleton of the singular complex of `BG`. For `r ≥ 1` there are surjective homomorphisms
`φ` from `{x ∈ Cⁿ(X_G, A_G; k) | x ∈ Fᵖ, d x ∈ Fᵖ⁺ʳ}` onto `E_r^{p,n-p}`, with `φ x = 0` if and only
if `x - d w ∈ Fᵖ⁺¹` for some `w ∈ Fᵖ⁻ʳ⁺¹`, and `d_r (φ x) = φ (d x)`. -/
theorem unnumbered_III_1_p182_pages_topological (r : ℤ) (hr : 1 ≤ r) :
    ∃ φ : ∀ (p : ℤ) (n : ℕ), (JoinBorel.serreTower A k).pageCochains r p n →ₗ[k]
        ((JoinBorel.serreTower A k).spectralSequence.page r hr).X (p, (n : ℤ) - p),
      (∀ p n, Function.Surjective (φ p n)) ∧
      (∀ (p : ℤ) (n : ℕ) x, φ p n x = 0 ↔ ∃ w : (joinBorelCochains_III_1 A k).X (n - 1),
        ((JoinBorel.serreTower A k).res (p - r)).f (n - 1) w = 0 ∧
          ((JoinBorel.serreTower A k).res p).f n
            (x.1 - (joinBorelCochains_III_1 A k).d (n - 1) n w) = 0) ∧
      ∀ (p : ℤ) (n : ℕ) x, ((JoinBorel.serreTower A k).spectralSequence.page r hr).d
          (p, (n : ℤ) - p) (p + r, ((n + 1 : ℕ) : ℤ) - (p + r)) (φ p n x) =
        φ (p + r) (n + 1) ⟨(joinBorelCochains_III_1 A k).d n (n + 1) x.1,
          (JoinBorel.serreTower A k).d_mem_pageCochains x.2⟩ :=
  (JoinBorel.serreTower A k).exists_pageHom r hr

variable (k) in
/-- The submodule `Fᵖ Hⁿ_G(X, A; k)` of the classes of the cocycles that vanish over the
`(p - 1)`-skeleton of the singular complex of `BG`. -/
abbrev equivariantFiltration_III_1 (p n : ℕ) :
    Submodule k (PairCohomology.Group k (JoinBorel.pair A) n) :=
  skeletalFiltration k (JoinBorel.singularProj A) p n

/-- **Convergence of the Leray–Serre spectral sequence** (p. 182): `Hⁿ_G(X, A; k)` has a finite
decreasing filtration `Hⁿ = F⁰Hⁿ ⊇ F¹Hⁿ ⊇ ⋯ ⊇ Fⁿ⁺¹Hⁿ = 0`, and for `p + q = n` and all `r ≥ n + 2`
the module `E_r^{p,q}` is isomorphic to `FᵖHⁿ/Fᵖ⁺¹Hⁿ`. -/
theorem unnumbered_III_1_p182_convergence (n : ℕ) :
    Antitone (fun p ↦ equivariantFiltration_III_1 A k p n) ∧
      equivariantFiltration_III_1 A k 0 n = ⊤ ∧
      equivariantFiltration_III_1 A k (n + 1) n = ⊥ ∧
      ∀ (p q r : ℕ) (_ : p + q = n) (hr : n + 2 ≤ r),
        Nonempty (((JoinBorel.serreTower A k).spectralSequence.page r (by omega)).X
            ((p : ℤ), (q : ℤ)) ≃ₗ[k]
          (equivariantFiltration_III_1 A k p n ⧸
            (equivariantFiltration_III_1 A k (p + 1) n).submoduleOf
              (equivariantFiltration_III_1 A k p n))) := by
  refine ⟨skeletalFiltration_anti n, skeletalFiltration_zero n,
    skeletalFiltration_eq_bot (Nat.lt_succ_self n), fun p q r hn hr ↦ ?_⟩
  obtain ⟨-, ε, -⟩ := exists_pageEquiv_filtrationQuotient k (JoinBorel.singularProj A) hn hr
  exact ⟨ε⟩

/-! ### The second page -/

/-- **The column `E₂^{0,*}`** (p. 182) for a topological group `G`:
`E₂^{0,q} ≅ H^q(X, A; k)^{π₀(G)}`, where `π₀(G)` is the quotient of `G` by the path component of the
identity and acts on `H^q(X, A; k)` by `[g] · u = (l_g⁻¹)^* u`, `l_g x = g x`. A relative cochain
`x` of `(X_G, A_G)` of degree `q` with coboundary in `F²` represents an element `φ x` of `E₂^{0,q}`,
every element is of this form, and the isomorphism maps `φ x` to the class of the restriction of `x`
to the fibre, for every `e ∈ EG`: the edge homomorphism is the restriction to the fibre. -/
theorem unnumbered_III_1_p182_secondPage_components (q : ℕ) :
    ∃ (φ : (JoinBorel.serreTower A k).pageCochains 2 0 q →ₗ[k]
        ((JoinBorel.serreTower A k).spectralSequence.page 2).X (0, (q : ℤ)))
      (ε : ((JoinBorel.serreTower A k).spectralSequence.page 2).X (0, (q : ℤ)) ≃ₗ[k]
        (JoinBorel.componentRepresentation A k q).invariants), Function.Surjective φ ∧
      ∀ x (e : MilnorJoin G), (ε (φ x) : pairCohomology A k q) =
        kerClass ((TopPair.singularCochainComplexMap (JoinBorel.fiberAt A e)).f q x.1)
          (JoinBorel.d_fiberAt_eq_zero A x.2 e) :=
  JoinBorel.exists_secondPageEquiv_serreTower A q

/-- The invariant classes (p. 182): `u ∈ H^q(X, A; k)^{π₀(G)}` if and only if `l_g^* u = u` for all
`g ∈ G`. -/
theorem unnumbered_III_1_p182_invariants_components {q : ℕ} (u : pairCohomology A k q) :
    u ∈ (JoinBorel.componentRepresentation A k q).invariants ↔
      ∀ g : G, TopPair.singularCohomologyMap (smulPairMap A g) q u = u :=
  JoinBorel.mem_invariants_componentRepresentation A

/-- **The second page** (p. 182) for a topological group that acts trivially on `H^q(X, A; k)`:
`E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))`, singular cohomology with coefficients in `H^q(X, A; k)`. -/
theorem unnumbered_III_1_p182_secondPage_topological (p : ℕ) {q : ℕ}
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u) :
    Nonempty (((JoinBorel.serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k (pairCohomology A k q)) p) :=
  JoinBorel.nonempty_secondPageEquiv_serreTower A p h

/-- **The second page** (p. 182) for a path connected group: `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))`. -/
theorem unnumbered_III_1_p182_secondPage_connected [PathConnectedSpace G] (p q : ℕ) :
    Nonempty (((JoinBorel.serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k (pairCohomology A k q)) p) :=
  JoinBorel.nonempty_secondPageEquiv_of_pathConnected A p q

/-- **The tensor product form** (p. 182): if `G` acts trivially on `H^q(X, A; k)` and this module is
free and finitely generated, then `E₂^{p,q} ≅ Hᵖ(BG; k) ⊗ E₂^{0,q}`. -/
theorem unnumbered_III_1_p182_tensor_topological (p : ℕ) {q : ℕ}
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    [Module.Free k (pairCohomology A k q)] [Module.Finite k (pairCohomology A k q)] :
    Nonempty (((JoinBorel.serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p
        ⊗[k] ((JoinBorel.serreTower A k).spectralSequence.page 2).X (0, (q : ℤ))) :=
  JoinBorel.nonempty_secondPageEquiv_tensor A p h

/-! ### (1.16), (1.17) and (1.18) -/

/-- **(1.16)** (p. 182) for a topological group `G`: the image of the restriction
`jₑ^* : Hⁿ_G(X, A; k) → Hⁿ(X, A; k)` to the fibre consists of invariant classes. In particular, `G`
acts trivially on `H*(X, A; k)` if `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`. -/
theorem equation_III_1_16_topological (e : MilnorJoin G) {n : ℕ}
    (w : PairCohomology.Group k (JoinBorel.pair A) n) (g : G) :
    TopPair.singularCohomologyMap (smulPairMap A g) n
        (TopPair.singularCohomologyMap (JoinBorel.fiberAt A e) n w) =
      TopPair.singularCohomologyMap (JoinBorel.fiberAt A e) n w :=
  JoinBorel.singularCohomologyMap_smulPairMap_fiberAt A e w g

/-- **Proposition (1.17)** (p. 182) for a topological group `G`: `(X, A)` is totally nonhomologous
to zero in `(X_G, A_G)` if and only if `G` acts trivially on `H*(X, A; k)` and `E₂^{0,*}` consists
of permanent cocycles, that is, all differentials `d_r`, `r ≥ 2`, vanish on `E_r^{0,*}`. -/
theorem proposition_III_1_17_topological (e : MilnorJoin G) :
    (∀ n, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (JoinBorel.fiberAt A e) n)) ↔
    (∀ n (u : pairCohomology A k n) (g : G),
        TopPair.singularCohomologyMap (smulPairMap A g) n u = u) ∧
      (JoinBorel.serreTower A k).ColumnDegenerates 0 :=
  JoinBorel.surjective_fiberAt_iff_columnDegenerates A e

/-- **Proposition (1.18)**, (i) ⇔ (ii) (p. 182), for a topological group `G`: let `H^q(X, A; k)` be
free and finitely generated for all `q`. Then `(X, A)` is totally nonhomologous to zero in
`(X_G, A_G)` if and only if `G` acts trivially on `H*(X, A; k)` and the Leray–Serre spectral
sequence of `(X_G, A_G) → BG` degenerates. -/
theorem proposition_III_1_18_topological (hfree : ∀ q, Module.Free k (pairCohomology A k q))
    (hfin : ∀ q, Module.Finite k (pairCohomology A k q)) (e : MilnorJoin G) :
    (∀ q, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (JoinBorel.fiberAt A e) q)) ↔
    (∀ q (u : pairCohomology A k q) (g : G),
        TopPair.singularCohomologyMap (smulPairMap A g) q u = u) ∧
      (JoinBorel.serreTower A k).Degenerates :=
  JoinBorel.surjective_fiberAt_iff_degenerates A hfree hfin e

/-- **Proposition (1.18)(iii)** (p. 182) for a topological group `G`: homogeneous classes
`x q i ∈ H^q_G(X, A; k)`, finitely many in every degree, whose restrictions to the fibre form a
`k`-basis of `H^q(X, A; k)` for every `q` are a basis of `H*_G(X, A; k)` as a module over
`H*(BG; k)`, `a · y = p^* a ⌣ y`. -/
theorem proposition_III_1_18_topological_basis {ι : ℕ → Type} [∀ q, Fintype (ι q)]
    (x : ∀ q, ι q → PairCohomology.Group k (JoinBorel.pair A) q) (e : MilnorJoin G)
    (hx : ∀ q : ℕ,
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (JoinBorel.fiberAt A e) q (x q i)) ∧
        ⊤ ≤ Submodule.span k (Set.range fun i ↦
          TopPair.singularCohomologyMap (JoinBorel.fiberAt A e) q (x q i))) :
    letI := SerrePages.pairPullbackModule (K := k) (P := JoinBorel.pair A)
      (Y := TopCat.of (MilnorJoin.Base G)) (JoinBorel.projHom G X)
    ∃ b : Basis (Σ q, ι q) (CohomologyRing k (TopCat.of (MilnorJoin.Base G)))
        (PairCohomology.Total k (JoinBorel.pair A)),
      ∀ s, b s = PairCohomology.of s.1 (x s.1 s.2) :=
  JoinBorel.exists_basis_fiberAt A (fun q ↦ Basis.mk (hx q).1 (hx q).2) x e fun _ _ ↦
    Basis.mk_apply _ _ _

/-- **Proposition (1.18)(iii)** (p. 182) for a topological group `G`: let `H^q(X, A; k)` be free and
finitely generated for all `q`. If `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`, then
`H*_G(X, A; k)` is a free `H*(BG; k)`-module, with a basis of `rank H^q(X, A; k)` classes in every
degree `q` that restrict to a basis of `H*(X, A; k)`. -/
theorem proposition_III_1_18_topological_free [Nontrivial k]
    (hfree : ∀ q, Module.Free k (pairCohomology A k q))
    (hfin : ∀ q, Module.Finite k (pairCohomology A k q)) (e : MilnorJoin G)
    (h : ∀ q, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (JoinBorel.fiberAt A e) q)) :
    letI := SerrePages.pairPullbackModule (K := k) (P := JoinBorel.pair A)
      (Y := TopCat.of (MilnorJoin.Base G)) (JoinBorel.projHom G X)
    Module.Free (CohomologyRing k (TopCat.of (MilnorJoin.Base G)))
        (PairCohomology.Total k (JoinBorel.pair A)) ∧
      ∃ (x : ∀ q, Fin (finrank k (pairCohomology A k q)) →
            PairCohomology.Group k (JoinBorel.pair A) q)
        (b : Basis (Σ q, Fin (finrank k (pairCohomology A k q)))
          (CohomologyRing k (TopCat.of (MilnorJoin.Base G)))
          (PairCohomology.Total k (JoinBorel.pair A))),
        (∀ s, b s = PairCohomology.of s.1 (x s.1 s.2)) ∧
          ∀ q, ∃ β : Basis (Fin (finrank k (pairCohomology A k q))) k (pairCohomology A k q),
            ∀ i, β i = TopPair.singularCohomologyMap (JoinBorel.fiberAt A e) q (x q i) := by
  let _ := SerrePages.pairPullbackModule (K := k) (P := JoinBorel.pair A)
    (Y := TopCat.of (MilnorJoin.Base G)) (JoinBorel.projHom G X)
  obtain ⟨x, b, h₁, h₂⟩ := JoinBorel.exists_basis_of_surjective_fiberAt A hfree hfin e h
  exact ⟨Module.Free.of_basis b, x, b, h₁, h₂⟩

/-! ### Cohomology in even degrees, p. 183 -/

section Even

variable [PathConnectedSpace G] (hfree : ∀ q, Module.Free k (pairCohomology A k q))
  (hfin : ∀ q, Module.Finite k (pairCohomology A k q))
  (hodd : ∀ q, Odd q → Subsingleton (pairCohomology A k q))
  (hBG : ∀ p, Odd p → Subsingleton ((TopCat.of (MilnorJoin.Base G)).singularCohomology
    (ModuleCat.of k k) k (ModuleCat.of k k) p))
include hfree hfin hodd hBG

/-- **The example of p. 183.** Let `G` be a path connected topological group, let `H^q(X, A; k)` be
free and finitely generated for all `q` and zero for odd `q`, and let `Hᵖ(BG; k)` be zero for odd
`p`. Then the Leray–Serre spectral sequence of `(X_G, A_G) → BG` degenerates. -/
theorem unnumbered_III_1_p183_degenerates : (JoinBorel.serreTower A k).Degenerates :=
  JoinBorel.degenerates_serreTower_of_even A hfree hfin hodd hBG

/-- **The example of p. 183**: under the assumptions of
`TomDieck.unnumbered_III_1_p183_degenerates`, `(X, A)` is totally nonhomologous to zero in
`(X_G, A_G)`. -/
theorem unnumbered_III_1_p183_surjective (e : MilnorJoin G) (q : ℕ) :
    Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (JoinBorel.fiberAt A e) q) :=
  JoinBorel.surjective_fiberAt_of_even A hfree hfin hodd hBG e q

/-- **The example of p. 183**: under the assumptions of
`TomDieck.unnumbered_III_1_p183_degenerates`, `H*_G(X, A; k)` is a free `H*(BG; k)`-module, with a
basis of `rank H^q(X, A; k)` classes in every degree `q` that restrict to a basis of
`H*(X, A; k)`. -/
theorem unnumbered_III_1_p183_free [Nontrivial k] (e : MilnorJoin G) :
    letI := SerrePages.pairPullbackModule (K := k) (P := JoinBorel.pair A)
      (Y := TopCat.of (MilnorJoin.Base G)) (JoinBorel.projHom G X)
    Module.Free (CohomologyRing k (TopCat.of (MilnorJoin.Base G)))
        (PairCohomology.Total k (JoinBorel.pair A)) ∧
      ∃ (x : ∀ q, Fin (finrank k (pairCohomology A k q)) →
            PairCohomology.Group k (JoinBorel.pair A) q)
        (b : Basis (Σ q, Fin (finrank k (pairCohomology A k q)))
          (CohomologyRing k (TopCat.of (MilnorJoin.Base G)))
          (PairCohomology.Total k (JoinBorel.pair A))),
        (∀ s, b s = PairCohomology.of s.1 (x s.1 s.2)) ∧
          ∀ q, ∃ β : Basis (Fin (finrank k (pairCohomology A k q))) k (pairCohomology A k q),
            ∀ i, β i = TopPair.singularCohomologyMap (JoinBorel.fiberAt A e) q (x q i) :=
  proposition_III_1_18_topological_free A hfree hfin e
    (unnumbered_III_1_p183_surjective A hfree hfin hodd hBG e)

end Even

end TomDieck
