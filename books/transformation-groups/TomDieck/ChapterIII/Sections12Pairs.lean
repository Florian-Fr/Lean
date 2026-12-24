module

public import TopComb.KunnethProducts.Kunneth
public import TopComb.SerreCollapse.BorelPairs

/-!
# Chapter III, Sections 1 and 2: pairs of spaces and the Künneth map

T. tom Dieck, *Transformation Groups*, III.(1.16)–(1.19), pp. 182–183, and III.2, p. 184.

**(1.17), (1.18) and Exercise (1.19), 3**, for a pair `(X, A)`: `G` is a discrete group, `A` an
invariant subset of the `G`-space `X`, and the coefficients are in a field `k`. The inclusion of the
fibre is `jₑ : (X, A) → (X_G, A_G)`, `x ↦ [e, x]`, for a point `e` of `EG`; `jₑ^*` does not depend
on `e`. The Leray–Serre spectral sequence of `(X_G, A_G) → BG` is the spectral sequence of the
filtration of the singular cochains of `(X_G, A_G)` by the preimages of the skeleta of the CW
complex `BG` (`TopComb.borelTower`).

* `exercise_III_1_19_3_pair_trivial`: (1.16), the restrictions to the fibre are invariant classes.
* `proposition_III_1_17`: `(X, A)` is totally nonhomologous to zero if and only if `G` acts
  trivially on `H*(X, A; k)` and `E₂^{0,*}` consists of permanent cocycles.
* `exercise_III_1_19_3_pair`: (1.18), the equivalence of (i) and (ii).
* `exercise_III_1_19_3_pair_converse`: (ii) implies (i) without a finiteness hypothesis.
* `exercise_III_1_19_3_pair_basis`, `exercise_III_1_19_3_pair_free`: (1.18)(iii).

**The Künneth map of p. 184**, `H*(BS¹) ⊗ ⋯ ⊗ H*(BS¹) → H*(BT(n))`,
`x₁ ⊗ ⋯ ⊗ xₙ ↦ (B₁^* x₁) ⋯ (Bₙ^* xₙ)`, `Bᵢ = B(prᵢ)`, is an isomorphism. It is stated for every
commutative ring of coefficients, and for the classifying spaces of arbitrary topological groups
with finite dimensional cohomology groups over a field.

`BG` is the orbit space of Milnor's countable join `EG`, cohomology is singular cohomology, and
`CohomologyRing K X` is the graded ring `⨁ₙ Hⁿ(X; K)` with the cup product. The Künneth map
`kunnethMap f` of maps `f i : Y → X i` is the linear map on the tensor product `⨂ᵢ H*(X i; K)` with
`x₁ ⊗ ⋯ ⊗ xₙ ↦ (f₁^* x₁) ⋯ (fₙ^* xₙ)`, the product in this order.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TensorProduct Module AlgebraicTopology

namespace TomDieck

/-! ### (1.16)–(1.18) for pairs -/

section Pairs

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X) {k : Type} [Field k]

/-- **(1.16)** (p. 182) for a pair `(X, A)`: the image of the restriction
`jₑ^* : Hᵖ_G(X, A; k) → Hᵖ(X, A; k)` to the fibre consists of invariant classes. In particular, `G`
acts trivially on `H*(X, A; k)` if `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`. -/
theorem exercise_III_1_19_3_pair_trivial (e : universalGSpace G) {p : ℕ}
    (w : PairCohomology.Group k (borelPair A) p) (g : G) :
    TopPair.singularCohomologyMap (smulPairMap A g) p
        (TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p w) =
      TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p w :=
  isInvariantClass_fiber A e w g

/-- **Proposition (1.17)** (p. 182) for a discrete group `G`, a pair `(X, A)` and coefficients in a
field `k` with finite dimensional groups `Hᵖ(X, A; k)`: `(X, A)` is totally nonhomologous to zero in
`(X_G, A_G)` if and only if `G` acts trivially on `H*(X, A; k)` and `E₂^{0,*}` consists of permanent
cocycles, that is, all differentials `d_r`, `r ≥ 2`, vanish on `E_r^{0,*}`. -/
theorem proposition_III_1_17
    (hX : ∀ p, Module.Finite k
      (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p))
    (e : universalGSpace G) :
    (∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) ↔
    (∀ p (u : PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p) (g : G),
        TopPair.singularCohomologyMap (smulPairMap A g) p u = u) ∧
      (borelTower A k).ColumnDegenerates 0 :=
  surjective_fiber_iff_columnDegenerates A hX e

/-- **Exercise (1.19), 3** (p. 183), Proposition (1.18)(i), (ii) (p. 182), for a discrete group `G`
and a pair `(X, A)`: let `Hᵖ(X, A; k)` be finite dimensional for all `p`. Then `(X, A)` is totally
nonhomologous to zero in `(X_G, A_G)` if and only if `G` acts trivially on `H*(X, A; k)` and the
Leray–Serre spectral sequence of `(X_G, A_G) → BG` degenerates. -/
theorem exercise_III_1_19_3_pair
    (hX : ∀ p, Module.Finite k
      (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p))
    (e : universalGSpace G) :
    (∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) ↔
    (∀ p (u : PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p) (g : G),
        TopPair.singularCohomologyMap (smulPairMap A g) p u = u) ∧
      (borelTower A k).Degenerates :=
  surjective_fiber_iff_degenerates A hX e

/-- **Exercise (1.19), 3** (p. 183), (ii) ⇒ (i) of Proposition (1.18) without a finiteness
hypothesis: if `G` acts trivially on `H*(X, A; k)` and the Leray–Serre spectral sequence of
`(X_G, A_G) → BG` degenerates, `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`. -/
theorem exercise_III_1_19_3_pair_converse (e : universalGSpace G)
    (hG : ∀ p (u : PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p)
      (g : G), TopPair.singularCohomologyMap (smulPairMap A g) p u = u)
    (hE : (borelTower A k).Degenerates) (p : ℕ) :
    Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p) :=
  surjective_fiber_of_columnDegenerates A e hG (hE.column 0) p

/-- **Exercise (1.19), 3** (p. 183), Proposition (1.18)(iii) (p. 182) for a pair: homogeneous
classes `x p i ∈ Hᵖ_G(X, A; k)`, finitely many in every degree, whose restrictions to the fibre form
a `k`-basis of `Hᵖ(X, A; k)` for every `p` are a basis of `H*_G(X, A; k)` as a module over
`H*(BG; k)`, `a · y = p^* a ⌣ y`. -/
theorem exercise_III_1_19_3_pair_basis {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (x : ∀ p, ι p → PairCohomology.Group k (borelPair A) p) (e : universalGSpace G)
    (hx : ∀ p : ℕ,
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (x p i)) ∧
        ⊤ ≤ Submodule.span k (Set.range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (x p i))) :
    letI := pairPullbackModule (K := k) (P := borelPair A) (Y := TopCat.of (classifyingSpace G))
      (TopCat.ofHom (borelBaseProj G X))
    ∃ b : Basis (Σ p, ι p) (CohomologyRing k (TopCat.of (classifyingSpace G)))
        (PairCohomology.Total k (borelPair A)),
      ∀ s, b s = PairCohomology.of s.1 (x s.1 s.2) :=
  exists_basis_borelPair A x e hx

/-- **Exercise (1.19), 3** (p. 183), Proposition (1.18)(iii) (p. 182) for a pair: if `Hᵖ(X, A; k)`
is finite dimensional for all `p` and `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`,
then `H*_G(X, A; k)` is a free `H*(BG; k)`-module, with a basis of `dim Hᵖ(X, A; k)` classes in
every degree `p` that restrict to a basis of `H*(X, A; k)`. -/
theorem exercise_III_1_19_3_pair_free
    (hX : ∀ p, Module.Finite k
      (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) p))
    (e : universalGSpace G)
    (h : ∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) :
    letI := pairPullbackModule (K := k) (P := borelPair A) (Y := TopCat.of (classifyingSpace G))
      (TopCat.ofHom (borelBaseProj G X))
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
  let _ := pairPullbackModule (K := k) (P := borelPair A) (Y := TopCat.of (classifyingSpace G))
    (TopCat.ofHom (borelBaseProj G X))
  obtain ⟨x, b, h₁, h₂⟩ := exists_basis_borelPair_of_surjective A hX e h
  exact ⟨Module.Free.of_basis b, x, b, h₁, h₂⟩

end Pairs

/-! ### The Künneth map of p. 184 -/

section Kunneth

/-- **The Künneth map of the torus** (p. 184), for every commutative ring `K`: the linear map
`H*(BS¹; K) ⊗ ⋯ ⊗ H*(BS¹; K) → H*(BT(n); K)` that maps `x₁ ⊗ ⋯ ⊗ xₙ` to `(B₁^* x₁) ⋯ (Bₙ^* xₙ)`,
`Bᵢ = B(prᵢ)`, is an isomorphism. The book has `K = ℤ`. -/
theorem unnumbered_III_2_p184_kunneth (K : Type) [CommRing K] (n : ℕ) :
    ∃ φ : (⨂[K] _i : Fin n, CohomologyRing K (TopCat.of (MilnorJoin.Base Circle))) ≃ₗ[K]
        CohomologyRing K (TopCat.of (MilnorJoin.Base (Fin n → Circle))),
      ∀ x : Fin n → CohomologyRing K (TopCat.of (MilnorJoin.Base Circle)),
        φ (PiTensorProduct.tprod K x) = (List.ofFn fun i ↦
          cohomologyRingMap (TopCat.ofHom (classifyingMap (torusProj i))) (x i)).prod :=
  ⟨LinearEquiv.ofBijective _ (bijective_kunnethMap_torus K n), fun x ↦ kunnethMap_tprod _ x⟩

/-- **The Künneth map of classifying spaces** (p. 184, for further groups): let `K` be a field and
let `G₁, …, Gₙ` be topological groups such that all `Hᵖ(BGᵢ; K)` are finite dimensional. The linear
map `H*(BG₁; K) ⊗ ⋯ ⊗ H*(BGₙ; K) → H*(B(G₁ × ⋯ × Gₙ); K)` that maps `x₁ ⊗ ⋯ ⊗ xₙ` to
`(B₁^* x₁) ⋯ (Bₙ^* xₙ)`, `Bᵢ = B(prᵢ)`, is an isomorphism. -/
theorem unnumbered_III_2_p184_kunneth_field (K : Type) [Field K] {n : ℕ} (G : Fin n → Type)
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (hG : ∀ i p, Module.Finite K (CohomologyGroup K (TopCat.of (MilnorJoin.Base (G i))) p)) :
    ∃ φ : (⨂[K] i, CohomologyRing K (TopCat.of (MilnorJoin.Base (G i)))) ≃ₗ[K]
        CohomologyRing K (TopCat.of (MilnorJoin.Base (∀ i, G i))),
      ∀ x : ∀ i, CohomologyRing K (TopCat.of (MilnorJoin.Base (G i))),
        φ (PiTensorProduct.tprod K x) = (List.ofFn fun i ↦
          cohomologyRingMap (TopCat.ofHom (classifyingMap (piProj (G := G) i))) (x i)).prod :=
  ⟨LinearEquiv.ofBijective _ (bijective_kunnethMap_classifying G hG), fun x ↦ kunnethMap_tprod _ x⟩

/-- **The Künneth map of a product of spaces** (p. 184): let `K` be a field and let `X₁, …, Xₙ` be
spaces such that all `Hᵖ(Xᵢ; K)` are finite dimensional. The linear map
`H*(X₁; K) ⊗ ⋯ ⊗ H*(Xₙ; K) → H*(X₁ × ⋯ × Xₙ; K)` that maps `x₁ ⊗ ⋯ ⊗ xₙ` to
`(pr₁^* x₁) ⋯ (prₙ^* xₙ)` is an isomorphism. -/
theorem unnumbered_III_2_p184_kunneth_product (K : Type) [Field K] {n : ℕ} (X : Fin n → Type)
    [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i p, Module.Finite K (CohomologyGroup K (TopCat.of (X i)) p)) :
    ∃ φ : (⨂[K] i, CohomologyRing K (TopCat.of (X i))) ≃ₗ[K]
        CohomologyRing K (TopCat.of (∀ i, X i)),
      ∀ x : ∀ i, CohomologyRing K (TopCat.of (X i)),
        φ (PiTensorProduct.tprod K x) = (List.ofFn fun i ↦
          cohomologyRingMap (TopCat.ofHom (ContinuousMap.eval i : C(∀ i, X i, X i))) (x i)).prod :=
  ⟨LinearEquiv.ofBijective _ (bijective_kunnethMap_pi X hX), fun x ↦ kunnethMap_tprod _ x⟩

end Kunneth

end TomDieck
