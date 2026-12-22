module

public import TopComb.Cohomology.BorelBasics
public import TopComb.Cohomology.BorelInduction
public import TopComb.Cohomology.BorelLerayHirsch
public import TopComb.Cohomology.BorelPairs
public import TopComb.Cohomology.BorelTrivialAction
public import TopComb.Cohomology.BorelVectorBundle

/-!
# Chapter III, Section 1: equivariant bundle cohomology

tom Dieck, *Transformation Groups*, III.1 (pp. 177–182): the Borel construction (1.1), Borel
cohomology (1.2), its homotopy invariance (1.3), the exact sequence of a pair (1.4), restriction to
subgroups (1.6)–(1.8), induction (1.9), the Thom isomorphism (1.10), free actions (1.11), the
Künneth formula for trivial actions (p. 180), cohomology extensions of the fibre (1.12) with the map
`φ_t` (1.13), the Leray–Hirsch theorem (1.14), and the consequences (1.15), (1.16) of total
non-homology to zero.

**Setting.** `G` is a discrete group (the book's compact Lie group, restricted here to the
finite and discrete case), `EG → BG` is Milnor's universal bundle
(`TauCeti.universalGSpace G → TauCeti.classifyingSpace G`), `X_G = EG ×_G X` is
`AlgebraicTopology.borelSpace G X` and `H*_G(X) = H*(X_G)` is singular cohomology
(`AlgebraicTopology.borelCohomology`) with coefficients `M` in an abelian category over a ring
`k`. Statements are for single `G`-spaces (`A = ∅`), except (1.4), where `A` is a `G`-invariant
subset (`SubMulAction G X`), `A_G` is a subspace of `X_G`
(`TopComb.isEmbedding_borelMap_subMulActionIncl`) and `H*_G(X, A)` is the singular cohomology of
the pair `(X_G, A_G)` (`TopComb.borelPair`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti AlgebraicTopology TopComb
open scoped TensorProduct

namespace TomDieck

universe w v u

section Spaces

variable {G X : Type w} [Group G] [TopologicalSpace X] [MulAction G X]

/-- **Display (1.1)** (p. 177): the associated bundle `p_X : X_G = EG ×_G X → BG`,
`[e, x] ↦ [e]`. -/
theorem display_III_1_1 (e : universalGSpace G) (x : X) :
    borelBaseProj G X (borelMk G e x) = classifyingSpaceProj G e :=
  borelBaseProj_mk e x

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [Ring k] [Linear k C] (M : C)

/-- **Display (1.2)** (p. 177): `Hⁿ_G(X) = Hⁿ(EG ×_G X)`. -/
theorem display_III_1_2 (n : ℕ) :
    borelCohomology G X R k M n = (TopCat.of (borelSpace G X)).singularCohomology R k M n :=
  rfl

variable {R k M}

/-- **Display (1.3)** (p. 178): `H*_G` is a contravariant functor on `G`-maps (identities and
composites) which is `G`-homotopy invariant. -/
theorem display_III_1_3 {Y Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G Y] [MulAction G Z] (n : ℕ) :
    borelCohomologyMap (R := R) (k := k) (M := M) (EquivariantMap.id G X) n = 𝟙 _ ∧
      (∀ (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y),
        borelCohomologyMap (R := R) (k := k) (M := M) (g.comp f) n =
          borelCohomologyMap g n ≫ borelCohomologyMap f n) ∧
      ∀ {f₀ f₁ : EquivariantMap G X Y}, EquivariantHomotopic f₀ f₁ →
        borelCohomologyMap (R := R) (k := k) (M := M) f₀ n = borelCohomologyMap f₁ n :=
  ⟨borelCohomologyMap_id n, fun g f => borelCohomologyMap_comp g f n,
    fun h => h.borelCohomologyMap_eq n⟩

end Spaces

section Restriction

variable {G X : Type w} [Group G] [TopologicalSpace X] [MulAction G X]

/-- **Display (1.6)** (p. 179): the restriction `res^G_K : H*_G(X) → H*_K(X)` to a subgroup `K`
is induced by `EG ×_K X → EG ×_G X`, which lies over `Bi : BK → BG`. -/
theorem display_III_1_6 (K : Subgroup G) :
    (borelBaseProj G X).comp (borelChangeMap K.subtype (fun _ _ => rfl)) =
      K.subtype.classifyingSpaceMap.comp (borelBaseProj K X) :=
  borelBaseProj_comp_borelChangeMap _ _

/-- **Display (1.7)** (p. 179): `res^G_K(x y) = res^G_K(x) res^G_K(y)` for `x ∈ H*(BG)`,
`y ∈ H*_G(X)`; here `res^G_K(x) = (Bi)^* x` on `H*(BG)`. -/
theorem display_III_1_7 (k : Type w) [CommRing k] (M : ModuleCat.{w} k) (K : Subgroup G)
    (p q n : ℕ) (h : p + q = n)
    (c : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (α : borelCohomology G X (ModuleCat.of k k) k M q) :
    borelCohomologyChange (ModuleCat.of k k) k M K.subtype (fun _ _ => rfl) n
        (borelCupAction k M p q n h c α) =
      borelCupAction k M p q n h
        (TopCat.singularCohomologyMap (TopCat.ofHom K.subtype.classifyingSpaceMap) p c)
        (borelCohomologyChange (ModuleCat.of k k) k M K.subtype (fun _ _ => rfl) q α) :=
  borelCohomologyChange_borelCupAction k M K.subtype (fun _ _ => rfl) p q n h c α

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*}
  [Ring k] [Linear k C] {M : C}

/-- **Display (1.8)** (p. 179): `res^G_L = res^K_L ∘ res^G_K` for `L ⊆ K ⊆ G`; here `L` is a
subgroup of `K` and `res^G_L` is the restriction along the composite inclusion `L → K → G`. -/
theorem display_III_1_8 (K : Subgroup G) (L : Subgroup K) (n : ℕ) :
    borelCohomologyChange R k M K.subtype (X := X) (fun _ _ => rfl) n ≫
        borelCohomologyChange R k M L.subtype (fun _ _ => rfl) n =
      borelCohomologyChange R k M (K.subtype.comp L.subtype) (fun _ _ => rfl) n :=
  borelCohomologyChange_comp _ _ _ _ n

end Restriction

section Induction

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] (K : Subgroup G)
  (X : Type) [TopologicalSpace X] [MulAction K X] [ContinuousConstSMul K X]

/-- **Display (1.9)** (p. 179), induction: for a subgroup `K` of `G` and a `K`-space `X`, the map
`EK ×_K X → EG ×_G (G ×_K X)`, `[e, x] ↦ [e, [1, x]]` (`TopComb.borelInductionMap`), induces an
isomorphism `r : H*_G(G ×_K X; k) ≅ H*_K(X; k)`, and `r(x y) = res^G_K(x) r(y)` for
`x ∈ Hᵖ(BG; k)` and `y ∈ H^q_G(G ×_K X; M)`. Stated for a discrete group `G` and coefficients in a
field `k` (the module property for every `k`-module `M`). The book's isomorphism comes from the
canonical homeomorphism `EG ×_G (G ×_K X) ≅ EG ×_K X` (`TopComb.borelInductionHomeomorph`) and
`EG` as a model of `EK` (`TopComb.bijective_borelSubgroupModelMap`). -/
theorem display_III_1_9 (k : Type) [Field k] :
    (∀ n, Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (borelInductionMap K X)) n)) ∧
    ∀ (M : ModuleCat.{0} k) (p q n : ℕ) (h : p + q = n)
      (x : (TopCat.of (classifyingSpace G)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) p)
      (y : borelCohomology G (TwistedProduct K X) (ModuleCat.of k k) k M q),
      TopCat.singularCohomologyMap (TopCat.ofHom (borelInductionMap K X)) n
          (borelCupAction k M p q n h x y) =
        borelCupAction k M p q n h
          (TopCat.singularCohomologyMap (TopCat.ofHom K.subtype.classifyingSpaceMap) p x)
          (TopCat.singularCohomologyMap (TopCat.ofHom (borelInductionMap K X)) q y) :=
  ⟨bijective_borelInduction K X k,
    fun M p q n h x y => borelInduction_borelCupAction K X k M p q n h x y⟩

end Induction

section Free

variable {G X B : Type w} [Group G] [TopologicalSpace X] [TopologicalSpace B] [MulAction G X]
  {q : X → B}

/-- **Display (1.11)** (p. 180): for a free action, `H*_G(X) ≅ H*(X/G)`. Here the action is free
with quotient covering map `q : X → B` (for a finite group acting freely on a Hausdorff space,
`B = X/G`), coefficients are a field `k`, and the isomorphism is the pullback along the
projection `X_G → B`, `[e, x] ↦ q x`. -/
theorem display_III_1_11 (hq : IsQuotientCoveringMap q G) (k : Type w) [Field k] (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (borelQuotientProj hq)) n) :=
  bijective_borelCohomology_of_quotientCovering hq k n

end Free

section Pairs

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C) (k : Type*) [Ring k]
  [Linear k C] (M : C) (A : SubMulAction G X)

/-- **Display (1.4)** (p. 178): for a `G`-invariant subset `A ⊆ X`, `A_G` is a subspace of `X_G`
and the cohomology sequence
`⋯ → Hⁿ_G(X, A) → Hⁿ_G(X) → Hⁿ_G(A) → Hⁿ⁺¹_G(X, A) → ⋯` is exact. -/
theorem display_III_1_4 (n : ℕ) :
    Topology.IsEmbedding (borelMap (Volovikov.subMulActionIncl A)) ∧
      (ShortComplex.mk _ _ (borelRelToAbs_comp_borelRestrict R k M A n)).Exact ∧
      (ShortComplex.mk _ _ (borelRestrict_comp_borelConnecting R k M A n)).Exact ∧
      (ShortComplex.mk _ _ (borelConnecting_comp_borelRelToAbs R k M A n)).Exact :=
  ⟨isEmbedding_borelMap_subMulActionIncl A, borelPair_exact_space R k M A n,
    borelPair_exact_subspace R k M A n, borelPair_exact_relative R k M A n⟩

end Pairs

section Module

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (k : Type) [CommRing k] (M : ModuleCat.{0} k) (A : SubMulAction G X)

/-- **Display (1.5)** (p. 178), the `H*(BG)`-module structure of `H*_G(X, A)`: for
`x ∈ Hᵖ(BG; M)` and `y ∈ H^q_G(X, A; k)` the product `x y = p_X^*(x) ⌣ y ∈ Hᵖ⁺^q_G(X, A; M)`
(`TopPair.pullbackCup` along `p_X : X_G → BG`). The unit `1 ∈ H⁰(BG; k)` acts as the identity,
and `x (x' y) = (x x') y` for `x ∈ Hᵖ(BG; M)`, `x' ∈ H^q(BG; k)`. Stated for a `G`-invariant
subset `A` (the book also states the product pairing `H_G(X, A) ⊗ H_G(X, B) → H_G(X, A ∪ B)`,
not included here). -/
theorem display_III_1_5 :
    (∀ (n : ℕ) (y : (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n),
      (borelPair A).pullbackCup (ModuleCat.of k k) (TopCat.ofHom (borelBaseProj G X)) n 0 n
        (zero_add n) y (((TopCat.of (classifyingSpace G)).singularCochainComplex
          (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
          ((TopCat.of (classifyingSpace G)).constSingularCocycle k (𝟙 (ModuleCat.of k k)))) = y) ∧
    ∀ {p q n r s m : ℕ} (hpq : p + q = n) (hqr : q + r = s) (h : p + s = m) (h' : n + r = m)
      (y : (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r)
      (x' : (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) q)
      (x : (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k M p),
      (borelPair A).pullbackCup M (TopCat.ofHom (borelBaseProj G X)) s p m h
          ((borelPair A).pullbackCup (ModuleCat.of k k) (TopCat.ofHom (borelBaseProj G X)) r q s
            hqr y x') x =
        (borelPair A).pullbackCup M (TopCat.ofHom (borelBaseProj G X)) r n m h' y
          ((TopCat.of (classifyingSpace G)).singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
            (ρ_ M).hom p q n hpq x x') :=
  ⟨fun _ y ↦ TopPair.pullbackCup_one _ _ _ y,
    fun hpq hqr h h' y x' x ↦ TopPair.pullbackCup_pullbackCup _ _ hpq hqr h h' y x' x⟩

end Module

section TrivialAction

variable (k : Type) [Field k] {G X : Type} [Group G] [Finite G] [TopologicalSpace X]
  [MulAction G X]

/-- **The Künneth formula for trivial actions** (p. 180): if `G` acts trivially on `X`, then
`X_G = BG × X` and, with coefficients in a field `k`,
`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)`, `u ⊗ v ↦ pr₁^* u ⌣ pr₂^* v`, is bijective.
Stated for a finite group `G`. -/
theorem unnumbered_III_1_p180_kunneth (hX : ∀ (g : G) (x : X), g • x = x) (n : ℕ) :
    Function.Bijective (borelTrivialKunneth k hX n) :=
  bijective_borelTrivialKunneth k hX n

end TrivialAction

section LerayHirsch

variable (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] (k : Type) [CommRing k]

/-- The restriction `j* : Hⁿ_G(X; k) → Hⁿ(X; k)` to a fibre `X → X_G`, `x ↦ [e₀, x]`. -/
abbrev fiberRestriction (n : ℕ) :
    borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n →ₗ[k]
      (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  (TopCat.singularCohomologyMap (TopCat.ofHom (borelFiberIncl G X)) n).hom

/-- A **cohomology extension of the fibre** (1.12): `k`-linear maps
`t : Hⁿ(X; k) → Hⁿ_G(X; k)` of degree zero with `j* ∘ t = id`. -/
def IsCohomologyExtensionOfFiber
    (t : ∀ n, (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n →ₗ[k]
      borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n) : Prop :=
  ∀ n, fiberRestriction G X k n ∘ₗ t n = LinearMap.id

/-- **Definition (1.12)** (p. 180): `t` is a cohomology extension of the fibre if and only if
`j*(t(v)) = v` for every class `v ∈ H*(X; k)`. -/
theorem definition_III_1_12
    (t : ∀ n, (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n →ₗ[k]
      borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    IsCohomologyExtensionOfFiber G X k t ↔ ∀ n v, fiberRestriction G X k n (t n v) = v :=
  forall_congr' fun _ => LinearMap.ext_iff

/-- The map `φ_t` of (1.13) in degree `(p, q)`:
`Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)`, `u ⊗ v ↦ p_X^*(u) ⌣ t(v)`, `p + q = n`. -/
def lerayHirschMap
    (t : ∀ n, (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n →ₗ[k]
      borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n) (p q n : ℕ)
    (h : p + q = n) :
    (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p
        ⊗[k] (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q →ₗ[k]
      borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  TensorProduct.lift ((borelCupAction k (ModuleCat.of k k) p q n h).compl₂ (t q))

/-- **Display (1.13)** (p. 180): `φ_t(u ⊗ v) = p_X^*(u) ⌣ t(v)`, where the product of
`u ∈ Hᵖ(BG; k)` with `H*_G(X; k)` is the cup product with the pullback `p_X^*(u)` along
`p_X : X_G → BG` (`AlgebraicTopology.borelCupAction`). -/
theorem display_III_1_13
    (t : ∀ n, (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n →ₗ[k]
      borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n) (p q n : ℕ)
    (h : p + q = n) (u : (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) p)
    (v : (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) :
    lerayHirschMap G X k t p q n h (u ⊗ₜ v) =
      borelCupAction k (ModuleCat.of k k) p q n h u (t q v) := by
  rw [lerayHirschMap, TensorProduct.lift.tmul]
  rfl

end LerayHirsch

section LerayHirschTheorem

variable (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (k : Type) [Field k]

/-- **Proposition (1.14)** (p. 181), the Leray–Hirsch theorem: if `H*(X; k)` is finite
dimensional in each degree and `t` is a cohomology extension of the fibre, then
`φ_t : ⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)`, `u ⊗ v ↦ p_X^*(u) ⌣ t(v)`, is bijective
in every degree. Stated for a discrete group `G`, coefficients in a field `k` (the book: a
principal ideal domain `R` and `H*(X, A)` finitely generated free) and single spaces. -/
theorem proposition_III_1_14
    (t : ∀ n, (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n →ₗ[k]
      borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (ht : IsCohomologyExtensionOfFiber G X k t)
    (hX : ∀ q, Module.Finite k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) q)) (n : ℕ) :
    Function.Bijective (DirectSum.toModule k {pq : ℕ × ℕ // pq.1 + pq.2 = n} _
      fun pq ↦ lerayHirschMap G X k t pq.1.1 pq.1.2 n pq.2) :=
  bijective_borelLerayHirschTensor t (fun n v ↦ (definition_III_1_12 G X k t).1 ht n v) hX n

end LerayHirschTheorem

section NonhomologousToZero

variable (G X : Type w) [Group G] [TopologicalSpace X] [MulAction G X]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [Ring k] [Linear k C] (M : C)

/-- `X` is **totally nonhomologous to zero in `X_G`** (p. 181) if the restriction
`j* : H*_G(X) → H*(X)` to a fibre is surjective in every degree. -/
def IsTotallyNonhomologousToZero : Prop :=
  ∀ n, Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
    (TopCat.ofHom (borelFiberIncl G X)) n)

/-- **Display (1.15)** (p. 181): if `X` is totally nonhomologous to zero in `X_G` and `H*(X)` is
a free module, then a cohomology extension of the fibre exists: in every degree there is
`t : Hⁿ(X) → Hⁿ_G(X)` with `j* ∘ t = id`. -/
theorem display_III_1_15 (h : IsTotallyNonhomologousToZero G X R k M)
    (hfree : ∀ n, Module.Free k ((TopCat.of X).singularCohomology R k M n)) (n : ℕ) :
    ∃ t : (TopCat.of X).singularCohomology R k M n →ₗ[k]
        (TopCat.of (borelSpace G X)).singularCohomology R k M n,
      (TopCat.singularCohomologyMap (TopCat.ofHom (borelFiberIncl G X)) n).hom ∘ₗ t =
        LinearMap.id := by
  have := hfree n
  exact exists_rightInverse_of_surjective_projective _ (h n)

/-- **Display (1.16)** (p. 182): if `X` is totally nonhomologous to zero in `X_G`, then `G` acts
trivially on `H*(X)`: the translation `l_g : x ↦ g • x` induces the identity. -/
theorem display_III_1_16 [ContinuousConstSMul G X] (h : IsTotallyNonhomologousToZero G X R k M)
    (g : G) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom (smulMap (X := X) g))
      n = 𝟙 _ :=
  singularCohomologyMap_smulMap_eq_id_of_surjective R k M n (h n) g

end NonhomologousToZero

section Thom

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]

attribute [local instance] borelContinuousConstSMul

/-- **Display (1.10)** (p. 180), the Thom isomorphism: for a complex representation `V` of `G`
of dimension `n ≥ 1` there is a class `t ∈ H²ⁿ_G(V × X, V₀ × X; k)`, `V₀ = V ∖ {0}`, such that
`Hᵖ_G(X; M) → Hᵖ⁺²ⁿ_G(V × X, V₀ × X; M)`, `a ↦ pr^*a ⌣ t`, is bijective in every degree, for
every module `M` over the field `k`. Stated for the pair `(V × X, V₀ × X)` (the book:
`(DV × X, SV × X)`) and with the degree written `dim_ℝ V = 2n`. -/
theorem display_III_1_10 (k : Type) [Field k] (hV : 1 ≤ Module.finrank ℂ V) :
    Module.finrank ℝ V = 2 * Module.finrank ℂ V ∧
      ∃ t : (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) (Module.finrank ℝ V),
        ∀ (M : ModuleCat.{0} k) (p m : ℕ) (h : p + Module.finrank ℝ V = m),
          Function.Bijective ((borelPair (borelNonzero G X V)).pullbackCup M
            (TopCat.ofHom (borelMap (borelVecProj G X V))) _ p m h t) :=
  ⟨finrank_real_eq_two_mul_finrank_complex, exists_bijective_borelThom k hV⟩

end Thom

end TomDieck
