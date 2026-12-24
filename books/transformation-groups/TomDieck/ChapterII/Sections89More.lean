module

public import TopComb.GCW.CellularComparison.BredonCochains
public import TopComb.GCW.CellularComparison.FreeCoefficients
public import TopComb.Mackey.RelativeThom.PairGysin
public import TomDieck.ChapterII.Section9Uniqueness

/-!
# Chapter II, Sections 8 and 9. Further results

T. tom Dieck, *Transformation Groups*, de Gruyter 1987.

Let `G` be a finite group and `(X, A)` a relatively free `G`-complex. The groups `𝔥ⁿ(X, A; M)` of
§3, display (3.3), are the cohomology groups of the equivariant cellular cochains
`Hom_{ℤG}(Hₙ(Xₙ, Xₙ₋₁), M)` for a `ℤG`-module `M`.

* p. 164: the Bredon cohomology `Hⁿ(X, A; M)` with coefficients in a Mackey functor `M` is
  `𝔥ⁿ(X, A; M(G))`, where `M(G)` is the `ℤG`-module given by the values of `M` on the `G`-maps
  `G → G` (`proposition_II_9_7_bredon`).
* (9.7) (i): `𝔥ⁿ(X, A; K[G]) ≅ Hⁿ(X, A; K)` for the permutation module `K[G]` of an abelian group
  `K` (`proposition_II_9_7_i`).
* (9.7) (ii): `𝔥ⁿ(X, A; M) ≅ Hⁿ(X/G, A/G; M)` for an abelian group `M` with trivial action
  (`proposition_II_9_7_ii`).

The groups on the right of (9.7) are relative singular cohomology groups. The isomorphisms (9.7) do
not use that the action on `X ∖ A` is free.

Let `V ≠ 0` be a complex representation of `G` of real dimension `2n`, `|G|` invertible in the
commutative ring `R`, `M` an `R`-module, and `(X, A)` a `G`-complex with a subcomplex. We use
`(V, V₀)`, `V₀ = V ∖ 0`, in place of `(DV, SV)`; then `(V, V₀) × (X, A)` is the pair
`(V × X, V × A ∪ V₀ × X)`.

* (9.14): `Hᵏ(X/G, A/G; M) ≅ H²ⁿ⁺ᵏ((V, V₀) ×_G (X, A); M)` (`thomHom_II_9_14_relative`,
  `display_II_9_14_relative`), given by lifting along the projection and multiplying with `t(X)`
  (`thomHom_II_9_14_relative_spec`, `thomHom_II_9_14_relative_unique`), and natural
  (`thomHom_II_9_14_relative_natural`).
* (9.15): the Gysin sequence of the pair `(X/G, A/G)` (`display_II_9_15_relative`); its first
  homomorphism is the multiplication with the Euler class `e(X)`
  (`eulerHom_II_9_15_relative_spec`).

The relative cup product needs open subsets. A class `a ∈ Hᵏ(X/G, A/G; M)` is therefore extended to
a class `b ∈ Hᵏ(X/G, U/G; M)` for an open invariant neighbourhood `U` of `A`, which is possible for
suitable `U` (`display_II_9_14_neighbourhood`); the value on `a` is the restriction of
`q^*b ⌣ t(X)`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory Topology MulAction Opposite TopComb

section Cellular

variable {G X : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (L : RelGCWComplex.{0, 0} G C D)

/-- **p. 164.** For a relatively free `G`-complex `(X, A)` and a Mackey functor `M`, the Bredon
cohomology `Hⁿ(X, A; M)` is the equivariant cellular cohomology `𝔥ⁿ(X, A; M(G))` of §3. -/
def proposition_II_9_7_bredon (hfree : ∀ x ∈ C, x ∉ D → stabilizer G x = ⊥)
    (M : MackeyFunctor.{0, 0, 0} G) (n : ℕ) :
    (M.bredonCohomology n).obj (op L.spacePair) ≃+
      L.cellularCohomology ℤ M.freeOrbitModule n :=
  L.bredonCellularEquiv M hfree n

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The action of `G` on `M(G)` is given by the restrictions along the right translations. -/
theorem proposition_II_9_7_module (M : MackeyFunctor.{0, 0, 0} G) (g : G)
    (x : M.obj (freeOrbitSet G).obj) :
    M.freeOrbitModule.ρ g x = M.pull (freeOrbitTranslation g).hom x :=
  M.freeOrbitModule_ρ g x

/-- **Proposition II (9.7)(i).** `𝔥ⁿ(X, A; K[G]) ≅ Hⁿ(X, A; K)` for the permutation module `K[G]` of
an abelian group `K`. -/
def proposition_II_9_7_i (K : Type) [AddCommGroup K] (n : ℕ) :
    L.cellularCohomology ℤ (permutationRep ℤ G K) n ≅
      (TopPair.ofInclusion (X := TopCat.of X) L.base_subset).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ K) n :=
  L.cellularCohomologyPermutationIso ℤ K n

/-- **Proposition II (9.7)(ii).** `𝔥ⁿ(X, A; M) ≅ Hⁿ(X/G, A/G; M)` for an abelian group `M` with
trivial action. -/
def proposition_II_9_7_ii (M : Type) [AddCommGroup M] (n : ℕ) :
    L.cellularCohomology ℤ (Rep.trivial ℤ G M) n ≅
      (TopPair.ofInclusion (X := TopCat.of (orbitRel.Quotient G X))
        (Set.image_mono (f := OrbitProjection.full G) L.base_subset)).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) n :=
  haveI : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  L.cellularCohomologyTrivialIso ℤ M n

end Cellular

section Thom

open GSpacePair Module

universe u

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousConstSMul G V] {R : Type u} [CommRing R]
  {X Y : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {K : RelGCWComplex G (Set.univ : Set X) ∅} {A : Set X}
  {L : RelGCWComplex G (Set.univ : Set Y) ∅} {B : Set Y} (hA : K.IsSubcomplex A ∅)
  (hB : L.IsSubcomplex B ∅) (hR : IsUnit (Nat.card G : R))
  (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) (finrank ℝ V))
  (M : ModuleCat.{u} R)

/-- The class `t(X) ∈ H²ⁿ((V × X)/G, (V₀ × X)/G; R)`, restricting to a given class `w` of
`H²ⁿ(V, V₀; R)`. -/
def thomClass_II_9_14_relative :
    ((orbitPair G).obj (thomPair V (subcomplexPair hA))).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) (finrank ℝ V) :=
  orbitThomClass hR (orbitComparable_subcomplex V hA).thomPair w

/-- **The homomorphism of (9.14) for a pair `(X, A)`** (p. 167),
`Hᵏ(X/G, A/G; M) → Hᵏ⁺²ⁿ((V, V₀) ×_G (X, A); M)`. -/
def thomHom_II_9_14_relative (k m : ℕ) (h : k + finrank ℝ V = m) :
    ((orbitPair G).obj (subcomplexPair hA)).singularCohomology (ModuleCat.of R R) R M k →ₗ[R]
      ((orbitPair G).obj (relThomPair V (subcomplexPair hA))).singularCohomology (ModuleCat.of R R)
        R M m :=
  pairThom hR (orbitComparable_subcomplex V hA) (nonempty_collarRetraction_subcomplex hA).some w M
    k m h

variable {k m : ℕ} (h : k + finrank ℝ V = m)

/-- The homomorphism of (9.14) is the lifting along the projection
`(V, V₀) ×_G (X, A) → (X/G, A/G)`, followed by the multiplication with `t(X)`: on the restriction of
`b ∈ Hᵏ(X/G, U/G; M)`, for an open invariant neighbourhood `U` of `A`, its value is the restriction
of `q^*b ⌣ t(X)`. -/
theorem thomHom_II_9_14_relative_spec (U : Set (subcomplexPair hA).carrier)
    (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hUo : IsOpen U) (hAU : (subcomplexPair hA).sub ⊆ U)
    (b : ((orbitPair G).obj ((subcomplexPair hA).replaceSub U hU)).singularCohomology
      (ModuleCat.of R R) R M k) :
    thomHom_II_9_14_relative hA hR w M k m h (TopPair.singularCohomologyMap
        ((orbitPair G).map ((subcomplexPair hA).toReplaceSub U hU hAU)) k b) =
      TopPair.singularCohomologyMap ((orbitPair G).map
        (relThomPairMap (V := V) ((subcomplexPair hA).toReplaceSub U hU hAU))) m
          (orbitRelThom (P := (subcomplexPair hA).replaceSub U hU) hR
            (orbitComparable_subcomplex V hA).thomPair w M hUo k m h b) :=
  pairThom_restrict hR _ _ w M h U hU hUo hAU b

omit [Finite G] in
/-- There is an open invariant neighbourhood `U` of `A` for which all classes of `Hᵏ(X/G, A/G; M)`
are restrictions of classes of `Hᵏ(X/G, U/G; M)`. -/
theorem display_II_9_14_neighbourhood :
    ∃ (U : Set (subcomplexPair hA).carrier) (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (_ : IsOpen U)
      (hAU : (subcomplexPair hA).sub ⊆ U), ∀ k,
      Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map ((subcomplexPair hA).toReplaceSub U hU hAU)) k) := by
  let r := (nonempty_collarRetraction_subcomplex hA).some
  exact ⟨r.nhd, r.smul_mem_nhd, r.isOpen_nhd, r.subset_nhd, fun k => r.surjective_restrict_nhd M k⟩

/-- The homomorphism of (9.14) is the only one with the property of
`thomHom_II_9_14_relative_spec`. -/
theorem thomHom_II_9_14_relative_unique
    (Φ : ((orbitPair G).obj (subcomplexPair hA)).singularCohomology (ModuleCat.of R R) R M k →ₗ[R]
      ((orbitPair G).obj (relThomPair V (subcomplexPair hA))).singularCohomology (ModuleCat.of R R)
        R M m)
    (hΦ : ∀ (U : Set (subcomplexPair hA).carrier) (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U)
      (hUo : IsOpen U) (hAU : (subcomplexPair hA).sub ⊆ U)
      (b : ((orbitPair G).obj ((subcomplexPair hA).replaceSub U hU)).singularCohomology
        (ModuleCat.of R R) R M k),
      Φ (TopPair.singularCohomologyMap
          ((orbitPair G).map ((subcomplexPair hA).toReplaceSub U hU hAU)) k b) =
        TopPair.singularCohomologyMap ((orbitPair G).map
          (relThomPairMap (V := V) ((subcomplexPair hA).toReplaceSub U hU hAU))) m
            (orbitRelThom (P := (subcomplexPair hA).replaceSub U hU) hR
              (orbitComparable_subcomplex V hA).thomPair w M hUo k m h b)) :
    Φ = thomHom_II_9_14_relative hA hR w M k m h :=
  (existsUnique_pairThom hR (orbitComparable_subcomplex V hA)
    (nonempty_collarRetraction_subcomplex hA).some w M h).unique hΦ
      (thomHom_II_9_14_relative_spec hA hR w M h)

/-- **(9.14)** (p. 167) for a `G`-complex `X` and a subcomplex `A`, with `(V, V₀)` in place of
`(DV, SV)`: `Hᵏ(X/G, A/G; M) ≅ H²ⁿ⁺ᵏ((V, V₀) ×_G (X, A); M)`. -/
theorem display_II_9_14_relative (hV : 1 ≤ finrank ℂ V) (hw : Submodule.span R {w} = ⊤) :
    Function.Bijective (thomHom_II_9_14_relative hA hR w M k m h) :=
  bijective_pairThom hR _ _ M hV w hw h

/-- The isomorphisms (9.14) are natural in the pair `(X, A)`. -/
theorem thomHom_II_9_14_relative_natural (f : subcomplexPair hA ⟶ subcomplexPair hB)
    (a : ((orbitPair G).obj (subcomplexPair hB)).singularCohomology (ModuleCat.of R R) R M k) :
    thomHom_II_9_14_relative hA hR w M k m h
        (TopPair.singularCohomologyMap ((orbitPair G).map f) k a) =
      TopPair.singularCohomologyMap ((orbitPair G).map (relThomPairMap (V := V) f)) m
        (thomHom_II_9_14_relative hB hR w M k m h a) :=
  pairThom_naturality hR _ (orbitComparable_subcomplex V hB) _ _ w M h f a

/-- The first homomorphism `Hᵏ(X/G, A/G; M) → Hᵏ⁺²ⁿ(X/G, A/G; M)` of (9.15) for a pair: the
homomorphism of (9.14), followed by the restriction to the zero section. -/
def eulerHom_II_9_15_relative (k m : ℕ) (h : k + finrank ℝ V = m) :
    ((orbitPair G).obj (subcomplexPair hA)).singularCohomology (ModuleCat.of R R) R M k →ₗ[R]
      ((orbitPair G).obj (subcomplexPair hA)).singularCohomology (ModuleCat.of R R) R M m :=
  pairEuler hR (orbitComparable_subcomplex V hA) (nonempty_collarRetraction_subcomplex hA).some w M
    k m h

/-- The first homomorphism of (9.15) is the multiplication with the Euler class
`e(X) ∈ H²ⁿ(X/G; R)`, the restriction of `t(X)` to the zero section: on the restriction of
`b ∈ Hᵏ(X/G, U/G; M)`, for an open invariant neighbourhood `U` of `A`, its value is the restriction
of `b ⌣ e(X)`. -/
theorem eulerHom_II_9_15_relative_spec (U : Set (subcomplexPair hA).carrier)
    (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hUo : IsOpen U) (hAU : (subcomplexPair hA).sub ⊆ U)
    (b : ((orbitPair G).obj ((subcomplexPair hA).replaceSub U hU)).singularCohomology
      (ModuleCat.of R R) R M k) :
    eulerHom_II_9_15_relative hA hR w M k m h (TopPair.singularCohomologyMap
        ((orbitPair G).map ((subcomplexPair hA).toReplaceSub U hU hAU)) k b) =
      TopPair.singularCohomologyMap
        ((orbitPair G).map ((subcomplexPair hA).toReplaceSub U hU hAU)) m
          (orbitCupRight (P := (subcomplexPair hA).replaceSub U hU) M hUo
            (TopPair.eulerClass (orbitZero V (subcomplexPair hA))
              (thomClass_II_9_14_relative hA hR w)) k m h b) :=
  pairEuler_restrict hR _ _ w M h U hU hUo hAU b

/-- **(9.15)** (p. 167) for a `G`-complex `X` and a subcomplex `A`, with `V₀` in place of `SV`: the
exact Gysin sequence
`Hᵏ(X/G, A/G) --e--> Hᵏ⁺²ⁿ(X/G, A/G) --q^*--> Hᵏ⁺²ⁿ(V₀ ×_G (X, A)) → Hᵏ⁺¹(X/G, A/G) --e-->`
with values in an `R`-module `M`. -/
theorem display_II_9_15_relative (hV : 1 ≤ finrank ℂ V) (hw : Submodule.span R {w} = ⊤) :
    let e := eulerHom_II_9_15_relative hA hR w M
    let q := pairGysinRestrict (subcomplexPair hA) M V
    ∃ δ : ∀ n k (_ : n + 1 = k + finrank ℝ V),
      ((orbitPair G).obj (prodSpace (PuncturedRep V) (subcomplexPair hA))).singularCohomology
        (ModuleCat.of R R) R M n →ₗ[R]
          ((orbitPair G).obj (subcomplexPair hA)).singularCohomology (ModuleCat.of R R) R M k,
      (∀ k m h, Function.Exact (e k m h) (q m)) ∧ (∀ n k h, Function.Exact (q n) (δ n k h)) ∧
        ∀ n k h, Function.Exact (δ n k h) (e k (n + 1) h.symm) :=
  ⟨pairGysinMap hR (orbitComparable_subcomplex V hA) (nonempty_collarRetraction_subcomplex hA).some
      w M fun _ _ h => display_II_9_14_relative hA hR w M h hV hw,
    exact_pairGysin hR _ _ w M _⟩

end Thom

end TomDieck
