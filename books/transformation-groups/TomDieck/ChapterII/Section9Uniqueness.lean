module

public import TopComb.Mackey.OrdinaryTheory.CircleQuotients
public import TopComb.Mackey.OrdinaryTheory.IndiscreteExample
public import TopComb.Mackey.OrdinaryTheory.InvertibleOrder
public import TopComb.Mackey.OrdinaryTheory.OrbitThom

/-!
# Chapter II, Section 9: uniqueness of ordinary theories, orbit spaces, and the Gysin sequence

T. tom Dieck, *Transformation Groups*, II §9: the uniqueness of ordinary theories (p. 161), (9.9)
(p. 165), (9.13) for `G`-complexes (p. 166), (9.14), (9.15) and the remark after it (p. 167), and
Exercise (9.16.4). The conventions for pairs of `G`-spaces and for equivariant theories are those of
`TomDieck.ChapterII.Section9Bredon`. In addition:

* Relative `G`-complexes `(X, A)` are given by `L : TopComb.RelGCWComplex G X A`, with
  `L.spacePair : GSpacePair G`; the group `G` is discrete, and finite from (9.9) on.
* `(orbitPair G).obj P` is the pair `(X/G, A/G)`, `P.toTopPair` is the underlying pair `(X, A)` of
  spaces, and `P.toOrbitPair : (X, A) → (X/G, A/G)` is the projection.
* The Mackey functor `M(S) = Abb(S/G, K)` of (9.8) is `MackeyFunctor.orbitFunctions G K`.
* `H^n(X, A; M)` for a module `M` over a commutative ring `R` is Tau Ceti's
  `TopPair.singularCohomology (ModuleCat.of R R) R M n`.
* In (9.14) and (9.15) the pair `(DV, SV)` is replaced by the homotopy equivalent pair `(V, V₀)`,
  `V₀ = V ∖ 0`: `(orbitPair G).obj (thomPair V P)` is `((X × V)/G, (X × V₀)/G)`. For the finite
  group `G` this is the pair `(V, V₀) ×_G X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Module TopComb TopComb.GSpacePair

namespace TomDieck

universe u w w'

variable {G : Type u} [Group G]

section Uniqueness

variable [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} (L : RelGCWComplex G C D)

/-- **Uniqueness of ordinary equivariant homology theories** (p. 161). A natural transformation of
ordinary theories which is an isomorphism of the coefficient systems `G/H ↦ h_0(G/H)` is an
isomorphism on finite relative `G`-complexes. -/
theorem uniqueness_II_9_homology {E : EquivariantHomologyTheory.{u, w} G}
    {E' : EquivariantHomologyTheory.{u, w'} G} (φ : EquivariantHomologyTheory.Transformation E E')
    (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)
    (h : ∀ H : Subgroup G, Function.Bijective (φ.app 0 (discrete (G ⧸ H))))
    [Finite (Σ n, L.cell n)] (q : ℤ) : Function.Bijective (φ.app q L.spacePair) :=
  φ.bijective_of_finite_ordinary L hE hE' h q

/-- **Uniqueness of ordinary equivariant cohomology theories** (p. 161), on finite relative
`G`-complexes. -/
theorem uniqueness_II_9_cohomology {E : EquivariantCohomologyTheory.{u, w} G}
    {E' : EquivariantCohomologyTheory.{u, w'} G}
    (φ : EquivariantCohomologyTheory.Transformation E E')
    (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)
    (h : ∀ H : Subgroup G, Function.Bijective (φ.app 0 (discrete (G ⧸ H))))
    [Finite (Σ n, L.cell n)] (q : ℤ) : Function.Bijective (φ.app q L.spacePair) :=
  φ.bijective_of_finite_ordinary L hE hE' h q

/-- **Uniqueness of additive ordinary equivariant homology theories** on finite-dimensional
relative `G`-complexes with any number of cells. -/
theorem uniqueness_II_9_homology_finiteDimensional {E : EquivariantHomologyTheory.{u, w} G}
    {E' : EquivariantHomologyTheory.{u, w'} G} (φ : EquivariantHomologyTheory.Transformation E E')
    (hE : E.IsOrdinary) (hE' : E'.IsOrdinary) (hA : E.IsAdditive) (hA' : E'.IsAdditive)
    (h : ∀ H : Subgroup G, Function.Bijective (φ.app 0 (discrete (G ⧸ H))))
    {N : ℕ} (hN : L.skeletonLT N = C) (q : ℤ) : Function.Bijective (φ.app q L.spacePair) :=
  φ.bijective_of_finiteDimensional_ordinary L hE hE' hA hA' hN h q

/-- **Uniqueness of additive ordinary equivariant cohomology theories** on finite-dimensional
relative `G`-complexes with any number of cells. -/
theorem uniqueness_II_9_cohomology_finiteDimensional {E : EquivariantCohomologyTheory.{u, w} G}
    {E' : EquivariantCohomologyTheory.{u, w'} G}
    (φ : EquivariantCohomologyTheory.Transformation E E')
    (hE : E.IsOrdinary) (hE' : E'.IsOrdinary) (hA : E.IsAdditive) (hA' : E'.IsAdditive)
    (h : ∀ H : Subgroup G, Function.Bijective (φ.app 0 (discrete (G ⧸ H))))
    {N : ℕ} (hN : L.skeletonLT N = C) (q : ℤ) : Function.Bijective (φ.app q L.spacePair) :=
  φ.bijective_of_finiteDimensional_ordinary L hE hE' hA hA' hN h q

end Uniqueness

section OrbitSpaces

variable [Finite G] (K : Type u) [AddCommGroup K] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (L : RelGCWComplex G C D)

/-- **(9.9)** (p. 165): `H_n(X, A; M) ≅ H_n(X/G, A/G; K)` for `M(S) = Abb(S/G, K)` and relative
`G`-complexes `(X, A)`. The isomorphism is given by a homomorphism for all pairs of `G`-spaces,
which is natural and part of the transformation `orbitTransformation K` of homology theories. -/
theorem display_II_9_9 (n : ℕ) :
    Function.Bijective (orbitHomologyHom K n L.spacePair) ∧
      ∀ P : GSpacePair G, (orbitTransformation K).app n P = orbitHomologyHom K n P :=
  ⟨bijective_orbitHomologyHom K L n, fun _ => rfl⟩

/-- **(9.9) for cohomology**: `H^n(X/G, A/G; K) ≅ H^n(X, A; M')` for relative `G`-complexes, where
`M'(S) = Hom(Abb(S/G, ℤ), K)`. -/
theorem display_II_9_9_cohomology (n : ℕ) :
    Function.Bijective (orbitCohomologyHom K n L.spacePair) :=
  bijective_orbitCohomologyHom K L n

/-- **(9.9) for cohomology**, with the Mackey functor `M(S) = Abb(S/G, K)` itself, if multiplication
by `|G|` is an isomorphism of `K`. -/
theorem display_II_9_9_cohomology_invertible (hK : Function.Bijective fun k : K => Nat.card G • k)
    (n : ℕ) : Function.Bijective (orbitCohomologyHomWeighted K n L.spacePair) :=
  bijective_orbitCohomologyHomWeighted K hK L n

/-- **(9.13) for cohomology and `G`-complexes** (p. 166). If multiplication by `|G|` is an
isomorphism of the module `M`, then `π^* : H^n(X/G, A/G; M) → H^n(X, A; M)` is injective, and its
image is the group of `G`-invariant elements. -/
theorem proposition_II_9_13_complexes {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (hM : Function.Bijective fun m : M => Nat.card G • m) (n : ℕ) :
    Function.Injective (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      L.spacePair.toOrbitPair n) ∧
    ∀ x : L.spacePair.toTopPair.singularCohomology (ModuleCat.of R R) R M n,
      (∃ y, TopPair.singularCohomologyMap L.spacePair.toOrbitPair n y = x) ↔
        ∀ g : G, TopPair.singularCohomologyMap (L.spacePair.translation g) n x = x :=
  ⟨injective_toOrbitPair (quasiIso_orbitComparison L IntLift) hM,
    mem_range_toOrbitPair_iff (quasiIso_orbitComparison L IntLift) hM⟩

end OrbitSpaces

/-- **Exercise (9.16.4)**, first question (p. 167): the isomorphism (9.9) for `G`-complexes. -/
theorem exercise_II_9_16_4 [Finite G] (K : Type u) [AddCommGroup K] [TopologicalSpace G]
    [DiscreteTopology G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} (L : RelGCWComplex G C D) (n : ℕ) :
    Nonempty (((MackeyFunctor.orbitFunctions G K).bredonHomology n).obj L.spacePair ≃+
      orbitHomology K n L.spacePair) :=
  ⟨orbitHomologyEquiv K L n⟩

/-- **Exercise (9.16.4)**, second question (p. 167): (9.9) does not extend to all `G`-spaces. For
two points with the indiscrete topology which are exchanged by the group with two elements and
`K = ℤ/2`, the groups `H_1(X; M)` and `H_1(X/G; K)` are not isomorphic. -/
theorem exercise_II_9_16_4_counterexample :
    IsEmpty (((MackeyFunctor.orbitFunctions SwapGroup (ZMod 2)).bredonHomology 1).obj swapPair ≃+
      orbitHomology (ZMod 2) 1 swapPair) :=
  isEmpty_equiv_swapPair

section Thom

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {R : Type u} [CommRing R]

variable (V R) in
/-- The group `H^{2n}(V, V₀; R)`, `2n = dim_ℝ V`, is generated by one element (p. 166). -/
theorem display_II_9_14_generator :
    ∃ w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) (finrank ℝ V),
      Submodule.span R {w} = ⊤ := by
  have : FiniteDimensional ℝ V := inferInstance
  exact TauCeti.exists_span_singularCohomology_complSingleton_eq_top
    (OpenPartialHomeomorph.refl V) (x := 0) (Set.mem_univ _)

variable [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousConstSMul G V] [Finite G]
  [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {C : Set X} (L : RelGCWComplex G C ∅) (hR : IsUnit (Nat.card G : R))
  (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) (finrank ℝ V))

variable (V) in
/-- The comparison of `C_*(-; Abb(?/G, ℤ))` with the chains of the orbit pair is a quasi-isomorphism
for `(X × V, X × V₀)`. -/
theorem display_II_9_14_comparison :
    QuasiIso ((orbitComparison G IntLift).app (thomPair V L.spacePair)) := by
  have := smulCommClass_real_of_complex (G := G) (V := V)
  exact quasiIso_orbitComparison_thomPair IntLift L

variable (V) in
/-- The class `t(X) ∈ H^{2n}((X × V)/G, (X × V₀)/G; R)` of (9.14) for a generator `w` of
`H^{2n}(V, V₀; R)`. -/
def thomClass_II_9_14 : ((orbitPair G).obj (thomPair V L.spacePair)).singularCohomology
    (ModuleCat.of R R) R (ModuleCat.of R R) (finrank ℝ V) :=
  orbitThomClass hR (display_II_9_14_comparison V L) w

/-- The class `t(X)` is the only one whose image under the projection
`(X × V, X × V₀) → ((X × V)/G, (X × V₀)/G)` is the pull-back of the generator `w` along
`(X × V, X × V₀) → (V, V₀)` (p. 167). -/
theorem display_II_9_14_class
    (t : ((orbitPair G).obj (thomPair V L.spacePair)).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) (finrank ℝ V)) :
    TopPair.singularCohomologyMap (thomPair V L.spacePair).toOrbitPair _ t =
      fibreClass L.spacePair w ↔ t = thomClass_II_9_14 V L hR w := by
  have hT := display_II_9_14_comparison V L
  constructor
  · intro ht
    exact (existsUnique_orbitThomClass hR hT w).unique ht (toOrbitPair_orbitThomClass hR hT w)
  · rintro rfl
    exact toOrbitPair_orbitThomClass hR hT w

/-- **(9.14)** (p. 167), for `A = ∅` and with `(V, V₀)` in place of `(DV, SV)`: let `V ≠ 0` be a
complex representation of real dimension `2n` of the finite group `G`, and let `|G|` be invertible
in the commutative ring `R`. For every `G`-complex `X` and every `R`-module `M` the homomorphism
`H^k(X/G; M) → H^{2n+k}((V, V₀) ×_G X; M)`, `a ↦ q^*a ⌣ t(X)`, is an isomorphism. -/
theorem display_II_9_14 (hV : 1 ≤ finrank ℂ V) (hw : Submodule.span R {w} = ⊤)
    (M : ModuleCat.{u} R) {k m : ℕ} (h : k + finrank ℝ V = m) :
    Function.Bijective (((orbitPair G).obj (thomPair V L.spacePair)).pullbackCup M
      (orbitProj V L.spacePair) _ k m h (thomClass_II_9_14 V L hR w)) :=
  bijective_orbitThomMap hR (display_II_9_14_comparison V L) M
    (quasiIso_orbitComparison L IntLift) (Set.eq_empty_of_forall_notMem fun _ h => h) hV w hw h

/-- The Euler class `e(X) ∈ H^{2n}(X/G; R)` of (9.15): the restriction of `t(X)` to
`H^{2n}((X × V)/G; R) ≅ H^{2n}(X/G; R)`. -/
def eulerClass_II_9_15 : (orbitSpace L.spacePair).singularCohomology (ModuleCat.of R R) R
    (ModuleCat.of R R) (finrank ℝ V) :=
  TopPair.eulerClass (orbitZero V L.spacePair) (thomClass_II_9_14 V L hR w)

/-- The image of the Euler class in `H^{2n}((X × V)/G; R)` is the restriction of `t(X)`. -/
theorem eulerClass_II_9_15_spec :
    TopCat.singularCohomologyMap (orbitProj V L.spacePair) _ (eulerClass_II_9_15 (V := V) L hR w) =
      ((orbitPair G).obj (thomPair V L.spacePair)).singularCohomologyπ _ R _ _
        (thomClass_II_9_14 V L hR w) :=
  orbitProj_orbitZero _ _ _

/-- **(9.15)** (p. 167), the exact Gysin sequence
`H^k(X/G) --e--> H^{k+2n}(X/G) --q^*--> H^{k+2n}(V₀ ×_G X) → H^{k+1}(X/G) --e--> H^{k+1+2n}(X/G)`
with values in an `R`-module `M`, under the hypotheses of `display_II_9_14`. The first map is the
cup product with the Euler class. -/
theorem display_II_9_15 (hV : 1 ≤ finrank ℂ V) (hw : Submodule.span R {w} = ⊤)
    (M : ModuleCat.{u} R) :
    let ht := fun k m (h : k + finrank ℝ V = m) => display_II_9_14 L hR w hV hw M h
    let e := TopPair.eulerCup M (orbitZero V L.spacePair) (thomClass_II_9_14 V L hR w)
    let q := TopPair.gysinRestrict (E := (orbitPair G).obj (thomPair V L.spacePair)) M
      (orbitProj V L.spacePair)
    (∀ k m (h : k + finrank ℝ V = m), Function.Exact (e k m h) (q m)) ∧
    (∀ m k (h : m + 1 = k + finrank ℝ V), Function.Exact (q m) (TopPair.gysinMap M ht m k h)) ∧
    ∀ m k (h : m + 1 = k + finrank ℝ V),
      Function.Exact (TopPair.gysinMap M ht m k h) (e k (m + 1) h.symm) :=
  ⟨fun k m h => TopPair.exact_eulerCup_gysinRestrict M (fun N => orbitZero_orbitProj N)
      (fun N => orbitProj_orbitZero N) (fun _ _ h => display_II_9_14 L hR w hV hw M h) k m h,
    fun m k h => TopPair.exact_gysinRestrict_gysinMap M (fun N => orbitProj_orbitZero N)
      (fun _ _ h => display_II_9_14 L hR w hV hw M h) m k h,
    fun m k h => TopPair.exact_gysinMap_eulerCup M (fun N => orbitZero_orbitProj N)
      (fun N => orbitProj_orbitZero N) (fun _ _ h => display_II_9_14 L hR w hV hw M h) m k h⟩

end Thom

section Circle

open TopComb.Cech

/-- **The remark after (9.15)** (p. 167), second part, for relative `S¹`-complexes of finite orbit
type and finite subgroups `G` of `S¹`: the projection induces isomorphisms
`H^n(X/G, A/G; ℚ) ≅ H^n(X, A; ℚ)`. The subgroup `μ_N ⊂ S¹` for which `S¹/μ_N` acts semifreely on
`X/μ_N` is given by `circle_exists_finite_subgroup_semifree`. -/
theorem remark_II_9_15_rational {X : Type} [TopologicalSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] {C D : Set X} (L : RelGCWComplex Circle C D)
    (hfin : (Set.range fun p : Σ n, L.cell n => L.isotropy p.1 p.2).Finite) (H : Subgroup Circle)
    [Finite H] (n : ℕ) :
    Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) (circlePair H.subtype L).toOrbitPair n) := by
  refine bijective_toOrbitPair_circle H.subtype L hfin (bijective_card_smul_of_isUnit ?_ _)
  exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- **The remark after (9.15)** (p. 167), both parts, for an `S¹`-complex of finite orbit type:
there is a finite subgroup `μ_N` of `S¹` such that `S¹/μ_N ≅ S¹` acts semifreely on `X/μ_N`, and
`H^*(X; ℚ) ≅ H^*(X/μ_N; ℚ)`. -/
theorem remark_II_9_15 {X : Type} [TopologicalSpace X] [T2Space X] [MulAction Circle X]
    [ContinuousSMul Circle X] (L : RelGCWComplex Circle (Set.univ : Set X) ∅)
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) :
    ∃ (N : ℕ) (_ : NeZero N), Finite (circleRoots N) ∧
      (∀ (z : Circle) (ξ : RootsQuot X N), ξ ∉ fixedPoints Circle (RootsQuot X N) →
        z • ξ = ξ → z = 1) ∧
      ∀ n, Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (circlePair (circleRoots N).subtype L).toOrbitPair n) := by
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  have hf := finite_circleRoots hN
  refine ⟨N, inferInstance, hf, fun z ξ hξ hz => rootsQuot_semifree hH z ξ hξ hz,
    remark_II_9_15_rational L (hfin.subset ?_) _⟩
  rintro _ ⟨⟨n, j⟩, rfl⟩
  exact ⟨_, L.stabilizer_charMap_center n j⟩

end Circle

end TomDieck
