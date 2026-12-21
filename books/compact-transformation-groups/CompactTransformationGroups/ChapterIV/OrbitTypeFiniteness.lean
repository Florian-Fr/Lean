module

public import TopComb.Cech.ClcInfinity
public import TopComb.Cech.Orientation
public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.OrbitTypeFiniteness

/-!
# Finiteness of the number of orbit types: Section IV.10

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Lemma IV.10.1 (p. 218), Corollary IV.10.2 (p. 219), Lemma IV.10.3 (pp. 219–220),
Theorem IV.10.4 (p. 220) and Theorem IV.10.5 (p. 221).

Encodings. `M` is a topological `n`-manifold: a Hausdorff, second countable space with charts to
`ℝⁿ` (`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`), with one-point compactification
`M⁺ = OnePoint M`, on which a group acting on `M` acts fixing `∞` (`TopComb.onePointMulAction`).
"`M` is orientable" is the Čech orientability `TopComb.Cech.IsOrientable ℤ n M`; the proofs of
Lemma IV.10.1 and Corollary IV.10.2 do not use it. "`M` has finite type" (each `Hᵢ(M; ℤ)`
finitely generated) is stated in the Čech form the proofs use, `TopComb.Cech.IsFiniteType M`:
each `Ȟⁱ(M⁺, ∞; ℤ)` is a finitely generated abelian group (for orientable `M` the two agree by
Poincaré duality, `Hᵢ(M; ℤ) ≅ Ȟⁿ⁻ⁱ(M⁺, ∞; ℤ)`). `Ȟⁱ(C, ∞; A)` for `C ⊆ M⁺` is the Čech
cohomology `TopComb.Cech.cohomology PUnit.{1} ↥C (Subtype.val ⁻¹' {∞}) A i`, and the map
`Ȟⁱ(C, ∞) → Ȟⁱ(C', ∞)` for `C' ⊆ C` is `TopComb.Cech.subsetRestrict {∞} _ i`, the map of the
inclusion; "trivial" means zero in every degree. A neighbourhood of `∞` is a member of `𝓝 ∞`;
the neighbourhood `C'` of Lemma IV.10.1 is compact. In Corollary IV.10.2, `ℤ_p` is both the
abelian group `TopComb.Cech.modCoeff p` and the field `TopComb.Smith.fieldCoeff (ZMod p)`, and
"uniformly in `p`" means that one `C'` serves every prime `p` and every degree `i`; in
Lemma IV.10.3 the coefficients are the field. In Lemma IV.10.3, `G = ℤ_p` is a group of prime
order `p` acting on `M` by homeomorphisms, the neighbourhoods `C₀ ⊇ ⋯ ⊇ C_{n+1}` are the first
`n + 2` terms of a sequence `C : ℕ → Set (OnePoint M)` (the hypotheses concern only these), and
`Cᵢ^G` is `Cᵢ ∩ (M⁺)^G`. A compact Lie group is a compact group with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space; a toral group is a compact connected
commutative Lie group. The action is locally smooth (`TopComb.IsLocallySmooth`). A finite
`p`-group in `G` is a finite subgroup `P` with `IsPGroup p P`; "`K` touches every component of
`M^P`" means that `K` meets the component `connectedComponentIn (fixedPoints P M) x` of every
point `x ∈ M^P`. The orbit types are the values of `TopComb.orbitTypeOf G`.
-/

@[expose] public section

open Set MulAction TopComb Topology

open scoped ContDiff Manifold Pointwise

namespace CompactTransformationGroups

universe u

/-- **Lemma IV.10.1** (p. 218). Let `M` be orientable and of finite type. If `C` is a compact
neighborhood of `∞` in `M⁺`, then there is a neighborhood `C' ⊆ C` of `∞` with
`Ȟ*(C, ∞; ℤ) → Ȟ*(C', ∞; ℤ)` trivial; that is, `M⁺` is clc at `∞`. -/
theorem lemma_IV_10_1 {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    (_hMo : Cech.IsOrientable ℤ n M) (hft : Cech.IsFiniteType M) {C : Set (OnePoint M)}
    (hC : IsCompact C) (hCi : C ∈ 𝓝 (OnePoint.infty : OnePoint M)) :
    ∃ (C' : Set (OnePoint M)) (hC'C : C' ⊆ C), IsCompact C' ∧
      C' ∈ 𝓝 (OnePoint.infty : OnePoint M) ∧
        ∀ i, Cech.subsetRestrict {OnePoint.infty} Cech.intCoeff.{u} i hC'C = 0 :=
  Cech.exists_subsetRestrict_eq_zero (Cech.isLocallyEuclidean_of_chartedSpace (n := n)) hft hC hCi

/-- **Corollary IV.10.2** (p. 219). The conclusion of Lemma IV.10.1 holds for coefficients in
`ℤ_p`, uniformly in `p`. -/
theorem corollary_IV_10_2 {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    (_hMo : Cech.IsOrientable ℤ n M) (hft : Cech.IsFiniteType M) {C : Set (OnePoint M)}
    (hC : IsCompact C) (hCi : C ∈ 𝓝 (OnePoint.infty : OnePoint M)) :
    ∃ (C' : Set (OnePoint M)) (hC'C : C' ⊆ C), IsCompact C' ∧
      C' ∈ 𝓝 (OnePoint.infty : OnePoint M) ∧ ∀ (p : ℕ) [Fact p.Prime] (i : ℕ),
        Cech.subsetRestrict {OnePoint.infty} (Cech.modCoeff.{u} p) i hC'C = 0 ∧
        Cech.subsetRestrict {OnePoint.infty} (Smith.fieldCoeff.{0, u} (ZMod p)) i hC'C = 0 :=
  Cech.exists_subsetRestrict_mod_eq_zero (Cech.isLocallyEuclidean_of_chartedSpace (n := n))
    hft hC hCi

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M]

/-- **Lemma IV.10.3** (pp. 219–220). Let `M` be an `n`-manifold. Suppose that `G = ℤ_p` acts on
`M` and that `C₀ ⊇ C₁ ⊇ ⋯ ⊇ C_{n+1}` are compact invariant neighborhoods of infinity in `M⁺` such
that `Ȟ*(Cᵢ, ∞; ℤ_p) → Ȟ*(Cᵢ₊₁, ∞; ℤ_p)` is trivial for all `i`. Then
`Ȟ*(C₀^G, ∞; ℤ_p) → Ȟ*(C_{n+1}^G, ∞; ℤ_p)` is trivial. -/
theorem lemma_IV_10_3 {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p)
    [MulAction G M] [ContinuousConstSMul G M] (C : ℕ → Set (OnePoint M))
    (hCc : ∀ i ≤ n + 1, IsCompact (C i)) (_hCi : ∀ i ≤ n + 1, C i ∈ 𝓝 (OnePoint.infty : OnePoint M))
    (hinv : ∀ i ≤ n + 1, ∀ g : G, g • C i ⊆ C i) (hmono : ∀ i ≤ n, C (i + 1) ⊆ C i)
    (hzero : ∀ i (hi : i ≤ n) (j : ℕ),
      Cech.subsetRestrict {OnePoint.infty} (Smith.fieldCoeff.{0, u} (ZMod p)) j (hmono i hi) = 0)
    (j : ℕ) (h : C (n + 1) ∩ fixedPoints G (OnePoint M) ⊆ C 0 ∩ fixedPoints G (OnePoint M)) :
    Cech.subsetRestrict {OnePoint.infty} (Smith.fieldCoeff.{0, u} (ZMod p)) j h = 0 := by
  let D : ℕ → Set (OnePoint M) := fun k => C (min k (n + 1))
  have key : ∀ {S T S' T' : Set (OnePoint M)} (h : S ⊆ T) (h' : S' ⊆ T') (j : ℕ), S = S' →
      T = T' → Cech.subsetRestrict {OnePoint.infty} (Smith.fieldCoeff.{0, u} (ZMod p)) j h = 0 →
      Cech.subsetRestrict {OnePoint.infty} (Smith.fieldCoeff.{0, u} (ZMod p)) j h' = 0 := by
    rintro S T _ _ h h' j rfl rfl h0
    exact h0
  have hD : ∀ k ≤ n + 1, D k = C k := fun k hk => congrArg C (Nat.min_eq_left hk)
  have hDmono : ∀ k, D (k + 1) ⊆ D k := fun k => by
    rcases le_or_gt k n with hk | hk
    · rw [hD k (by omega), hD (k + 1) (by omega)]
      exact hmono k hk
    · show C (min (k + 1) (n + 1)) ⊆ C (min k (n + 1))
      rw [Nat.min_eq_right (by omega : n + 1 ≤ k + 1), Nat.min_eq_right (by omega : n + 1 ≤ k)]
  have hle : D (n + 1) ∩ fixedPoints G (OnePoint M) ⊆ D 0 ∩ fixedPoints G (OnePoint M) := by
    rw [hD 0 (by omega), hD (n + 1) le_rfl]
    exact h
  refine key hle h j (by rw [hD (n + 1) le_rfl]) (by rw [hD 0 (by omega)]) ?_
  exact subsetRestrict_inter_fixedPoints_onePoint_eq_zero
    (Cech.isLocallyEuclidean_of_chartedSpace (n := n)) hG D
    (fun k => hCc _ (min_le_right _ _)) (fun k => hinv _ (min_le_right _ _)) hDmono
    (fun k hk j => key (hmono k hk) (hDmono k) j (hD (k + 1) (by omega)).symm
      (hD k (by omega)).symm (hzero k hk j)) hle j

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Theorem IV.10.4** (p. 220). Let `G` be a compact Lie group acting locally smoothly on the
orientable manifold `M` of finite type. Then there is a compact subset `K` of `M` which touches
every component of the fixed point set of every finite `p`-group in `G`, uniformly for all primes
`p`. -/
theorem theorem_IV_10_4 {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] [MulAction G M] [ContinuousSMul G M]
    (hM : IsLocallySmooth G M) (ho : Cech.IsOrientable ℤ n M) (hft : Cech.IsFiniteType M) :
    ∃ K : Set M, IsCompact K ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Subgroup G) [Finite P],
      IsPGroup p P → ∀ x ∈ fixedPoints P M,
        (K ∩ connectedComponentIn (fixedPoints P M) x).Nonempty :=
  exists_isCompact_inter_connectedComponentIn_fixedPoints_nonempty
    (Cech.isLocallyEuclidean_of_chartedSpace (n := n)) ho hft
    (isFiniteDimRealLieGroup_of_lieGroup I G) hM

/-- **Theorem IV.10.5** (p. 221). Let `T` be a toral group acting locally smoothly on the
orientable manifold `M` of finite type. Then `T` has only finitely many orbit types on `M`. -/
theorem theorem_IV_10_5 {T : Type*} [TopologicalSpace T] [ChartedSpace H T] [CommGroup T]
    [LieGroup I ∞ T] [CompactSpace T] [ConnectedSpace T] [MulAction T M] [ContinuousSMul T M]
    (hM : IsLocallySmooth T M) (ho : Cech.IsOrientable ℤ n M) (hft : Cech.IsFiniteType M) :
    (orbitTypeOf T '' (univ : Set M)).Finite :=
  finite_image_orbitTypeOf_of_isFiniteType (Cech.isLocallyEuclidean_of_chartedSpace (n := n)) ho
    hft (isFiniteDimRealLieGroup_of_lieGroup I T) hM

end CompactTransformationGroups
