module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.OddOrderFixed
public import TopComb.Cech.FixedSetCorollaries

/-!
# Fixed sets of maps of prime period: Theorem IV.2.1 to Corollary IV.2.5

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Theorem IV.2.1 (p. 175), Theorem IV.2.2 (p. 177) and Corollaries IV.2.3, IV.2.4 and
IV.2.5 (p. 178).

Encodings. `M` is a Hausdorff, second countable manifold modelled on `ℝⁿ`
(`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`), with a locally smooth action of `G`
(`TopComb.IsLocallySmooth`). Cohomology is Čech cohomology. "Orientable over `R`" is
`TopComb.Cech.IsOrientable R n M`; "a component `F` of `M^G` is an `r`-manifold" is
`TopComb.Cech.IsLocallyEuclidean r F` (every point has an open neighborhood in `F` homeomorphic
to `ℝʳ`). The fixed set is `MulAction.fixedPoints G M`, the component of `M^G` through `x` is
`connectedComponentIn (fixedPoints G M) x`, or `connectedComponent x` in the subspace `M^G`, and
`M* = M/G` is `MulAction.orbitRel.Quotient G M`. A finite group is a compact Lie group with the
discrete topology; a torus is a compact connected commutative Lie group (`LieGroup I ∞ T`). The
coefficients `ℤ_p` are the module `TopComb.Smith.fieldCoeff (ZMod p)`. A group of prime order
`p` is cyclic (`isCyclic_of_prime_card`), so "the cyclic group of order `p`" is a group `G` with
`Nat.card G = p`, and an involution is the action of a group of order `2`.

Readings. Theorem IV.2.1 for groups of odd order is stated for solvable groups (every group of
odd order is solvable by the Feit–Thompson theorem, which is not formalized). Theorem IV.2.2 and
Corollary IV.2.5 are stated for connected `M` and a nontrivial action; Corollaries IV.2.3 and
IV.2.4 are stated for `n > 0`. In Theorem IV.2.2 the components `F₁, …, F_k` of dimension `r`
are indexed by their points, and a class `λᵢ ∈ Ȟʳ(Fᵢ; ℤ_p)` is a class of `Ȟʳ(M^G; ℤ_p)` whose
restriction to `Fᵢ` is nonzero and whose restriction to every other component vanishes. In
Corollary IV.2.4 "only isolated fixed points" is the discrete topology on `M^G`, and the
conclusion includes the finiteness of `M^G`. In Corollary IV.2.5 a retraction of `M*` onto `F`
(embedded in `M*` by the orbit map) is a map `ρ : M* → M` with values in `F` and `ρ(π(z)) = z`
for `z ∈ F`.
-/

@[expose] public section

open Set MulAction TopComb

open scoped ContDiff Manifold

namespace CompactTransformationGroups

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M]

/-- **Theorem IV.2.1, groups of odd order** (p. 175). If a finite group `G` of odd order acts
locally smoothly on an orientable `n`-manifold `M`, then each component of `M^G` is an orientable
manifold. Stated for solvable `G`; every group of odd order is solvable (Feit–Thompson). -/
theorem theorem_IV_2_1 {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G)) [MulAction G M]
    [ContinuousSMul G M] (hM : IsLocallySmooth G M) (ho : Cech.IsOrientable ℤ n M) {x : M}
    (hx : x ∈ fixedPoints G M) :
    ∃ r ≤ n, Cech.IsLocallyEuclidean r (connectedComponentIn (fixedPoints G M) x) ∧
      Cech.IsOrientable ℤ r (connectedComponentIn (fixedPoints G M) x) := by
  have hE : Cech.IsLocallyEuclidean n M := Cech.isLocallyEuclidean_of_chartedSpace
  have := hE.locallyCompactSpace
  have hNo := hE.isOpen_connectedComponent x
  exact exists_isOrientable_connectedComponentIn_fixedPoints_of_odd
    ⟨isClosed_connectedComponent, hNo⟩ isPreconnected_connectedComponent (hE.subtype hNo)
    (ho.subtype hNo) hodd (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G) hM hx
    mem_connectedComponent

/-- **Theorem IV.2.1, tori** (p. 175). If a torus `T` acts locally smoothly on an orientable
`n`-manifold `M`, then each component of `M^T` is an orientable manifold. -/
theorem theorem_IV_2_1_torus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {T : Type*} [TopologicalSpace T] [ChartedSpace H T] [CommGroup T] [LieGroup I ∞ T]
    [CompactSpace T] [ConnectedSpace T] [MulAction T M] [ContinuousSMul T M]
    (hM : IsLocallySmooth T M) (ho : Cech.IsOrientable ℤ n M) {x : M}
    (hx : x ∈ fixedPoints T M) :
    ∃ r ≤ n, Cech.IsLocallyEuclidean r (connectedComponentIn (fixedPoints T M) x) ∧
      Cech.IsOrientable ℤ r (connectedComponentIn (fixedPoints T M) x) := by
  have hE : Cech.IsLocallyEuclidean n M := Cech.isLocallyEuclidean_of_chartedSpace
  have := hE.locallyCompactSpace
  have hNo := hE.isOpen_connectedComponent x
  exact exists_isOrientable_connectedComponentIn_fixedPoints_torus
    ⟨isClosed_connectedComponent, hNo⟩ isPreconnected_connectedComponent (hE.subtype hNo)
    (ho.subtype hNo) (isFiniteDimRealLieGroup_of_lieGroup I T) hM hx mem_connectedComponent

/-- A group of prime order is finite and cyclic. -/
private theorem exists_generator_of_card_eq_prime {p : ℕ} {G : Type*} [Group G] (hp : p.Prime)
    (hG : Nat.card G = p) :
    Finite G ∧ ∃ g : G, ∀ h : G, h ∈ Subgroup.zpowers g := by
  have : Fact p.Prime := ⟨hp⟩
  have := isCyclic_of_prime_card hG
  exact ⟨Nat.finite_of_card_ne_zero (hG ▸ hp.ne_zero), IsCyclic.exists_generator⟩

section PrimePeriod

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]
  [ContinuousSMul G M]

/-- **Theorem IV.2.2** (p. 177). Let `M` be a compact `n`-manifold, orientable over `ℤ_p`, on
which the cyclic group `G` of prime order `p` acts locally smoothly. Then `M^G` is homologous to
`0` mod `p` in `M* = M/G`: for every `r`, there are classes `λ_x ∈ Ȟʳ(M^G; ℤ_p)`, one for each
point `x` of a component `F_x` of `M^G` of dimension `r`, nonzero on `F_x` and zero on the other
components, such that if `∑ a_x λ_x` (over finitely many such `x`) is in the image of
`Ȟʳ(M*; ℤ_p) → Ȟʳ(M^G; ℤ_p)`, then `∑ a_x = 0` in `ℤ_p`. Stated for connected `M` and a
nontrivial action. -/
theorem theorem_IV_2_2 (hG : Nat.card G = p) [CompactSpace M] [ConnectedSpace M]
    (hM : IsLocallySmooth G M) (ho : Cech.IsOrientable (ZMod p) n M)
    (hnt : fixedPoints G M ≠ univ) (r : ℕ) :
    ∃ l : fixedPoints G M →
        Cech.cohomology PUnit.{1} (fixedPoints G M) ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) r,
      (∀ x, Cech.IsLocallyEuclidean r (connectedComponent x) →
        (Cech.cohomologyRestriction (connectedComponent x) _ r).hom (l x) ≠ 0 ∧
        ∀ y, connectedComponent y ≠ connectedComponent x →
          (Cech.cohomologyRestriction (connectedComponent y) _ r).hom (l x) = 0) ∧
      ∀ (s : Finset (fixedPoints G M)) (a : fixedPoints G M → ZMod p),
        (∀ x ∈ s, Cech.IsLocallyEuclidean r (connectedComponent x)) →
        ∑ x ∈ s, a x • l x ∈ range (Cech.cohomologyMap (G := PUnit.{1}) .rel
          (Smith.fieldCoeff.{0, u} (ZMod p)) r
          (continuous_quotient_mk'.comp continuous_subtype_val :
            Continuous fun z : fixedPoints G M => Quotient.mk (orbitRel G M) (z : M))
          (fun _ _ => rfl) (empty_subset (_ ⁻¹' (∅ : Set (orbitRel.Quotient G M))))).hom →
        ∑ x ∈ s, a x = 0 := by
  obtain ⟨_, g, hg⟩ := exists_generator_of_card_eq_prime Fact.out hG
  exact Cech.exists_fixedPoints_homologous_zero hG hg hM.hasLinearFixedCells
    Cech.isLocallyEuclidean_of_chartedSpace ho hnt r

/-- **Corollary IV.2.3** (p. 178). If `M` is a compact `n`-manifold, orientable over `ℤ_p`, then
there is no locally smooth action of a cyclic group `G` of prime order `p` on `M` having
precisely one fixed point. Stated for `n > 0`. -/
theorem corollary_IV_2_3 (hG : Nat.card G = p) [CompactSpace M] (hn : 0 < n)
    (hM : IsLocallySmooth G M) (ho : Cech.IsOrientable (ZMod p) n M) (x₀ : M) :
    fixedPoints G M ≠ {x₀} := by
  obtain ⟨_, g, hg⟩ := exists_generator_of_card_eq_prime Fact.out hG
  exact Cech.fixedPoints_ne_singleton hG hg hM.hasLinearFixedCells hn
    Cech.isLocallyEuclidean_of_chartedSpace ho x₀

/-- **Corollary IV.2.4** (p. 178). If `M` is a compact `n`-manifold and `T` is a locally smooth
involution on `M` (an action of a group `G` of order `2`) having only isolated fixed points, then
the number of fixed points is finite and even. Stated for `n > 0`. -/
theorem corollary_IV_2_4 (hG : Nat.card G = 2) [CompactSpace M] (hn : 0 < n)
    (hM : IsLocallySmooth G M) [DiscreteTopology (fixedPoints G M)] :
    Finite (fixedPoints G M) ∧ Even (Nat.card (fixedPoints G M)) := by
  obtain ⟨_, g, hg⟩ := exists_generator_of_card_eq_prime Nat.prime_two hG
  exact Cech.even_card_fixedPoints hG hg hM.hasLinearFixedCells hn
    Cech.isLocallyEuclidean_of_chartedSpace

/-- **Corollary IV.2.5** (p. 178). Let `M` be a compact `n`-manifold, orientable over `ℤ_p`, with
a locally smooth action of the cyclic group `G` of prime order `p`, let `r` be the maximum
dimension of the components of `M^G` and suppose that `M^G` has just one component `F` of
dimension `r`. Then `F` is not a retract of `M*`: there is no map `ρ : M* → M` with values in
`F` such that `ρ(π(z)) = z` for `z ∈ F`. Stated for connected `M` and a nontrivial action. -/
theorem corollary_IV_2_5 (hG : Nat.card G = p) [CompactSpace M] [ConnectedSpace M]
    (hM : IsLocallySmooth G M) (ho : Cech.IsOrientable (ZMod p) n M)
    (hnt : fixedPoints G M ≠ univ) {x : M} (hx : x ∈ fixedPoints G M) {r : ℕ}
    (hF : Cech.IsLocallyEuclidean r (connectedComponentIn (fixedPoints G M) x))
    (hmax : ∀ y ∈ fixedPoints G M, ∀ k,
      Cech.IsLocallyEuclidean k (connectedComponentIn (fixedPoints G M) y) → k ≤ r)
    (huniq : ∀ y ∈ fixedPoints G M,
      Cech.IsLocallyEuclidean r (connectedComponentIn (fixedPoints G M) y) →
        connectedComponentIn (fixedPoints G M) y = connectedComponentIn (fixedPoints G M) x) :
    ¬∃ ρ : orbitRel.Quotient G M → M, Continuous ρ ∧
      (∀ q, ρ q ∈ connectedComponentIn (fixedPoints G M) x) ∧
      ∀ z ∈ connectedComponentIn (fixedPoints G M) x, ρ (Quotient.mk (orbitRel G M) z) = z := by
  obtain ⟨_, g, hg⟩ := exists_generator_of_card_eq_prime Fact.out hG
  rintro ⟨ρ, hρc, hρF, hρ⟩
  have hdim : ∀ y (hy : y ∈ fixedPoints G M) k,
      Cech.IsLocallyEuclidean k (connectedComponentIn (fixedPoints G M) y) ↔
        Cech.IsLocallyEuclidean k (connectedComponent (⟨y, hy⟩ : fixedPoints G M)) :=
    fun y hy k => ⟨fun h => h.homeomorph (connectedComponentHomeomorph hy).symm,
      fun h => h.homeomorph (connectedComponentHomeomorph hy)⟩
  refine Cech.not_exists_retraction_connectedComponent hG hg hM.hasLinearFixedCells
    Cech.isLocallyEuclidean_of_chartedSpace ho hnt (x := ⟨x, hx⟩) ((hdim x hx r).1 hF)
    (fun y k hk => hmax y y.2 k ((hdim y y.2 k).2 hk)) (fun y hy => ?_)
    ⟨ρ, hρc, fun q => connectedComponentIn_eq_image hx ▸ hρF q,
      fun z hz => hρ z (connectedComponentIn_eq_image hx ▸ mem_image_of_mem _ hz)⟩
  have h := huniq y y.2 ((hdim y y.2 r).2 hy)
  rw [connectedComponentIn_eq_image y.2, connectedComponentIn_eq_image hx] at h
  exact Subtype.val_injective.image_injective h

end PrimePeriod

end CompactTransformationGroups
