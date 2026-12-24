module

public import TomDieck.ChapterIV.Section10FamiliesLie
public import TopComb.EquivariantHomotopy.StableTransfersLie.CohomologyTransfers
public import TopComb.EquivariantHomotopy.StableTransfersLie.PairTransfers

/-!
# Chapter IV, Section 10. The transfers in stable theories for compact Lie groups

T. tom Dieck, *Transformation Groups*, IV.10, p. 285: "In stable homology theories, the restriction
is induced by a transfer map II.8 associated to `G/K → G/U`." For a compact Lie group `G` the stable
theories are theories with transfers in the sense of p. 285, so that Proposition (10.3) applies to
them.

* `stablePairTheoryOver (le_refl (AdmissibleReps.continuous G)) K` is the homology theory
  `ω_nᴳ(K; (X, A)) = ω_nᴳ(K; C(A⁺ → X⁺))` on the pairs of `G`-spaces, for a compact Hausdorff
  pointed `G`-space `K`; for `K = S⁰` it is `stableHomotopyPairs G`, the equivariant stable homotopy
  groups `ω_nᴳ(X, A)`.
* `stablePairTheoryTransfers K` consists of the action of `A(G) ≅ ω₀ᴳ` by composition, the action of
  `A(U)` on `h^U(X, A) = h(G/U × (X, A))` by the isomorphism II.(6.9), and the restrictions
  `h^U(X, A) → h^K(X, A)`, which are the compositions with the stable `G`-maps
  `StableClassesOver.orbitTransfer`. The space `C(G/U × (X, A))` is a model of the induced space
  `G₊ ∧_U C(X, A)`, and the restriction of this stable map to `C(X, A)` is the transfer of the orbit
  `U/K`.
* `StableHomologyTheoryOver.orbitTransfers T a hT` and `StableCohomologyTheoryOver.orbitTransfers`
  are the transfers for general stable theories. The hypothesis `hT` is excision for the mapping
  cones of pairs; it is needed for a theory on pairs.

The statements for a homology theory with given transfers are in
`TomDieck.ChapterIV.Section10FamiliesLie`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopComb TopComb.GTopPair TopComb.LieBurnsideRing
  TopComb.StableClassesOver TopComb.PointedGSpace

namespace TomDieck

universe w

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-! ### The transfers in stable equivariant homotopy -/

section Homotopy

variable (K : PointedGSpace.{0} G) [CompactSpace K] [T2Space K] [ContinuousSMul G K]

/-- The sentence on p. 285: in stable equivariant homotopy the restriction
`h^U(X, A) → h^L(X, A)`, `L ⊆ U`, is the composition with the transfer map of `G/L → G/U`. -/
theorem display_IV_10_restriction_lie {L U : SubgroupSpace G} (hLU : L.toSubgroup ≤ U.toSubgroup)
    (n : ℤ) (P : GTopPair G) (x : GradedStableClassesOver (AdmissibleReps.continuous G) K.smul_pt
      (orbitProd U P).coneSpace.smul_pt n) :
    (stablePairTheoryTransfers K).res hLU n P x =
      GradedStableClassesOver.stableMap K.smul_pt (orbitTransfer P.coneSpace.smul_pt
        (isInduced_orbitConeMap U P) (orbitProd L P).coneSpace.smul_pt (orbitConeMap L P)) n x :=
  res_stablePairTheoryTransfers K hLU n P x

/-- **(10.1)**, p. 285, for stable equivariant homotopy: `r(x y) = s(x) r(y)` for `x ∈ A(U)` and
`y ∈ h^U(X, A)`, where `r` is induced by the transfer map. -/
theorem display_IV_10_1_stable_lie {L U : SubgroupSpace G} (hLU : L.toSubgroup ≤ U.toSubgroup)
    (n : ℤ) (P : GTopPair G) (x : LieBurnsideRing U.toSubgroup)
    (y : ((stablePairTheoryOver (le_refl (AdmissibleReps.continuous G)) K).h n).obj
      (orbitProd U P)) :
    (stablePairTheoryTransfers K).res hLU n P ((stablePairTheoryTransfers K).orbitAct U n P x y) =
      (stablePairTheoryTransfers K).orbitAct L n P (resOfLE hLU x)
        ((stablePairTheoryTransfers K).res hLU n P y) :=
  display_IV_10_1_lie _ hLU n P x y

/-- **(10.2)**, p. 285, for stable equivariant homotopy: the composite
`h^U(X, A) → h^L(X, A) → h^U(X, A)` of the homomorphisms induced by the transfer map and by
`G/L → G/U` is multiplication by `[U/L] ∈ A(U)`. -/
theorem display_IV_10_2_stable_lie {L U : SubgroupSpace G} (hLU : L.toSubgroup ≤ U.toSubgroup)
    (n : ℤ) (P : GTopPair G)
    (x : ((stablePairTheoryOver (le_refl (AdmissibleReps.continuous G)) K).h n).obj
      (orbitProd U P)) :
    (stablePairTheoryOver (le_refl (AdmissibleReps.continuous G)) K).map n (orbitProdMap hLU P)
        ((stablePairTheoryTransfers K).res hLU n P x) =
      (stablePairTheoryTransfers K).orbitAct U n P (orbitIn L U) x :=
  display_IV_10_2_lie _ hLU n P x

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

/-- **Proposition (10.3)**, p. 286, for stable equivariant homotopy `h = ω_*ᴳ(K; -)` of a compact
Lie group `G`. Let `𝔉₁` consist of closed subgroups and contain the closed subgroups of its members,
and let `q(L, p) = q(H, p)` for all `L ∈ 𝔉₁ ∖ 𝔉₂`, where `p` is a prime number or `0`.
Multiplication by `y ∉ q(H, p)` is an automorphism of the homology theory `h[𝔉₁, 𝔉₂]_(p)`, and the
canonical map `h[𝔉₁, 𝔉₂]_(p) → h[𝔉₁, 𝔉₂]_q`, `q = q(H, p)`, is an isomorphism. No condition on
transfers is needed. -/
theorem proposition_IV_10_3_stable_lie (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (hc : ∀ L ∈ 𝔉₁, IsClosed (L : Set G))
    (hle : ∀ L ∈ 𝔉₁, ∀ M ≤ L, IsClosed (M : Set G) → M ∈ 𝔉₁) {p : ℕ} (hp : p.Prime ∨ p = 0)
    {H : SubgroupSpace G} (hq : ∀ L : SubgroupSpace G, L.toSubgroup ∈ 𝔉₁ \ 𝔉₂ →
      primeIdeal L p = primeIdeal H p) :
    (∀ y ∉ primeIdeal H p, ∀ P, ((((stablePairTheoryTransfers K).smulHom y).relative E
      hE.halo).localize (notDvdSubmonoid p hp)).IsIsoOn P) ∧
    ∀ (n : ℤ) (P : GTopPair G),
      letI := (stablePairTheoryTransfers K).module n (GTopPair.prodPair E P)
      haveI := isPrime_primeIdeal H hp
      ∃ e : LocalizedModule (notDvdSubmonoid p hp)
          (((stablePairTheoryOver (le_refl (AdmissibleReps.continuous G)) K).h n).obj
            (GTopPair.prodPair E P)) ≃+
          LocalizedModule (primeIdeal H p).primeCompl
            (((stablePairTheoryOver (le_refl (AdmissibleReps.continuous G)) K).h n).obj
              (GTopPair.prodPair E P)),
        ∀ x, e (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 :=
  proposition_IV_10_3_lie _ (isRestrictionCompatible_stablePairTheoryTransfers K)
    (isAdditive_stablePairTheoryOver _ K) hE hc hle hp hq

/-- **Proposition (10.3)**, p. 286, for the equivariant stable homotopy groups `ω_nᴳ(X, A)` of a
compact Lie group `G`, the case `K = S⁰` of `proposition_IV_10_3_stable_lie`. -/
theorem proposition_IV_10_3_stableHomotopy_lie (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (hc : ∀ L ∈ 𝔉₁, IsClosed (L : Set G))
    (hle : ∀ L ∈ 𝔉₁, ∀ M ≤ L, IsClosed (M : Set G) → M ∈ 𝔉₁) {p : ℕ} (hp : p.Prime ∨ p = 0)
    {H : SubgroupSpace G} (hq : ∀ L : SubgroupSpace G, L.toSubgroup ∈ 𝔉₁ \ 𝔉₂ →
      primeIdeal L p = primeIdeal H p) :
    (∀ y ∉ primeIdeal H p, ∀ P, ((((stableHomotopyPairsTransfers G).smulHom y).relative E
      hE.halo).localize (notDvdSubmonoid p hp)).IsIsoOn P) ∧
    ∀ (n : ℤ) (P : GTopPair G),
      letI := (stableHomotopyPairsTransfers G).module n (GTopPair.prodPair E P)
      haveI := isPrime_primeIdeal H hp
      ∃ e : LocalizedModule (notDvdSubmonoid p hp)
          (((stableHomotopyPairs G).h n).obj (GTopPair.prodPair E P)) ≃+
          LocalizedModule (primeIdeal H p).primeCompl
            (((stableHomotopyPairs G).h n).obj (GTopPair.prodPair E P)),
        ∀ x, e (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 :=
  proposition_IV_10_3_lie _ (isRestrictionCompatible_stableHomotopyPairsTransfers G)
    (isAdditive_stableHomotopyPairs G) hE hc hle hp hq

end Homotopy

/-! ### Stable theories -/

section Theories

variable {A : Type*} [AddCommGroup A] {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

/-- **Proposition (10.3)**, p. 286, for a stable equivariant homology theory `T` of a compact Lie
group `G`, graded over a group `A`. The theory on pairs is `h_n(X, A) = T_{a+n}(C(A⁺ → X⁺))`. The
hypothesis `hT` is excision for the mapping cones of pairs, and `hh` is additivity. The structure
of p. 285 is constructed from the transfer maps. -/
theorem proposition_IV_10_3_theories_lie
    (T : StableHomologyTheoryOver.{0, 0, w} (AdmissibleReps.continuous G)
      (⊤ : ObjectProperty (PointedGSpace.{0} G)) A) (a : A) (hT : (T.unstable a).IsConeExcisive)
    (hh : (T.unstable a).IsAdditive) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (hc : ∀ L ∈ 𝔉₁, IsClosed (L : Set G))
    (hle : ∀ L ∈ 𝔉₁, ∀ M ≤ L, IsClosed (M : Set G) → M ∈ 𝔉₁) {p : ℕ} (hp : p.Prime ∨ p = 0)
    {H : SubgroupSpace G} (hq : ∀ L : SubgroupSpace G, L.toSubgroup ∈ 𝔉₁ \ 𝔉₂ →
      primeIdeal L p = primeIdeal H p) :
    (∀ y ∉ primeIdeal H p, ∀ P, ((((T.orbitTransfers a hT).smulHom y).relative E
      hE.halo).localize (notDvdSubmonoid p hp)).IsIsoOn P) ∧
    ∀ (n : ℤ) (P : GTopPair G),
      letI := (T.orbitTransfers a hT).module n (GTopPair.prodPair E P)
      haveI := isPrime_primeIdeal H hp
      ∃ e : LocalizedModule (notDvdSubmonoid p hp)
          ((((T.unstable a).pairTheory hT).h n).obj (GTopPair.prodPair E P)) ≃+
          LocalizedModule (primeIdeal H p).primeCompl
            ((((T.unstable a).pairTheory hT).h n).obj (GTopPair.prodPair E P)),
        ∀ x, e (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 :=
  proposition_IV_10_3_lie _ (T.isRestrictionCompatible_orbitTransfers a hT)
    (UnstableHomologyTheory.isAdditive_pairTheory hT hh) hE hc hle hp hq

/-- **Proposition (10.3)** for a stable equivariant cohomology theory `T` of a compact Lie group
`G`. The theory on pairs is `h^n(X, A) = T^{a+n}(C(A⁺ → X⁺))`. The hypothesis `hT` is excision for
the mapping cones of pairs, `hh` is additivity, and `hD` is the condition of
`proposition_IV_10_3_cohomology_lie` on the torsion. The transfers are constructed from the transfer
maps. -/
theorem proposition_IV_10_3_cohomologyTheories_lie
    (T : StableCohomologyTheoryOver.{0, 0, w} (AdmissibleReps.continuous G)
      (⊤ : ObjectProperty (PointedGSpace.{0} G)) A) (a : A) (hT : (T.unstable a).IsConeExcisive)
    (hh : ((T.unstable a).pairTheory hT).IsAdditive) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (hc : ∀ L ∈ 𝔉₁, IsClosed (L : Set G))
    (hle : ∀ L ∈ 𝔉₁, ∀ M ≤ L, IsClosed (M : Set G) → M ∈ 𝔉₁) {p : ℕ} (hp : p.Prime ∨ p = 0)
    {H : SubgroupSpace G} (hq : ∀ L : SubgroupSpace G, L.toSubgroup ∈ 𝔉₁ \ 𝔉₂ →
      primeIdeal L p = primeIdeal H p)
    (hD : ∀ n P, ∀ d ∈ notDvdSubmonoid p hp,
      ∀ x : (((T.unstable a).pairTheory hT).h n).obj (op (GTopPair.prodPair E P)),
        d • x = 0 → x = 0) (n : ℤ) (P : GTopPair G) :
    (∀ y ∉ primeIdeal H p, Function.Bijective (localizeHom (notDvdSubmonoid p hp)
      ((T.orbitTransfers a hT).act n (GTopPair.prodPair E P) y))) ∧
    letI := (T.orbitTransfers a hT).module n (GTopPair.prodPair E P)
    haveI := isPrime_primeIdeal H hp
    ∃ e : LocalizedModule (notDvdSubmonoid p hp)
        ((((T.unstable a).pairTheory hT).h n).obj (op (GTopPair.prodPair E P))) ≃+
        LocalizedModule (primeIdeal H p).primeCompl
          ((((T.unstable a).pairTheory hT).h n).obj (op (GTopPair.prodPair E P))),
      ∀ x, e (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 :=
  proposition_IV_10_3_cohomology_lie _ (T.isRestrictionCompatible_orbitTransfers a hT) hh hE hc hle
    hp hq hD n P

end Theories

end TomDieck
