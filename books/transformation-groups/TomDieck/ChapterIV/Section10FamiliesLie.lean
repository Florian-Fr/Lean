module

public import TopComb.EquivariantHomotopy.RationalFamiliesLie.CohomologyTransfers
public import TopComb.EquivariantHomotopy.RationalFamiliesLie.PrintedConditions

/-!
# Chapter IV, Section 10. Localization and homology with families for compact Lie groups

T. tom Dieck, *Transformation Groups*, IV.(10.1)–(10.3), pp. 285–287, for a compact Lie group `G`.

* `h` is an additive equivariant homology theory on the pairs of `G`-spaces, and
  `h^U(X, A) = h(G/U × (X, A))` for closed subgroups `U` of `G`.
* `T : h.OrbitTransfers` is the structure of p. 285: `h(X, A)` is an `A(G)`-module, `h^U(X, A)` is
  an `A(U)`-module, and there are restrictions `r : h^U(X, A) → h^K(X, A)` for `K ⊆ U`; all data are
  natural in `(X, A)`, the action of `A(G)` commutes with the boundary homomorphisms, and (10.1) and
  (10.2) hold.
* `T.IsRestrictionCompatible`: the element `y ∈ A(G)` acts on `h(G/U × (X, A)) = h^U(X, A)` as its
  restriction `s(y) ∈ A(U)`. This condition is used on p. 287, where the action of `y` on
  `h(G/K × Z)` is expressed by `s(y) ∈ A(K)`. It is not a consequence of the conditions which are
  displayed on p. 285; see `remark_IV_10_3_compatibility_lie`.
* `E = (E₁, E₂)` is a pair of classifying spaces for the families `𝔉₁` and `𝔉₂` (`IsFamilyPair`),
  and `h[𝔉₁, 𝔉₂](X, A) = h(E × (X, A))`, the homology theory `h.relative E hE.halo`. For
  `𝔉₂ ⊆ 𝔉₁` such pairs exist (`isFamilyPair_familyPair`).
* `q(H, p)` is `LieBurnsideRing.primeIdeal H p`. The index `(p)` is the localization at the integers
  which are not divisible by `p`, for a prime number `p` or `p = 0`.

The only condition on the families is that `𝔉₁` consists of closed subgroups and contains the closed
subgroups of its members. The condition that `NH/H` is finite of order prime to `p` is not used in
(10.3); it is the condition for `[G/H] ∉ q(H, p)` (`recall_IV_10_3_lie`).

For finite groups and stable theories on pointed `G`-spaces see
`TomDieck.ChapterIV.Section10Families` and `TomDieck.ChapterIV.Section10Cohomology`. There the
actions and the restrictions are not part of the data: they are constructed from the transfers of
the theory.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopComb TopComb.GTopPair TopComb.LieBurnsideRing

namespace TomDieck

universe v

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **(10.1)**, p. 285: `r(x y) = s(x) r(y)` for `x ∈ A(U)`, `y ∈ h^U(X, A)`. -/
theorem display_IV_10_1_lie {h : GHomologyTheory.{v} G} (T : h.OrbitTransfers)
    {K U : SubgroupSpace G} (hKU : K.toSubgroup ≤ U.toSubgroup) (q : ℤ) (P : GTopPair G)
    (x : LieBurnsideRing U.toSubgroup) (y : (h.h q).obj (orbitProd U P)) :
    T.res hKU q P (T.orbitAct U q P x y) = T.orbitAct K q P (resOfLE hKU x) (T.res hKU q P y) :=
  T.res_orbitAct hKU q P x y

/-- **(10.2)**, p. 285: the composite `h^U(X, A) → h^K(X, A) → h^U(X, A)` of the restriction and the
homomorphism induced by `G/K → G/U` is multiplication by `[U/K] ∈ A(U)`. -/
theorem display_IV_10_2_lie {h : GHomologyTheory.{v} G} (T : h.OrbitTransfers)
    {K U : SubgroupSpace G} (hKU : K.toSubgroup ≤ U.toSubgroup) (q : ℤ) (P : GTopPair G)
    (x : (h.h q).obj (orbitProd U P)) :
    h.map q (orbitProdMap hKU P) (T.res hKU q P x) = T.orbitAct U q P (orbitIn K U) x :=
  T.map_orbitProdMap_res hKU q P x

/-- The remark in **(10.3)**, p. 286: `[G/H] ∉ q(H, p)` if `NH/H` is finite of order prime to `p`,
respectively finite for `p = 0`. -/
theorem recall_IV_10_3_lie (H : SubgroupSpace G) [Finite (NormalizerQuotient H.toSubgroup)] {p : ℕ}
    (hp : ¬ p ∣ Nat.card (NormalizerQuotient H.toSubgroup)) : orbit H ∉ primeIdeal H p := by
  rw [mem_primeIdeal, mark_orbit_self]
  exact fun h ↦ hp (Int.natCast_dvd_natCast.1 h)

section Proposition

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

/-- **Proposition (10.3)**, p. 286, for compact Lie groups. Let `h` be an additive homology theory
with transfers, let `𝔉₁` consist of closed subgroups and contain the closed subgroups of its
members, and let `q(K, p) = q(H, p)` for all `K ∈ 𝔉₁ ∖ 𝔉₂`, where `p` is a prime number or `0`.
Multiplication by `y ∉ q(H, p)` is an automorphism of the homology theory `h[𝔉₁, 𝔉₂]_(p)`, and the
canonical map `h[𝔉₁, 𝔉₂]_(p) → h[𝔉₁, 𝔉₂]_q`, `q = q(H, p)`, is an isomorphism. -/
theorem proposition_IV_10_3_lie {h : GHomologyTheory.{v} G} (T : h.OrbitTransfers)
    (hT : T.IsRestrictionCompatible) (hh : h.IsAdditive) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (hc : ∀ K ∈ 𝔉₁, IsClosed (K : Set G))
    (hle : ∀ K ∈ 𝔉₁, ∀ L ≤ K, IsClosed (L : Set G) → L ∈ 𝔉₁) {p : ℕ} (hp : p.Prime ∨ p = 0)
    {H : SubgroupSpace G} (hq : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ \ 𝔉₂ →
      primeIdeal K p = primeIdeal H p) :
    (∀ y ∉ primeIdeal H p, ∀ P, (((T.smulHom y).relative E hE.halo).localize
      (notDvdSubmonoid p hp)).IsIsoOn P) ∧
    ∀ (q : ℤ) (P : GTopPair G),
      letI := T.module q (GTopPair.prodPair E P)
      haveI := isPrime_primeIdeal H hp
      ∃ e : LocalizedModule (notDvdSubmonoid p hp) ((h.h q).obj (GTopPair.prodPair E P)) ≃+
          LocalizedModule (primeIdeal H p).primeCompl ((h.h q).obj (GTopPair.prodPair E P)),
        ∀ x, e (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 := by
  refine ⟨fun y hy P ↦ T.isIsoOn_localize_smulHom hT hh hE hc hle hp hq hy P, fun q P ↦ ?_⟩
  let := T.module q (GTopPair.prodPair E P)
  have := isPrime_primeIdeal H hp
  refine ⟨.ofBijective _ (T.bijective_localizedToLocalized hT hh hE hc hle hp hq q P), fun x ↦ ?_⟩
  exact congrArg (LocalizedModule.mk x) (Subtype.ext Int.cast_one)

/-- **Proposition (10.3)** for cohomology theories and compact Lie groups. Let `h` be an additive
cohomology theory with transfers, let the families satisfy the conditions of
`proposition_IV_10_3_lie`, and let the groups `h^q[𝔉₁, 𝔉₂](X, A)` have no torsion prime to `p`.
Multiplication by `y ∉ q(H, p)` is an automorphism of `h^q[𝔉₁, 𝔉₂](X, A)_(p)`, and the canonical map
`h^q[𝔉₁, 𝔉₂](X, A)_(p) → h^q[𝔉₁, 𝔉₂](X, A)_q`, `q = q(H, p)`, is an isomorphism. -/
theorem proposition_IV_10_3_cohomology_lie {h : GCohomologyTheory.{0, v} G} (T : h.OrbitTransfers)
    (hT : T.IsRestrictionCompatible) (hh : h.IsAdditive) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (hc : ∀ K ∈ 𝔉₁, IsClosed (K : Set G))
    (hle : ∀ K ∈ 𝔉₁, ∀ L ≤ K, IsClosed (L : Set G) → L ∈ 𝔉₁) {p : ℕ} (hp : p.Prime ∨ p = 0)
    {H : SubgroupSpace G} (hq : ∀ K : SubgroupSpace G, K.toSubgroup ∈ 𝔉₁ \ 𝔉₂ →
      primeIdeal K p = primeIdeal H p)
    (hD : ∀ q P, ∀ d ∈ notDvdSubmonoid p hp, ∀ x : (h.h q).obj (op (GTopPair.prodPair E P)),
      d • x = 0 → x = 0) (q : ℤ) (P : GTopPair G) :
    (∀ y ∉ primeIdeal H p, Function.Bijective (localizeHom (notDvdSubmonoid p hp)
      (T.act q (GTopPair.prodPair E P) y))) ∧
    letI := T.module q (GTopPair.prodPair E P)
    haveI := isPrime_primeIdeal H hp
    ∃ e : LocalizedModule (notDvdSubmonoid p hp) ((h.h q).obj (op (GTopPair.prodPair E P))) ≃+
        LocalizedModule (primeIdeal H p).primeCompl ((h.h q).obj (op (GTopPair.prodPair E P))),
      ∀ x, e (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 := by
  refine ⟨fun y hy ↦ T.bijective_localize_act hT hh hE hc hle hp hq hD hy q P, ?_⟩
  let := T.module q (GTopPair.prodPair E P)
  have := isPrime_primeIdeal H hp
  refine ⟨.ofBijective _ (T.bijective_localizedToLocalized hT hh hE hc hle hp hq hD q P),
    fun x ↦ ?_⟩
  exact congrArg (LocalizedModule.mk x) (Subtype.ext Int.cast_one)

end Proposition

/-- **The compatibility of the actions in (10.3).** Let `G` be a finite group with more than one
element, and let `p` be `0` or a prime number which does not divide the order of `G`. There are an
additive homology theory `h` and a structure `T` as on p. 285, with (10.1) and (10.2), such that for
`H = 1`, `𝔉₁ = {1}`, `𝔉₂ = ∅` multiplication by some `y ∉ q(H, p)` is not an automorphism of
`h[𝔉₁, 𝔉₂]_(p)`. So the condition `T.IsRestrictionCompatible` in `proposition_IV_10_3_lie` is not a
consequence of the other conditions. -/
theorem remark_IV_10_3_compatibility_lie {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [Finite G] [Nontrivial G]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {p : ℕ} (hp : p.Prime ∨ p = 0)
    (hpG : ¬ p ∣ Nat.card G) :
    ∃ (h : GHomologyTheory.{0} G) (T : h.OrbitTransfers), h.IsAdditive ∧
      ∀ (E : GTopPair G) (hE : IsFamilyPair {⊥} ∅ E),
        ∃ y ∉ primeIdeal (.mk ⊥ (isClosed_discrete _) : SubgroupSpace G) p,
          ¬ (((T.smulHom y).relative E hE.halo).localize (notDvdSubmonoid p hp)).IsIsoOn
            (ofSpace PUnit) :=
  GHomologyTheory.exists_orbitTransfers_not_isIsoOn hp hpG

end TomDieck
