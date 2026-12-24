module

public import TopComb.BurnsideRingLie.KTheoryLocalization.BundleSplitting
public import TopComb.BurnsideRingLie.KTheoryLocalization.FiniteComparison
public import TopComb.BurnsideRingLie.KTheoryLocalization.VectorBundleK

/-!
# Chapter IV, Section 10: localization of equivariant K-theory for compact Lie groups

T. tom Dieck, *Transformation Groups*, pp. 288–292: the definition (10.18), Proposition (10.20) and
Corollary (10.21) in degree zero, for a compact Lie group `G`.

* `A(G)` is `TopComb.LieBurnsideRing G`, and `q(H, p)` is `LieBurnsideRing.primeIdeal H p`.
* `R(G)` is `contRepRing ℂ G`, the Grothendieck ring of the continuous finite-dimensional complex
  representations. It is an algebra over `A(G)` by the equivariant Euler characteristic `χ_G`.
* `H_p` is `H.residual p`, the smallest normal subgroup of `H` such that `H/H_p` is a finite
  `p`-group. `C(p)` is `regularCartanClasses G p`, the set of the conjugacy classes `(S)` of
  `p`-regular Cartan subgroups; `c.rep` is a chosen subgroup in the class `c`.
* `K_G(X)` is `EquivariantK G X`, the Grothendieck ring of the bundles which are given as
  equivariant retracts of product bundles `X × V` with a continuous representation `V`. For a
  compact Hausdorff space `X` these are all complex `G`-vector bundles
  (`equivariantK_IV_10_lie`, after G. Segal).
* `M_(p)` is the localization at the integers prime to `p`, `integersPrimeTo (LieBurnsideRing G) p`.

Proposition (10.20) is proved for all closed subgroups `H` for which the Weyl group of `H_p` is
finite, in particular if the Weyl group of `H` is finite of order prime to `p`; every ideal
`q(H, p)` is given by such a subgroup (`residual_primeIdeal_IV_10_lie`).
For infinite groups `G` a condition of this kind is necessary: `example_IV_10_20_trivial_lie` and
`example_IV_10_20_dihedral_lie`.
`proposition_IV_10_20_general_lie` is a version without a condition.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.BurnsideRing TopComb.LieBurnsideRing CategoryTheory TauCeti Topology

namespace TomDieck

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-! ### Cartan subgroups and residual subgroups -/

omit [T2Space G] in
/-- **IV(10.18)** for compact Lie groups. A closed subgroup `S` is a Cartan subgroup if it is
topologically cyclic and `NS/S` is finite. It is `p`-regular if the number of its components is
prime to `p`; equivalently, `S_p = S`. -/
theorem definition_IV_10_18_lie (S : SubgroupSpace G) (p : ℕ) [Fact p.Prime] :
    (IsCartanSubgroup S.toSubgroup ↔
      Finite (NormalizerQuotient S.toSubgroup) ∧ IsTopologicallyCyclic S.toSubgroup) ∧
    (IsPRegularCartan p S.toSubgroup ↔
      IsCartanSubgroup S.toSubgroup ∧ ¬ p ∣ Nat.card (ConnectedComponents S.toSubgroup)) ∧
    (IsPRegularCartan p S.toSubgroup ↔ IsCartanSubgroup S.toSubgroup ∧ S.residual p = S) :=
  ⟨and_iff_right S.isClosed, Iff.rfl,
    fun h => ⟨h.1, (isPRegularCartan_iff_residual_eq_self p h.1).1 h⟩,
    fun h => (isPRegularCartan_iff_residual_eq_self p h.1).2 h.2⟩

omit [T2Space G] in
/-- **The subgroup `H_p`** (p. 291) of a closed subgroup `H` of a compact Lie group: it is closed
and normal in `H`, its index is a power of `p`, and it is contained in all normal subgroups of `H`
whose index is a power of `p`. -/
theorem residual_IV_10_lie (H : SubgroupSpace G) (p : ℕ) [Fact p.Prime] :
    IsClosed ((H.residual p).toSubgroup : Set G) ∧
      IsLeast {N : Subgroup G | N ≤ H.toSubgroup ∧
        H.toSubgroup ≤ Subgroup.normalizer (N : Set G) ∧ ∃ k, N.relIndex H.toSubgroup = p ^ k}
        (H.residual p).toSubgroup := by
  refine ⟨(H.residual p).isClosed, ?_⟩
  convert H.isLeast_residual p using 1
  ext N
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.le, h.le_normalizer, h.exists_relIndex_eq⟩⟩

/-- `q(H_p, p) = q(H, p)`. If `NH/H` is finite of order prime to `p`, then the Weyl group of `H_p`
is finite. Every ideal `q(K, p)` is the ideal `q(H, p)` of a closed subgroup `H` with this
property. -/
theorem residual_primeIdeal_IV_10_lie (H : SubgroupSpace G) (p : ℕ) [Fact p.Prime] :
    primeIdeal (H.residual p) p = primeIdeal H p ∧
      (Finite (NormalizerQuotient H.toSubgroup) →
        ¬ p ∣ Nat.card (NormalizerQuotient H.toSubgroup) →
          Finite (NormalizerQuotient (H.residual p).toSubgroup)) ∧
      ∃ K : SubgroupSpace G, primeIdeal K p = primeIdeal H p ∧
        Finite (NormalizerQuotient K.toSubgroup) ∧
          ¬ p ∣ Nat.card (NormalizerQuotient K.toSubgroup) :=
  ⟨primeIdeal_residual H, fun _ h => finite_normalizerQuotient_residual H h,
    exists_primeIdeal_eq_not_dvd H⟩

/-! ### Proposition (10.20) -/

/-- **Proposition IV(10.20)** for compact Lie groups. Let the Weyl group of `H_p` be finite. The
localization of `R(G)` at `q(H, p)` is nonzero if and only if `H_p` is a `p`-regular Cartan
subgroup. -/
theorem proposition_IV_10_20_lie (H : SubgroupSpace G) (p : ℕ) [Fact p.Prime]
    [Finite (NormalizerQuotient (H.residual p).toSubgroup)] :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (contRepRing ℂ G)) ↔
      IsPRegularCartan p (H.residual p).toSubgroup :=
  nontrivial_localized_contRepRing_iff ℂ H p

/-- **Proposition IV(10.20)** for a closed subgroup `H` such that `NH/H` is finite of order prime to
`p`. Every ideal `q(K, p)` is the ideal `q(H, p)` of such a subgroup `H`
(`residual_primeIdeal_IV_10_lie`). -/
theorem proposition_IV_10_20_weyl_lie (H : SubgroupSpace G) (p : ℕ) [Fact p.Prime]
    [Finite (NormalizerQuotient H.toSubgroup)]
    (hH : ¬ p ∣ Nat.card (NormalizerQuotient H.toSubgroup)) :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (contRepRing ℂ G)) ↔
      IsPRegularCartan p (H.residual p).toSubgroup :=
  nontrivial_localized_contRepRing_iff_of_not_dvd ℂ H p hH

/-- **Proposition IV(10.20)** without a condition on the closed subgroup `H`: the localization of
`R(G)` at `q(H, p)` is nonzero if and only if `q(H, p) = q(S, p)` for a `p`-regular Cartan
subgroup `S`. It is nonzero if `H_p` is a `p`-regular Cartan subgroup. -/
theorem proposition_IV_10_20_general_lie (H : SubgroupSpace G) (p : ℕ) [Fact p.Prime] :
    (Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (contRepRing ℂ G)) ↔
      ∃ S : SubgroupSpace G, IsPRegularCartan p S.toSubgroup ∧ primeIdeal S p = primeIdeal H p) ∧
    (IsPRegularCartan p (H.residual p).toSubgroup →
      Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (contRepRing ℂ G))) :=
  ⟨nontrivial_localized_contRepRing_iff_exists ℂ H p,
    nontrivial_localized_contRepRing_of_isPRegularCartan ℂ H p⟩

/-- **Proposition IV(10.20)** for the prime ideals `q(H, 0)`: if `NH/H` is finite, then the
localization of `R(G)` at `q(H, 0)` is nonzero if and only if `H` is a Cartan subgroup. -/
theorem proposition_IV_10_20_zero_lie (H : SubgroupSpace G)
    [Finite (NormalizerQuotient H.toSubgroup)] :
    Nontrivial (LocalizedModule (primeIdeal H 0).primeCompl (contRepRing ℂ G)) ↔
      IsCartanSubgroup H.toSubgroup :=
  nontrivial_localized_contRepRing_zero_iff ℂ H

/-- **An example for the condition in IV(10.20)**: let `G` be infinite and `H = 1`. Then `H_p = 1`
is not a Cartan subgroup, since `NH/H = G`, but the localization of `R(G)` at `q(H, p)` is
nonzero. -/
theorem example_IV_10_20_trivial_lie [Infinite G] (p : ℕ) [Fact p.Prime] :
    Nontrivial (LocalizedModule (primeIdeal (trivialSubgroup G) p).primeCompl
        (contRepRing ℂ G)) ∧
      (trivialSubgroup G).residual p = trivialSubgroup G ∧
      ¬ IsCartanSubgroup (trivialSubgroup G).toSubgroup :=
  nontrivial_localized_contRepRing_bot ℂ p

/-- **An example with a finite Weyl group**: let `H` be the subgroup of `O(2)` generated by a
reflection. Then `NH/H` has order two and the localization of `R(O(2))` at `q(H, 2)` is nonzero, but
`H_2 = 1` is not a Cartan subgroup. -/
theorem example_IV_10_20_dihedral_lie :
    let H : SubgroupSpace OrthogonalTwo :=
      .mk (OrthogonalTwo.dihedral 1) (OrthogonalTwo.isClosed_dihedral 1)
    Nat.card (NormalizerQuotient H.toSubgroup) = 2 ∧
      Nontrivial (LocalizedModule (primeIdeal H 2).primeCompl (contRepRing ℂ OrthogonalTwo)) ∧
      H.residual 2 = trivialSubgroup OrthogonalTwo ∧
      ¬ IsCartanSubgroup (H.residual 2).toSubgroup :=
  OrthogonalTwo.nontrivial_localized_contRepRing_dihedral_one ℂ

/-! ### Corollary (10.21) -/

/-- **Corollary IV(10.21)** for modules `M` over the representation ring `R(G)` of a compact Lie
group: the canonical map from `M_(p)` to the product of the localizations at `q(S, p)`,
`(S) ∈ C(p)`, is bijective, and the localizations at the other ideals `q(H, p)` vanish. -/
theorem corollary_IV_10_21_module_lie (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module (LieBurnsideRing G) M] [Module (contRepRing ℂ G) M]
    [IsScalarTower (LieBurnsideRing G) (contRepRing ℂ G) M] :
    Function.Bijective (toCartanPi (G := G) p M) ∧
      ∀ H : SubgroupSpace G,
        (¬ ∃ S : SubgroupSpace G, IsPRegularCartan p S.toSubgroup ∧
          primeIdeal S p = primeIdeal H p) →
          Subsingleton (LocalizedModule (primeIdeal H p).primeCompl M) :=
  ⟨toCartanPi_bijective p M ℂ, subsingleton_localized_of_not_exists p M ℂ⟩

/-- **Corollary IV(10.21)** in degree zero for a compact Lie group `G` and a compact Hausdorff
`G`-space `X`: the canonical map `K_G(X)_(p) → ∏ K_G(X)_{q(S, p)}`, `(S) ∈ C(p)`, is an isomorphism
of rings. It sends a fraction `x/n` to the family of the fractions `x/n`. -/
theorem corollary_IV_10_21_lie (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (p : ℕ) [Fact p.Prime] :
    ∃ e : LocalizedModule (integersPrimeTo (LieBurnsideRing G) p) (EquivariantK G X) ≃+*
      ∀ c : regularCartanClasses G p,
        LocalizedModule (primeIdeal c.1.rep p).primeCompl (EquivariantK G X),
      ∀ x n c, e (LocalizedModule.mk x n) c = LocalizedModule.mk x
        (⟨n, integersPrimeTo_le_primeCompl c.1.rep n.2⟩ : (primeIdeal c.1.rep p).primeCompl) :=
  ⟨equivariantKSplitting G X p, equivariantKSplitting_mk G X p⟩

section Spaces

variable {X : Type*} [TopologicalSpace X] [MulAction G X]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- **Naturality** of the splitting for continuous equivariant maps `f : X → Y`. -/
theorem corollary_IV_10_21_natural_lie (p : ℕ) [Fact p.Prime] (f : X →[G] Y) (hf : Continuous f)
    (x : LocalizedModule (integersPrimeTo (LieBurnsideRing G) p) (EquivariantK G Y))
    (c : regularCartanClasses G p) :
    equivariantKSplitting G X p (LocalizedModule.map _ (pullEquivariantKLinear f hf) x) c =
      LocalizedModule.map _ (pullEquivariantKLinear f hf) (equivariantKSplitting G Y p x c) :=
  equivariantKSplitting_natural p f hf x c

/-- **Nonzero factors** of the splitting: the factor of the class of a `p`-regular Cartan subgroup
`S` is nonzero if `S` has a fixed point; more generally, if there are a point `x` and an element `g`
with `g x = x` such that `q(C, p) = q(S, p)` for the closed subgroup `C` generated by `g`. -/
theorem corollary_IV_10_21_factor_lie (p : ℕ) [Fact p.Prime] (S : SubgroupSpace G)
    (hS : IsPRegularCartan p S.toSubgroup) :
    ((∃ x : X, ∀ g ∈ S.toSubgroup, g • x = x) →
      Nontrivial (LocalizedModule (primeIdeal S p).primeCompl (EquivariantK G X))) ∧
    ((∃ (x : X) (g : G), g • x = x ∧ primeIdeal (.closedCyclic g) p = primeIdeal S p) →
      Nontrivial (LocalizedModule (primeIdeal S p).primeCompl (EquivariantK G X))) :=
  ⟨fun ⟨x, hx⟩ => nontrivial_localized_equivariantK_of_fixed hS x hx,
    fun ⟨x, g, hx, h⟩ => nontrivial_localized_equivariantK S p g x hx h⟩

/-- **A nonzero factor without fixed points**: for an infinite compact Lie group `G` and the free
orbit `X = G` there is a `p`-regular Cartan subgroup `S` without fixed points on `X` such that the
localization of `K_G(X)` at `q(S, p)` is nonzero. -/
theorem example_IV_10_21_factor_lie [Infinite G] (p : ℕ) [Fact p.Prime] :
    ∃ S : SubgroupSpace G, IsPRegularCartan p S.toSubgroup ∧
      (∀ x : G, ∃ s ∈ S.toSubgroup, s • x ≠ x) ∧
        Nontrivial (LocalizedModule (primeIdeal S p).primeCompl (EquivariantK G G)) :=
  exists_nontrivial_localized_equivariantK_self p

/-! ### The ring `K_G(X)` -/

omit [T2Space G] in
/-- **The ring `K_G(X)` and equivariant vector bundles** (G. Segal, *Equivariant K-theory*,
Section 2). Let `X` be a compact Hausdorff space. The Grothendieck group of all complex `G`-vector
bundles over `X` is isomorphic to the additive group of `EquivariantK G X`. A bundle `E` corresponds
to the class of a retract of a product bundle with the same family of fibres, and `X × V`
corresponds to the image of `[V] ∈ R(G)`. -/
theorem equivariantK_IV_10_lie [ContinuousSMul G X] [CompactSpace X] [T2Space X] :
    ∃ e : EquivariantVectorBundle.KGroup ℂ G X ≃+ EquivariantK G X,
      (∀ E : EquivariantVectorBundle ℂ G X, ∃ B : RepresentationBundle G X,
        B.obj.family = EquivariantVectorBundle.fibreFamily.obj E ∧
          e (Algebra.GrothendieckAddGroup.of E.cls) = SplitK0.of B) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
        [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V],
        e (Algebra.GrothendieckAddGroup.of (EquivariantVectorBundle.trivial ℂ G X V).cls) =
          representationBundleK G X (SplitK0.of (EquivariantVectorBundle.contActionRep G V)) :=
  ⟨EquivariantVectorBundle.kGroupEquiv G X,
    fun E => ⟨(EquivariantVectorBundle.toRepresentationBundle G X).obj E, rfl,
      EquivariantVectorBundle.kGroupEquiv_cls E⟩,
    fun V => EquivariantVectorBundle.kGroupEquiv_trivial V⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- **Normal form**: every element of `K_G(X)` is the difference of the class of a bundle and the
class of a product bundle `X × V`. -/
theorem normal_form_IV_10_21_lie (x : EquivariantK G X) :
    ∃ (E : RepresentationBundle G X) (V : ContFDRep ℂ G),
      x = SplitK0.of E - representationBundleK G X (SplitK0.of V) :=
  equivariantK_exists_bundle_sub_product G X x

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- **Homotopy invariance** of `K_G(X)` for compact spaces `X`: in a continuous family of
equivariant maps with a preconnected space of parameters all maps induce the same homomorphism. -/
theorem homotopy_IV_10_21_lie [CompactSpace X] {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (f : T → X →[G] Y) (hf : Continuous fun p : T × X => f p.1 p.2)
    (s t : T) :
    pullEquivariantK (f s) (ContinuousBundle.continuous_slice f hf s) =
      pullEquivariantK (f t) (ContinuousBundle.continuous_slice f hf t) :=
  pullEquivariantK_homotopy f hf s t

end Spaces

/-! ### Finite groups -/

section Finite

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **Comparison for finite groups**: the subgroups `H_p`, the ideals `q(H, p)` and the sets `C(p)`
are those of the statements for finite groups, and the two rings `K_G(X)` are isomorphic, linearly
over the isomorphism of the Burnside rings. -/
theorem comparison_IV_10_21_lie (X : Type*) [TopologicalSpace X] [MulAction G X] (p : ℕ)
    [Fact p.Prime] :
    (∀ H : SubgroupSpace G, (H.residual p).toSubgroup = pResidual p H.toSubgroup ∧
      (primeIdeal H p).comap (finiteEquiv G) = BurnsideRing.primeIdeal H.toSubgroup p) ∧
    (∃ e : regularCartanClasses G p ≃ RegularCartanClass G p, ∀ c,
      (primeIdeal c.1.rep p).comap (finiteEquiv G) = BurnsideRing.primeIdeal (e c).1.out p) ∧
    ∃ e : EquivariantK G X ≃+* ContinuousK G X, ∀ (a : BurnsideRing G) x,
      e (finiteEquiv G a • x) = a • e x :=
  ⟨fun H => ⟨toSubgroup_residual_of_finite H p, comap_finiteEquiv_primeIdeal H p⟩,
    ⟨regularCartanClassesEquiv p, comap_primeIdeal_regularCartanClassesEquiv p⟩,
    finiteKEquiv X, finiteKEquiv_smul X⟩

end Finite

end TomDieck
