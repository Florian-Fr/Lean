module

public import TopComb.BurnsideRingLie.MultiplicativeInduction
public import TopComb.BurnsideRingLie.UniversalRing

/-!
# Chapter IV, Section 2: the Burnside ring of a compact Lie group, continued

T. tom Dieck, *Transformation Groups*, IV §2, pp. 241–246, for a compact Lie group `G`: (2.3)–(2.5),
(2.12)–(2.14), (2.16) and Exercise 1 of (2.22). The definition of `A(G)`, (2.1) and (2.2) are in
`TomDieck.ChapterIV.Section4Lie`; (2.12)–(2.14) and (2.16) for finite groups are in
`TomDieck.ChapterIV.Section2`.

* `A(G)` is `TopComb.LieBurnsideRing G`, `φ_H` is `LieBurnsideRing.mark H`, and `[G/H]` is
  `LieBurnsideRing.orbit H`. The classes `[X]` of finite `G`-complexes `X` are
  `LieBurnsideRing.of X`.
* The class `[X]` of a compact `G`-ENR `X` is `LieBurnsideRing.ofGENR X`, see
  `exercise_IV_2_22_1_lie`. The assignments of this section are given on compact `G`-ENRs.
* `ψ(G)` is `SubgroupClassSpace G`, `φ(G)` is `finiteWeylClasses G`. For `c ∈ ψ(G)` the subgroup
  `c.rep` is a chosen element of the conjugacy class `c`.
* `U'(G)` is the ring `EulerClassGroup G` of compact `G`-ENRs of (1.13), `U(G)` is the group
  `UniversalAdditiveGroup G`.
* Groups belong to the lowest universe.
-/

@[expose] public section

open TopComb TopologicalSpace MulAction

namespace TomDieck

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **IV(2.3)** (p. 241): the canonical map `v : U'(G) → A(G)`, `u'(X) ↦ [X]` for all compact
`G`-ENRs `X`, is a surjective homomorphism of rings. -/
theorem display_IV_2_3_lie :
    ∃ v : EulerClassGroup G →+* LieBurnsideRing G, Function.Surjective v ∧
      (∀ X : CompactGENR G, v (EulerClassGroup.of X) = LieBurnsideRing.ofGENR X) ∧
      ∀ Y : FiniteGComplex G, v (EulerClassGroup.ofComplex Y) = LieBurnsideRing.of Y :=
  ⟨EulerClassGroup.toBurnsideRingHom G, EulerClassGroup.toBurnsideRingHom_surjective,
    EulerClassGroup.toBurnsideRingHom_of, EulerClassGroup.toBurnsideRing_ofComplex⟩

attribute [local instance] finiteFixedOrbits_of_fact in
/-- **IV(2.3)** (p. 241) on the group `U(G)` of pointed finite `G`-complexes: there is a surjective
homomorphism `v : U(G) → A(G)` with `v(u(Y⁺)) = [Y]` for all finite `G`-complexes `Y`. -/
theorem display_IV_2_3_lie_complexes :
    ∃ v : UniversalAdditiveGroup G →+ LieBurnsideRing G, Function.Surjective v ∧
      ∀ Y : FiniteGComplex G, v (UniversalAdditiveGroup.of G Y.plus) = LieBurnsideRing.of Y := by
  refine ⟨(EulerClassGroup.toBurnsideRing G).comp
    (EulerClassGroup.universalEquiv G).symm.toAddMonoidHom,
    EulerClassGroup.toBurnsideRing_surjective.comp
      (EulerClassGroup.universalEquiv G).symm.surjective,
    fun Y => ?_⟩
  change EulerClassGroup.toBurnsideRing G ((EulerClassGroup.universalEquiv G).symm _) = _
  rw [← EulerClassGroup.universalEquiv_ofComplex, AddEquiv.symm_apply_apply,
    EulerClassGroup.toBurnsideRing_ofComplex]

/-- **Proposition IV(2.4)** (p. 241): the kernel of the homomorphism `v : U'(G) → A(G)` with
`v(u'(X)) = [X]` is the nilradical of `U'(G)`, the set of the nilpotent elements. -/
theorem proposition_IV_2_4_lie (v : EulerClassGroup G →+* LieBurnsideRing G)
    (hv : ∀ X : CompactGENR G, v (EulerClassGroup.of X) = LieBurnsideRing.ofGENR X) :
    RingHom.ker v = nilradical (EulerClassGroup G) ∧ ∀ x, v x = 0 ↔ IsNilpotent x := by
  have h : v = EulerClassGroup.toBurnsideRingHom G := RingHom.ext fun x => by
    obtain ⟨X, rfl⟩ := EulerClassGroup.of_surjective x
    rw [hv, EulerClassGroup.toBurnsideRingHom_of]
  subst h
  have hk := EulerClassGroup.ker_toBurnsideRingHom (G := G)
  exact ⟨hk, fun x => by rw [← RingHom.mem_ker, hk, mem_nilradical]⟩

/-- **Proposition IV(2.4)** (p. 241), finite groups: for finite `G` the homomorphism
`v : U(G) → A(G)`, `u(Y⁺) ↦ [Y]`, is an isomorphism of rings. -/
theorem proposition_IV_2_4_lie_finite {G : Type} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    ∃ v : UniversalAdditiveGroup G ≃+* LieBurnsideRing G, ∀ Y : FiniteGComplex G,
      v (UniversalAdditiveGroup.of G Y.plus) = LieBurnsideRing.of Y :=
  ⟨EulerClassGroup.burnsideRingEquiv G, EulerClassGroup.burnsideRingEquiv_of_plus⟩

/-- **Proposition IV(2.5)** (p. 241, Schwänzl): if `[G/H] [G/K] = Σ_(L) n_L [G/L]`, the sum over
`(L) ∈ φ(G)`, then `0 ≤ n_L`. By (2.2) there is exactly one such relation. -/
theorem proposition_IV_2_5_lie (H K : SubgroupSpace G) :
    (∃! n : finiteWeylClasses G →₀ ℤ, LieBurnsideRing.orbit H * LieBurnsideRing.orbit K =
      n.sum fun L a => a • LieBurnsideRing.orbit L.1.rep) ∧
    ∀ n : finiteWeylClasses G →₀ ℤ, LieBurnsideRing.orbit H * LieBurnsideRing.orbit K =
      (n.sum fun L a => a • LieBurnsideRing.orbit L.1.rep) → ∀ L, 0 ≤ n L := by
  have h : ∀ n : finiteWeylClasses G →₀ ℤ, LieBurnsideRing.orbit H * LieBurnsideRing.orbit K =
      (n.sum fun L a => a • LieBurnsideRing.orbit L.1.rep) →
        n = (LieBurnsideRing.basis G).repr
          (LieBurnsideRing.orbit H * LieBurnsideRing.orbit K) := fun n hn => by
    rw [hn]
    have := (LieBurnsideRing.basis G).repr_linearCombination n
    rw [Finsupp.linearCombination_apply] at this
    simpa only [LieBurnsideRing.basis_apply] using this.symm
  refine ⟨⟨_, ?_, h⟩, fun n hn L => ?_⟩
  · have := (LieBurnsideRing.basis G).linearCombination_repr
      (LieBurnsideRing.orbit H * LieBurnsideRing.orbit K)
    rw [Finsupp.linearCombination_apply] at this
    simpa only [LieBurnsideRing.basis_apply] using this.symm
  · rw [h n hn]
    exact LieBurnsideRing.repr_orbit_mul_orbit_nonneg H K L

/-- **IV(2.12)** (p. 243): a continuous homomorphism `α : G₁ → G₂` of compact Lie groups induces the
homomorphism of rings `α^* : A(G₂) → A(G₁)`, `[X] ↦ [res_α X]`, where `res_α X` is `X` with the
action `g x = α(g) x`. The assignment `α ↦ α^*` is a contravariant functor. -/
theorem display_IV_2_12_lie {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G₁)]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂] [T2Space G₂]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G₂)] (α : G₁ →* G₂) (hα : Continuous α) :
    (∃ f : LieBurnsideRing G₂ →+* LieBurnsideRing G₁, ∀ X : CompactGENR G₂,
      f (LieBurnsideRing.ofGENR X) = LieBurnsideRing.ofGENR (X.res α hα)) ∧
    LieBurnsideRing.res (MonoidHom.id G₂) continuous_id = RingHom.id _ ∧
    ∀ (G₀ : Type) [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [CompactSpace G₀]
      [T2Space G₀] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G₀)] (β : G₀ →* G₁)
      (hβ : Continuous β), LieBurnsideRing.res (α.comp β) (hα.comp hβ) =
        (LieBurnsideRing.res β hβ).comp (LieBurnsideRing.res α hα) :=
  ⟨⟨LieBurnsideRing.res α hα, LieBurnsideRing.res_ofGENR α hα⟩, LieBurnsideRing.res_id,
    fun _ _ _ _ _ _ _ β hβ => LieBurnsideRing.res_comp α hα β hβ⟩

/-- **IV(2.13)** (p. 243): for a closed subgroup `H` the assignment `X ↦ X^H`, with `X^H` as a space
with action of `WH = NH/H`, induces a homomorphism of rings `A(G) → A(WH)`. -/
theorem display_IV_2_13_lie (H : SubgroupSpace G) :
    ∃ f : LieBurnsideRing G →+* LieBurnsideRing (NormalizerQuotient H.toSubgroup),
      ∀ X : CompactGENR G, f (LieBurnsideRing.ofGENR X) = LieBurnsideRing.ofGENR (X.weylFixed H) :=
  ⟨LieBurnsideRing.weylFixed H, LieBurnsideRing.weylFixed_ofGENR H⟩

/-- **Proposition IV(2.14)** (pp. 243–244): for a closed subgroup `H` the assignment
`X ↦ G ×_H X`, `X` a compact `H`-ENR, induces an additive homomorphism `e^G_H : A(H) → A(G)`. For
`(K) ∈ φ(G)` one has `φ_K(e^G_H x) = Σ_{gH ∈ (G/H)^K} φ_{g⁻¹Kg ∩ H}(x)`, a finite sum. If `WH` is
infinite, then `e^G_H = 0`. -/
theorem proposition_IV_2_14_lie (H : SubgroupSpace G) :
    ∃ e : LieBurnsideRing H.toSubgroup →+ LieBurnsideRing G,
      (∀ X : CompactGENR H.toSubgroup,
        e (LieBurnsideRing.ofGENR X) = LieBurnsideRing.ofGENR (X.ind H)) ∧
      (∀ K : SubgroupSpace G, Finite (NormalizerQuotient K.toSubgroup) →
        Finite (fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup)) ∧
        ∀ x, LieBurnsideRing.mark K (e x) =
          ∑ᶠ q : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
            LieBurnsideRing.mark (H.restrict ((q : G ⧸ H.toSubgroup).out⁻¹ • K)) x) ∧
      (Infinite (NormalizerQuotient H.toSubgroup) → e = 0) :=
  ⟨LieBurnsideRing.ind H, LieBurnsideRing.ind_ofGENR H, fun K hK =>
    ⟨finite_fixedSubMulAction_quotient hG.out K hK H.isClosed_toSubgroup,
      LieBurnsideRing.mark_ind H K hK⟩, LieBurnsideRing.ind_eq_zero H⟩

/-- **Proposition IV(2.16)** (p. 244), for a closed subgroup `K` of finite index: the multiplicative
induction `X ↦ Hom_K(G, X)` of I (4.10) on compact `K`-ENRs induces a map `m^G_K : A(K) → A(G)`
which preserves products and units, with `φ_H(m^G_K x) = Π φ_{K ∩ gHg⁻¹}(x)`, the product over the
`K`-orbits of the elements `gH` of `G/H`; `K ∩ gHg⁻¹` is the isotropy group of `gH`. -/
theorem proposition_IV_2_16_lie (K : SubgroupSpace G) [K.toSubgroup.FiniteIndex] :
    ∃ m : LieBurnsideRing K.toSubgroup → LieBurnsideRing G,
      (∀ X : CompactGENR K.toSubgroup,
        m (LieBurnsideRing.ofGENR X) = LieBurnsideRing.ofGENR (X.mulInd K)) ∧
      (∀ x y, m (x * y) = m x * m y) ∧ m 1 = 1 ∧
      ∀ (H : SubgroupSpace G) (x : LieBurnsideRing K.toSubgroup),
        LieBurnsideRing.mark H (m x) =
          ∏ᶠ ω : orbitRel.Quotient K.toSubgroup (G ⧸ H.toSubgroup),
            LieBurnsideRing.mark (LieBurnsideRing.orbitStabilizer K H ω.out) x :=
  ⟨LieBurnsideRing.mulInd K, LieBurnsideRing.mulInd_ofGENR K, LieBurnsideRing.mulInd_mul K,
    LieBurnsideRing.mulInd_one K, LieBurnsideRing.mark_mulInd K⟩

/-- **IV(2.16)** (p. 244), "in general, this map is not additive": if `K ≠ G`, then the map
`m = m^G_K` of (2.16) is not additive, `m(1 + 1) ≠ m(1) + m(1)`. -/
theorem proposition_IV_2_16_not_additive_lie (K : SubgroupSpace G) [K.toSubgroup.FiniteIndex]
    (hK : K.toSubgroup ≠ ⊤) :
    LieBurnsideRing.mulInd K (1 + 1) ≠ LieBurnsideRing.mulInd K 1 + LieBurnsideRing.mulInd K 1 := by
  intro h
  let E : SubgroupSpace G := .mk ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
  have := finite_orbitRel_quotient_of_finiteIndex K.toSubgroup E.toSubgroup
  have := Fintype.ofFinite (orbitRel.Quotient K.toSubgroup (G ⧸ E.toSubgroup))
  have h1 := congrArg (LieBurnsideRing.mark E) h
  simp only [LieBurnsideRing.mark_mulInd, LieBurnsideRing.mulInd_one, map_add, map_one,
    finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ] at h1
  have h2 : Fintype.card (orbitRel.Quotient K.toSubgroup (G ⧸ E.toSubgroup)) = 1 :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h1)
  have := (Fintype.card_eq_one_iff_nonempty_unique.1 h2).some
  refine hK ((Subgroup.eq_top_iff' _).2 fun g => ?_)
  obtain ⟨k, hk⟩ := Quotient.exact (Subsingleton.elim
    (Quotient.mk _ (g : G ⧸ E.toSubgroup) : orbitRel.Quotient K.toSubgroup (G ⧸ E.toSubgroup))
    (Quotient.mk _ ((1 : G) : G ⧸ E.toSubgroup)))
  have h3 : (((k : G) * 1 : G) : G ⧸ E.toSubgroup) = g := hk
  have h4 := Subgroup.mem_bot.1 (QuotientGroup.eq.1 h3)
  rw [mul_one, inv_mul_eq_one] at h4
  exact h4 ▸ k.2

/-- **Exercise IV(2.22) 1** (p. 246): the ring `A(G)` can be defined by compact `G`-ENRs instead of
finite `G`-complexes. Every compact `G`-ENR `X` has a class `[X] ∈ A(G)` with `φ_H[X] = χ(X^H)`,
which is the class of (2.1) for a finite `G`-complex; one has `[X] = [Y]` if and only if
`χ(X^H) = χ(Y^H)` for all closed subgroups `H`; every element of `A(G)` is a class `[X]`; the sum is
given by the disjoint union and the product by the cartesian product. -/
theorem exercise_IV_2_22_1_lie :
    ∃ c : CompactGENR G → LieBurnsideRing G,
      (∀ (X : CompactGENR G) (H : SubgroupSpace G),
        LieBurnsideRing.mark H (c X) = fixedEulerChar H.toSubgroup X) ∧
      (∀ Y : FiniteGComplex G, c (.ofFiniteGComplex hG.out Y) = LieBurnsideRing.of Y) ∧
      (∀ X Y : CompactGENR G, c X = c Y ↔
        ∀ H : Subgroup G, IsClosed (H : Set G) → fixedEulerChar H X = fixedEulerChar H Y) ∧
      Function.Surjective c ∧
      (∀ X Y : CompactGENR G, c (X.sum hG.out Y) = c X + c Y) ∧
      ∀ X Y : CompactGENR G, c (X.prod hG.out Y) = c X * c Y :=
  ⟨LieBurnsideRing.ofGENR, fun X H => LieBurnsideRing.mark_ofGENR H X,
    LieBurnsideRing.ofGENR_ofFiniteGComplex, fun _ _ => LieBurnsideRing.ofGENR_eq_iff,
    LieBurnsideRing.ofGENR_surjective, LieBurnsideRing.ofGENR_sum, LieBurnsideRing.ofGENR_prod⟩

end TomDieck
