module

public import TopComb.EulerCharacteristic.NilpotentOrbits
public import TopComb.EulerCharacteristicBundles.ProductSum
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Euler characteristics of fixed point sets as sums over the orbit types

Let `X` be a compact `G`-ENR for a compact Lie group `G` and `L` a closed subgroup of `G`. Euler
characteristics are those of integral Čech cohomology.

* `fixedOrbitEulerChar_prod_orbit`: `(X × G/L)^L/NL ≅ X^L`, so that the Euler characteristics of
  the two spaces agree;
* `IsGENR.eulerChar_fixedPoints_eq_sum`: `χ(X^L) = ∑_(H) χ_c(X_(H)/G) χ((G/H)^L)`, the sum over the
  orbit types of `X`;
* `IsGENR.sum_eulerChar_fixedPoints`: for a finite group `G`,
  `∑_{g ∈ G} χ(X^g) = |G| χ(X/G)` (T. tom Dieck, *Transformation Groups*, III (6.17), Exercise 4,
  p. 225). For a finite `G`-set this is the orbit counting formula, and the general case is reduced
  to it by the preceding sum.
-/

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

open Cech

/-- **A finite discrete group is a compact Lie group** (of dimension `0`). -/
theorem isFiniteDimRealLieGroup_of_finite_discrete (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] : TopologicalGroup.IsFiniteDimRealLieGroup G := by
  have : IsTopologicalGroup G := {}
  obtain ⟨n, K, hK, ⟨e⟩⟩ := hasNoSmallSubgroups_iff_exists_orthogonal.1
    (TopologicalGroup.hasNoSmallSubgroups_of_discreteTopology G)
  exact (isFiniteDimRealLieGroup_of_isClosed hK).of_continuousMulEquiv e

section Lie

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [CompactSpace X]

/-- **`(X × G/L)^L/NL ≃ₜ X^L`** for a compact `G`-ENR `X` and a closed subgroup `L`: every class has
exactly one representative of the form `(x, L)`. -/
theorem fixedOrbitEulerChar_prod_orbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) {L : Subgroup G} (hL : IsClosed (L : Set G)) :
    fixedOrbitEulerChar L (X × (G ⧸ L)) = eulerChar (fixedSubMulAction L X) ∅ := by
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have : IsClosed (L : Set G) := hL
  have : CompactSpace (fixedSubMulAction L X) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := L) (X := X)).isCompact
  have hX : IsGENR G (X × (G ⧸ L)) := h.prod hG (isGENR_of_isPretransitive hG)
  have := (hX.isENR_fixedOrbitSpace hG hL).1.metrizableSpace
  let f : fixedSubMulAction L X → FixedOrbitSpace L (X × (G ⧸ L)) := fun q =>
    Quotient.mk _ ⟨((q : X), ((1 : G) : G ⧸ L)), fun l hl => Prod.ext (q.2 l hl)
      ((QuotientGroup.eq.2 (by simpa using hl)) : ((l * 1 : G) : G ⧸ L) = ((1 : G) : G ⧸ L))⟩
  have hf : Continuous f :=
    continuous_quotient_mk'.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  have hbij : Function.Bijective f := by
    constructor
    · intro q q' h
      obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (L : Set G), n • (_ : fixedSubMulAction L _) = _ :=
        Quotient.exact h
      have h₁ : (n : G) • (q' : X) = q := congrArg (fun z => z.1.1) hn
      have h₂ : (((n : G) * 1 : G) : G ⧸ L) = ((1 : G) : G ⧸ L) := congrArg (fun z => z.1.2) hn
      have hnL : (n : G) ∈ L := by simpa using QuotientGroup.eq.1 h₂.symm
      exact Subtype.ext (h₁.symm.trans (q'.2 n hnL))
    · intro x
      induction x using Quotient.inductionOn with | h x => ?_
      obtain ⟨⟨q, r⟩, hx⟩ := x
      induction r using QuotientGroup.induction_on with | H g => ?_
      have hg : ∀ l ∈ L, g⁻¹ * l * g ∈ L := fun l hl => by
        have h := QuotientGroup.eq.1 (congrArg Prod.snd (hx l hl) : ((l * g : G) : G ⧸ L) = g)
        have h' := inv_mem h
        rw [mul_inv_rev, inv_inv] at h'
        simpa [mul_assoc] using h'
      have hgN : g⁻¹ ∈ Subgroup.normalizer (L : Set G) :=
        (mem_normalizer_iff_forall_conj_mem hL).2 fun l hl => by simpa using hg l hl
      refine ⟨⟨g⁻¹ • q, fun l hl => ?_⟩, Quotient.sound ⟨⟨g⁻¹, hgN⟩, Subtype.ext (Prod.ext rfl ?_)⟩⟩
      · have h := congrArg Prod.fst (hx _ (by simpa using
          (Subgroup.mem_normalizer_iff.1 (inv_mem hgN) l).1 hl : g * l * g⁻¹ ∈ L))
        have h : (g * l * g⁻¹) • q = q := h
        rw [← mul_smul, eq_inv_smul_iff, ← mul_smul, ← mul_assoc, h]
      · change ((g⁻¹ * g : G) : G ⧸ L) = ((1 : G) : G ⧸ L)
        rw [inv_mul_cancel]
  exact (eulerChar_eq_of_homeomorph (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hbij) hf) (B := ∅) preimage_empty).symm

/-- **Euler characteristics of fixed point sets by orbit types**: for a compact `G`-ENR `X` and a
closed subgroup `L` of the compact Lie group `G`,
`χ(X^L) = ∑_(H) χ_c(X_(H)/G) χ((G/H)^L)`, the sum over the orbit types `(H)` of `X`. -/
theorem IsGENR.eulerChar_fixedPoints_eq_sum (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) {L : Subgroup G} (hL : IsClosed (L : Set G)) :
    eulerChar (fixedSubMulAction L X) ∅ = ∑ o ∈ (h.finite_range_orbitTypeOf hG).toFinset,
      orbitTypeEulerChar X o * eulerChar (fixedSubMulAction L (G ⧸ o.out)) ∅ := by
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have : IsClosed (L : Set G) := hL
  have hGL : IsGENR G (G ⧸ L) := isGENR_of_isPretransitive hG
  rw [← fixedOrbitEulerChar_prod_orbit hG h hL,
    fixedOrbitEulerChar_congr L (Homeomorph.prodComm X (G ⧸ L)) fun _ _ => rfl,
    hGL.fixedOrbitEulerChar_prod hG h hL]
  refine Finset.sum_congr rfl fun o ho => ?_
  obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).1 ho
  have hH : IsClosed (((orbitTypeOf G x).out : Subgroup G) : Set G) :=
    isClosed_of_orbitType_eq (Quotient.out_eq _ : OrbitType.mk _ = _).symm
      (isClosed_stabilizer_of_continuousSMul x)
  rw [fixedOrbitEulerChar_congr L (Homeomorph.prodComm (G ⧸ L) _) fun _ _ => rfl,
    fixedOrbitEulerChar_quotient_prod_self hG hH hL]

end Lie

section Finite

variable {G : Type u} [Group G]

/-- `X^{1}/N{1} ≃ₜ X/G`. -/
def fixedOrbitSpaceBotHomeomorph (X : Type u) [TopologicalSpace X] [MulAction G X] :
    FixedOrbitSpace (⊥ : Subgroup G) X ≃ₜ orbitRel.Quotient G X where
  toFun := Quotient.lift (fun x => Quotient.mk (orbitRel G X) (x : X)) (by
    rintro _ x ⟨n, rfl⟩
    exact Quotient.sound ⟨(n : G), rfl⟩)
  invFun := Quotient.lift (fun x => Quotient.mk _ ⟨x, fun g hg => by
      rw [Subgroup.mem_bot.1 hg, one_smul]⟩) (by
    rintro _ x ⟨g, rfl⟩
    refine Quotient.sound ⟨⟨g, ?_⟩, Subtype.ext rfl⟩
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top g)
  left_inv q := by
    induction q using Quotient.inductionOn with | h x => rfl
  right_inv q := by
    induction q using Quotient.inductionOn with | h x => rfl
  continuous_toFun := (continuous_quotient_mk'.comp continuous_subtype_val).quotient_lift _
  continuous_invFun :=
    (continuous_quotient_mk'.comp (continuous_id.subtype_mk _)).quotient_lift _

/-- Every orbit `G/H` contributes one point to the orbit space: `|(G/H)^{1}/N{1}| = 1`. -/
theorem fixedOrbitNumber_bot (o : OrbitType G) : fixedOrbitNumber (⊥ : Subgroup G) o = 1 := by
  rw [← Quotient.out_eq o]
  change fixedOrbitNumber _ (OrbitType.mk o.out) = 1
  let _ : TopologicalSpace (G ⧸ o.out) := ⊥
  rw [← card_fixedOrbitSpace_quotient, Nat.card_congr (fixedOrbitSpaceBotHomeomorph _).toEquiv,
    Nat.card_eq_one_iff_unique]
  exact ⟨pretransitive_iff_subsingleton_quotient G _ |>.1 inferInstance,
    ⟨Quotient.mk _ ((1 : G) : G ⧸ o.out)⟩⟩

variable [TopologicalSpace G] [DiscreteTopology G] [Finite G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [CompactSpace X]

/-- **Euler characteristics of orbit spaces by orbit types**: `χ(X/G) = ∑_(H) χ_c(X_(H)/G)` for a
compact `G`-ENR `X` of a finite group `G`. -/
theorem IsGENR.eulerChar_orbitSpace_eq_sum (h : IsGENR G X) :
    eulerChar (orbitRel.Quotient G X) ∅ = ∑ o ∈ (h.finite_range_orbitTypeOf
      (isFiniteDimRealLieGroup_of_finite_discrete G)).toFinset, orbitTypeEulerChar X o := by
  have hG := isFiniteDimRealLieGroup_of_finite_discrete G
  rw [← eulerChar_eq_of_homeomorph (fixedOrbitSpaceBotHomeomorph (G := G) X) (A := ∅)
    preimage_empty, h.eulerChar_fixedOrbitSpace hG (isClosed_discrete _)]
  exact Finset.sum_congr rfl fun o _ => by rw [fixedOrbitNumber_bot, Nat.cast_one, mul_one]

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] [CompactSpace X] in
/-- The fixed points of the cyclic group generated by `g` are the fixed points of `g`. -/
theorem eulerChar_fixedSubMulAction_zpowers (g : G) :
    eulerChar (fixedSubMulAction (Subgroup.zpowers g) X) ∅ = eulerChar (fixedBy X g) ∅ := by
  refine eulerChar_eq_of_homeomorph (Homeomorph.setCongr (Set.ext fun x => ?_)) preimage_empty
  exact ⟨fun hx => hx g (Subgroup.mem_zpowers g), fun hx k hk =>
    (Subgroup.zpowers_le (H := stabilizer G x)).2 hx hk⟩

/-- **The orbit counting formula for compact `G`-ENRs** (T. tom Dieck, *Transformation Groups*,
III (6.17), Exercise 4, p. 225): `∑_{g ∈ G} χ(X^g) = |G| χ(X/G)` for a finite group `G`. -/
theorem IsGENR.sum_eulerChar_fixedPoints [Fintype G] (h : IsGENR G X) :
    ∑ g : G, eulerChar (fixedBy X g) ∅ = Nat.card G * eulerChar (orbitRel.Quotient G X) ∅ := by
  classical
  simp only [← eulerChar_fixedSubMulAction_zpowers]
  have hG := isFiniteDimRealLieGroup_of_finite_discrete G
  have hsum : ∀ H : Subgroup G,
      ∑ g : G, eulerChar (fixedSubMulAction (Subgroup.zpowers g) (G ⧸ H)) ∅ = Nat.card G := by
    intro H
    have := Fintype.ofFinite (G ⧸ H)
    have := Fintype.ofFinite (orbitRel.Quotient G (G ⧸ H))
    have h1 := sum_card_fixedBy_eq_card_orbits_mul_card_group G (G ⧸ H)
    have h2 : Fintype.card (orbitRel.Quotient G (G ⧸ H)) = 1 := by
      have := (pretransitive_iff_subsingleton_quotient G (G ⧸ H)).1 inferInstance
      exact Fintype.card_eq_one_iff_nonempty_unique.2
        ⟨⟨⟨Quotient.mk _ ((1 : G) : G ⧸ H)⟩, fun _ => Subsingleton.elim _ _⟩⟩
    rw [h2, one_mul] at h1
    rw [Nat.card_eq_fintype_card, ← h1, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : DiscreteTopology (G ⧸ H) := inferInstance
    rw [(eulerChar_of_finite _).2, ← Nat.card_eq_fintype_card]
    exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun q =>
      ⟨fun hq => hq g (Subgroup.mem_zpowers g), fun hq k hk =>
        (Subgroup.zpowers_le (H := stabilizer G q)).2 hq hk⟩))
  rw [Finset.sum_congr rfl fun g _ => h.eulerChar_fixedPoints_eq_sum hG (isClosed_discrete _),
    Finset.sum_comm, h.eulerChar_orbitSpace_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← Finset.mul_sum, hsum, mul_comm]

end Finite

end TopComb
