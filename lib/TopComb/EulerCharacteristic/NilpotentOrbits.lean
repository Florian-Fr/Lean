module

public import TopComb.EulerCharacteristic.FiniteComplexes
public import TopComb.EulerCharacteristic.OrbitPowers

@[expose] public section

/-!
# Orbits with infinite automorphism group act nilpotently on `U'(G)`

Let `H` be a closed subgroup of a compact Lie group `G` such that `NH/H` is infinite. Then every
element of `U'(G)` is annihilated by a power of the multiplication by `u'(G/H)`
(`EulerClassGroup.exists_iterate_mulHom_orbit_eq_zero`). The proof is the one of T. tom Dieck,
*Transformation Groups*, IV(1.14): in the expansion of `u'(G/H × G/L)` only the classes `u'(G/K)`
with `K` conjugate to a subgroup of `L` occur, and the coefficient of `u'(G/L)` is `χ((G/H)^L)`,
which is zero, since `(G/H)^L` has a free circle action. One concludes with the descending chain
condition for closed subgroups.
-/

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

open Cech

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Fixed point sets of orbits**: if `NH/H` is infinite, then `χ((G/H)^L) = 0` for every subgroup
`L`, since `(G/H)^L` has a free action of the circle. -/
theorem eulerChar_fixedSubMulAction_quotient_eq_zero
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G} (hH : IsClosed (H : Set G))
    [Infinite (NormalizerQuotient H)] (L : Subgroup G) :
    eulerChar (fixedSubMulAction L (G ⧸ H)) ∅ = 0 := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (H : Set G) := hH
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hL : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc)
      (hH.preimage continuous_subtype_val)
  obtain ⟨c, hc, hcinj⟩ := exists_circle_hom_injective hL
  let _ : MulAction Circle (fixedSubMulAction L (G ⧸ H)) :=
    { smul := fun s q => ⟨c s • (q : G ⧸ H), fun l hl => by rw [smul_comm, q.2 l hl]⟩
      one_smul := fun q => Subtype.ext (by
        change c 1 • (q : G ⧸ H) = q
        rw [map_one, one_smul])
      mul_smul := fun s t q => Subtype.ext (by
        change c (s * t) • (q : G ⧸ H) = c s • c t • (q : G ⧸ H)
        rw [map_mul, mul_smul]) }
  have hcont : ContinuousSMul Circle (fixedSubMulAction L (G ⧸ H)) :=
    ⟨((hc.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have : CompactSpace (fixedSubMulAction L (G ⧸ H)) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := L) (X := G ⧸ H)).isCompact
  have hfree : ∀ (s : Circle) (q : fixedSubMulAction L (G ⧸ H)), s • q = q → s = 1 :=
    fun s q h => hcinj ((eq_one_of_normalizerQuotient_smul_eq (congrArg Subtype.val h)).trans
      (map_one c).symm)
  have hE : IsENR (fixedSubMulAction L (G ⧸ H)) :=
    ((isGENR_of_isPretransitive (X := G ⧸ H) hG).fixedPoints L).isENR
  refine eulerChar_eq_zero_of_circle finitistic_of_compactSpace finitistic_of_compactSpace
    ((finite_singleton (⊥ : Subgroup Circle)).subset ?_) isClosed_empty (fun g => by simp)
    hE.cohomologyFG fun q hq => ?_
  · rintro _ ⟨q, rfl⟩
    exact (Subgroup.eq_bot_iff_forall _).2 fun s hs => hfree s q hs
  · obtain ⟨z, hz⟩ := exists_orderOf_eq_circle two_ne_zero
    rw [hfree z q (hq z), orderOf_one] at hz
    exact absurd hz (by norm_num)

/-- `(G/H × G/L)^L/NL ≃ₜ (G/H)^L`: every class has exactly one representative `(q, L)`. -/
theorem fixedOrbitEulerChar_quotient_prod_self (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H L : Subgroup G} (hH : IsClosed (H : Set G)) (hL : IsClosed (L : Set G)) :
    fixedOrbitEulerChar L ((G ⧸ H) × (G ⧸ L)) = eulerChar (fixedSubMulAction L (G ⧸ H)) ∅ := by
  have := hG.isTopologicalGroup
  have : IsClosed (H : Set G) := hH
  have : IsClosed (L : Set G) := hL
  have : CompactSpace (fixedSubMulAction L (G ⧸ H)) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := L) (X := G ⧸ H)).isCompact
  have hX : IsGENR G ((G ⧸ H) × (G ⧸ L)) :=
    (isGENR_of_isPretransitive hG).prod hG (isGENR_of_isPretransitive hG)
  have := (hX.isENR_fixedOrbitSpace hG hL).1.metrizableSpace
  let f : fixedSubMulAction L (G ⧸ H) → FixedOrbitSpace L ((G ⧸ H) × (G ⧸ L)) := fun q =>
    Quotient.mk _ ⟨((q : G ⧸ H), ((1 : G) : G ⧸ L)), fun l hl => Prod.ext (q.2 l hl)
      ((QuotientGroup.eq.2 (by simpa using hl)) : ((l * 1 : G) : G ⧸ L) = ((1 : G) : G ⧸ L))⟩
  have hf : Continuous f :=
    continuous_quotient_mk'.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  have hbij : Function.Bijective f := by
    constructor
    · intro q q' h
      obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (L : Set G), n • (_ : fixedSubMulAction L _) = _ :=
        Quotient.exact h
      have h₁ : (n : G) • (q' : G ⧸ H) = q := congrArg (fun z => z.1.1) hn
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

namespace EulerClassGroup

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **Occurring orbit types in a product with an orbit**: if `u'(G/K)` occurs in the expansion of
`u'(X × G/L)`, then `K` is conjugate to a subgroup of `L`. -/
theorem le_of_orbitTypeEulerChar_prod_orbit_ne_zero (X : CompactGENR G) {L : Subgroup G}
    (hL : IsClosed (L : Set G)) {o : OrbitType G}
    (ho : orbitTypeEulerChar (X.prod hG.out (CompactGENR.orbit hG.out L hL)) o ≠ 0) :
    o ≤ OrbitType.mk L := by
  by_contra hle
  refine ho (orbitTypeEulerChar_eq_zero _ fun x hx => (hle (hx.trans ?_)).elim)
  obtain ⟨x, r⟩ := x
  induction r using QuotientGroup.induction_on with | H g => ?_
  refine orbitType_mk_le_mk_iff.2 ⟨g⁻¹, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have h : ((k * g : G) : G ⧸ L) = (g : G ⧸ L) := congrArg Prod.snd (mem_stabilizer_iff.1 hk)
  simpa [mul_assoc] using QuotientGroup.eq.1 h.symm

/-- If `NH/H` is infinite, then `u'(G/L)` does not occur in the expansion of `u'(G/H × G/L)`. -/
theorem orbitTypeEulerChar_orbit_prod_self {H L : Subgroup G} (hH : IsClosed (H : Set G))
    (hL : IsClosed (L : Set G)) [Infinite (NormalizerQuotient H)] :
    orbitTypeEulerChar ((CompactGENR.orbit hG.out H hH).prod hG.out
      (CompactGENR.orbit hG.out L hL)) (OrbitType.mk L) = 0 := by
  have := hG.out.isTopologicalGroup
  have := hG.out.t2Space
  set X := (CompactGENR.orbit hG.out H hH).prod hG.out (CompactGENR.orbit hG.out L hL) with hX
  have h₀ : eulerHom hL (of X) = 0 :=
    (fixedOrbitEulerChar_quotient_prod_self hG.out hH hL).trans
      (eulerChar_fixedSubMulAction_quotient_eq_zero hG.out hH L)
  obtain ⟨hfin, hsum⟩ := of_eq_finsum X
  have hself : fixedOrbitNumber L (OrbitType.mk L) = 1 := fixedOrbitNumber_self _ fun g hg => by
    have := (mem_normalizer_iff_forall_conj_mem hL (g := g⁻¹)).2 fun k hk => by
      simpa using hg k hk
    simpa using inv_mem this
  let l : ClosedOrbitType G := .mk L hL
  have hsupp : (Function.support fun o : ClosedOrbitType G =>
      orbitTypeEulerChar X o.1 • orbitClass o).Finite :=
    hfin.subset fun o ho h => ho (by
      change orbitTypeEulerChar X o.1 • orbitClass o = 0
      rw [show orbitTypeEulerChar X o.1 = 0 from h, zero_smul])
  rw [hsum, AddMonoidHom.map_finsum _ hsupp, finsum_eq_single _ l fun o ho => ?_] at h₀
  · rw [map_zsmul, eulerHom_orbitClass, smul_eq_mul] at h₀
    change orbitTypeEulerChar X (OrbitType.mk L) * (fixedOrbitNumber L (OrbitType.mk L) : ℤ) = 0
      at h₀
    rwa [hself, Nat.cast_one, mul_one] at h₀
  · rw [map_zsmul, eulerHom_orbitClass, smul_eq_mul]
    by_contra hne
    have h₁ := le_of_orbitTypeEulerChar_prod_orbit_ne_zero (CompactGENR.orbit hG.out H hH) hL
      (left_ne_zero_of_mul hne)
    refine ho (ClosedOrbitType.antisymm h₁ ?_)
    by_contra hle
    refine right_ne_zero_of_mul hne ?_
    rw [← show OrbitType.mk o.1.out = o.1 from Quotient.out_eq _,
      fixedOrbitNumber_eq_zero _ fun hsub => hle ?_, Nat.cast_zero]
    rw [← show OrbitType.mk o.1.out = o.1 from Quotient.out_eq _]
    exact OrbitType.mk_le_mk_iff.2 hsub

variable [IsTopologicalGroup G] [T2Space G] [FiniteFixedOrbits G]

/-- **The multiplication by `u'(G/H)` is locally nilpotent if `NH/H` is infinite** (tom Dieck
IV(1.14)): for every `x ∈ U'(G)` there is `k` with `u'(G/H) (u'(G/H) ( ⋯ (u'(G/H) x))) = 0`, with
`k` factors `u'(G/H)`. -/
theorem exists_iterate_mulHom_orbit_eq_zero {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hinf : Infinite (NormalizerQuotient H)) (x : EulerClassGroup G) :
    ∃ k, (mulHom G (of (CompactGENR.orbit hG.out H hH)))^[k] x = 0 := by
  set m := mulHom G (of (CompactGENR.orbit hG.out H hH)) with hm
  let D : AddSubgroup (EulerClassGroup G) :=
    { carrier := {x | ∃ k, m^[k] x = 0}
      zero_mem' := ⟨0, rfl⟩
      add_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, ?_⟩
        rw [iterate_map_add, add_comm k l, Function.iterate_add_apply, hk, iterate_map_zero,
          add_comm l k, Function.iterate_add_apply, hl, iterate_map_zero, add_zero]
      neg_mem' := by
        rintro x ⟨k, hk⟩
        exact ⟨k, by rw [iterate_map_neg, hk, neg_zero]⟩ }
  have hD : ∀ x, m x ∈ D → x ∈ D := fun x ⟨k, hk⟩ => ⟨k + 1, hk⟩
  have key : ∀ L : Subgroup G, ∀ hL : IsClosed (L : Set G),
      of (CompactGENR.orbit hG.out L hL) ∈ D := by
    intro L hL
    refine closedSubgroup_induction hG.out
      (P := fun L => ∀ hL : IsClosed (L : Set G), of (CompactGENR.orbit hG.out L hL) ∈ D)
      (fun L _ ih hL => hD _ ?_) L hL hL
    have hmul : m (of (CompactGENR.orbit hG.out L hL)) = of ((CompactGENR.orbit hG.out H hH).prod
        hG.out (CompactGENR.orbit hG.out L hL)) :=
      mulHom_ofComplex (.orbit H hH) (.orbit L hL)
    rw [hmul, (of_eq_finsum _).2]
    refine finsum_induction (· ∈ D) D.zero_mem (fun _ _ => D.add_mem) fun o => ?_
    by_cases ho : orbitTypeEulerChar ((CompactGENR.orbit hG.out H hH).prod hG.out
        (CompactGENR.orbit hG.out L hL)) o.1 = 0
    · rw [ho, zero_smul]
      exact D.zero_mem
    refine D.zsmul_mem ?_ _
    have hle := le_of_orbitTypeEulerChar_prod_orbit_ne_zero _ hL ho
    have hne : o.1 ≠ OrbitType.mk L := fun h =>
      ho (h ▸ orbitTypeEulerChar_orbit_prod_self hH hL)
    -- a representative of `o` contained in `L`
    have hout : OrbitType.mk o.1.out = o.1 := Quotient.out_eq _
    rw [← hout] at hle
    obtain ⟨a, ha⟩ := orbitType_mk_le_mk_iff.1 hle
    have hK : OrbitType.mk (o.1.out.map (MulAut.conj a).toMonoidHom) = o.1 :=
      (orbitType_mk_eq_mk_iff.2 ⟨a, rfl⟩).symm.trans hout
    have hKc : IsClosed ((o.1.out.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G) :=
      isClosed_of_orbitType_eq (hout.trans hK.symm) o.2
    have hlt := lt_of_le_of_ne ha fun h => hne (by rw [← hK, h])
    have he : orbitClass o = of (CompactGENR.orbit hG.out _ hKc) :=
      (congrArg orbitClass (Subtype.ext hK.symm : o = .mk _ hKc)).trans (of_orbit hKc).symm
    exact he ▸ ih _ hKc hlt hKc
  have hspan : Submodule.span ℤ (range (orbitClass : ClosedOrbitType G → EulerClassGroup G)) ≤
      AddSubgroup.toIntSubmodule D := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    exact key _ o.2
  rw [span_orbitClass] at hspan
  exact hspan (Submodule.mem_top (x := x))

end EulerClassGroup

end TopComb
