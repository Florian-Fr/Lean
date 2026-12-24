module

public import TopComb.BurnsideRingLie.RetractMarks

/-!
# The multiplication table of the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(2.5) (p. 241). Let `G` be
a compact Lie group.

* `LieBurnsideRing.repr_ofGENR`: for a compact `G`-ENR `X` the coefficient of `[G/L]`,
  `(L) ∈ φ(G)`, in the expansion of `[X]` is `χ_c(X_(L)/G)`;
* `orbitTypeEulerChar_nonneg`: this number is not negative if `X^L` is finite;
* `LieBurnsideRing.repr_orbit_mul_orbit_nonneg` ((2.5)): the coefficients of `[G/H] [G/K]` are not
  negative.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise

universe u

namespace TopComb

open Cech

/-- The coefficients of `∑ a_i b_i` with respect to a basis `(b_i)`. -/
theorem repr_finsum_smul {ι M : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M) (a : ι → ℤ)
    (ha : (Function.support a).Finite) (i : ι) : b.repr (∑ᶠ j, a j • b j) i = a i := by
  classical
  have hs : (Function.support fun j => a j • b j) ⊆ ha.toFinset :=
    (Function.support_smul_subset_left a b).trans (by simp)
  rw [finsum_eq_sum_of_support_subset _ hs, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finite.mem_toFinset,
    Function.mem_support, ne_eq, ite_not]
  split_ifs with h
  · exact h.symm
  · rfl

section Finite

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **The number of orbits of type `(H)`**: if `X^H` is finite for the closed subgroup `H`, then
`χ_c(X_(H)/G)` is not negative: it is the number of points of the finite space `X_(H)/G`. -/
theorem orbitTypeEulerChar_nonneg (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : Type u} [TopologicalSpace X] [MulAction G X] (h : IsGENR G X)
    (H : Subgroup G) [Finite (fixedSubMulAction H X)] :
    0 ≤ orbitTypeEulerChar X (OrbitType.mk H) := by
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  let T := Quotient.mk (orbitRel G X) '' {x | OrbitType.mk H ≤ orbitTypeOf G x}
  have hT : T ⊆ range fun x : fixedSubMulAction H X => Quotient.mk (orbitRel G X) (x : X) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := OrbitType.mk_le_mk_iff.1 hx
    refine ⟨⟨g⁻¹ • x, fun k hk => ?_⟩, Quotient.sound ⟨g⁻¹, rfl⟩⟩
    have : (g * k * g⁻¹) • x = x := hg ⟨k, hk, rfl⟩
    rw [mul_smul, mul_smul] at this
    exact eq_inv_smul_iff.2 this
  have hTf : Finite T := (finite_range _).subset hT
  let A : Set T := Subtype.val ⁻¹' (Quotient.mk (orbitRel G X) ''
    {x | OrbitType.mk H < orbitTypeOf G x})
  have key := eulerChar_eq_add_of_isClosed (toFinite A).isClosed (eulerChar_of_finite T).1
    (eulerChar_of_finite A).1
  rw [(eulerChar_of_finite T).2, (eulerChar_of_finite A).2] at key
  have hle : Nat.card A ≤ Nat.card T := Nat.card_le_card_of_injective _ Subtype.val_injective
  change 0 ≤ eulerChar T A
  omega

end Finite

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

omit [IsTopologicalGroup G] [T2Space G] in
/-- The coefficient of `u'(G/H)` in the expansion of `u'(X)` is `χ_c(X_(H)/G)`. -/
theorem EulerClassGroup.repr_of (X : CompactGENR G) (o : ClosedOrbitType G) :
    (EulerClassGroup.basis G).repr (EulerClassGroup.of X) o = orbitTypeEulerChar X o.1 := by
  obtain ⟨hfin, h⟩ := EulerClassGroup.of_eq_finsum X
  rw [h]
  have := repr_finsum_smul (EulerClassGroup.basis G) (fun o => orbitTypeEulerChar X o.1) hfin o
  simpa only [EulerClassGroup.basis_apply] using this

namespace LieBurnsideRing

/-- **The coefficients of `[X]`** (tom Dieck, *Transformation Groups*, Proposition IV.(2.2)
(p. 240)): for a compact `G`-ENR `X` and `(L) ∈ φ(G)`, the coefficient of `[G/L]` in the expansion
of `[X] ∈ A(G)` is `χ_c(X_(L)/G)`. -/
theorem repr_ofGENR (X : CompactGENR G) (c : finiteWeylClasses G) :
    (basis G).repr (ofGENR X) c = orbitTypeEulerChar X c.1.toOrbitType := by
  obtain ⟨Y, hY⟩ := EulerClassGroup.exists_finiteGComplex (EulerClassGroup.of X)
  have h₁ : ofGENR X = of Y := Subtype.ext (by
    change X.marks = (CompactGENR.ofFiniteGComplex hG.out Y).marks
    rw [← EulerClassGroup.marksHom_of, ← EulerClassGroup.marksHom_ofComplex, hY])
  have h₂ : orbitTypeEulerChar X c.1.toOrbitType = orbitTypeEulerChar Y.space c.1.toOrbitType := by
    have h := EulerClassGroup.repr_of X (SubgroupClassSpace.equivClosedOrbitType c.1)
    rw [← hY] at h
    exact h.symm.trans (EulerClassGroup.repr_of (CompactGENR.ofFiniteGComplex hG.out Y)
      (SubgroupClassSpace.equivClosedOrbitType c.1))
  obtain ⟨hfin, h⟩ := of_eq_finsum Y
  rw [h₁, h₂, h]
  have := repr_finsum_smul (basis G) (fun c => orbitTypeEulerChar Y.space c.1.toOrbitType) hfin c
  simpa only [basis_apply] using this

/-- `[G/H] [G/K] = [G/H × G/K]`. -/
theorem orbit_mul_orbit (H K : SubgroupSpace G) : orbit H * orbit K =
    ofGENR ((CompactGENR.orbit hG.out H.toSubgroup H.isClosed).prod hG.out
      (CompactGENR.orbit hG.out K.toSubgroup K.isClosed)) :=
  (ofGENR_prod (CompactGENR.orbit hG.out H.toSubgroup H.isClosed)
    (CompactGENR.orbit hG.out K.toSubgroup K.isClosed)).symm

/-- **The multiplication table has non-negative coefficients** (tom Dieck, *Transformation Groups*,
Proposition IV.(2.5) (p. 241)): in the expansion `[G/H] [G/K] = ∑ n_L [G/L]`, the sum over
`(L) ∈ φ(G)`, one has `0 ≤ n_L`. -/
theorem repr_orbit_mul_orbit_nonneg (H K : SubgroupSpace G) (c : finiteWeylClasses G) :
    0 ≤ (basis G).repr (orbit H * orbit K) c := by
  rw [orbit_mul_orbit, repr_ofGENR]
  set L := c.1.rep with hL
  have hfin : Finite (NormalizerQuotient L.toSubgroup) := finite_normalizerQuotient_rep c
  have h₁ : Finite (fixedSubMulAction L.toSubgroup (G ⧸ H.toSubgroup)) :=
    finite_fixedSubMulAction_quotient hG.out L hfin H.isClosed
  have h₂ : Finite (fixedSubMulAction L.toSubgroup (G ⧸ K.toSubgroup)) :=
    finite_fixedSubMulAction_quotient hG.out L hfin K.isClosed
  have h₃ : Finite (fixedSubMulAction L.toSubgroup ((G ⧸ H.toSubgroup) × (G ⧸ K.toSubgroup))) :=
    Finite.of_injective (fun z => ((⟨z.1.1, fun h hh => congrArg Prod.fst (z.2 h hh)⟩ :
        fixedSubMulAction L.toSubgroup (G ⧸ H.toSubgroup)),
      (⟨z.1.2, fun h hh => congrArg Prod.snd (z.2 h hh)⟩ :
        fixedSubMulAction L.toSubgroup (G ⧸ K.toSubgroup)))) fun z z' h => Subtype.ext (Prod.ext
          (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h))
  rw [← c.1.mk_rep]
  exact @orbitTypeEulerChar_nonneg _ _ _ _ hG.out _ _ _ (CompactGENR.isGENR _) L.toSubgroup h₃

end LieBurnsideRing

end TopComb
