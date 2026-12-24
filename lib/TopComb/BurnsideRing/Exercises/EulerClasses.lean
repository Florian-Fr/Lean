module

public import TopComb.GroupTheory.ExteriorPolynomial
public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic
public import Mathlib.RingTheory.Localization.Defs

/-!
# Localization of the representation ring at the Euler classes

T. tom Dieck, *Transformation Groups* (1987), IV (10.22), Exercise 7, p. 292.

Let `G` be a finite group and `k` a field of characteristic zero. The Euler class of a
representation `V` is `λ_{-1}(V) = ∑ (-1)^i Λ^i(V)`, in Lean
`TopComb.ExteriorCharacters.lambda V`; its character at `g` is the determinant of `1 - g`. The
Euler classes of the representations without trivial direct summand form a multiplicative subset
`eulerSubmonoid k G` of the representation ring. The localization there is nonzero if and only if
`G` is cyclic (`nontrivial_localization_eulerSubmonoid_iff`): if `G` is not cyclic, then for every
`g` the reduced permutation representation on `G/⟨g⟩` has a nonzero vector fixed by `g`, and the
product over all `g` of the Euler classes is zero.
-/

@[expose] public section

noncomputable section

open TauCeti Module MulAction

namespace TopComb.ExteriorCharacters

universe u v

variable (k : Type u) (G : Type v) [Field k] [Group G]

/-- A representation without nonzero fixed vectors. For a finite group and a field of
characteristic zero these are the representations without trivial direct summand. -/
def FixedPointFree {k : Type u} {G : Type v} [Field k] [Group G] (V : FDRep k G) : Prop :=
  ∀ v : V.V, (∀ g : G, V.ρ g v = v) → v = 0

variable {k G}

/-- Representations with isomorphic underlying equivariant vector spaces have fixed vectors at the
same time. -/
lemma fixedPointFree_ofShrink_iff {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
    (ρ : Representation k G W) :
    FixedPointFree (FDRep.ofShrink ρ) ↔ ∀ w : W, (∀ g, ρ g w = w) → w = 0 := by
  let e := FDRep.ofShrinkEquiv ρ
  have he : ∀ g x, e ((FDRep.ofShrink ρ).ρ g x) = ρ g (e x) := fun g x =>
    e.toIntertwiningMap.isIntertwining _ _ g x
  constructor
  · intro h w hw
    have h0 := h (e.symm w) fun g => by
      have := congrArg e.symm (he g (e.symm w))
      rwa [e.symm_apply_apply, e.apply_symm_apply, hw] at this
    have := congrArg e h0
    rwa [e.apply_symm_apply, map_zero] at this
  · intro h v hv
    have := congrArg e.symm (h (e v) fun g => by rw [← he, hv])
    rwa [e.symm_apply_apply, map_zero] at this

/-- The character of the Euler class at `g` is the determinant of `1 - g`. -/
lemma character_lambda_ofShrink {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
    (ρ : Representation k G W) (g : G) :
    repRingCharacter k G (lambda (FDRep.ofShrink ρ)) g = LinearMap.det (1 - ρ g) := by
  let e := FDRep.ofShrinkEquiv ρ
  have he : ∀ g x, e ((FDRep.ofShrink ρ).ρ g x) = ρ g (e x) := fun g x =>
    e.toIntertwiningMap.isIntertwining _ _ g x
  rw [character_lambda, ← LinearMap.det_conj _ e.toLinearEquiv]
  congr 1
  ext w
  change e (e.symm w - (FDRep.ofShrink ρ).ρ g (e.symm w)) = w - ρ g w
  rw [map_sub, he, e.apply_symm_apply]

section Finite

variable [CharZero k] [Finite G]

variable (k G) in
/-- The multiplicative subset of the representation ring formed by the Euler classes `λ_{-1}(V)` of
the representations `V` without trivial direct summand. -/
def eulerSubmonoid : Submonoid (repRing k G) where
  carrier := {x | ∃ V : FDRep k G, FixedPointFree V ∧ lambda V = x}
  one_mem' := by
    refine ⟨FDRep.ofShrink (Representation.trivial k G PUnit.{1}), ?_, ?_⟩
    · exact (fixedPointFree_ofShrink_iff _).mpr fun _ _ => rfl
    · refine repRingCharacter_injective (funext fun g => ?_)
      rw [character_lambda_ofShrink, map_one, Pi.one_apply]
      exact LinearMap.det_eq_one_of_subsingleton _
  mul_mem' := by
    rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
    refine ⟨FDRep.ofShrink (Representation.prod V.ρ W.ρ), ?_, ?_⟩
    · refine (fixedPointFree_ofShrink_iff _).mpr fun w hw => ?_
      exact Prod.ext (hV w.1 fun g => congrArg Prod.fst (hw g))
        (hW w.2 fun g => congrArg Prod.snd (hw g))
    · refine repRingCharacter_injective (funext fun g => ?_)
      rw [character_lambda_ofShrink, map_mul, Pi.mul_apply, character_lambda, character_lambda,
        ← LinearMap.det_prodMap]
      rfl

lemma mem_eulerSubmonoid {x : repRing k G} :
    x ∈ eulerSubmonoid k G ↔ ∃ V : FDRep k G, FixedPointFree V ∧ lambda V = x := Iff.rfl

/-- At a generator of a cyclic group the character of an Euler class of a representation without
trivial direct summand does not vanish. -/
lemma character_ne_zero_of_generator {g : G} (hg : ∀ h : G, h ∈ Subgroup.zpowers g)
    {x : repRing k G} (hx : x ∈ eulerSubmonoid k G) : repRingCharacter k G x g ≠ 0 := by
  obtain ⟨V, hV, rfl⟩ := hx
  refine (character_lambda_ne_zero V g).mpr fun v hv => hV v fun h => ?_
  obtain ⟨n, rfl⟩ := (Subgroup.mem_zpowers_iff.mp (hg h)).imp fun _ h => h.symm
  have hpow : ∀ n : ℕ, V.ρ (g ^ n) v = v := fun n => by
    induction n with
    | zero => rw [pow_zero, map_one, one_apply_eq_self]
    | succ n ih => rw [pow_succ, map_mul, mul_apply_eq_comp, hv, ih]
  obtain ⟨n, h | h⟩ := n.eq_nat_or_neg
  · rw [h, zpow_natCast, hpow]
  · rw [h, zpow_neg, zpow_natCast]
    conv_lhs => rw [← hpow n]
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- If `C` is a proper subgroup, then the reduced permutation representation on `G/C` has no
nonzero vector fixed by `G`, but one which is fixed by `C`. -/
lemma exists_euler_vanishing (C : Subgroup G) (hC : C ≠ ⊤) :
    ∃ x ∈ eulerSubmonoid k G, ∀ g ∈ C, repRingCharacter k G x g = 0 := by
  classical
  have := Fintype.ofFinite (G ⧸ C)
  let A := (augmentationSubrepresentation k G (G ⧸ C)).toRepresentation
  have hcard : (Fintype.card (G ⧸ C) : k) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∀ v : MonoidAlgebra k (G ⧸ C),
      (MonoidAlgebra.basis (G ⧸ C) k).sumCoords v = ∑ x, v.coeff x := fun v => by
    rw [Basis.coe_sumCoords_of_fintype, LinearMap.sum_apply]
    rfl
  refine ⟨_, ⟨FDRep.ofShrink A, (fixedPointFree_ofShrink_iff _).mpr fun w hw => ?_, rfl⟩,
    fun g hg => ?_⟩
  · -- the coefficients of a fixed vector agree, and their sum is zero
    have hc : ∀ x, w.1.coeff x = w.1.coeff ((1 : G) : G ⧸ C) := fun x => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have := congrArg (fun u : MonoidAlgebra k (G ⧸ C) => u.coeff (g : G ⧸ C))
        (congrArg Subtype.val (hw g))
      change (Representation.ofMulAction k G (G ⧸ C) g w.1).coeff _ = _ at this
      rw [Representation.coeff_ofMulAction] at this
      rw [← this, MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel]
    have h0 := (hsum w.1).symm.trans (mem_augmentationSubrepresentation_iff.mp w.2)
    rw [Finset.sum_congr rfl fun x _ => hc x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      at h0
    refine Subtype.ext (MonoidAlgebra.ext (Finsupp.ext fun x => ?_))
    rw [hc x, (mul_eq_zero.mp h0).resolve_left hcard]
    rfl
  · -- the vector `|G/C| [C] - ∑ [gC]` is fixed by `C`
    let v : MonoidAlgebra k (G ⧸ C) :=
      (Fintype.card (G ⧸ C) : k) • MonoidAlgebra.single ((1 : G) : G ⧸ C) 1 -
        permutationSum k (G ⧸ C)
    have hv : v ∈ augmentationSubrepresentation k G (G ⧸ C) := by
      rw [mem_augmentationSubrepresentation_iff, map_sub, map_smul,
        sumCoords_basis_permutationSum]
      simp
    rw [character_lambda_ofShrink, LinearMap.det_eq_zero_iff_ker_ne_bot]
    refine (Submodule.ne_bot_iff _).mpr ⟨⟨v, hv⟩, ?_, fun h => ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
      refine Subtype.ext ?_
      change v = Representation.ofMulAction k G (G ⧸ C) g v
      rw [map_sub, map_smul, ofMulAction_permutationSum, Representation.ofMulAction_single]
      have h1 : g • ((1 : G) : G ⧸ C) = ((1 : G) : G ⧸ C) := by
        rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq]
        simpa using hg
      rw [h1]
    · obtain ⟨x, hx⟩ : ∃ x : G ⧸ C, x ≠ ((1 : G) : G ⧸ C) := by
        obtain ⟨a, ha⟩ := SetLike.exists_notMem_of_ne_top C hC
        exact ⟨a, fun h => ha (by simpa using QuotientGroup.eq.mp h.symm)⟩
      have := congrArg (fun u : MonoidAlgebra k (G ⧸ C) => u.coeff x) (congrArg Subtype.val h)
      change (((Fintype.card (G ⧸ C) : k) • MonoidAlgebra.single ((1 : G) : G ⧸ C) 1 -
        permutationSum k (G ⧸ C) : MonoidAlgebra k (G ⧸ C))).coeff x = 0 at this
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_permutationSum] at this
      simp [hx.symm] at this

/-- **IV(10.22), Exercise 7.** The localization of the representation ring of a finite group `G`
at the Euler classes of the representations without trivial direct summand is nonzero if and only
if `G` is cyclic. -/
theorem nontrivial_localization_eulerSubmonoid_iff :
    Nontrivial (Localization (eulerSubmonoid k G)) ↔ IsCyclic G := by
  rw [← not_subsingleton_iff_nontrivial,
    IsLocalization.subsingleton_iff (M := eulerSubmonoid k G)]
  constructor
  · intro h
    by_contra hc
    refine h ?_
    have hne : ∀ g : G, Subgroup.zpowers g ≠ ⊤ := fun g hg =>
      hc ⟨g, fun x => (hg ▸ Subgroup.mem_top x : x ∈ Subgroup.zpowers g)⟩
    choose x hx hx0 using fun g : G => exists_euler_vanishing (k := k) _ (hne g)
    have := Fintype.ofFinite G
    convert Submonoid.prod_mem (eulerSubmonoid k G) (t := Finset.univ) fun g _ => hx g
    refine (repRingCharacter_injective (funext fun g => ?_)).symm
    rw [map_prod, Finset.prod_apply, map_zero, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ g) (hx0 g g (Subgroup.mem_zpowers g))
  · rintro ⟨g, hg⟩ h
    exact character_ne_zero_of_generator hg h (by rw [map_zero, Pi.zero_apply])

end Finite

end TopComb.ExteriorCharacters
