module

public import TopComb.EquivariantHomotopy.StableLocalization.DirectLimits
public import TopComb.GroupTheory.AdamsBasis

/-!
# Cofinal sequences of representations exist

Let `G` be a finite group. The set of isomorphism classes of complex representations of `G` is
countable (`TopComb.ComplexRepClass.instCountable`), since the representation ring is a free abelian
group on the finite set of the classes of irreducible representations. Hence each class `S` of
representations which is closed under direct sums has a cofinal sequence `V_0 ⊂ V_1 ⊂ …`
(`TopComb.CofinalSequence.nonempty`); see T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
p. 195.

By the theorem of Maschke a subrepresentation is a direct summand
(`TopComb.ComplexRep.exists_isIsomorphic_prod_of_injective`). Hence the cofinal sequences may be
given by inclusions `V_i ⊂ V_{i+1}` such that each representation of the class `S` is isomorphic to
a subrepresentation of some `V_i` (`TopComb.CofinalSequence.ofInjective`).
-/

@[expose] public section

noncomputable section

open TauCeti

universe u v

namespace TopComb

/-! ### Finitely many irreducible representations -/

namespace BorelSmith.Adams

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Finite G]

/-- The characters of the simple classes are linearly independent functions. -/
theorem linearIndependent_character_cls :
    LinearIndependent k fun i : SimpleClass k G ↦ repRingCharacter k G (cls i) := by
  classical
  have := Fintype.ofFinite G
  rw [linearIndependent_iff']
  intro s f h i hi
  have h1 : ∀ j ∈ s, j ≠ i → f j * pairing (cls i) (cls j) = 0 := fun j _ hj ↦ by
    rw [pairing_cls_zero hj.symm, mul_zero]
  have h2 : ∑ j ∈ s, f j * pairing (cls i) (cls j) = 0 := by
    have h3 : ∀ g, ∑ j ∈ s, f j * repRingCharacter k G (cls j) g = 0 := fun g ↦ by
      have h4 := congrFun h g
      rwa [Finset.sum_apply] at h4
    simp only [pairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have h5 := congrArg (((Nat.card G : k)⁻¹ * repRingCharacter k G (cls i) g) * ·) (h3 g⁻¹)
    simp only [Finset.mul_sum, mul_zero] at h5
    rw [← h5]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_eq_single_of_mem i hi h1, pairing_cls_self] at h2
  exact (mul_eq_zero.1 h2).resolve_right (Int.cast_ne_zero.2 (weight_pos i).ne')

/-- A finite group has only finitely many classes of simple representations. -/
instance finite_simpleClass : Finite (SimpleClass k G) :=
  linearIndependent_character_cls.finite

/-- The representation ring of a finite group is countable. -/
instance countable_repRing : Countable (repRing k G) :=
  have := Fintype.ofFinite G
  (DFunLike.coe_injective.comp
    (simpleBasis (k := k) (G := G)).repr.toEquiv.injective).countable

end BorelSmith.Adams

namespace ComplexRepClass

variable {G : Type v} [Group G] [Finite G]

/-- **The set of isomorphism classes of complex representations of a finite group is countable.** -/
instance instCountable : Countable (ComplexRepClass G) := toRepRing_injective.countable

end ComplexRepClass

/-! ### Subrepresentations are direct summands -/

namespace ComplexRep

variable {G : Type v} [Group G]

/-- An invariant subspace as a representation. -/
def ofSubrepresentation (V : ComplexRep G)
    (B : Subrepresentation (Representation.ofDistribMulAction ℂ G V)) : ComplexRep G :=
  letI : DistribMulAction G B.toSubmodule :=
    { smul := fun g x ↦ ⟨g • (x : V), B.apply_mem_toSubmodule g x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G (x : V))
      mul_smul := fun g h x ↦ Subtype.ext (mul_smul g h (x : V))
      smul_zero := fun g ↦ Subtype.ext (smul_zero g)
      smul_add := fun g x y ↦ Subtype.ext (smul_add g (x : V) y) }
  letI : SMulCommClass G ℂ B.toSubmodule :=
    ⟨fun g c x ↦ Subtype.ext (smul_comm g c (x : V))⟩
  ⟨B.toSubmodule⟩

/-- **A subrepresentation is a direct summand** (theorem of Maschke): if there is an injective
homomorphism `U → V` of representations of a finite group, then `V ≅ U ⊕ R`, such that the given
homomorphism corresponds to the inclusion of `U`. -/
theorem exists_isIsomorphic_prod_of_injective [Finite G] {U V : ComplexRep G} (f : U →ₗ[ℂ] V)
    (hf : Function.Injective f) (hfG : ∀ (g : G) u, f (g • u) = g • f u) :
    ∃ (R : ComplexRep G) (e : U.prod R ≃ₗ[ℂ] V), (∀ (g : G) p, e (g • p) = g • e p) ∧
      ∀ u, e ((u, 0) : U × R) = f u := by
  let A : Subrepresentation (Representation.ofDistribMulAction ℂ G V) :=
    ⟨LinearMap.range f, by
      rintro g _ ⟨u, rfl⟩
      exact ⟨g • u, hfG g u⟩⟩
  obtain ⟨B, hB⟩ := exists_isCompl A
  have hB' : IsCompl (LinearMap.range f) B.toSubmodule := by
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · have h := congrArg Subrepresentation.toSubmodule (disjoint_iff.1 hB.1)
      rwa [Subrepresentation.toSubmodule_inf] at h
    · have h := congrArg Subrepresentation.toSubmodule (codisjoint_iff.1 hB.2)
      rwa [Subrepresentation.toSubmodule_sup] at h
  refine ⟨V.ofSubrepresentation B, ((LinearEquiv.ofInjective f hf).prodCongr (.refl ℂ _)).trans
    (Submodule.prodEquivOfIsCompl _ _ hB'), fun g p ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨u, b, hb⟩ := p
    change f (g • u) + (g • b : V) = g • (f u + b)
    rw [hfG, smul_add]
  · exact add_zero (f u)

end ComplexRep

/-! ### Cofinal sequences -/

namespace CofinalSequence

open ComplexRep ComplexRepClass

variable {G : Type v} [Group G] [Finite G] {S : AddSubmonoid (ComplexRepClass G)}

/-- **Cofinal sequences given by inclusions.** Let `V_0 → V_1 → …` be injective homomorphisms of
representations of the class `S`, such that each representation of `S` is isomorphic to a
subrepresentation of some `V_i`. Then the `V_i` are the representations of a cofinal sequence whose
inclusions are the given homomorphisms (`TopComb.CofinalSequence.ofInjective_iso`). -/
def ofInjective (V : ℕ → ComplexRep G) (f : ∀ i, V i →ₗ[ℂ] V (i + 1))
    (hf : ∀ i, Function.Injective (f i)) (hfG : ∀ i (g : G) v, f i (g • v) = g • f i v)
    (hV : ∀ i, ComplexRepClass.mk (V i) ∈ S) (hS : ∀ U : ComplexRep G, ComplexRepClass.mk U ∈ S →
      ∃ i, ∃ k : U →ₗ[ℂ] V i, Function.Injective k ∧ ∀ (g : G) u, k (g • u) = g • k u) :
    CofinalSequence S where
  V := V
  W i := (exists_isIsomorphic_prod_of_injective (f i) (hf i) (hfG i)).choose
  iso i := (exists_isIsomorphic_prod_of_injective (f i) (hf i) (hfG i)).choose_spec.choose
  iso_smul i :=
    (exists_isIsomorphic_prod_of_injective (f i) (hf i) (hfG i)).choose_spec.choose_spec.1
  mem := hV
  cofinal U hU := by
    obtain ⟨i, k, hk, hkG⟩ := hS U hU
    obtain ⟨Q, e', he', -⟩ := exists_isIsomorphic_prod_of_injective k hk hkG
    exact ⟨i, Q, IsIsomorphic.symm ⟨e', he'⟩⟩

theorem ofInjective_iso (V : ℕ → ComplexRep G) (f : ∀ i, V i →ₗ[ℂ] V (i + 1)) (hf hfG)
    (hV : ∀ i, ComplexRepClass.mk (V i) ∈ S) (hS) (i : ℕ) (v : V i) :
    (ofInjective V f hf hfG hV hS).iso i
      ((v, 0) : V i × (ofInjective V f hf hfG hV hS).W i) = f i v :=
  (exists_isIsomorphic_prod_of_injective (f i) (hf i) (hfG i)).choose_spec.choose_spec.2 v

variable (S)

/-- **Cofinal sequences exist** for each class of representations of a finite group which is closed
under direct sums (T. tom Dieck, *Transformation Groups*, p. 195). -/
theorem nonempty : Nonempty (CofinalSequence S) := by
  obtain ⟨s, hs⟩ := exists_surjective_nat S
  let R : ℕ → ComplexRep G := fun i ↦ (s i : ComplexRepClass G).out
  have hR : ∀ i, ComplexRepClass.mk (R i) = s i := fun i ↦ Quotient.out_eq _
  let V : ℕ → ComplexRep G := fun i ↦ i.rec (R 0) fun i U ↦ U.prod (R (i + 1))
  refine ⟨⟨V, fun i ↦ R (i + 1), fun i ↦ .refl ℂ _, fun _ _ _ ↦ rfl, fun i ↦ ?_, fun U hU ↦ ?_⟩⟩
  · induction i with
    | zero => exact (hR 0).symm ▸ (s 0).2
    | succ i ih =>
      have h : ComplexRepClass.mk (V i) + ComplexRepClass.mk (R (i + 1)) ∈ S :=
        S.add_mem ih ((hR (i + 1)).symm ▸ (s (i + 1)).2)
      exact h
  · obtain ⟨i, hi⟩ := hs ⟨ComplexRepClass.mk U, hU⟩
    have hi' : IsIsomorphic (R i) U := mk_eq_mk_iff.1 ((hR i).trans (congrArg Subtype.val hi))
    refine ⟨i, ?_⟩
    cases i with
    | zero =>
      exact ⟨.zero G,
        hi'.trans ((isIsomorphic_zero_prod U).symm.trans (isIsomorphic_prod_comm _ _))⟩
    | succ i => exact ⟨V i, (isIsomorphic_prod_comm _ _).trans (hi'.prod (.refl _))⟩

end CofinalSequence

end TopComb
