module

public import TopComb.GroupTheory.AdamsGalois
public import TopComb.GroupTheory.AdamsOrbits
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Representations with irreducible components which are conjugate in pairs

Let `G` be a finite group of order `l` and let `ω` be a primitive `l`-th root of unity. The values
of the characters of `G` lie in the field `ℚ(ω)`. Two representations are conjugate if an element
of the Galois group `Gal(ℚ(ω)/ℚ)` carries one character to the other. Equivalently, the second
character is `g ↦ χ(gⁿ)` for a number `n` prime to `l`, where `χ` is the first character.

The irreducible components of two representations `V` and `W` are conjugate in pairs if and only if
`dim V^H = dim W^H` for all subgroups `H` of `G`. This is a statement about the kernel of the
dimension function on the representation ring (T. tom Dieck, *Transformation Groups*, III (5.9)).
It is used in A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant
Maps*, Section 5.5.

* `TopComb.IsGaloisConjugate`: conjugate class functions;
* `TopComb.isGaloisConjugate_character_iff`: the description by powers of group elements;
* `TopComb.IrreducibleDecomposition`: decompositions into irreducible subrepresentations;
* `TopComb.IrreducibleDecomposition.finrank_invariants_eq_iff`: the main equivalence, for given
  decompositions;
* `TopComb.isGaloisConjugate_of_invariants_eq_bot`: irreducible representations without fixed
  vectors of nontrivial subgroups are conjugate.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory Module
open scoped Classical IntermediateField

namespace TopComb

section Definition

variable {k G : Type*} [Field k] [Algebra k ℂ]

/-- The functions `χ` and `ψ` on a finite group `G` of order `l` are **conjugate** if their values
lie in the field `ℚ(ω)`, where `ω = exp(2πi/l)`, and an element of the Galois group `Gal(ℚ(ω)/ℚ)`
carries `χ` to `ψ`. -/
def IsGaloisConjugate (χ ψ : G → k) : Prop :=
  ∃ s : Gal(ℚ⟮Cyclotomic.complexRoot (Nat.card G)⟯/ℚ), ∀ g,
    ∃ z : ℚ⟮Cyclotomic.complexRoot (Nat.card G)⟯,
      (z : ℂ) = algebraMap k ℂ (χ g) ∧ (s z : ℂ) = algebraMap k ℂ (ψ g)

/-- Conjugacy is symmetric. -/
theorem IsGaloisConjugate.symm {χ ψ : G → k} (h : IsGaloisConjugate χ ψ) :
    IsGaloisConjugate ψ χ := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s.symm, fun g => ?_⟩
  obtain ⟨z, h1, h2⟩ := hs g
  exact ⟨s z, h2, by rw [AlgEquiv.symm_apply_apply, h1]⟩

variable [Group G] [Finite G]

/-- **Conjugate characters.** The character `ψ` is conjugate to the character `χ` of a
representation if and only if `ψ(g) = χ(gⁿ)` for a number `n` prime to the order of the group. -/
theorem isGaloisConjugate_character_iff {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) (ψ : G → k) :
    IsGaloisConjugate ρ.character ψ ↔
      ∃ n : ℕ, (Nat.card G).Coprime n ∧ ∀ g, ψ g = ρ.character (g ^ n) := by
  let l := Nat.card G
  let ω := Cyclotomic.complexRoot l
  let K := ℚ⟮ω⟯
  have hω : IsPrimitiveRoot ω l := Cyclotomic.isPrimitiveRoot_complexRoot
  let ζ : K := ⟨ω, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hζ : IsPrimitiveRoot ζ l := IsPrimitiveRoot.coe_submonoidClass_iff.mp hω
  have : IsCyclotomicExtension {l} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin l ℚ ℂ K hω).mpr rfl
  have : NumberField K := IsCyclotomicExtension.numberField {l} ℚ K
  have hrange (z : Cyclotomic l) : Cyclotomic.complexEmbedding z ∈ K := by
    have h := Cyclotomic.mem_range_complexEmbedding_iff.mp ⟨z, rfl⟩
    have hle : Algebra.adjoin ℤ {ω} ≤ K.toSubalgebra.restrictScalars ℤ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr ζ.2)
    exact hle h
  let ι : Cyclotomic l →+* K := Cyclotomic.complexEmbedding.codRestrict K hrange
  have key (s : Gal(K/ℚ)) (g : G) : ∃ z : K, (z : ℂ) = algebraMap k ℂ (ρ.character g) ∧
      (s z : ℂ) = algebraMap k ℂ
        (ρ.character (g ^ (IsCyclotomicExtension.Rat.galEquivZMod l K s).val.val)) := by
    have hg : g ^ l = 1 := pow_card_eq_one'
    obtain ⟨x, hx⟩ := Cyclotomic.mem_range_complexEmbedding_iff.mpr
      (Representation.char_mem_adjoin_of_isPrimitiveRoot (Representation.baseChange ℂ ρ) hω hg)
    refine ⟨ι x, hx.trans (Representation.character_baseChange _ _), ?_⟩
    refine Eq.trans ?_ (Representation.character_baseChange ρ _)
    refine Representation.map_cyclotomic_character_eq_character_pow
      (Representation.baseChange ℂ ρ) hg hx
      ((K.val : K →+* ℂ).comp ((s : K →+* K).comp ι)) ?_
    have h1 : ι (Cyclotomic.zeta l) = ζ := Subtype.ext Cyclotomic.complexEmbedding_zeta
    change ((s (ι (Cyclotomic.zeta l)) : K) : ℂ) = _
    rw [h1, IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq l K s hζ.pow_eq_one]
    rfl
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨_, (ZMod.val_coe_unit_coprime (IsCyclotomicExtension.Rat.galEquivZMod l K s)).symm,
      fun g => ?_⟩
    obtain ⟨z, h1, h2⟩ := hs g
    obtain ⟨z', h1', h2'⟩ := key s g
    obtain rfl : z = z' := Subtype.ext (h1.trans h1'.symm)
    exact (algebraMap k ℂ).injective (h2.symm.trans h2')
  · rintro ⟨n, hn, h⟩
    refine ⟨(IsCyclotomicExtension.Rat.galEquivZMod l K).symm (ZMod.unitOfCoprime n hn.symm),
      fun g => ?_⟩
    obtain ⟨z, h1, h2⟩ :=
      key ((IsCyclotomicExtension.Rat.galEquivZMod l K).symm (ZMod.unitOfCoprime n hn.symm)) g
    refine ⟨z, h1, h2.trans ?_⟩
    rw [MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime, ZMod.val_natCast, h]
    exact congrArg (fun x => algebraMap k ℂ (ρ.character x)) (pow_mod_natCard g n)

end Definition

section Decomposition

variable {k : Type*} [Field k] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]

/-- A **decomposition into irreducible components**: the space is the internal direct sum of a
finite family of irreducible subrepresentations. -/
structure IrreducibleDecomposition (ρ : Representation k G V) (ι : Type*) [DecidableEq ι] where
  /-- The components. -/
  component : ι → Subrepresentation ρ
  /-- The components are irreducible. -/
  irreducible : ∀ i, (component i).toRepresentation.IsIrreducible
  /-- The space is the direct sum of the components. -/
  isInternal : DirectSum.IsInternal fun i => (component i).toSubmodule

/-- The character is the sum of the characters of the components. -/
theorem IrreducibleDecomposition.character_eq [FiniteDimensional k V] {ρ : Representation k G V}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : IrreducibleDecomposition ρ ι) (g : G) :
    ρ.character g = ∑ i, (A.component i).toRepresentation.character g :=
  LinearMap.trace_eq_sum_trace_restrict A.isInternal
    fun i _ hv => (A.component i).apply_mem_toSubmodule g hv

end Decomposition

/-- Two finite families with the same number of members of each kind correspond by a bijection. -/
theorem exists_equiv_of_card_fiber_eq {ι κ α : Type*} [Fintype ι] [Fintype κ] (u : ι → α)
    (v : κ → α) (h : ∀ c, Fintype.card {i // u i = c} = Fintype.card {j // v j = c}) :
    ∃ e : ι ≃ κ, ∀ i, v (e i) = u i := by
  let e := (Equiv.sigmaFiberEquiv u).symm.trans
    ((Equiv.sigmaCongrRight fun c => Fintype.equivOfCardEq (h c)).trans (Equiv.sigmaFiberEquiv v))
  exact ⟨e, fun i => (Fintype.equivOfCardEq (h (u i)) ⟨i, rfl⟩).2⟩

open BorelSmith BorelSmith.Adams

universe u v

variable {k : Type u} [Field k] [CharZero k] {G : Type v} [Group G] [Fintype G]
  {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- The class of an irreducible representation. -/
def simpleClass (ρ : Representation k G V) (h : ρ.IsIrreducible) : SimpleClass k G :=
  ⟨SplitK0.of (FDRep.of ρ), FDRep.of ρ, (FDRep.simple_iff_isIrreducible _).mpr h, rfl⟩

/-- The chosen simple class in the Adams orbit of a simple class. -/
theorem exists_representative (i : SimpleClass k G) :
    ∃ j : SimpleClass k G, representative (cls i) = cls j := by
  obtain ⟨j, hj⟩ := exists_orbitRep i
  exact ⟨j.val, hj⟩

/-- The class of a representation is the sum of the classes of its components. -/
theorem IrreducibleDecomposition.of_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : IrreducibleDecomposition ρ ι) :
    (SplitK0.of (FDRep.of ρ) : repRing k G) =
      ∑ i, cls (simpleClass _ (A.irreducible i)) := by
  apply repRingCharacter_injective
  ext g
  rw [map_sum, Finset.sum_apply]
  refine (congrFun (repRingCharacter_of _) g).trans ((A.character_eq g).trans ?_)
  exact Finset.sum_congr rfl fun i _ =>
    (congrFun (repRingCharacter_of (FDRep.of (A.component i).toRepresentation)) g).symm

/-- Equality of the dimensions of all fixed spaces as an equality of dimension functions. -/
theorem dim_of_eq_iff :
    dim k G (SplitK0.of (FDRep.of ρ)) = dim k G (SplitK0.of (FDRep.of σ)) ↔
      ∀ H : Subgroup G, finrank k (Representation.invariants (ρ.comp H.subtype)) =
        finrank k (Representation.invariants (σ.comp H.subtype)) := by
  refine funext_iff.trans (forall_congr' fun H => ?_)
  rw [dim_of, dim_of]
  exact Nat.cast_inj

variable [Algebra k ℂ]

/-- Irreducible representations are conjugate if and only if the fixed spaces of all subgroups have
the same dimensions. -/
theorem isGaloisConjugate_iff_finrank_invariants (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) :
    IsGaloisConjugate ρ.character σ.character ↔
      ∀ H : Subgroup G, finrank k (Representation.invariants (ρ.comp H.subtype)) =
        finrank k (Representation.invariants (σ.comp H.subtype)) := by
  have : Simple (FDRep.of ρ) := (FDRep.simple_iff_isIrreducible _).mpr hρ
  have : Simple (FDRep.of σ) := (FDRep.simple_iff_isIrreducible _).mpr hσ
  rw [isGaloisConjugate_character_iff, ← dim_of_eq_iff, dim_simple_eq_iff]
  rfl

/-- **Components which are conjugate in pairs.** Let `V = ⨁ A_i` and `W = ⨁ B_j` be decompositions
into irreducible components. Then `dim V^H = dim W^H` for all subgroups `H` if and only if there is
a bijection between the components such that corresponding components are conjugate. -/
theorem IrreducibleDecomposition.finrank_invariants_eq_iff {ι κ : Type*} [Finite ι] [Finite κ]
    [DecidableEq ι] [DecidableEq κ] (A : IrreducibleDecomposition ρ ι)
    (B : IrreducibleDecomposition σ κ) :
    (∀ H : Subgroup G, finrank k (Representation.invariants (ρ.comp H.subtype)) =
        finrank k (Representation.invariants (σ.comp H.subtype))) ↔
      ∃ e : ι ≃ κ, ∀ i, IsGaloisConjugate (A.component i).toRepresentation.character
        (B.component (e i)).toRepresentation.character := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  choose r hr using exists_representative (k := k) (G := G)
  let a i := r (simpleClass _ (A.irreducible i))
  let b j := r (simpleClass _ (B.irreducible j))
  have hab (i : ι) (j : κ) : b j = a i ↔
      IsGaloisConjugate (A.component i).toRepresentation.character
        (B.component j).toRepresentation.character := by
    rw [isGaloisConjugate_iff_finrank_invariants (A.irreducible i) (B.irreducible j),
      ← dim_of_eq_iff, ← normalForm_eq_iff]
    change _ ↔ normalForm (cls (simpleClass _ (A.irreducible i))) =
      normalForm (cls (simpleClass _ (B.irreducible j)))
    rw [normalForm_cls, normalForm_cls, hr, hr]
    exact eq_comm.trans cls_injective.eq_iff.symm
  have hsum : (∀ H : Subgroup G, finrank k (Representation.invariants (ρ.comp H.subtype)) =
      finrank k (Representation.invariants (σ.comp H.subtype))) ↔
      ∑ i, cls (a i) = ∑ j, cls (b j) := by
    rw [← dim_of_eq_iff, ← normalForm_eq_iff, A.of_eq_sum, B.of_eq_sum, map_sum, map_sum]
    simp only [normalForm_cls, hr]
    rfl
  rw [hsum]
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_equiv_of_card_fiber_eq a b fun c => by
      have h1 := DFunLike.congr_fun (congrArg simpleBasis.repr h) c
      simp only [map_sum, ← simpleBasis_apply, Basis.repr_self, Finsupp.finsetSum_apply,
        Finsupp.single_apply, Finset.sum_boole] at h1
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact_mod_cast h1
    exact ⟨e, fun i => (hab i _).mp (he i)⟩
  · rintro ⟨e, he⟩
    exact Fintype.sum_equiv e _ _ fun i => congrArg cls ((hab i _).mpr (he i)).symm

/-- **Free irreducible representations are conjugate.** Two irreducible representations of a finite
group in which only the trivial subgroup has nonzero fixed vectors are conjugate. For cyclic groups
these are the faithful irreducible representations. -/
theorem isGaloisConjugate_of_invariants_eq_bot (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible)
    (h : ∀ H : Subgroup G, H ≠ ⊥ → Representation.invariants (ρ.comp H.subtype) = ⊥)
    (h' : ∀ H : Subgroup G, H ≠ ⊥ → Representation.invariants (σ.comp H.subtype) = ⊥) :
    IsGaloisConjugate ρ.character σ.character := by
  have hV := hρ.nontrivial
  have hW := hσ.nontrivial
  have hbot {U : Type u} [AddCommGroup U] [Module k U] (τ : Representation k G U) :
      finrank k (Representation.invariants (τ.comp (⊥ : Subgroup G).subtype)) = finrank k U := by
    have h1 : Representation.invariants (τ.comp (⊥ : Subgroup G).subtype) = ⊤ :=
      eq_top_iff.mpr fun v _ g => by
        rw [Subsingleton.elim g 1, map_one]
        rfl
    rw [h1, finrank_top]
  let x : repRing k G := SplitK0.of (FDRep.of ρ)
  let y : repRing k G := SplitK0.of (FDRep.of σ)
  have hd : dim k G ((finrank k W : ℤ) • x) = dim k G ((finrank k V : ℤ) • y) := by
    ext H
    rw [map_zsmul, map_zsmul, Pi.smul_apply, Pi.smul_apply, dim_of, dim_of]
    change (finrank k W : ℤ) • (finrank k (Representation.invariants (ρ.comp H.subtype)) : ℤ) =
      (finrank k V : ℤ) • (finrank k (Representation.invariants (σ.comp H.subtype)) : ℤ)
    by_cases hH : H = ⊥
    · subst hH
      rw [hbot, hbot, smul_eq_mul, smul_eq_mul, mul_comm]
    · rw [h H hH, h' H hH, finrank_bot, finrank_bot, Nat.cast_zero, smul_zero, smul_zero]
  rw [isGaloisConjugate_iff_finrank_invariants hρ hσ, ← dim_of_eq_iff, ← normalForm_eq_iff]
  obtain ⟨i, hi⟩ := exists_representative (simpleClass ρ hρ)
  obtain ⟨j, hj⟩ := exists_representative (simpleClass σ hσ)
  have hx : normalForm x = cls i := (normalForm_cls (simpleClass ρ hρ)).trans hi
  have hy : normalForm y = cls j := (normalForm_cls (simpleClass σ hσ)).trans hj
  rw [← normalForm_eq_iff, map_zsmul, map_zsmul, hx, hy] at hd
  change normalForm x = normalForm y
  rw [hx, hy]
  by_contra hne
  have h1 := DFunLike.congr_fun (congrArg simpleBasis.repr hd) i
  rw [map_zsmul, map_zsmul, ← simpleBasis_apply, ← simpleBasis_apply, Basis.repr_self,
    Basis.repr_self, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne fun e => hne (congrArg cls e), smul_zero, smul_eq_mul, mul_one,
    Nat.cast_eq_zero] at h1
  exact finrank_pos.ne' h1

end TopComb
