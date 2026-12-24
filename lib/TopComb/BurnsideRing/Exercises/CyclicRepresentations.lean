module

public import TopComb.BurnsideRing.Exercises.EulerClasses
public import TopComb.GroupTheory.AdamsGalois
public import TopComb.GroupTheory.ExteriorDivisibility
public import TopComb.GroupTheory.NormalPlaneCyclic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The representation ring of a finite cyclic group

T. tom Dieck, *Transformation Groups* (1987), IV (10.22), Exercise 8, p. 292, first part.

Let `G` be a finite cyclic group of order `m` with generator `g` and let `u` be a primitive `m`-th
root of unity in `ℂ`. The standard representation `x` is the one-dimensional representation with
`g ↦ u` (`standardClass`).

* `cyclicRepRingEquiv`: `ℤ[X]/(X^m - 1) ≅ R(G)`, `X ↦ x`.
* `range_atElement`: the evaluation of characters at `g` has image `ℤ[u]`.
* `isLocalization_eulerSubmonoid`: evaluation at `g` identifies the localization of `R(G)` at the
  Euler classes of the representations without trivial direct summand with `ℤ[1/m, u]`.
-/

@[expose] public section

noncomputable section

open TauCeti Module MulAction Polynomial TopComb.BorelSmith TopComb.BorelSmith.Adams

namespace TopComb.ExteriorCharacters

universe v

section RootRings

/-- The subring `ℤ[u, 1/n | n ∈ N]` of the complex numbers. -/
def rootRing (u : ℂ) (N : Set ℕ) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ (insert u ((fun n : ℕ => (n : ℂ)⁻¹) '' N))

variable {u : ℂ} {N : Set ℕ}

lemma adjoin_le_rootRing (u : ℂ) (N : Set ℕ) : Algebra.adjoin ℤ {u} ≤ rootRing u N :=
  Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

lemma self_mem_rootRing (u : ℂ) (N : Set ℕ) : u ∈ rootRing u N :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

lemma inv_mem_rootRing {n : ℕ} (hn : n ∈ Submonoid.closure N) : (n : ℂ)⁻¹ ∈ rootRing u N := by
  induction hn using Submonoid.closure_induction with
  | mem n hn => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩)
  | one => simp [one_mem]
  | mul a b _ _ ha hb => rw [Nat.cast_mul, mul_inv]; exact mul_mem ha hb

/-- Every element of `ℤ[u, 1/n | n ∈ N]` is a fraction with numerator in `ℤ[u]` and denominator a
product of elements of `N`. -/
lemma exists_mul_mem_of_mem_rootRing (h0 : 0 ∉ N) {z : ℂ} (hz : z ∈ rootRing u N) :
    ∃ n ∈ Submonoid.closure N, z * n ∈ Algebra.adjoin ℤ {u} := by
  have hcast : ∀ n : ℕ, (n : ℂ) ∈ Algebra.adjoin ℤ {u} := fun n => natCast_mem _ n
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨n, hn, rfl⟩
    · exact ⟨1, one_mem _, by simp⟩
    · have hn0 : (n : ℂ) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        rintro rfl
        exact h0 hn
      exact ⟨n, Submonoid.subset_closure hn, by
        change (n : ℂ)⁻¹ * n ∈ _
        rw [inv_mul_cancel₀ hn0]; exact one_mem _⟩
  | algebraMap r => exact ⟨1, one_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    refine ⟨a * b, mul_mem ha hb, ?_⟩
    have : (x + y) * ((a * b : ℕ) : ℂ) = x * a * b + y * b * a := by push_cast; ring
    rw [this]
    exact add_mem (mul_mem hx (hcast b)) (mul_mem hy (hcast a))
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    refine ⟨a * b, mul_mem ha hb, ?_⟩
    have : x * y * ((a * b : ℕ) : ℂ) = x * a * (y * b) := by push_cast; ring
    rw [this]
    exact mul_mem hx hy

/-- A criterion for a ring homomorphism with image `ℤ[u]` to be a localization with values in
`ℤ[u, 1/n | n ∈ N]`. -/
theorem isLocalization_rootRing {A : Type*} [CommRing A] (T : Submonoid A) (h0 : 0 ∉ N)
    [Algebra A (rootRing u N)]
    (hrange : ∀ z ∈ Algebra.adjoin ℤ {u}, ∃ a : A, (algebraMap A (rootRing u N) a : ℂ) = z)
    (hT : ∀ t ∈ T, ∃ z ∈ Algebra.adjoin ℤ {u}, ∃ n ∈ Submonoid.closure N,
      (algebraMap A (rootRing u N) t : ℂ) * z = n)
    (hN : ∀ n ∈ N, ∃ t ∈ T, (algebraMap A (rootRing u N) t : ℂ) = n)
    (hker : ∀ a, algebraMap A (rootRing u N) a = 0 → ∃ t ∈ T, t * a = 0) :
    IsLocalization T (rootRing u N) := by
  have hne : ∀ n ∈ Submonoid.closure N, (n : ℂ) ≠ 0 := fun n hn => by
    rw [Nat.cast_ne_zero]
    induction hn using Submonoid.closure_induction with
    | mem n hn => rintro rfl; exact h0 hn
    | one => exact one_ne_zero
    | mul a b _ _ ha hb => exact mul_ne_zero ha hb
  have hN' : ∀ n ∈ Submonoid.closure N, ∃ t ∈ T, (algebraMap A (rootRing u N) t : ℂ) = n := by
    intro n hn
    induction hn using Submonoid.closure_induction with
    | mem n hn => exact hN n hn
    | one => exact ⟨1, one_mem _, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨s, hs, hs'⟩ := ha
      obtain ⟨t, ht, ht'⟩ := hb
      exact ⟨s * t, mul_mem hs ht, by
        rw [map_mul, Nat.cast_mul, ← hs', ← ht']; rfl⟩
  refine ⟨fun t => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · obtain ⟨z, hz, n, hn, h⟩ := hT t t.2
    refine IsUnit.of_mul_eq_one
      ⟨z * (n : ℂ)⁻¹, mul_mem (adjoin_le_rootRing u N hz) (inv_mem_rootRing hn)⟩
      (Subtype.ext ?_)
    change (algebraMap A (rootRing u N) t : ℂ) * (z * (n : ℂ)⁻¹) = 1
    rw [← mul_assoc, h, mul_inv_cancel₀ (hne n hn)]
  · obtain ⟨n, hn, h⟩ := exists_mul_mem_of_mem_rootRing h0 z.2
    obtain ⟨a, ha⟩ := hrange _ h
    obtain ⟨t, ht, ht'⟩ := hN' n hn
    refine ⟨(a, ⟨t, ht⟩), Subtype.ext ?_⟩
    change (z : ℂ) * (algebraMap A (rootRing u N) t : ℂ) = _
    rw [ht', ha]
  · obtain ⟨t, ht, h'⟩ := hker (x - y) (by rw [map_sub, h, sub_self])
    exact ⟨⟨t, ht⟩, by rwa [mul_sub, sub_eq_zero] at h'⟩

end RootRings

variable {G : Type v} [Group G]

/-- The one-dimensional complex representation given by a homomorphism `G → ℂˣ`. -/
def lineRep (χ : G →* ℂˣ) : FDRep ℂ G :=
  FDRep.of ((Algebra.lmul ℂ ℂ).toRingHom.toMonoidHom.comp ((Units.coeHom ℂ).comp χ))

lemma lineRep_apply (χ : G →* ℂˣ) (g : G) (z : ℂ) : (lineRep χ).ρ g z = (χ g : ℂ) * z := rfl

lemma finrank_lineRep (χ : G →* ℂˣ) : finrank ℂ (lineRep χ).V = 1 := finrank_self ℂ

lemma character_lineRep (χ : G →* ℂˣ) (g : G) : (lineRep χ).character g = χ g := by
  have h : (lineRep χ).ρ g = (χ g : ℂ) • (1 : Module.End ℂ (lineRep χ).V) :=
    LinearMap.ext fun z => rfl
  change LinearMap.trace ℂ (lineRep χ).V ((lineRep χ).ρ g) = _
  rw [h, map_smul, LinearMap.trace_one, finrank_lineRep, Nat.cast_one, smul_eq_mul, mul_one]

/-- The class of the one-dimensional representation given by a homomorphism `G → ℂˣ`. -/
def lineClass (χ : G →* ℂˣ) : repRing ℂ G := SplitK0.of (lineRep χ)

@[simp] lemma character_lineClass (χ : G →* ℂˣ) (g : G) :
    repRingCharacter ℂ G (lineClass χ) g = χ g := by
  rw [lineClass, repRingCharacter_of, character_lineRep]

/-- The character of a one-dimensional representation is a homomorphism. -/
lemma exists_character_eq_of_finrank (V : FDRep ℂ G) (hV : finrank ℂ V.V = 1) :
    ∃ χ : G →* ℂˣ, ∀ g, V.character g = χ g := by
  have h : ∀ g, V.ρ g = V.character g • (1 : Module.End ℂ V.V) := fun g =>
    LinearMap.eq_trace_smul_one_of_finrank_eq_one hV _
  have h1 : V.character 1 = 1 := by rw [FDRep.char_one, hV, Nat.cast_one]
  have hmul : ∀ a b, V.character (a * b) = V.character a * V.character b := fun a b => by
    change LinearMap.trace ℂ V.V (V.ρ (a * b)) = _
    rw [map_mul, h a, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    rfl
  let χ : G →* ℂ := { toFun := V.character, map_one' := h1, map_mul' := hmul }
  exact ⟨χ.toHomUnits, fun g => rfl⟩

variable [Finite G]

lemma lineClass_mul (χ ψ : G →* ℂˣ) : lineClass (χ * ψ) = lineClass χ * lineClass ψ :=
  repRingCharacter_injective (funext fun g => by simp)

lemma lineClass_pow (χ : G →* ℂˣ) (n : ℕ) : lineClass (χ ^ n) = lineClass χ ^ n :=
  repRingCharacter_injective (funext fun g => by simp)

/-- For a nontrivial one-dimensional representation `L` the element `1 - L` is an Euler class. -/
lemma one_sub_lineClass_mem {χ : G →* ℂˣ} (hχ : χ ≠ 1) :
    1 - lineClass χ ∈ eulerSubmonoid ℂ G := by
  have := Fintype.ofFinite G
  refine ⟨lineRep χ, fun v hv => ?_, lambda_line _ (finrank_lineRep χ)⟩
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.mp hχ
  by_contra hv0
  have key : ∀ w : ℂ, w ≠ 0 → (χ h : ℂ) * w = w → False := fun w hw h1 =>
    hh (Units.ext (mul_right_cancel₀ hw (h1.trans (one_mul _).symm)))
  exact key v hv0 (hv h)

section Cyclic

variable {g : G} (hg : ∀ h : G, h ∈ Subgroup.zpowers g) {u : ℂ}
  (hu : IsPrimitiveRoot u (Nat.card G))

omit [Finite G] in
include hg in
lemma orderOf_generator : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg

/-- The standard character of a finite cyclic group with generator `g`: it maps `g` to the
primitive root of unity `u`. -/
def standardCharacter : G →* ℂˣ :=
  monoidHomOfForallMemZpowers hg (g' := (hu.isUnit Nat.card_pos.ne').unit) (by
    rw [orderOf_generator hg]
    exact orderOf_dvd_of_pow_eq_one (Units.ext hu.pow_eq_one))

@[simp] lemma standardCharacter_generator : (standardCharacter hg hu g : ℂ) = u := by
  rw [standardCharacter, monoidHomOfForallMemZpowers_apply_gen]
  rfl

/-- The class of the standard representation of a finite cyclic group. -/
def standardClass : repRing ℂ G := lineClass (standardCharacter hg hu)

lemma standardCharacter_pow (n : ℕ) : (standardCharacter hg hu (g ^ n) : ℂ) = u ^ n := by
  rw [map_pow, Units.val_pow_eq_pow_val, standardCharacter_generator]

include hg in
lemma exists_eq_pow (h : G) : ∃ n : ℕ, g ^ n = h := by
  have h' := hg h
  rw [← mem_powers_iff_mem_zpowers] at h'
  exact h'

/-- Every one-dimensional representation of a finite cyclic group is a power of the standard
one. -/
lemma exists_eq_standardCharacter_pow (χ : G →* ℂˣ) :
    ∃ n : ℕ, χ = standardCharacter hg hu ^ n := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have h1 : (χ g : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  obtain ⟨n, -, hn⟩ := hu.eq_pow_of_pow_eq_one h1
  refine ⟨n, MonoidHom.ext fun h => ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_pow hg h
  refine Units.ext ?_
  rw [map_pow, map_pow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, standardCharacter_generator, hn]

/-- The ring homomorphism `ℤ[X] → R(G)`, `X ↦ x`. -/
def polynomialToRepRing : ℤ[X] →+* repRing ℂ G :=
  (aeval (standardClass hg hu)).toRingHom

lemma character_polynomialToRepRing (P : ℤ[X]) (n : ℕ) :
    repRingCharacter ℂ G (polynomialToRepRing hg hu P) (g ^ n) = aeval (u ^ n) P := by
  change atElement ℂ (g ^ n) (aeval (standardClass hg hu) P) = _
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · change repRingCharacter ℂ G (standardClass hg hu) (g ^ n) = _
    rw [standardClass, character_lineClass, standardCharacter_pow]

lemma surjective_polynomialToRepRing : Function.Surjective (polynomialToRepRing hg hu) := by
  have := Fintype.ofFinite G
  have : IsCyclic G := ⟨g, hg⟩
  have key : ∀ V : FDRep ℂ G, SplitK0.of V ∈ (polynomialToRepRing hg hu).range := by
    refine simple_induction (fun x => x ∈ (polynomialToRepRing hg hu).range) (zero_mem _)
      (fun i => ?_) fun x y => add_mem
    obtain ⟨V, hV, hi⟩ := exists_simple i
    obtain ⟨χ, hχ⟩ := exists_character_eq_of_finrank V
      (NormalPlane.finrank_complex_of_simple_cyclic V)
    obtain ⟨n, hn⟩ := exists_eq_standardCharacter_pow hg hu χ
    refine ⟨X ^ n, ?_⟩
    rw [map_pow, hi]
    change (aeval (standardClass hg hu) X) ^ n = _
    rw [aeval_X, standardClass, ← lineClass_pow, ← hn]
    exact repRingCharacter_injective (funext fun a => by
      rw [character_lineClass, repRingCharacter_of, hχ])
  intro x
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  exact sub_mem (key V) (key W)

lemma ker_polynomialToRepRing :
    RingHom.ker (polynomialToRepRing hg hu) = Ideal.span {(X ^ Nat.card G - 1 : ℤ[X])} := by
  have hm : 0 < Nat.card G := Nat.card_pos
  have hmonic : (X ^ Nat.card G - 1 : ℤ[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℤ) hm.ne'
  have hdeg : (X ^ Nat.card G - 1 : ℤ[X]).natDegree = Nat.card G := by
    simpa using natDegree_X_pow_sub_C (n := Nat.card G) (a := (1 : ℤ))
  apply le_antisymm
  · intro P hP
    rw [Ideal.mem_span_singleton, ← modByMonic_eq_zero_iff_dvd hmonic]
    have hroot : ∀ n : ℕ, aeval (u ^ n) (P %ₘ (X ^ Nat.card G - 1)) = 0 := fun n => by
      have h1 : aeval (u ^ n) (X ^ Nat.card G - 1 : ℤ[X]) = 0 := by
        rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul, hu.pow_eq_one,
          one_pow, sub_self]
      rw [aeval_modByMonic_eq_self_of_root h1, ← character_polynomialToRepRing hg hu,
        RingHom.mem_ker.mp hP, map_zero, Pi.zero_apply]
    by_contra hne
    have hlt : (P %ₘ (X ^ Nat.card G - 1)).natDegree < Nat.card G := by
      have := natDegree_modByMonic_lt P hmonic (fun h => by simp [h] at hdeg; omega)
      rwa [hdeg] at this
    have hne' : (P %ₘ (X ^ Nat.card G - 1)).map (algebraMap ℤ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).mpr hne
    have hcard := card_le_degree_of_subset_roots
      (p := (P %ₘ (X ^ Nat.card G - 1)).map (algebraMap ℤ ℂ))
      (Z := (Finset.range (Nat.card G)).image fun n => u ^ n) (by
        intro z hz
        obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
        rw [mem_roots hne', IsRoot.def, eval_map_algebraMap, hroot])
    rw [Finset.card_image_of_injOn fun a ha b hb h =>
      hu.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h, Finset.card_range] at hcard
    exact absurd (hcard.trans (natDegree_map_le ..)) (not_le.mpr hlt)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero]
    change (aeval (standardClass hg hu) X) ^ _ = _
    rw [aeval_X]
    exact repRingCharacter_injective (funext fun h => by
      rw [map_pow, Pi.pow_apply, standardClass, character_lineClass, map_one, Pi.one_apply,
        ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one])

/-- The representation ring of a finite cyclic group of order `m` is `ℤ[X]/(X^m - 1)`; the
isomorphism maps `X` to the standard representation. -/
def cyclicRepRingEquiv :
    ℤ[X] ⧸ Ideal.span {(X ^ Nat.card G - 1 : ℤ[X])} ≃+* repRing ℂ G :=
  (Ideal.quotEquivOfEq (ker_polynomialToRepRing hg hu).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_polynomialToRepRing hg hu))

lemma cyclicRepRingEquiv_X :
    cyclicRepRingEquiv hg hu (Ideal.Quotient.mk _ X) = standardClass hg hu :=
  aeval_X _

omit [Finite G] in
include hu in
/-- The character values of a virtual representation of a group of order `m` lie in `ℤ[u]`. -/
lemma atElement_mem [Finite G] (h : G) (x : repRing ℂ G) :
    atElement ℂ h x ∈ Algebra.adjoin ℤ ({u} : Set ℂ) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  rw [map_sub, atElement_of, atElement_of]
  exact sub_mem (Representation.char_mem_adjoin_of_isPrimitiveRoot V.ρ hu pow_card_eq_one')
    (Representation.char_mem_adjoin_of_isPrimitiveRoot W.ρ hu pow_card_eq_one')

include hg hu in
/-- The evaluation of characters at a generator maps `R(G)` onto `ℤ[u]`. -/
theorem range_atElement :
    (atElement ℂ g : repRing ℂ G →+* ℂ).range = (Algebra.adjoin ℤ ({u} : Set ℂ)).toSubring := by
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨x, rfl⟩
    exact atElement_mem hu g x
  · rw [Subalgebra.mem_toSubring, Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨P, rfl⟩ := hz
    refine ⟨polynomialToRepRing hg hu P, ?_⟩
    have := character_polynomialToRepRing hg hu P 1
    rwa [pow_one, pow_one] at this

/-- If the character of a virtual representation vanishes at one generator of a cyclic group, then
it vanishes at all generators. -/
lemma character_eq_zero_of_generator {x : repRing ℂ G} (hx : repRingCharacter ℂ G x g = 0)
    {n : ℕ} (hn : (Nat.card G).Coprime n) : repRingCharacter ℂ G x (g ^ n) = 0 := by
  have := Fintype.ofFinite G
  obtain ⟨z, hz, h⟩ := adams_cyclotomic x g
  have h0 : z = 0 := Cyclotomic.complexEmbedding_injective (by
    rw [hz, hx, map_zero, map_zero])
  have := h n hn
  rw [h0, map_zero, map_zero, character_adams] at this
  exact this.symm

/-- The Euler class `(1 - x)(1 - x²)⋯(1 - x^{m-1})`. -/
def reducedRegularEuler : repRing ℂ G :=
  ∏ j ∈ Finset.range (Nat.card G - 1), (1 - standardClass hg hu ^ (j + 1))

lemma character_reducedRegularEuler (n : ℕ) :
    repRingCharacter ℂ G (reducedRegularEuler hg hu) (g ^ n) =
      ∏ j ∈ Finset.range (Nat.card G - 1), (1 - (u ^ n) ^ (j + 1)) := by
  rw [reducedRegularEuler, map_prod, Finset.prod_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, map_one, map_pow, Pi.sub_apply, Pi.one_apply, Pi.pow_apply, standardClass,
    character_lineClass, standardCharacter_pow]

lemma reducedRegularEuler_mem : reducedRegularEuler hg hu ∈ eulerSubmonoid ℂ G := by
  refine Submonoid.prod_mem _ fun j hj => ?_
  rw [standardClass, ← lineClass_pow]
  refine one_sub_lineClass_mem fun h => ?_
  have h1 : u ^ (j + 1) = 1 := by
    have := congrArg (fun χ : G →* ℂˣ => (χ g : ℂ)) h
    simpa using this
  exact Nat.not_dvd_of_pos_of_lt j.succ_pos (by have := Finset.mem_range.mp hj; omega)
    (hu.dvd_of_pow_eq_one _ h1)

lemma prod_one_sub_eq {z : ℂ} (hz : IsPrimitiveRoot z (Nat.card G)) :
    ∏ j ∈ Finset.range (Nat.card G - 1), (1 - z ^ (j + 1)) = Nat.card G := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n + 1 := ⟨Nat.card G - 1, by
    have := Nat.card_pos (α := G); omega⟩
  rw [hn] at hz ⊢
  rw [Nat.add_sub_cancel, hz.prod_one_sub_pow_eq_order]
  push_cast
  rfl

lemma character_reducedRegularEuler_generator :
    repRingCharacter ℂ G (reducedRegularEuler hg hu) g = Nat.card G := by
  have := character_reducedRegularEuler hg hu 1
  rwa [pow_one, pow_one, prod_one_sub_eq hu] at this

lemma character_reducedRegularEuler_eq_zero {n : ℕ} (hn : ¬ (Nat.card G).Coprime n) :
    repRingCharacter ℂ G (reducedRegularEuler hg hu) (g ^ n) = 0 := by
  rw [character_reducedRegularEuler, Finset.prod_eq_zero_iff]
  have hm := Nat.card_pos (α := G)
  have hd : 1 < (Nat.card G).gcd n := by
    have := Nat.gcd_pos_of_pos_left n hm
    have : (Nat.card G).gcd n ≠ 1 := hn
    omega
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left (Nat.card G) n
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right (Nat.card G) n
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ha; omega
  have hlt : a < Nat.card G := by nlinarith
  refine ⟨a - 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel ha0, sub_eq_zero, eq_comm, ← pow_mul]
  refine (hu.pow_eq_one_iff_dvd _).mpr ⟨b, ?_⟩
  conv_lhs => rw [hb]
  conv_rhs => rw [ha]
  ring

/-- An element with character zero at the generator is annihilated by the Euler class
`(1 - x)⋯(1 - x^{m-1})`. -/
lemma reducedRegularEuler_mul_eq_zero {y : repRing ℂ G} (hy : repRingCharacter ℂ G y g = 0) :
    reducedRegularEuler hg hu * y = 0 := by
  refine repRingCharacter_injective (funext fun h => ?_)
  obtain ⟨n, rfl⟩ := exists_eq_pow hg h
  rw [map_mul, Pi.mul_apply, map_zero, Pi.zero_apply]
  by_cases hn : (Nat.card G).Coprime n
  · rw [character_eq_zero_of_generator hy hn, mul_zero]
  · rw [character_reducedRegularEuler_eq_zero hg hu hn, zero_mul]

include hu in
/-- For an `m`-th root of unity `r ≠ 1` the number `1 - r` divides `m` in `ℤ[u]`. -/
lemma exists_one_sub_mul_eq {r : ℂ} (hr : r ^ Nat.card G = 1) (h1 : r ≠ 1) :
    ∃ z ∈ Algebra.adjoin ℤ ({u} : Set ℂ), (1 - r) * z = Nat.card G := by
  classical
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨n, hn, rfl⟩ := hu.eq_pow_of_pow_eq_one hr
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => h1 (by rw [h, pow_zero])
  have hmem : n - 1 ∈ Finset.range (Nat.card G - 1) := Finset.mem_range.mpr (by omega)
  refine ⟨∏ j ∈ (Finset.range (Nat.card G - 1)).erase (n - 1), (1 - u ^ (j + 1)),
    prod_mem fun j _ => sub_mem (one_mem _)
      (pow_mem (Algebra.self_mem_adjoin_singleton ℤ u) _), ?_⟩
  have := Finset.mul_prod_erase _ (fun j => 1 - u ^ (j + 1)) hmem
  rwa [prod_one_sub_eq hu, Nat.sub_add_cancel hn0] at this

include hg hu in
/-- At the generator the character of an Euler class of a representation without trivial direct
summand divides a power of the order `m` in `ℤ[u]`. -/
lemma exists_mul_eq_pow_card {x : repRing ℂ G} (hx : x ∈ eulerSubmonoid ℂ G) :
    ∃ z ∈ Algebra.adjoin ℤ ({u} : Set ℂ), ∃ k : ℕ,
      repRingCharacter ℂ G x g * z = (Nat.card G : ℂ) ^ k := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨V, hV, rfl⟩ := hx
  have hne := character_ne_zero_of_generator hg (mem_eulerSubmonoid.mpr ⟨V, hV, rfl⟩)
  rw [character_lambda] at hne ⊢
  have hdet : LinearMap.det (1 - V.ρ g) = ((V.ρ g).charpoly.roots.map (1 - ·)).prod := by
    rw [← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (LinearMap.charpoly_monic _),
      LinearMap.eval_charpoly, map_one]
  have key : ∀ r ∈ (V.ρ g).charpoly.roots, ∃ z ∈ Algebra.adjoin ℤ ({u} : Set ℂ),
      (1 - r) * z = Nat.card G := fun r hr => by
    have heig : Module.End.HasEigenvalue (V.ρ g) r :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
        (isRoot_of_mem_roots hr)
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    refine exists_one_sub_mul_eq hu ?_ fun h1 => ?_
    · have h := hv.pow_apply (Nat.card G)
      rw [← map_pow, pow_card_eq_one', map_one, one_apply_eq_self] at h
      exact smul_left_injective ℂ hv.2 (h.symm.trans (one_smul ℂ v).symm)
    · refine hne ?_
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
      refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv.2⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, hv.apply_eq_smul, h1,
        one_smul, sub_self]
  rw [hdet]
  generalize (V.ρ g).charpoly.roots = s at key
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_mem _, 0, by simp⟩
  | cons r s ih =>
    obtain ⟨z, hz, k, hk⟩ := ih fun r hr => key r (Multiset.mem_cons_of_mem hr)
    obtain ⟨w, hw, h⟩ := key r (Multiset.mem_cons_self r s)
    refine ⟨w * z, mul_mem hw hz, k + 1, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, mul_mul_mul_comm, h, hk, pow_succ']

/-- The evaluation of characters at the generator, with values in `ℤ[u, 1/n | n ∈ N]`. -/
def evalGenerator (N : Set ℕ) (g : G) (hu : IsPrimitiveRoot u (Nat.card G)) :
    repRing ℂ G →+* rootRing u N :=
  (atElement ℂ g).codRestrict (rootRing u N) fun x =>
    adjoin_le_rootRing u N (atElement_mem hu g x)

lemma evalGenerator_apply (N : Set ℕ) (x : repRing ℂ G) :
    (evalGenerator N g hu x : ℂ) = repRingCharacter ℂ G x g := rfl

include hg in
/-- **IV(10.22), Exercise 8**, first part. Let `G` be a finite cyclic group of order `m` with
generator `g`. The evaluation of characters at `g` exhibits `ℤ[1/m, u]` as the localization of
the representation ring at the Euler classes of the representations without trivial direct
summand. -/
theorem isLocalization_eulerSubmonoid :
    letI := (evalGenerator {Nat.card G} g hu).toAlgebra
    IsLocalization (eulerSubmonoid ℂ G) (rootRing u {Nat.card G}) := by
  let _ := (evalGenerator {Nat.card G} g hu).toAlgebra
  refine isLocalization_rootRing _ (fun h => Nat.card_pos.ne (Set.mem_singleton_iff.mp h))
    (fun z hz => ?_) (fun t ht => ?_) (fun n hn => ?_) fun a ha => ?_
  · rw [← Subalgebra.mem_toSubring, ← range_atElement hg hu] at hz
    exact hz
  · obtain ⟨z, hz, k, hk⟩ := exists_mul_eq_pow_card hg hu ht
    exact ⟨z, hz, Nat.card G ^ k, pow_mem (Submonoid.subset_closure rfl) k, by
      rw [Nat.cast_pow]; exact hk⟩
  · rw [Set.mem_singleton_iff.mp hn]
    exact ⟨_, reducedRegularEuler_mem hg hu, character_reducedRegularEuler_generator hg hu⟩
  · exact ⟨_, reducedRegularEuler_mem hg hu, reducedRegularEuler_mul_eq_zero hg hu
      (congrArg Subtype.val ha)⟩

end Cyclic

end TopComb.ExteriorCharacters
