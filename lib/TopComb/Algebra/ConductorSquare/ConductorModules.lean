module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Conductor squares and the Picard group

Let `A ⊆ C` be commutative rings and let `I` be an ideal of `C` which is contained in `A`. Write
`C̄ = C/I` and `Ā = A/I ⊆ C̄`. A unit `u` of `C̄` defines the `A`-submodule
`M(u) = {x ∈ C | x̄ ∈ u Ā}` of `C`.

* `TopComb.conductorModule`: the submodule `M(u)`;
* `TopComb.conductorModule_mul`: `M(u) M(v) = M(u v)`; in particular `M(u)` is an invertible
  `A`-module;
* `TopComb.conductorToPic`: the homomorphism `C̄ˣ → Pic A`, `u ↦ [M(u)]`;
* `TopComb.ker_conductorToPic`: its kernel is `Cˣ Āˣ`;
* `TopComb.exists_unit_iff`: an element of `Cˣ × Āˣ` comes from `Aˣ` if and only if both components
  have the same image in `C̄ˣ`.

This is the part `1 → Aˣ → Cˣ × Āˣ → C̄ˣ → Pic A` of the exact sequence of units and Picard groups.
The image of `C̄ˣ → Pic A` is described in `TopComb.Algebra.ConductorSquare.PicardSequence`.

Compare J. Milnor, *Introduction to Algebraic K-Theory*, Princeton 1971, §§2–3, and T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, II (10.24), p. 175.
-/

@[expose] public section

noncomputable section

universe u v

namespace TopComb

open CommRing Submodule

variable {A : Type u} {C : Type v} [CommRing A] [CommRing C] [Algebra A C] (I : Ideal C)

/-! ### The rings -/

/-- The homomorphism `A → C → C̄ = C/I`. -/
def conductorMap : A →+* C ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap A C)

variable (A) in
/-- The ring `Ā`, the image of `A` in `C̄ = C/I`. -/
abbrev conductorBase : Subalgebra A (C ⧸ I) := ⊥

/-- The elements of `Ā` are the classes of the elements of `A`. -/
theorem mem_conductorBase {x : C ⧸ I} : x ∈ conductorBase A I ↔ ∃ a : A, conductorMap I a = x :=
  Algebra.mem_bot

variable (A) in
/-- The units of `Ā`, as a subgroup of the units of `C̄`. -/
def conductorBaseUnits : Subgroup (C ⧸ I)ˣ :=
  (Units.map (conductorBase A I).val.toMonoidHom).range

/-- The image of the units of `C` in the units of `C̄`. -/
def conductorCoverUnits : Subgroup (C ⧸ I)ˣ :=
  (Units.map (Ideal.Quotient.mk I).toMonoidHom).range

instance normal_conductorUnits : (conductorCoverUnits I ⊔ conductorBaseUnits A I).Normal :=
  inferInstance

/-- A unit `u` of `C̄` belongs to `Āˣ` if and only if `u` and `u⁻¹` are classes of elements of `A`.
-/
theorem mem_conductorBaseUnits {u : (C ⧸ I)ˣ} : u ∈ conductorBaseUnits A I ↔
    ∃ a b : A, conductorMap I a = u ∧ conductorMap I b = (u⁻¹ : (C ⧸ I)ˣ) := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨a, ha⟩ := (mem_conductorBase I).1 w.1.2
    obtain ⟨b, hb⟩ := (mem_conductorBase I).1 (w⁻¹).1.2
    exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨⟨⟨u, (mem_conductorBase I).2 ⟨a, ha⟩⟩,
      ⟨(u⁻¹ : (C ⧸ I)ˣ), (mem_conductorBase I).2 ⟨b, hb⟩⟩,
      Subtype.ext (Units.mul_inv u), Subtype.ext (Units.inv_mul u)⟩, Units.ext rfl⟩

/-! ### The modules -/

/-- **The module `M(u) = {x ∈ C | x̄ ∈ u Ā}`** of an element `u` of `C̄ = C/I`. -/
def conductorModule (u : C ⧸ I) : Submodule A C where
  carrier := {x | ∃ a : A, Ideal.Quotient.mk I x = u * conductorMap I a}
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, map_add, ha, hb, mul_add]⟩
  zero_mem' := ⟨0, by rw [map_zero, map_zero, mul_zero]⟩
  smul_mem' := by
    rintro r x ⟨a, ha⟩
    refine ⟨r * a, ?_⟩
    rw [Algebra.smul_def, map_mul, map_mul, ha, mul_left_comm]
    rfl

variable {I}

/-- An element `x` of `C` belongs to `M(u)` if and only if its class is `u ā` for some `a ∈ A`. -/
theorem mem_conductorModule {u : C ⧸ I} {x : C} :
    x ∈ conductorModule (A := A) I u ↔ ∃ a : A, Ideal.Quotient.mk I x = u * conductorMap I a :=
  .rfl

/-- The conductor ideal is contained in each module `M(u)`. -/
theorem mem_conductorModule_of_mem (u : C ⧸ I) {x : C} (hx : x ∈ I) :
    x ∈ conductorModule (A := A) I u :=
  ⟨0, by rw [map_zero, mul_zero, Ideal.Quotient.eq_zero_iff_mem.2 hx]⟩

/-- An element of `C` with the class `u` belongs to `M(u)`. -/
theorem mem_conductorModule_self {u : C ⧸ I} {x : C} (hx : Ideal.Quotient.mk I x = u) :
    x ∈ conductorModule (A := A) I u := ⟨1, by rw [map_one, mul_one, hx]⟩

variable (hI : ∀ x ∈ I, ∃ a : A, algebraMap A C a = x)

include hI in
/-- An element of `C` lies in `A` if its image in `C̄` lies in `Ā`. -/
theorem exists_algebraMap_eq {x : C} {a : A} (h : Ideal.Quotient.mk I x = conductorMap I a) :
    ∃ b : A, algebraMap A C b = x := by
  obtain ⟨b, hb⟩ := hI (x - algebraMap A C a) (Ideal.Quotient.eq.1 h)
  exact ⟨a + b, by rw [map_add, hb, add_sub_cancel]⟩

include hI in
/-- The module of the unit `1` is `A`. -/
theorem conductorModule_one : conductorModule (A := A) I 1 = 1 := by
  ext x
  rw [mem_conductorModule, mem_one]
  constructor
  · rintro ⟨a, ha⟩
    exact exists_algebraMap_eq hI (ha.trans (one_mul _))
  · rintro ⟨a, rfl⟩
    exact ⟨a, (one_mul _).symm⟩

/-- **The product formula** `M(u) M(v) = M(u v)` for units `u` and `v`. -/
theorem conductorModule_mul (u v : (C ⧸ I)ˣ) :
    conductorModule (A := A) I u * conductorModule I v = conductorModule I (u * v : C ⧸ I) := by
  refine le_antisymm (mul_le.2 ?_) fun x hx ↦ ?_
  · rintro x ⟨a, ha⟩ y ⟨b, hb⟩
    exact ⟨a * b, by rw [map_mul, map_mul, ha, hb]; ring⟩
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (u : C ⧸ I)
  obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (C ⧸ I)ˣ) : C ⧸ I)
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (v : C ⧸ I)
  have hcm : c ∈ conductorModule (A := A) I u := mem_conductorModule_self hc
  have hdm : d ∈ conductorModule (A := A) I v := mem_conductorModule_self hd
  have h1 : 1 - c * c' ∈ I := Ideal.Quotient.eq.1 (by
    rw [map_one, map_mul, hc, hc', Units.mul_inv])
  have key : ∀ y ∈ I, y ∈ conductorModule (A := A) I u * conductorModule I v := by
    intro y hy
    have h2 : y = c * (c' * y) + (1 - c * c') * y := by ring
    rw [h2]
    exact add_mem (mul_mem_mul hcm (mem_conductorModule_of_mem _ (I.mul_mem_left c' hy)))
      (mul_mem_mul (mem_conductorModule_of_mem _ h1) (mem_conductorModule_of_mem _ hy))
  obtain ⟨a, ha⟩ := hx
  have h3 : x - a • (c * d) ∈ I := Ideal.Quotient.eq.1 (by
    rw [ha, Algebra.smul_def, map_mul, map_mul, hc, hd, mul_comm]
    rfl)
  rw [← sub_add_cancel x (a • (c * d))]
  exact add_mem (key _ h3) (smul_mem _ a (mul_mem_mul hcm hdm))

/-- **The homomorphism** `u ↦ M(u)` from the units of `C̄` to the invertible `A`-submodules of
`C`. -/
def conductorUnits : (C ⧸ I)ˣ →* (Submodule A C)ˣ where
  toFun u := ⟨conductorModule I u, conductorModule I ((u⁻¹ : (C ⧸ I)ˣ) : C ⧸ I), by
    rw [conductorModule_mul, Units.mul_inv, conductorModule_one hI], by
    rw [conductorModule_mul, Units.inv_mul, conductorModule_one hI]⟩
  map_one' := Units.ext (conductorModule_one hI)
  map_mul' u v := Units.ext (conductorModule_mul u v).symm

/-- The submodule which underlies the invertible module of a unit `u` is `M(u)`. -/
@[simp]
theorem coe_conductorUnits (u : (C ⧸ I)ˣ) :
    (conductorUnits hI u : Submodule A C) = conductorModule I u := rfl

include hI in
/-- **The module `M(u)` is invertible.** -/
theorem invertible_conductorModule [FaithfulSMul A C] (u : (C ⧸ I)ˣ) :
    Module.Invertible A (conductorModule (A := A) I u) :=
  inferInstanceAs (Module.Invertible A (conductorUnits hI u))

/-! ### The units -/

include hI in
/-- **Exactness at `Cˣ × Āˣ`**: a unit `c` of `C` whose image in `C̄` is a unit of `Ā` comes from a
unit of `A`. -/
theorem exists_unit_iff [FaithfulSMul A C] (c : Cˣ) :
    Units.map (Ideal.Quotient.mk I).toMonoidHom c ∈ conductorBaseUnits A I ↔
      ∃ a : Aˣ, Units.map (algebraMap A C).toMonoidHom a = c := by
  rw [mem_conductorBaseUnits]
  constructor
  · rintro ⟨a, b, ha, hb⟩
    obtain ⟨a', ha'⟩ := exists_algebraMap_eq hI (x := c) ha.symm
    obtain ⟨b', hb'⟩ := exists_algebraMap_eq hI (x := (c⁻¹ : Cˣ)) hb.symm
    have h : Function.Injective (algebraMap A C) := FaithfulSMul.algebraMap_injective A C
    refine ⟨⟨a', b', h ?_, h ?_⟩, Units.ext ha'⟩
    · rw [map_mul, ha', hb', Units.mul_inv, map_one]
    · rw [map_mul, ha', hb', Units.inv_mul, map_one]
  · rintro ⟨a, rfl⟩
    exact ⟨a, (a⁻¹ : Aˣ), rfl, rfl⟩

/-! ### The homomorphism to the Picard group -/

section Picard

variable [FaithfulSMul A C]

/-- **The homomorphism** `C̄ˣ → Pic A`, `u ↦ [M(u)]`. -/
def conductorToPic : (C ⧸ I)ˣ →* Pic A := (unitsToPic A C).comp (conductorUnits hI)

/-- The value of `C̄ˣ → Pic A` at `u` is the class of `M(u)`. -/
theorem conductorToPic_apply (u : (C ⧸ I)ˣ) :
    letI := invertible_conductorModule hI u
    conductorToPic hI u = Pic.mk A (conductorModule (A := A) I u) := rfl

/-- The class of `u` is represented by the module `M(u)`. -/
theorem nonempty_conductorToPic_equiv (u : (C ⧸ I)ˣ) :
    Nonempty (conductorToPic hI u ≃ₗ[A] conductorModule (A := A) I u) :=
  ⟨unitsToPicEquiv (conductorUnits hI u)⟩

/-- **Exactness at `C̄ˣ`**: the kernel of `C̄ˣ → Pic A` is `Cˣ Āˣ`. -/
theorem ker_conductorToPic :
    (conductorToPic hI).ker = conductorCoverUnits I ⊔ conductorBaseUnits A I := by
  refine le_antisymm (fun u hu ↦ ?_) (sup_le ?_ ?_)
  · have h1 : conductorUnits hI u ∈ (unitsToPic A C).ker := hu
    rw [ker_unitsToPic] at h1
    obtain ⟨c, hc⟩ := h1
    have hc' : span A {(c : C)} = conductorModule I (u : C ⧸ I) := congrArg Units.val hc
    obtain ⟨a, ha⟩ : (c : C) ∈ conductorModule (A := A) I (u : C ⧸ I) :=
      hc' ▸ mem_span_singleton_self _
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : C ⧸ I)
    have hx' : x ∈ conductorModule (A := A) I (u : C ⧸ I) := mem_conductorModule_self hx
    rw [← hc'] at hx'
    obtain ⟨b, hb⟩ := mem_span_singleton.1 hx'
    have h2 : (u : C ⧸ I) = conductorMap I b * Ideal.Quotient.mk I c := by
      rw [← hx, ← hb, Algebra.smul_def, map_mul]
      rfl
    let c' : (C ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom c
    have hc₁ : (c' : C ⧸ I) = Ideal.Quotient.mk I c := rfl
    refine Subgroup.mem_sup.2 ⟨c', ⟨c, rfl⟩, c'⁻¹ * u, (mem_conductorBaseUnits I).2
      ⟨b, a, ?_, ?_⟩, mul_inv_cancel_left _ _⟩
    · rw [Units.val_mul, h2, mul_comm, mul_assoc, ← hc₁, Units.mul_inv, mul_one]
    · rw [mul_inv_rev, inv_inv, Units.val_mul, hc₁, ha, Units.inv_mul_cancel_left]
  · rintro _ ⟨c, rfl⟩
    refine (?_ : conductorUnits hI _ ∈ (unitsToPic A C).ker)
    rw [ker_unitsToPic]
    refine ⟨c, Units.ext (ext fun x ↦ mem_span_singleton.trans ?_)⟩
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by rw [Algebra.smul_def, map_mul, mul_comm]; rfl⟩
    · rintro ⟨a, ha⟩
      have h1 : Ideal.Quotient.mk I ((c⁻¹ : Cˣ) * x) = conductorMap I a := by
        rw [map_mul, ha, ← mul_assoc]
        refine (congrArg (· * _) ?_).trans (one_mul _)
        exact (map_mul _ _ _).symm.trans ((congrArg _ c.inv_mul).trans (map_one _))
      obtain ⟨b, hb⟩ := exists_algebraMap_eq hI h1
      exact ⟨b, by rw [Algebra.smul_def, hb, mul_comm, Units.mul_inv_cancel_left]⟩
  · intro u hu
    obtain ⟨a, b, ha, hb⟩ := (mem_conductorBaseUnits I).1 hu
    have h1 : conductorUnits hI u = 1 := by
      refine Units.ext (Eq.trans ?_ (conductorModule_one hI))
      ext x
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨a * r, by rw [hr, map_mul, ha, one_mul]⟩
      · rintro ⟨r, hr⟩
        exact ⟨b * r, by rw [hr, map_mul, hb, one_mul, Units.mul_inv_cancel_left]⟩
    exact (congrArg (unitsToPic A C) h1).trans (map_one _)

end Picard

end TopComb
