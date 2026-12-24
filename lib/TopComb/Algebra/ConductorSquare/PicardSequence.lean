module

public import TopComb.Algebra.ConductorSquare.ConductorModules
public import TopComb.Algebra.ConductorSquare.PrincipalIdealRings

/-!
# The Picard group of a conductor square

Let `A ⊆ C` be commutative rings and let `I` be an ideal of `C` which is contained in `A`. Write
`C̄ = C/I` and `Ā = A/I ⊆ C̄`. The homomorphism `C̄ˣ → Pic A` sends a unit `u` to the class of the
invertible module `M(u) = {x ∈ C | x̄ ∈ u Ā}`.

* `TopComb.range_conductorToPic`: its image is the kernel of `Pic A → Pic C × Pic Ā`;
* `TopComb.conductorKernelEquiv`: the isomorphism of `C̄ˣ/(Cˣ Āˣ)` with this kernel;
* `TopComb.conductorPicEquiv`: the isomorphism `C̄ˣ/(Cˣ Āˣ) ≅ Pic A` if `Pic C` and `Pic Ā` are
  trivial, for instance if `C` is a principal ideal ring and `C̄` is finite.

For the proof an invertible `A`-module which becomes free over `C` is embedded into `C`. Its image
`N` contains `I`, and it is determined by its image in `C̄`, which is an invertible module over `Ā`.
If this module is free, then it is `u Ā` for a unit `u` of `C̄`, and `N = M(u)`.

Compare J. Milnor, *Introduction to Algebraic K-Theory*, Princeton 1971, §§2–3, and T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, II (10.24), p. 175.
-/

@[expose] public section

noncomputable section

universe u v

namespace TopComb

open CommRing Submodule

open scoped TensorProduct

variable {A : Type u} {C : Type v} [CommRing A] [CommRing C] [Algebra A C] {I : Ideal C}

/-! ### The image of a submodule in the quotient -/

variable (I) in
/-- The image in `C̄ = C/I` of an `A`-submodule of `C`, as a module over `Ā`. -/
def reducedSubmodule (N : Submodule A C) : Submodule (conductorBase A I) (C ⧸ I) where
  carrier := Ideal.Quotient.mk I '' N
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, add_mem hx hy, map_add _ _ _⟩
  zero_mem' := ⟨0, zero_mem _, map_zero _⟩
  smul_mem' := by
    rintro ⟨r, hr⟩ _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_conductorBase I).1 hr
    refine ⟨a • x, N.smul_mem a hx, ?_⟩
    rw [Algebra.smul_def, map_mul]
    rfl

/-- The elements of the reduction of `N` are the classes of the elements of `N`. -/
theorem mem_reducedSubmodule {N : Submodule A C} {y : C ⧸ I} :
    y ∈ reducedSubmodule I N ↔ ∃ x ∈ N, Ideal.Quotient.mk I x = y := .rfl

/-- The reduction of `A` is `Ā`. -/
theorem reducedSubmodule_one : reducedSubmodule I (1 : Submodule A C) = 1 := by
  ext y
  rw [mem_reducedSubmodule, mem_one]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := mem_one.1 hx
    exact ⟨⟨conductorMap I a, (mem_conductorBase I).2 ⟨a, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨r, hr⟩, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_conductorBase I).1 hr
    exact ⟨algebraMap A C a, mem_one.2 ⟨a, rfl⟩, rfl⟩

/-- The reduction of submodules is compatible with products. -/
theorem reducedSubmodule_mul (N N' : Submodule A C) :
    reducedSubmodule I (N * N') = reducedSubmodule I N * reducedSubmodule I N' := by
  refine le_antisymm ?_ (mul_le.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn =>
      rw [map_mul]
      exact mul_mem_mul ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
    | add x hx y hy h1 h2 =>
      rw [map_add]
      exact add_mem h1 h2
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, mul_mem_mul hx hy, map_mul _ _ _⟩

variable (I) in
/-- The images in `C̄` of invertible submodules of `C` are invertible. -/
def reducedUnits (N : (Submodule A C)ˣ) : (Submodule (conductorBase A I) (C ⧸ I))ˣ :=
  ⟨reducedSubmodule I N, reducedSubmodule I (N⁻¹ : (Submodule A C)ˣ), by
    rw [← reducedSubmodule_mul, Units.mul_inv, reducedSubmodule_one], by
    rw [← reducedSubmodule_mul, Units.inv_mul, reducedSubmodule_one]⟩

/-- For an element `u` of `C̄` the image of `M(u)` is `u Ā`. -/
theorem reducedSubmodule_conductorModule (u : C ⧸ I) :
    reducedSubmodule I (conductorModule (A := A) I u) = span _ {u} := by
  ext y
  rw [mem_reducedSubmodule, mem_span_singleton]
  constructor
  · rintro ⟨x, ⟨a, ha⟩, rfl⟩
    exact ⟨⟨conductorMap I a, (mem_conductorBase I).2 ⟨a, rfl⟩⟩, (mul_comm _ _).trans ha.symm⟩
  · rintro ⟨⟨r, hr⟩, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_conductorBase I).1 hr
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (conductorMap I a * u)
    exact ⟨x, ⟨a, hx.trans (mul_comm _ _)⟩, hx⟩

variable (hI : ∀ x ∈ I, ∃ a : A, algebraMap A C a = x)

include hI in
/-- An invertible submodule of `C` contains the ideal `I`. -/
theorem mem_of_mem_ideal (N : (Submodule A C)ˣ) {x : C} (hx : x ∈ I) :
    x ∈ (N : Submodule A C) := by
  have h : ∀ y ∈ (((N⁻¹ : (Submodule A C)ˣ) : Submodule A C) * (N : Submodule A C)),
      x * y ∈ (N : Submodule A C) := by
    intro y hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn =>
      obtain ⟨a, ha⟩ := hI (x * m) (I.mul_mem_right m hx)
      rw [← mul_assoc, ← ha, ← Algebra.smul_def]
      exact smul_mem _ a hn
    | add y hy z hz h1 h2 =>
      rw [mul_add]
      exact add_mem h1 h2
  rw [Units.inv_mul] at h
  exact mul_one x ▸ h 1 (one_le.1 le_rfl)

include hI in
/-- An invertible submodule of `C` is determined by its image in `C̄`. -/
theorem eq_of_reducedSubmodule_eq {N N' : (Submodule A C)ˣ}
    (h : reducedSubmodule I (N : Submodule A C) = reducedSubmodule I (N' : Submodule A C)) :
    N = N' := by
  have key : ∀ {N N' : (Submodule A C)ˣ}, reducedSubmodule I (N : Submodule A C) =
      reducedSubmodule I (N' : Submodule A C) → (N : Submodule A C) ≤ N' := by
    intro N N' h x hx
    have h1 : Ideal.Quotient.mk I x ∈ reducedSubmodule I (N' : Submodule A C) := h ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h1
    rw [← sub_add_cancel x y]
    exact add_mem (mem_of_mem_ideal hI N' (Ideal.Quotient.eq.1 hxy.symm)) hy
  exact Units.ext (le_antisymm (key h) (key h.symm))

/-! ### Exactness at the Picard group of `A` -/

section Picard

variable [FaithfulSMul A C]

variable (I) in
/-- The class of the image `N̄` of an invertible submodule `N` is the class of `Ā ⊗ N`. -/
theorem unitsToPic_reducedUnits (N : (Submodule A C)ˣ) :
    unitsToPic (conductorBase A I) (C ⧸ I) (reducedUnits I N) =
      Pic.mapAlgebra A (conductorBase A I) (unitsToPic A C N) := by
  let N₁ : Submodule A C := N
  let N₂ : Submodule (conductorBase A I) (C ⧸ I) := reducedUnits I N
  let g : N₁ →ₗ[A] N₂ :=
    { toFun := fun x ↦ ⟨Ideal.Quotient.mk I x, x, x.2, rfl⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun a x ↦ Subtype.ext (by
        change Ideal.Quotient.mk I (a • (x : C)) = a • Ideal.Quotient.mk I (x : C)
        rfl) }
  let f : conductorBase A I ⊗[A] N₁ →ₗ[conductorBase A I] N₂ := g.liftBaseChange _
  have hf : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨1 ⊗ₜ ⟨x, hx⟩, (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)⟩
  have : Module.Invertible (conductorBase A I) N₂ :=
    inferInstanceAs (Module.Invertible _ (reducedUnits I N))
  have : Module.Invertible A N₁ := inferInstanceAs (Module.Invertible _ N)
  rw [Pic.mapAlgebra_apply, unitsToPic_apply]
  have e : N₂ ≃ₗ[conductorBase A I] conductorBase A I ⊗[A] N₁ :=
    (LinearEquiv.ofBijective f (Module.Invertible.bijective_of_surjective hf)).symm
  exact Pic.mk_eq_mk_iff.2 ⟨e.trans
    (TensorProduct.AlgebraTensorModule.congr (.refl _ _) (unitsToPicEquiv N).symm)⟩

/-- **Exactness at `Pic A`**: the image of `C̄ˣ → Pic A` consists of the classes whose images in
`Pic C` and in `Pic Ā` are trivial. -/
theorem range_conductorToPic : (conductorToPic hI).range =
    (Pic.mapAlgebra A C).ker ⊓ (Pic.mapAlgebra A (conductorBase A I)).ker := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · rintro _ ⟨u, rfl⟩
    have h : unitsToPic A C (conductorUnits hI u) ∈ (unitsToPic A C).range := ⟨_, rfl⟩
    rw [range_unitsToPic] at h
    exact h
  · rintro _ ⟨u, rfl⟩
    refine MonoidHom.mem_ker.2 ((unitsToPic_reducedUnits I (conductorUnits hI u)).symm.trans ?_)
    refine (?_ : reducedUnits I (conductorUnits hI u) ∈ (unitsToPic _ _).ker)
    rw [ker_unitsToPic]
    exact ⟨u, Units.ext (reducedSubmodule_conductorModule (A := A) (u : C ⧸ I)).symm⟩
  · rintro M ⟨h1, h2⟩
    have h3 : M ∈ (unitsToPic A C).range := by
      rw [range_unitsToPic]
      exact h1
    obtain ⟨N, rfl⟩ := h3
    have h4 : reducedUnits I N ∈ (unitsToPic (conductorBase A I) (C ⧸ I)).ker :=
      (unitsToPic_reducedUnits I N).trans h2
    rw [ker_unitsToPic] at h4
    obtain ⟨u, hu⟩ := h4
    refine ⟨u, congrArg (unitsToPic A C) (eq_of_reducedSubmodule_eq hI ?_)⟩
    exact (reducedSubmodule_conductorModule (A := A) (u : C ⧸ I)).trans (congrArg Units.val hu)

/-- **The kernel of `Pic A → Pic C × Pic Ā`** is isomorphic to `C̄ˣ/(Cˣ Āˣ)`. -/
def conductorKernelEquiv : (C ⧸ I)ˣ ⧸ (conductorCoverUnits I ⊔ conductorBaseUnits A I) ≃*
    ((Pic.mapAlgebra A C).ker ⊓ (Pic.mapAlgebra A (conductorBase A I)).ker : Subgroup (Pic A)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_conductorToPic hI).symm).trans
    ((QuotientGroup.quotientKerEquivRange _).trans
      (MulEquiv.subgroupCongr (range_conductorToPic hI)))

/-- The value of the isomorphism with the kernel at the class of `u` is the class of `M(u)`. -/
theorem coe_conductorKernelEquiv_mk (u : (C ⧸ I)ˣ) :
    (conductorKernelEquiv hI (QuotientGroup.mk u) : Pic A) = conductorToPic hI u := rfl

variable [Subsingleton (Pic C)] [Subsingleton (Pic (conductorBase A I))]

/-- If the Picard groups of `C` and `Ā` are trivial, then `C̄ˣ → Pic A` is surjective. -/
theorem conductorToPic_surjective : Function.Surjective (conductorToPic hI) := by
  rw [← MonoidHom.range_eq_top, range_conductorToPic, eq_top_iff]
  exact fun _ _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- **The Picard group of `A`**: if `Pic C` and `Pic Ā` are trivial, then `u ↦ [M(u)]` defines an
isomorphism `C̄ˣ/(Cˣ Āˣ) ≅ Pic A`. -/
def conductorPicEquiv :
    (C ⧸ I)ˣ ⧸ (conductorCoverUnits I ⊔ conductorBaseUnits A I) ≃* Pic A :=
  (QuotientGroup.quotientMulEquivOfEq (ker_conductorToPic hI).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (conductorToPic_surjective hI))

/-- The value of the isomorphism `C̄ˣ/(Cˣ Āˣ) ≅ Pic A` at the class of `u` is the class of `M(u)`.
-/
theorem conductorPicEquiv_mk (u : (C ⧸ I)ˣ) :
    conductorPicEquiv hI (QuotientGroup.mk u) = conductorToPic hI u := rfl

end Picard

/-- The ring `Ā` has a trivial Picard group if `C̄` is finite. -/
theorem subsingleton_pic_conductorBase [Finite (C ⧸ I)] :
    Subsingleton (Pic (conductorBase A I)) :=
  have : Finite (conductorBase A I) := Finite.of_injective _ Subtype.val_injective
  inferInstance

end TopComb
