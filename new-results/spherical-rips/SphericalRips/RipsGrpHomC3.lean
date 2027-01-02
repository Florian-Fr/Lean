import SphericalRips.RipsGrpHomA4
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

/-!
# The subgroups of order three of `A₄` in integral homology

For a group `H ≅ A₄` and a subgroup `C ≤ H` of order three (manuscript, proof of `prop:sweep`,
the inclusion `C₃ ⊂ A₄` of the stabilizer of the stack `Σ` into that of the regular tetrahedron):

* `injective_groupHomology_map_subtype`: `Hₙ(C; ℤ) → Hₙ(H; ℤ)` is injective in every degree. The
  abelianization `A₄ → C₃`, which kills `V₄`, restricts to an isomorphism on `C`, so the inclusion
  is split.
* `nat_card_groupHomologyThree_subgroup`: `H₃(C; ℤ) ≅ ℤ/3` has three elements, and
  `subsingleton_groupHomologyTwo_subgroup`: `H₂(C; ℤ) = 0`.
* `groupHomologyThreeOfMulEquiv`: `H₃(H; ℤ) ≅ ℤ/6`.
* `nat_card_groupHomologyThree_quotient_range`: the cokernel of `H₃(C; ℤ) → H₃(H; ℤ)` has two
  elements. This is the group `H₃(𝓑_G) ≅ ℤ/2` of the Mayer–Vietoris computation in the proof of
  `prop:sweep`.

The model `A4M` of `A₄` is identified with Mathlib's `alternatingGroup (Fin 4)` by its affine
action on `V₄ = Fin 4` (`a4MulEquiv`).
-/

namespace SphericalRips.GrpHom

open CategoryTheory

/-! ### `A4M ≅ alternatingGroup (Fin 4)` -/

/-- The affine action `x ↦ v + φᶜ x` of `(v, c) ∈ V₄ ⋊ C₃` on `V₄ = Fin 4`. -/
def actA (a : Fin 12) (x : Fin 4) : Fin 4 :=
  ⟨xorV (a.val % 4) (phiPow (a.val / 4) x.val) % 4, by omega⟩

lemma actA_mul : ∀ a b x, actA (mulA a b) x = actA a (actA b x) := by decide +kernel
lemma actA_zero : ∀ x, actA 0 x = x := by decide +kernel
lemma mulA_invA' : ∀ a : Fin 12, mulA a (invA a) = 0 := by decide +kernel
lemma actA_injective : ∀ a b, (∀ x, actA a x = actA b x) → a = b := by decide +kernel

/-- The permutation of `Fin 4` given by an element of `A4M`. -/
def permA (a : Fin 12) : Equiv.Perm (Fin 4) where
  toFun := actA a
  invFun := actA (invA a)
  left_inv x := by rw [← actA_mul, mulA_invA, actA_zero]
  right_inv x := by rw [← actA_mul, mulA_invA', actA_zero]

lemma sign_permA : ∀ a, Equiv.Perm.sign (permA a) = 1 := by decide +kernel

/-- The affine action of `A4M` on `Fin 4`, as a homomorphism to `alternatingGroup (Fin 4)`. -/
def a4Hom : A4M →* alternatingGroup (Fin 4) where
  toFun a := ⟨permA a.idx, Equiv.Perm.mem_alternatingGroup.2 (sign_permA a.idx)⟩
  map_one' := Subtype.ext (Equiv.ext actA_zero)
  map_mul' a b := Subtype.ext (Equiv.ext fun x => actA_mul a.idx b.idx x)

lemma a4Hom_injective : Function.Injective a4Hom := fun a b h => by
  have := actA_injective a.idx b.idx fun x => congrArg (fun p : alternatingGroup (Fin 4) => p.1 x) h
  cases a; cases b; simp_all

/-- **The model `A4M` is the alternating group `A₄`.** -/
noncomputable def a4MulEquiv : A4M ≃* alternatingGroup (Fin 4) :=
  MulEquiv.ofBijective a4Hom <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨a4Hom_injective, by rw [card_alternatingGroup]; rfl⟩

/-! ### The abelianization `A₄ → C₃` -/

lemma quotA_mul : ∀ a b : Fin 12,
    (((mulA a b).val / 4 : ℕ) : ZMod 3) =
      ((a.val / 4 : ℕ) : ZMod 3) + ((b.val / 4 : ℕ) : ZMod 3) := by
  decide +kernel

lemma quotA_ker : ∀ a : Fin 12, ((a.val / 4 : ℕ) : ZMod 3) = 0 → mulA a a = 0 := by decide +kernel

/-- The quotient `A₄ → A₄/V₄ = C₃`. -/
def quotA : A4M →* Multiplicative (ZMod 3) where
  toFun a := Multiplicative.ofAdd ((a.idx.val / 4 : ℕ) : ZMod 3)
  map_one' := rfl
  map_mul' a b := by
    rw [← ofAdd_add, ← quotA_mul]
    rfl

lemma sq_eq_one_of_quotA (a : A4M) (h : quotA a = 1) : a * a = 1 := by
  have := quotA_ker a.idx (by simpa [quotA] using h)
  exact congrArg A4M.mk this

/-! ### Groups isomorphic to `A₄` and their subgroups of order three -/

variable {H : Type} [Group H] (eH : H ≃* A4M)

/-- The change-of-group map `Hₙ(C; ℤ) → Hₙ(H; ℤ)` of a subgroup. -/
noncomputable abbrev subgroupMap (C : Subgroup H) (n : ℕ) :
    groupHomology (Rep.trivial ℤ C ℤ) n ⟶ groupHomology (Rep.trivial ℤ H ℤ) n :=
  groupHomology.map C.subtype (A := Rep.trivial ℤ C ℤ) (B := Rep.trivial ℤ H ℤ)
    (𝟙 (Rep.trivial ℤ C ℤ)) n

/-- Group homology with trivial integral coefficients is invariant under group isomorphisms. -/
noncomputable def groupHomologyIsoOfMulEquiv {G K : Type} [Group G] [Group K] (e : G ≃* K)
    (n : ℕ) : groupHomology (Rep.trivial ℤ G ℤ) n ≅ groupHomology (Rep.trivial ℤ K ℤ) n :=
  groupHomology.mapIso e (LinearEquiv.refl ℤ ℤ) (fun _ => rfl) n

/-- **`H₃(H; ℤ) ≅ ℤ/6` for every group `H ≅ A₄`.** -/
noncomputable def groupHomologyThreeOfMulEquiv :
    groupHomology (Rep.trivial ℤ H ℤ) 3 ≃ₗ[ℤ] ZMod 6 :=
  (groupHomologyIsoOfMulEquiv eH 3).toLinearEquiv ≪≫ₗ groupHomologyThreeA4

include eH in
lemma finite_of_mulEquiv : Finite H := Finite.of_equiv _ eH.symm.toEquiv

include eH in
/-- For `C ≤ H` of order three, the quotient `H ≅ A₄ → C₃` restricts to an isomorphism on `C`. -/
lemma bijective_quot_subgroup (C : Subgroup H) (hC : Nat.card C = 3) :
    Function.Bijective ((quotA.comp eH.toMonoidHom).comp C.subtype) := by
  have := finite_of_mulEquiv eH
  have hinj : Function.Injective ((quotA.comp eH.toMonoidHom).comp C.subtype) := by
    rw [injective_iff_map_eq_one]
    intro c hc
    have h2 : c * c = 1 := by
      apply Subtype.ext
      apply eH.injective
      simpa using sq_eq_one_of_quotA (eH c) hc
    have h3 : c ^ 3 = 1 := by rw [← hC]; exact pow_card_eq_one'
    calc c = c ^ 3 * (c * c)⁻¹ := by group
      _ = 1 := by rw [h3, h2]; simp
  refine (Function.Injective.bijective_of_nat_card_le hinj ?_)
  simp [hC]

/-- For `C ≤ H` of order three, `C ≅ C₃` through the quotient `H ≅ A₄ → C₃`. -/
noncomputable def subgroupMulEquiv (C : Subgroup H) (hC : Nat.card C = 3) :
    C ≃* Multiplicative (ZMod 3) :=
  MulEquiv.ofBijective _ (bijective_quot_subgroup eH C hC)

include eH in
/-- **The inclusion of a subgroup of order three of `H ≅ A₄` is injective on integral homology in
every degree**: it is split by the abelianization `H → C₃`. -/
theorem injective_groupHomology_map_subtype (C : Subgroup H) (hC : Nat.card C = 3) (n : ℕ) :
    Function.Injective (subgroupMap C n).hom := by
  let q := quotA.comp eH.toMonoidHom
  have key : subgroupMap C n ≫ groupHomology.map q (A := Rep.trivial ℤ H ℤ)
      (B := Rep.trivial ℤ (Multiplicative (ZMod 3)) ℤ) (𝟙 (Rep.trivial ℤ H ℤ)) n =
        (groupHomologyIsoOfMulEquiv (subgroupMulEquiv eH C hC) n).hom := by
    refine (groupHomology.map_comp C.subtype q (A := Rep.trivial ℤ C ℤ) (B := Rep.trivial ℤ H ℤ)
      (C := Rep.trivial ℤ (Multiplicative (ZMod 3)) ℤ) (𝟙 _) (𝟙 _) n).symm.trans ?_
    exact groupHomology.map_congr rfl rfl n
  have hinj : Function.Injective (subgroupMap C n ≫ groupHomology.map q
      (A := Rep.trivial ℤ H ℤ) (B := Rep.trivial ℤ (Multiplicative (ZMod 3)) ℤ)
      (𝟙 (Rep.trivial ℤ H ℤ)) n).hom := by
    rw [key]
    exact ((groupHomologyIsoOfMulEquiv (subgroupMulEquiv eH C hC) n).toLinearEquiv).injective
  rw [ModuleCat.hom_comp, LinearMap.coe_comp] at hinj
  exact hinj.of_comp

include eH in
/-- `H₂(C; ℤ) = 0` for a subgroup of order three. -/
theorem subsingleton_groupHomologyTwo_subgroup (C : Subgroup H) (hC : Nat.card C = 3) :
    Subsingleton (groupHomology (Rep.trivial ℤ C ℤ) 2) := by
  have := finite_of_mulEquiv eH
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic C := isCyclic_of_prime_card hC
  exact Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_int_of_even 2 even_two

/-- `H₃(C₃; ℤ) ≅ ℤ/3`. -/
lemma nat_card_groupHomologyThree_C3 :
    Nat.card (groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 3)) ℤ) 3) = 3 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Multiplicative (ZMod 3))
  rw [Nat.card_congr (Rep.FiniteCyclicGroup.groupHomologyTrivialIntLinearEquivOdd g hg 3
    ⟨1, rfl⟩).toEquiv]
  simp

include eH in
/-- **`H₃(C; ℤ) ≅ ℤ/3` for a subgroup of order three.** -/
theorem nat_card_groupHomologyThree_subgroup (C : Subgroup H) (hC : Nat.card C = 3) :
    Nat.card (groupHomology (Rep.trivial ℤ C ℤ) 3) = 3 := by
  rw [Nat.card_congr ((groupHomologyIsoOfMulEquiv (subgroupMulEquiv eH C hC) 3).toLinearEquiv
    |>.toEquiv), nat_card_groupHomologyThree_C3]

include eH in
/-- **The cokernel of `H₃(C; ℤ) → H₃(H; ℤ)` has two elements** for a subgroup `C` of order three
of a group `H ≅ A₄`. -/
theorem nat_card_groupHomologyThree_quotient_range (C : Subgroup H) (hC : Nat.card C = 3) :
    Nat.card (groupHomology (Rep.trivial ℤ H ℤ) 3 ⧸ LinearMap.range (subgroupMap C 3).hom) = 2 := by
  have h6 : Nat.card (groupHomology (Rep.trivial ℤ H ℤ) 3) = 6 := by
    rw [Nat.card_congr (groupHomologyThreeOfMulEquiv eH).toEquiv]
    simp
  have h3 : Nat.card (LinearMap.range (subgroupMap C 3).hom) = 3 := by
    rw [← Nat.card_congr (LinearEquiv.ofInjective _
      (injective_groupHomology_map_subtype eH C hC 3)).toEquiv]
    exact nat_card_groupHomologyThree_subgroup eH C hC
  have := Submodule.card_eq_card_quotient_mul_card (LinearMap.range (subgroupMap C 3).hom)
  rw [h6, h3] at this
  omega

end SphericalRips.GrpHom
