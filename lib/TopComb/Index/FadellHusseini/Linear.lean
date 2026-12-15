module

public import TopComb.Volovikov.Kunneth
public import TopComb.Volovikov.Borel
public import PaperLib.AlgebraicTopology.Equivariant.BorelConstruction
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Point

@[expose] public section

/-!
# Degree-one classes of classifying spaces are additive in the homomorphism

Let `C` be a finite commutative group, `k` a field and `c ∈ H¹(BC; k)`. For homomorphisms
`χ, χ' : G →* C` the pullbacks along classifying maps add up:
`(B(χ χ'))^* c = (Bχ)^* c + (Bχ')^* c` (`singularCohomologyMap_classifyingSpaceMap_mul`). For
`C = ℤ/2` this identifies the class of the character `∑_{i ∈ S} xᵢ` of `(ℤ/2)^k` with the sum of
the classes of the coordinate characters.

* `singularCohomologyMap_classifyingSpaceMap_one`: the trivial homomorphism kills positive
  degrees (it factors through the classifying space of the trivial group, which is
  contractible).
* `mem_sup_range_fst_snd`: on `BC × BC`, a degree-one class is `pr₁^* a + pr₂^* b` (the
  Künneth theorem in degree one, with `H⁰(BC; k) = k`).
* `singularCohomologyMap_classifyingSpaceMap_mul_fst_snd`: the case of the multiplication
  `C × C → C`; restricting to the two factors `C → C × C` detects degree-one classes on
  `B(C × C) ≃_w BC × BC`.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace TopComb.FadellHusseini

variable (k : Type) [Field k]

set_option quotPrecheck false in
/-- Singular cohomology with coefficients in the field `k`. -/
local notation "Hc" => TopCat.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k))

set_option quotPrecheck false in
/-- Pullback in singular cohomology with coefficients in the field `k`. -/
local notation "pb" => TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
  (M := 𝟙_ (ModuleCat.{0} k))

/-- The classifying space of the trivial group is contractible. -/
instance contractibleSpace_classifyingSpace_punit : ContractibleSpace (classifyingSpace PUnit) :=
  (borelUniqueHomeomorph PUnit PUnit).symm.contractibleSpace

/-- **The trivial homomorphism kills positive degrees.** -/
theorem singularCohomologyMap_classifyingSpaceMap_one {G C : Type} [Group G] [Group C] {n : ℕ}
    (hn : n ≠ 0) (c : Hc (TopCat.of (classifyingSpace C)) n) :
    pb (TopCat.ofHom (1 : G →* C).classifyingSpaceMap) n c = 0 := by
  have h1 : (1 : G →* C) = (1 : PUnit →* C).comp (1 : G →* PUnit) := by ext; rfl
  have hz := TauCeti.isZero_singularCohomology_of_contractibleSpace (𝟙_ (ModuleCat.{0} k)) k
    (𝟙_ (ModuleCat.{0} k)) (TopCat.of (classifyingSpace PUnit)) hn
  rw [h1, MonoidHom.classifyingSpaceMap_comp, Volovikov.singularCohomologyMap_ofHom_comp_apply,
    show pb (TopCat.ofHom (1 : PUnit →* C).classifyingSpaceMap) n c = 0 from
      (ModuleCat.subsingleton_of_isZero hz).elim _ _, map_zero]

variable {k}

/-- Pullback along `B(ψ ∘ φ)` is the composite of the pullbacks. -/
theorem pb_classifyingSpaceMap_comp {G H K : Type} [Group G] [Group H] [Group K] (ψ : H →* K)
    (φ : G →* H) (n : ℕ) (c : Hc (TopCat.of (classifyingSpace K)) n) :
    pb (TopCat.ofHom (ψ.comp φ).classifyingSpaceMap) n c =
      pb (TopCat.ofHom φ.classifyingSpaceMap) n (pb (TopCat.ofHom ψ.classifyingSpaceMap) n c) := by
  rw [MonoidHom.classifyingSpaceMap_comp, Volovikov.singularCohomologyMap_ofHom_comp_apply]

/-- Pullback along `B(id)` is the identity. -/
theorem pb_classifyingSpaceMap_id {G : Type} [Group G] (n : ℕ)
    (c : Hc (TopCat.of (classifyingSpace G)) n) :
    pb (TopCat.ofHom (MonoidHom.id G).classifyingSpaceMap) n c = c := by
  rw [MonoidHom.classifyingSpaceMap_id]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ _) c

/-- **Künneth in degree one.** On a product of path-connected spaces, the first of finite type,
every degree-one class is `pr₁^* a + pr₂^* b`. -/
theorem exists_eq_fst_add_snd (X Y : TopCat.{0}) [PathConnectedSpace X] [PathConnectedSpace Y]
    (hX : ∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (𝟙_ (ModuleCat.{0} k))).obj X)) (y : Hc (X ⊗ Y) 1) :
    ∃ a b, y = pb (fst X Y) 1 a + pb (snd X Y) 1 b := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  obtain ⟨t, rfl⟩ := (Volovikov.bijective_kunnethCup k X Y hX 1).2 y
  induction t using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | of pq t =>
    obtain ⟨⟨p, q⟩, h⟩ := pq
    induction t using TensorProduct.inductionOn with
    | tmul b a =>
      have hlof := Volovikov.kunnethCup_lof k X Y p q h b a
      rw [DirectSum.lof_eq_of] at hlof
      rw [hlof]
      rcases p with _ | _ | p
      · obtain rfl : q = 1 := by omega
        rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x₀ b, map_smul,
          singularCohomologyMap_singularCohomologyZeroOne, LinearMap.map_smul₂,
          TopCat.singularCup_singularCohomologyZeroOne_left]
        exact ⟨0, singularCohomologyZeroEval x₀ b • a, by rw [map_zero, map_smul, zero_add]⟩
      · obtain rfl : q = 0 := by omega
        rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne y₀ a, map_smul,
          singularCohomologyMap_singularCohomologyZeroOne, map_smul,
          TopCat.singularCup_singularCohomologyZeroOne_right]
        exact ⟨singularCohomologyZeroEval y₀ a • b, 0, by rw [map_zero, map_smul, add_zero]⟩
      · omega
    | add t t' ht ht' =>
      obtain ⟨a, b, hab⟩ := ht
      obtain ⟨a', b', hab'⟩ := ht'
      exact ⟨a + a', b + b', by rw [map_add, map_add, hab, hab', map_add, map_add]; abel⟩
  | add t t' ht ht' =>
    obtain ⟨a, b, hab⟩ := ht
    obtain ⟨a', b', hab'⟩ := ht'
    exact ⟨a + a', b + b', by rw [map_add, hab, hab', map_add, map_add]; abel⟩

section Mul

variable {C : Type} [CommGroup C] [Finite C]

omit [Finite C] in
/-- `B(C × C) → BC × BC` followed by the first projection is `B(pr₁)`. -/
private theorem classifyingSpaceProdMap_fst :
    TopCat.ofHom (classifyingSpaceProdMap C C) ≫
        fst (TopCat.of (classifyingSpace C)) (TopCat.of (classifyingSpace C)) =
      TopCat.ofHom (MonoidHom.fst C C).classifyingSpaceMap := by
  ext x
  change (classifyingSpaceProdMap C C x).1 = _
  rw [classifyingSpaceProdMap_apply]
  rfl

omit [Finite C] in
/-- `B(C × C) → BC × BC` followed by the second projection is `B(pr₂)`. -/
private theorem classifyingSpaceProdMap_snd :
    TopCat.ofHom (classifyingSpaceProdMap C C) ≫
        snd (TopCat.of (classifyingSpace C)) (TopCat.of (classifyingSpace C)) =
      TopCat.ofHom (MonoidHom.snd C C).classifyingSpaceMap := by
  ext x
  change (classifyingSpaceProdMap C C x).2 = _
  rw [classifyingSpaceProdMap_apply]
  rfl

omit [Finite C] in
variable (k) in
/-- `B(C × C) → BC × BC` is bijective on cohomology over a field. -/
theorem bijective_pb_classifyingSpaceProdMap (n : ℕ) :
    Function.Bijective (pb (TopCat.ofHom (classifyingSpaceProdMap C C)) n) := by
  have hwe := isWeakHomotopyEquivalence_classifyingSpaceProdMap C C
  have hb := (hwe.singularCohomologyFieldEquiv k n).bijective
  have heq : ⇑(hwe.singularCohomologyFieldEquiv k n) =
      ⇑(pb (TopCat.ofHom (classifyingSpaceProdMap C C)) n) :=
    funext fun α ↦ hwe.singularCohomologyFieldEquiv_apply k n α
  rwa [heq] at hb

/-- **The multiplication `C × C → C` on degree-one classes**:
`(Bμ)^* c = (B pr₁)^* c + (B pr₂)^* c`. -/
theorem pb_classifyingSpaceMap_mul_fst_snd (c : Hc (TopCat.of (classifyingSpace C)) 1) :
    pb (TopCat.ofHom (MonoidHom.fst C C * MonoidHom.snd C C).classifyingSpaceMap) 1 c =
      pb (TopCat.ofHom (MonoidHom.fst C C).classifyingSpaceMap) 1 c +
        pb (TopCat.ofHom (MonoidHom.snd C C).classifyingSpaceMap) 1 c := by
  let BC := TopCat.of (classifyingSpace C)
  let g : TopCat.of (classifyingSpace (C × C)) ⟶ BC ⊗ BC :=
    TopCat.ofHom (classifyingSpaceProdMap C C)
  rw [← sub_eq_zero, ← sub_sub]
  set x := pb (TopCat.ofHom (MonoidHom.fst C C * MonoidHom.snd C C).classifyingSpaceMap) 1 c -
      pb (TopCat.ofHom (MonoidHom.fst C C).classifyingSpaceMap) 1 c -
        pb (TopCat.ofHom (MonoidHom.snd C C).classifyingSpaceMap) 1 c with hx
  obtain ⟨y, hy⟩ := (bijective_pb_classifyingSpaceProdMap k (C := C) 1).2 x
  obtain ⟨a, b, rfl⟩ := exists_eq_fst_add_snd BC BC
    (Volovikov.finite_singularHomology_classifyingSpace k C) y
  have hf (a' : Hc BC 1) : pb g 1 (pb (fst BC BC) 1 a') =
      pb (TopCat.ofHom (MonoidHom.fst C C).classifyingSpaceMap) 1 a' := by
    rw [← classifyingSpaceProdMap_fst]
    exact ((ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp g (fst BC BC) 1) a').trans
      (ConcreteCategory.comp_apply _ _ _)).symm
  have hs (b' : Hc BC 1) : pb g 1 (pb (snd BC BC) 1 b') =
      pb (TopCat.ofHom (MonoidHom.snd C C).classifyingSpaceMap) 1 b' := by
    rw [← classifyingSpaceProdMap_snd]
    exact ((ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp g (snd BC BC) 1) b').trans
      (ConcreteCategory.comp_apply _ _ _)).symm
  replace hy : pb (TopCat.ofHom (MonoidHom.fst C C).classifyingSpaceMap) 1 a +
      pb (TopCat.ofHom (MonoidHom.snd C C).classifyingSpaceMap) 1 b = x := by
    rw [← hf, ← hs]
    exact (map_add _ _ _).symm.trans hy
  -- restrict to the two factors
  have key (φ : C →* C × C) : pb (TopCat.ofHom φ.classifyingSpaceMap) 1 x =
      pb (TopCat.ofHom ((MonoidHom.fst C C * MonoidHom.snd C C).comp φ).classifyingSpaceMap) 1 c -
        pb (TopCat.ofHom ((MonoidHom.fst C C).comp φ).classifyingSpaceMap) 1 c -
          pb (TopCat.ofHom ((MonoidHom.snd C C).comp φ).classifyingSpaceMap) 1 c := by
    rw [hx, map_sub, map_sub, pb_classifyingSpaceMap_comp, pb_classifyingSpaceMap_comp,
      pb_classifyingSpaceMap_comp]
  have key' (φ : C →* C × C) : pb (TopCat.ofHom φ.classifyingSpaceMap) 1 x =
      pb (TopCat.ofHom ((MonoidHom.fst C C).comp φ).classifyingSpaceMap) 1 a +
        pb (TopCat.ofHom ((MonoidHom.snd C C).comp φ).classifyingSpaceMap) 1 b := by
    rw [← hy, map_add, pb_classifyingSpaceMap_comp, pb_classifyingSpaceMap_comp]
  have h1 : (MonoidHom.fst C C).comp (MonoidHom.inl C C) = MonoidHom.id C := by ext; simp
  have h2 : (MonoidHom.snd C C).comp (MonoidHom.inl C C) = 1 := by ext; simp
  have h3 : (MonoidHom.fst C C * MonoidHom.snd C C).comp (MonoidHom.inl C C) = MonoidHom.id C := by
    ext; simp
  have h4 : (MonoidHom.fst C C).comp (MonoidHom.inr C C) = 1 := by ext; simp
  have h5 : (MonoidHom.snd C C).comp (MonoidHom.inr C C) = MonoidHom.id C := by ext; simp
  have h6 : (MonoidHom.fst C C * MonoidHom.snd C C).comp (MonoidHom.inr C C) = MonoidHom.id C := by
    ext; simp
  have ha : a = 0 := by
    have e1 := key (MonoidHom.inl C C)
    rw [key', h1, h2, h3, pb_classifyingSpaceMap_id, pb_classifyingSpaceMap_id,
      singularCohomologyMap_classifyingSpaceMap_one k one_ne_zero, add_zero,
      singularCohomologyMap_classifyingSpaceMap_one k one_ne_zero, sub_zero, sub_self] at e1
    exact e1
  have hb : b = 0 := by
    have e2 := key (MonoidHom.inr C C)
    rw [key', h4, h5, h6, pb_classifyingSpaceMap_id, pb_classifyingSpaceMap_id,
      singularCohomologyMap_classifyingSpaceMap_one k one_ne_zero, zero_add,
      singularCohomologyMap_classifyingSpaceMap_one k one_ne_zero, sub_zero, sub_self] at e2
    exact e2
  rw [ha, hb, map_zero, map_zero, add_zero] at hy
  exact hy.symm

/-- **Degree-one classes are additive in the homomorphism**:
`(B(χ χ'))^* c = (Bχ)^* c + (Bχ')^* c` for `χ, χ' : G →* C`, `C` finite commutative. -/
theorem pb_classifyingSpaceMap_mul {G : Type} [Group G] (χ χ' : G →* C)
    (c : Hc (TopCat.of (classifyingSpace C)) 1) :
    pb (TopCat.ofHom (χ * χ').classifyingSpaceMap) 1 c =
      pb (TopCat.ofHom χ.classifyingSpaceMap) 1 c +
        pb (TopCat.ofHom χ'.classifyingSpaceMap) 1 c := by
  have e : χ * χ' = (MonoidHom.fst C C * MonoidHom.snd C C).comp (χ.prod χ') := by ext; simp
  have e1 : χ = (MonoidHom.fst C C).comp (χ.prod χ') := by ext; simp
  have e2 : χ' = (MonoidHom.snd C C).comp (χ.prod χ') := by ext; simp
  rw [e, pb_classifyingSpaceMap_comp, pb_classifyingSpaceMap_mul_fst_snd, map_add,
    ← pb_classifyingSpaceMap_comp, ← pb_classifyingSpaceMap_comp, ← e1, ← e2]

end Mul

end TopComb.FadellHusseini
