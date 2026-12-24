module

public import TopComb.CechBorel.DualityModels
public import TopComb.CechBorel.DualityPairs
public import TopComb.Cech.ConvexUnions

/-!
# The Leray–Hirsch map of a space and of a product with a contractible space

* `TopComb.Cech.relCup`: the product `Ȟⁱ(X; R) × Ȟʲ(X, A; R) → Ȟⁱ⁺ʲ(X, A; R)` for a commutative
  ring `R`;
* `TopComb.Cech.absLhMap`: the map `Ȟ^*(Z; R) ⊗ H → Ȟ^*(E, S; R)`, `β ⊗ h ↦ p^*β ∪ θ(h)`, of
  Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.1.4 (p. 372);
  `TopComb.Cech.isLerayHirsch_empty_iff`: it is bijective if and only if the Leray–Hirsch map
  `Φ_∅` is;
* `TopComb.Cech.isLerayHirsch_empty_of_contractibleSpace`: it is bijective for the product
  `Z × X → Z` with a contractible space `Z` if `θ` is bijective on every fibre.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set DirectSum TensorProduct Topology

universe u v w

namespace TopComb.Cech

section Product

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Set X}

/-- **The product** `Ȟⁱ(X; R) × Ȟʲ(X, A; R) → Ȟⁱ⁺ʲ(X, A; R)`. -/
def relCup (i j : ℕ) :
    RelCohomology R X ∅ i →ₗ[R] RelCohomology R X A j →ₗ[R] RelCohomology R X A (i + j) :=
  cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R)) subset_union_right rfl

/-- **Graded commutativity** of the product with the classes of a pair. -/
theorem relCup_comm (i j : ℕ) (x : RelCohomology R X ∅ i) (y : RelCohomology R X A j) :
    relCup i j x y = (-1 : R) ^ (i * j) • cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R))
      (subset_union_left : A ⊆ A ∪ ∅) (add_comm j i) y x := by
  have e : ∀ {B : Set X} {m : ℕ} (x : RelCohomology R X B m),
      (CechBorel.trivialGroupIso B (Smith.fieldCoeff.{v, u} R) m).hom.hom
        ((CechBorel.trivialGroupIso B (Smith.fieldCoeff.{v, u} R) m).inv.hom x) = x :=
    fun {B m} x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (CechBorel.trivialGroupIso B (Smith.fieldCoeff.{v, u} R) m).inv_hom_id) x
  rw [relCup, ← e x, ← e y]
  refine (CechBorel.trivialGroupIso_cup _ _ rfl _ _).symm.trans (Eq.trans ?_
    (congrArg _ (CechBorel.trivialGroupIso_cup _ _ (add_comm j i) _ _)))
  rw [← map_smul]
  exact congrArg _ (CechBorel.cup_comm _ _
    (fun a b : ULift R => ULift.down_injective (mul_comm b.down a.down)) _ _ rfl _ _ _)

/-- `r ↦ r · 1` is bijective onto a free module `Ȟ⁰(X; R)` of rank one. -/
theorem bijective_smul_one (e : RelCohomology R X ∅ 0 ≃ₗ[R] R) :
    Function.Bijective
      (LinearMap.toSpanSingleton R (RelCohomology R X ∅ 0) (one PUnit.{1} X R)) := by
  let v := e.symm 1
  have hv : ∀ x, x = e x • v := fun x => e.injective (by
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one])
  let μ := cup (G := PUnit.{1}) (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R))
    (subset_union_right : (∅ : Set X) ⊆ ∅ ∪ ∅) (zero_add 0)
  have h₁ : e (one PUnit.{1} X R) * e (μ v v) = 1 := by
    have h : μ (one PUnit.{1} X R) v = v := one_cup v
    rw [hv (one PUnit.{1} X R), LinearMap.map_smul₂, hv (μ v v), smul_smul] at h
    simpa [v] using congrArg e h
  have h₂ : ∀ r : R, e (r • one PUnit.{1} X R) = r * e (one PUnit.{1} X R) := fun r => by
    rw [map_smul, smul_eq_mul]
  refine ⟨fun r s h => ?_, fun x => ⟨e x * e (μ v v), e.injective ?_⟩⟩
  · have h' := congrArg e h
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, h₂, h₂] at h'
    have h'' := congrArg (· * e (μ v v)) h'
    simpa only [mul_assoc, h₁, mul_one] using h''
  · rw [LinearMap.toSpanSingleton_apply, h₂, mul_assoc, mul_comm (e (μ v v)), h₁, mul_one]

end Product

section Absolute

variable {R : Type v} [CommRing R] {E Z : Type u} [TopologicalSpace E] [TopologicalSpace Z]
  {p : E → Z} (hp : Continuous p) {S : Set E} {H : ℕ → Type w} [∀ j, AddCommGroup (H j)]
  [∀ j, Module R (H j)] (θ : ∀ j, H j →ₗ[R] RelCohomology R E S j)

/-- **The Leray–Hirsch map** `Ȟ^*(Z; R) ⊗ H → Ȟ^*(E, S; R)`, `β ⊗ h ↦ p^*β ∪ θ(h)` (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.1.4, p. 372). -/
def absLhMap : (⨁ i, RelCohomology R Z ∅ i) ⊗[R] (⨁ j, H j) →ₗ[R] ⨁ n, RelCohomology R E S n :=
  totalPairing fun i j => ((relCup i j).comp
    (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) i hp (punit_equivariant _)
      (empty_subset _)).hom).compl₂ (θ j)

theorem absLhMap_lof (i j : ℕ) (x : RelCohomology R Z ∅ i) (h : H j) :
    absLhMap hp θ (DirectSum.lof R ℕ _ i x ⊗ₜ DirectSum.lof R ℕ H j h) =
      DirectSum.lof R ℕ (RelCohomology R E S) (i + j) (relCup i j
        ((cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) i hp (punit_equivariant _)
          (empty_subset _)).hom x) (θ j h)) :=
  totalPairing_lof _ i j x h

theorem lhMap_empty : lhMap hp θ ∅ =
    totalRestrict (union_subset subset_rfl (empty_subset S) : S ∪ p ⁻¹' ∅ ⊆ S) ∘ₗ
      absLhMap hp θ := by
  refine tensor_total_ext fun i j x h => ?_
  rw [LinearMap.comp_apply, absLhMap_lof, DirectSum.lmap_lof, lhMap, totalPairing_lof,
    lhCup_apply, relCup_comm]
  refine congrArg _ ?_
  rw [map_smul, cohomologyMapOfSubset_cup _ _
      (subset_rfl : S ∪ p ⁻¹' ∅ ⊆ S ∪ p ⁻¹' ∅) (subset_refl S) (subset_refl _),
    cohomologyMapOfSubset_refl, cohomologyMapOfSubset_refl]
  rfl

theorem bijective_totalRestrict {A B : Set E} (hBA : B ⊆ A) (h : B = A) :
    Function.Bijective (totalRestrict (R := R) hBA) := by
  subst h
  refine bijective_lmap fun i => ?_
  rw [cohomologyMapOfSubset_refl]
  exact Function.bijective_id

/-- The two forms of the Leray–Hirsch map of a space are bijective at the same time. -/
theorem isLerayHirsch_empty_iff : IsLerayHirsch hp θ ∅ ↔ Function.Bijective (absLhMap hp θ) := by
  rw [IsLerayHirsch, lhMap_empty, LinearMap.coe_comp, Function.Bijective.of_comp_iff'
    (bijective_totalRestrict _ (by rw [preimage_empty, union_empty]))]

end Absolute

section Contractible

variable {R : Type v} [CommRing R] {Z X : Type u} [TopologicalSpace Z] [TopologicalSpace X]
  {A : Set X}

variable (R Z A) in
/-- **The restriction to a fibre** `{z} × (X, A)` of the product `Z × (X, A)`. -/
abbrev fibreRestrict (z : Z) (j : ℕ) :
    RelCohomology R (Z × X) (Prod.snd ⁻¹' A) j →ₗ[R] RelCohomology R X A j :=
  (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) j
    (continuous_const.prodMk continuous_id : Continuous fun x : X => (z, x)) (punit_equivariant _)
    (subset_rfl : A ⊆ (fun x : X => (z, x)) ⁻¹' (Prod.snd ⁻¹' A))).hom

variable [CompactSpace Z] [T2Space Z] [ContractibleSpace Z] [ParacompactSpace X] [T2Space X]

variable (R Z A) in
/-- For a contractible space `Z` there is a point `z` such that the restriction from `Z × (X, A)`
to the fibre over `z` is bijective in every degree. -/
theorem exists_bijective_fibreRestrict :
    ∃ z : Z, ∀ j, Function.Bijective (fibreRestrict R Z A z j) := by
  obtain ⟨z, ⟨F⟩⟩ := id_nullhomotopic Z
  refine ⟨z, fun j => ?_⟩
  let f : C(X, Z × X) := ⟨fun x => (z, x), continuous_const.prodMk continuous_id⟩
  let g : C(Z × X, X) := ⟨Prod.snd, continuous_snd⟩
  let G : (f.comp g).Homotopy (ContinuousMap.id (Z × X)) :=
    { toFun := fun t => (F.symm (t.1, t.2.1), t.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => Prod.ext (F.symm.apply_zero _) rfl
      map_one_left := fun t => Prod.ext (F.symm.apply_one _) rfl }
  exact (ConcreteCategory.isIso_iff_bijective _).1
    (cohomologyIsoOfHomotopyEquivPair .rel (Smith.fieldCoeff.{v, u} R) j f g (A := A)
      (B := Prod.snd ⁻¹' A) subset_rfl subset_rfl (ContinuousMap.Homotopy.refl _)
      (fun _ _ h => h) G (fun _ _ h => h)).isIso_hom

omit [CompactSpace Z] in
variable (R Z) in
/-- The total cohomology of a contractible space is generated by the class `1`. -/
theorem bijective_lof_one [ParacompactSpace Z] : Function.Bijective
    (DirectSum.lof R ℕ (RelCohomology R Z ∅) 0 ∘ₗ
      LinearMap.toSpanSingleton R (RelCohomology R Z ∅ 0) (one PUnit.{1} Z R)) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv Z PUnit.{u + 1}
  have h₀ := bijective_smul_one (R := R) (X := Z)
    (((cohomologyIsoOfHomotopyEquiv .rel (Smith.fieldCoeff.{v, u} R) 0 e).symm.toLinearEquiv.trans
      (pointEquiv _)).trans ULift.moduleEquiv)
  have h₁ : ∀ i, Subsingleton (RelCohomology R Z ∅ (i + 1)) := fun i =>
    have := subsingleton_cohomology_of_coveringDimLE (X := PUnit.{u + 1})
      coveringDimLE_zero_of_discreteTopology ∅ (Smith.fieldCoeff.{v, u} R) (Nat.succ_pos i)
    (cohomologyIsoOfHomotopyEquiv .rel (Smith.fieldCoeff.{v, u} R) (i + 1)
      e).symm.toLinearEquiv.toEquiv.subsingleton
  rw [LinearMap.coe_comp]
  refine Function.Bijective.comp ⟨DirectSum.of_injective 0, fun x => ⟨x 0, ?_⟩⟩ h₀
  refine DFinsupp.ext fun i => ?_
  cases i with
  | zero => exact DirectSum.of_eq_same _ _
  | succ i => exact (h₁ i).elim _ _

variable {H : ℕ → Type w} [∀ j, AddCommGroup (H j)] [∀ j, Module R (H j)]
  (θ : ∀ j, H j →ₗ[R] RelCohomology R (Z × X) (Prod.snd ⁻¹' A) j)

/-- **The Leray–Hirsch theorem over a contractible space**: for a product `Z × (X, A)` with a
contractible compact Hausdorff space `Z`, and `θ` bijective on every fibre, the Leray–Hirsch map
is bijective. -/
theorem isLerayHirsch_empty_of_contractibleSpace
    (hθ : ∀ z j, Function.Bijective (fibreRestrict R Z A z j ∘ₗ θ j)) :
    IsLerayHirsch (continuous_fst : Continuous (Prod.fst : Z × X → Z)) θ ∅ := by
  rw [isLerayHirsch_empty_iff]
  obtain ⟨z, hz⟩ := exists_bijective_fibreRestrict R Z A
  have hθ' : ∀ j, Function.Bijective (θ j) := fun j => by
    have h := hθ z j
    rwa [LinearMap.coe_comp, Function.Bijective.of_comp_iff' (hz j)] at h
  have key : absLhMap (continuous_fst : Continuous (Prod.fst : Z × X → Z)) θ ∘ₗ
      (DirectSum.lof R ℕ (RelCohomology R Z ∅) 0 ∘ₗ LinearMap.toSpanSingleton R
        (RelCohomology R Z ∅ 0) (one PUnit.{1} Z R)).rTensor (⨁ j, H j) =
      DirectSum.lmap θ ∘ₗ (TensorProduct.lid R (⨁ j, H j)).toLinearMap := by
    refine TensorProduct.ext (LinearMap.ext_ring (DirectSum.linearMap_ext R fun j =>
      LinearMap.ext fun h => ?_))
    have h₁ : ∀ (n : ℕ) (e : 0 + j = n),
        DirectSum.lof R ℕ (RelCohomology R (Z × X) (Prod.snd ⁻¹' A)) (0 + j)
          (relCup 0 j (one PUnit.{1} (Z × X) R) (θ j h)) =
        DirectSum.lof R ℕ (RelCohomology R (Z × X) (Prod.snd ⁻¹' A)) n
          (cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R)) subset_union_right e
            (one PUnit.{1} (Z × X) R) (θ j h)) := by
      rintro n rfl
      rfl
    have h₂ := groupMap_one (R := R) (continuous_fst : Continuous (Prod.fst : Z × X → Z))
    change absLhMap _ θ ((DirectSum.lof R ℕ (RelCohomology R Z ∅) 0
      ((1 : R) • one PUnit.{1} Z R)) ⊗ₜ DirectSum.lof R ℕ H j h) =
        DirectSum.lmap θ ((1 : R) • DirectSum.lof R ℕ H j h)
    rw [one_smul, one_smul, absLhMap_lof, DirectSum.lmap_lof]
    refine (congrArg (fun y => DirectSum.lof R ℕ (RelCohomology R (Z × X) (Prod.snd ⁻¹' A))
      (0 + j) (relCup 0 j y (θ j h))) h₂).trans ((h₁ j (zero_add j)).trans ?_)
    exact congrArg _ (one_cup _)
  have hb := (bijective_lmap hθ').comp (TensorProduct.lid R (⨁ j, H j)).bijective
  have hr := bijective_rTensor (P := ⨁ j, H j) (bijective_lof_one R Z)
  refine (Function.Bijective.of_comp_iff _ hr).1 ?_
  rw [← LinearMap.coe_comp, key, LinearMap.coe_comp]
  exact hb

end Contractible

end TopComb.Cech
