module

public import MetricReconstruction.RotationQuotientBinarySylow

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.GroupTheory.Sylow
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor
import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic

public section

/-!
# Bounds on second integral homology from the Sylow subgroup at three

The integral Künneth sequence gives the second group homology of a product of two
groups of order three. Transfer to a Sylow subgroup of order nine then bounds the
second integral homology of the four- and five-sphere rotation quotients.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits MonoidalCategory TauCeti

namespace MetricReconstruction

open RegularFrame

private abbrev H (X : TopCat.{0}) (j : ℕ) :=
  ((singularChains ℤ).obj X).homology j

private def secondHomologyProductIso (X Y : TopCat.{0}) [PathConnectedSpace X]
    [PathConnectedSpace Y] (hX : IsZero (H X 2)) (hY : IsZero (H Y 2)) :
    H X 1 ⊗ H Y 1 ≅ H (X ⊗ Y) 2 := by
  let Z := ModuleCat.of ℤ ℤ
  let C := TopCat.singularHomologyKunnethUnitShortComplex ℤ X Y 1
  let hC := TopCat.singularHomologyKunnethUnitShortComplex_shortExact ℤ X Y 1
  have hX₀ : Projective (H X 0) := Projective.of_iso (asIso (X.singularHomology₀ε Z)).symm inferInstance
  have hY₀ : Projective (H Y 0) := Projective.of_iso (asIso (Y.singularHomology₀ε Z)).symm inferInstance
  have hzero : IsZero C.X₃ := by
    change IsZero (GradedObject.mapBifunctorMapObj (Tor (ModuleCat ℤ) 1)
      (fun pq : ℕ × ℕ => pq.1 + pq.2) (H X) (H Y) 1)
    rw [IsZero.iff_id_eq_zero]
    apply GradedObject.mapBifunctorMapObj_ext
    intro p q hpq
    rw [Category.comp_id, comp_zero]
    rcases (show (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let : Module.Projective ℤ (H X 0) := (IsProjective.iff_projective _).mpr hX₀
      exact (ModuleCat.isZero_Tor_succ_of_flat (H X 0) (H Y 1) 0).eq_of_src _ _
    · let : Projective (H Y 0) := hY₀
      exact (isZero_Tor_succ_of_projective (ModuleCat ℤ) (H X 1) (H Y 0) 0).eq_of_src _ _
  let : Mono C.f := hC.mono_f
  let : Epi C.f := hC.exact.epi_f (hzero.eq_of_tgt _ _)
  have hIso : IsIso C.f := isIso_of_mono_of_epi _
  let incl : H X 1 ⊗ H Y 1 ⟶ C.X₁ :=
    GradedObject.Monoidal.ιTensorObj (H X) (H Y) 1 1 2 rfl
  let pieces (p q : ℕ) (_ : p + q = 2) : H X p ⊗ H Y q ⟶ H X 1 ⊗ H Y 1 :=
    if hp : p = 1 then if hq : q = 1 then eqToHom (by rw [hp, hq]) else 0 else 0
  let proj : C.X₁ ⟶ H X 1 ⊗ H Y 1 := GradedObject.Monoidal.tensorObjDesc pieces
  have hip : incl ≫ proj = 𝟙 _ := by
    change GradedObject.Monoidal.ιTensorObj (H X) (H Y) 1 1 2 rfl ≫
      GradedObject.Monoidal.tensorObjDesc pieces = 𝟙 _
    rw [GradedObject.Monoidal.ι_tensorObjDesc]
    simp [pieces]
  have hpi : proj ≫ incl = 𝟙 _ := by
    apply GradedObject.Monoidal.tensorObj_ext
    intro p q hpq
    rw [← Category.assoc, Category.comp_id]
    change GradedObject.Monoidal.ιTensorObj (H X) (H Y) p q 2 hpq ≫
      GradedObject.Monoidal.tensorObjDesc pieces ≫ incl =
      GradedObject.Monoidal.ιTensorObj (H X) (H Y) p q 2 hpq
    rw [GradedObject.Monoidal.ι_tensorObjDesc_assoc]
    rcases (show (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (((tensoringLeft (ModuleCat ℤ)).obj (H X 0)).map_isZero hY).eq_of_src _ _
    · simp only [pieces, dite_eq_left rfl, eqToHom_refl, Category.id_comp]
      rfl
    · exact (((tensoringRight (ModuleCat ℤ)).obj (H Y 0)).map_isZero hX).eq_of_src _ _
  exact (⟨incl, proj, hip, hpi⟩ : H X 1 ⊗ H Y 1 ≅ C.X₁) ≪≫
    @asIso _ _ _ _ C.f hIso

/-- The second integral homology of a product of groups with vanishing second homology is
the tensor product of their first integral homology groups. -/
def groupHomologyTwoProductIso (G K : Type) [Group G] [Group K]
    (hG : IsZero (groupHomology (Rep.trivial ℤ G ℤ) 2))
    (hK : IsZero (groupHomology (Rep.trivial ℤ K ℤ) 2)) :
    groupHomology (Rep.trivial ℤ (G × K) ℤ) 2 ≅
      groupHomology (Rep.trivial ℤ G ℤ) 1 ⊗ groupHomology (Rep.trivial ℤ K ℤ) 1 := by
  let X := TopCat.of (classifyingSpace G)
  let Y := TopCat.of (classifyingSpace K)
  have hX : IsZero (H X 2) := hG.of_iso (classifyingSpaceSingularHomologyIsoGroupHomology ℤ G 2)
  have hY : IsZero (H Y 2) := hK.of_iso (classifyingSpaceSingularHomologyIsoGroupHomology ℤ K 2)
  exact (classifyingSpaceSingularHomologyIsoGroupHomology ℤ (G × K) 2).symm ≪≫
    @asIso _ _ _ _ _ (isIso_singularHomologyMap_classifyingSpaceProdMap G K ℤ 2) ≪≫
    (secondHomologyProductIso X Y hX hY).symm ≪≫
    (classifyingSpaceSingularHomologyIsoGroupHomology ℤ G 1 ⊗ᵢ
      classifyingSpaceSingularHomologyIsoGroupHomology ℤ K 1)

open scoped TensorProduct in
private def zmodThreeTensorLinearEquiv :
    (ZMod 3 ⊗[ℤ] ZMod 3) ≃ₗ[ℤ] ZMod 3 := by
  let f := LinearMap.mul' ℤ (ZMod 3)
  let g := TensorProduct.mk ℤ (ZMod 3) (ZMod 3) 1
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · ext x
    change 1 * x = x
    exact one_mul x
  · apply TensorProduct.ext'
    intro a b
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    change (1 : ZMod 3) ⊗ₜ[ℤ] ((algebraMap ℤ (ZMod 3)) z * b) =
      ((algebraMap ℤ (ZMod 3)) z) ⊗ₜ[ℤ] b
    rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

private abbrev C₃ := Multiplicative (ZMod 3)

private def cyclicThreeFirstHomologyIso :
    H (TopCat.of (classifyingSpace C₃)) 1 ≅ ModuleCat.of ℤ (ZMod 3) := by
  let g : C₃ := Multiplicative.ofAdd 1
  have hg (x : C₃) : x ∈ Subgroup.zpowers g := by
    obtain ⟨i, hi⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    exact ⟨i, by
      apply Multiplicative.toAdd.injective
      change i • (1 : ZMod 3) = Multiplicative.toAdd x
      rw [zsmul_eq_mul, mul_one, hi]⟩
  let e := Rep.FiniteCyclicGroup.groupHomologyTrivialIntLinearEquivOdd g hg 1 (by decide)
  have h : Nat.card C₃ = 3 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  exact classifyingSpaceSingularHomologyIsoGroupHomology ℤ C₃ 1 ≪≫
    e.toModuleIso ≪≫ (ZMod.ringEquivCongr h).toIntLinearEquiv.toModuleIso

/-- The second integral group homology of the elementary abelian group of order nine is cyclic
of order three. -/
def groupHomologyTwo_cyclicThreeProductIso :
    groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ℤ) 2 ≅
      ModuleCat.of ℤ (ZMod 3) := by
  let : IsCyclic C₃ := by infer_instance
  have h : IsZero (groupHomology (Rep.trivial ℤ C₃ ℤ) 2) :=
    ModuleCat.isZero_iff_subsingleton.mpr
      (Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_int_of_even 2 (by decide))
  let e := classifyingSpaceSingularHomologyIsoGroupHomology ℤ C₃ 1
  let e' := e.symm ≪≫ cyclicThreeFirstHomologyIso
  exact groupHomologyTwoProductIso C₃ C₃ h h ≪≫ (e' ⊗ᵢ e') ≪≫
    zmodThreeTensorLinearEquiv.toModuleIso

private theorem exists_groupHomologyTwo_embedding_of_card_nine (P : Type) [Group P] [Finite P]
    (hcard : Nat.card P = 9) :
    ∃ f : groupHomology (Rep.trivial ℤ P ℤ) 2 →ₗ[ℤ] ZMod 3, Function.Injective f := by
  by_cases hP : IsCyclic P
  · let : IsCyclic P := hP
    have h := Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_int_of_even (G := P)
      2 (by decide)
    exact ⟨0, fun _ _ _ => h.allEq _ _⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : CommGroup P := IsPGroup.commGroupOfCardEqPrimeSq (p := 3) hcard
  have hpow (x : P) : x ^ 3 = 1 := by
    have hd : orderOf x ∣ (3 : ℕ) ^ 2 := by
      rw [show (3 : ℕ) ^ 2 = 9 by decide, ← hcard]
      exact orderOf_dvd_natCard x
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd
    interval_cases k
    · have hx : x = 1 := orderOf_eq_one_iff.mp he
      simp [hx]
    · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [he, pow_one])
    · exact (hP (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, he.trans hcard.symm⟩)).elim
  have htop : AddSubgroup.torsionBy (Additive P) (3 : ℤ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    change (x.toMul ^ (3 : ℤ)) = 1
    exact (zpow_ofNat _ _).trans (hpow x.toMul)
  obtain ⟨e⟩ := AddCommGroup.nonempty_addEquiv_prod_zmod_primePow
    (G := Additive P) (p := 3) (k := 1) (by decide)
    (fun x => hpow x.toMul) hcard (by
      change Nat.card (AddSubgroup.torsionBy (Additive P) (3 : ℤ)) = 9
      rw [htop, AddSubgroup.card_top]
      exact hcard)
  let e' : P ≃* C₃ × C₃ := e.toMultiplicative.trans (MulEquiv.prodMultiplicative _ _)
  let eH := groupHomology.mapIso (A := Rep.trivial ℤ P ℤ) (B := Rep.trivial ℤ (C₃ × C₃) ℤ)
    e' (LinearEquiv.refl ℤ ℤ) (fun _ => by ext; simp) 2 ≪≫ groupHomologyTwo_cyclicThreeProductIso
  exact ⟨eH.toLinearEquiv, eH.toLinearEquiv.injective⟩

private theorem sylowThree_card_binarySimplex (n : ℕ) [NeZero (n + 1)] (hn : n = 4 ∨ n = 5)
    (P : Sylow 3 (SpinSimplexGroup n).op) : Nat.card P = 9 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Finite (SpinSimplexGroup n) := Set.finite_coe_iff.mpr (finite_spinSimplexGroup n)
  let : Finite (SpinSimplexGroup n).op := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  have h₂ : (3 : ℕ) ^ 2 ∣ (n + 2).factorial := by
    rcases hn with rfl | rfl <;> decide
  have h₃ : ¬ (3 : ℕ) ^ 3 ∣ (n + 2).factorial := by
    rcases hn with rfl | rfl <;> decide
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero (n + 2))] at h₂ h₃
  rw [P.card_eq_multiplicity, card_binarySimplexGroup,
    show (n + 2).factorial.factorization 3 = 2 by omega]
  decide

set_option maxHeartbeats 600000 in
/-- Transfer to the order-nine Sylow subgroup embeds the second integral homology of each of
the four- and five-sphere simplex rotation quotients into the cyclic group of order three. -/
theorem rotationQuotientSecondHomology_embeds_zmodThree (n : ℕ) (hn : n = 4 ∨ n = 5) :
    ∃ f : ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2 →ₗ[ℤ] ZMod 3,
      Function.Injective f := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let G := (SpinSimplexGroup n).op
  let : Finite (SpinSimplexGroup n) := Set.finite_coe_iff.mpr (finite_spinSimplexGroup n)
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  let S : Subgroup G := P.1
  have h9 : Nat.card S = 9 := sylowThree_card_binarySimplex n hn P
  let Q := H (TopCat.of (SimplexRotationQuotient n)) 2
  let M := Rep.trivial ℤ G ℤ
  let e : Q ≃ₗ[ℤ] groupHomology M 2 :=
    (rotationQuotientLowHomologyIsoBinaryGroup ℤ n 2 (by omega) le_rfl).toLinearEquiv
  have h3 : (3 : ℕ) • 𝟙 Q = 0 := by
    rcases hn with rfl | rfl
    · exact nsmul3_id_rotationQuotientFourSecondHomology_eq_zero
    · exact nsmul3_id_rotationQuotientFiveSecondHomology_eq_zero
  have hkill (x : groupHomology M 2) : 3 • x = 0 := by
    have hs : 3 • e.symm x = 0 := ConcreteCategory.congr_hom h3 (e.symm x)
    rw [← e.apply_symm_apply x, ← map_nsmul, hs, map_zero]
  let t := TauCeti.groupHomology.transfer M S 2
  have ht : Function.Injective t := by
    intro u v huv
    have him : t (u - v) = 0 := by
      change t.hom (u - v) = 0
      rw [t.hom.map_sub]
      rw [show t.hom u = t.hom v from huv, sub_self]
    have ht0 := TauCeti.groupHomology.index_nsmul_eq_zero_of_transfer_eq_zero
      (M := M) (S := S) (n := 2) him
    have hc : S.index.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr P.not_dvd_index).symm
    have hz : S.index.gcd 3 • (u - v) = 0 := by
      rw [← natCast_zsmul (u - v), Nat.gcd_eq_gcd_ab, add_zsmul,
        mul_comm (S.index : ℤ), mul_comm ((3 : ℕ) : ℤ), mul_zsmul, mul_zsmul,
        natCast_zsmul, natCast_zsmul, ht0, hkill (u - v), zsmul_zero, zsmul_zero]
      exact zero_add (0 : groupHomology M 2)
    rw [hc.gcd_eq_one, one_nsmul] at hz
    exact sub_eq_zero.mp hz
  have hM : Rep.res S.subtype M = Rep.trivial ℤ S ℤ := by
    simp only [M, Rep.res, Rep.trivial, Representation.trivial, MonoidHom.one_comp]
  have hf := exists_groupHomologyTwo_embedding_of_card_nine S h9
  rw [← hM] at hf
  obtain ⟨f, hfinj⟩ := hf
  exact ⟨f.comp (t.hom.comp e.toLinearMap), hfinj.comp (ht.comp e.injective)⟩

/-- For (n=4) and (n=5), the second integral homology is either zero or one cyclic group of
order three. -/
theorem rotationQuotientSecondHomology_isZero_or_cyclicThree (n : ℕ) (hn : n = 4 ∨ n = 5) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) ∨
      Nonempty (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2
        ≃ₗ[ℤ] ZMod 3) := by
  let Q := H (TopCat.of (SimplexRotationQuotient n)) 2
  rcases subsingleton_or_nontrivial Q with h | h
  · exact Or.inl (ModuleCat.isZero_iff_subsingleton.mpr h)
  · let : Nontrivial Q := h
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨f, hf⟩ := rotationQuotientSecondHomology_embeds_zmodThree n hn
    obtain ⟨x, hx⟩ := exists_ne (0 : Q)
    have hfx : f x ≠ 0 := fun he => hx (hf (he.trans f.map_zero.symm))
    right
    refine ⟨LinearEquiv.ofBijective f ⟨hf, fun y => ?_⟩⟩
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (y / f x)
    refine ⟨z • x, ?_⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul (R := ZMod 3), smul_eq_mul, hz,
      div_mul_cancel₀ _ hfx]

end MetricReconstruction
