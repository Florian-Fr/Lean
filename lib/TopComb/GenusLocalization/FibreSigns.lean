module

public import TopComb.ChernClasses.ThomOrientation
public import TopComb.GenusLocalization.FixedFrames
public import TopComb.GenusLocalization.StageThom

/-!
# Thom classes and partly conjugated coordinates

Let `G` be a complex vector bundle and let `Γ : ℂ^κ → G_x` be a real linear isomorphism. The
pullback of the restriction of the Thom class of `G` to the fibre is a generator of the relative
cohomology of `(ℂ^κ, ℂ^κ ∖ 0)`.

* `TopComb.GenusLocalization.fibreClass`: the pullback;
* `TopComb.GenusLocalization.bijective_smul_fibreClass`: it is a generator;
* `TopComb.GenusLocalization.fibreClass_eq`: if two isomorphisms are complex linear up to the
  conjugation of some of the coordinates and up to a real linear operator `T` of `ℂ^κ`, then their
  classes differ by the sign `(-1)^s sign(det T)`, where `s` is the number of the conjugations.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set TauCeti
open scoped ComplexConjugate

namespace TopComb.GenusLocalization

open ComplexProjectionBundle StageLocalization

/-! ### Conjugations of the coordinates -/

section Conj

variable {κ : Type} [Fintype κ]

/-- The conjugation of the coordinates `j` with `k_j ∈ P`. -/
def conjCoord (P : Set ℕ) (k : κ → ℕ) : (κ → ℂ) ≃ₗ[ℝ] (κ → ℂ) :=
  LinearEquiv.piCongrRight fun j ↦ conjOn P (k j)

omit [Fintype κ] in
@[simp] theorem conjCoord_apply (P : Set ℕ) (k : κ → ℕ) (z : κ → ℂ) (j : κ) :
    conjCoord P k z j = conjOn P (k j) (z j) := rfl

omit [Fintype κ] in
@[simp] theorem conjCoord_conjCoord (P : Set ℕ) (k : κ → ℕ) (z : κ → ℂ) :
    conjCoord P k (conjCoord P k z) = z := funext fun _ ↦ conjOn_conjOn _ _ _

/-- The sign of the conjugation of the coordinates `j` with `k_j ∈ P`. -/
def conjSign (P : Set ℕ) (k : κ → ℕ) : ℤ := open Classical in ∏ j, if k j ∈ P then -1 else 1

theorem conjSign_mul_self (P : Set ℕ) (k : κ → ℕ) : conjSign P k * conjSign P k = 1 := by
  classical
  rw [conjSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ by split_ifs <;> norm_num

theorem det_conjCoord (P : Set ℕ) (k : κ → ℕ) :
    LinearMap.det (conjCoord P k).toLinearMap = conjSign P k := by
  classical
  have h : (conjCoord P k).toLinearMap =
      LinearMap.pi fun j ↦ (conjOn P (k j)).toLinearMap ∘ₗ LinearMap.proj j := rfl
  rw [h, LinearMap.det_pi, conjSign, Int.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [conjOn, ite_eq_left hj]
    exact Complex.det_conjAe.trans (by norm_num)
  · rw [conjOn, ite_eq_right hj]
    exact LinearMap.det_id.trans (by norm_num)

end Conj

/-! ### The classes -/

variable {κ : Type} [Fintype κ] {X V Y W : Type} [TopologicalSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [TopologicalSpace Y] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {G : ComplexProjectionBundle X V}
  {G' : ComplexProjectionBundle Y W} {r : ℕ} (hr : G.HasRank r) (hr' : G'.HasRank r)
  (K : Type) [CommRing K]

/-- **The class of an isomorphism** `Γ : ℂ^κ → G_x`: the pullback of the restriction of the Thom
class of `G`. -/
def fibreClass {x : X} (Γ : (κ → ℂ) ≃ₗ[ℝ] G.fiber x) : SupportGroup K ({0} : Set (κ → ℂ)) (2 * r) :=
  supportPull (A := {0}) (B := {0}) ⟨Γ, Γ.toLinearMap.continuous_of_finiteDimensional⟩
    (fun _ ↦ Γ.map_eq_zero_iff.1) (2 * r) (hr.fibreThom K x)

omit [Fintype κ] in
theorem supportMap_eq_complZeroPairIso {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E ≃L[ℝ] F) (hA : ∀ x, A x ∈ ({0} : Set F) →
      x ∈ ({0} : Set E)) : supportMap (⟨A, A.continuous⟩ : C(E, F)) hA = A.complZeroPairIso.hom :=
  pair_hom_ext fun x ↦ (TopPair.ofSubsetMap_fst_apply _ _ _).trans
    (A.complZeroPairIso_hom_fst_apply x).symm

/-- The restriction of the Thom class to a fibre is a generator. -/
theorem bijective_smul_fibreThom (x : X) : Function.Bijective fun a : K ↦ a • hr.fibreThom K x := by
  let F := G.pullback (.const Unit x)
  let i : F.thomPair ⟶ G.fibrePair x := pairHom (P := F.thomPair) (Q := G.fibrePair x)
    ⟨fun v ↦ ⟨v.vec, v.vec_mem⟩, by fun_prop⟩ fun a ↦ ⟨⟨⟨a.1.vec, a.1.vec_mem⟩, fun h ↦ a.2
      (congrArg Subtype.val h)⟩, rfl⟩
  let l : G.fibrePair x ⟶ F.thomPair := pairHom (P := G.fibrePair x) (Q := F.thomPair)
    (F.fibreIncl ()) fun a ↦ ⟨⟨F.fibreIncl () a.1, fun h ↦ a.2 (Subtype.ext h)⟩, rfl⟩
  have h₁ : i ≫ G.fibrePairMap x = (G.fibreMap x).thomMap := pair_hom_ext fun _ ↦ rfl
  have h₂ : l ≫ i = 𝟙 _ := pair_hom_ext fun _ ↦ rfl
  have h₃ (a : K) : a • PairLocalization.rel (ModuleCat.of K K) (G.fibreMap x).thomMap (2 * r)
      (hr.thomClass K) = PairLocalization.rel (ModuleCat.of K K) i (2 * r)
        (a • hr.fibreThom K x) := by
    rw [← h₁, rel_comp, map_smul]
    rfl
  have h₄ : Function.Injective (PairLocalization.rel (ModuleCat.of K K) i (2 * r)) := by
    refine Function.LeftInverse.injective
      (g := PairLocalization.rel (ModuleCat.of K K) l (2 * r)) fun y ↦ ?_
    refine (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp (R := ModuleCat.of K K)
      (k := K) (M := ModuleCat.of K K) l i (2 * r)) y).symm.trans ?_
    rw [h₂]
    exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id _ _) _
  have h₅ := hr.bijective_smul_fibre K x
  constructor
  · exact fun a b h ↦ h₅.1 ((h₃ a).trans ((congrArg _ h).trans (h₃ b).symm))
  · intro y
    obtain ⟨a, ha⟩ := h₅.2 (PairLocalization.rel (ModuleCat.of K K) i (2 * r) y)
    exact ⟨a, h₄ ((h₃ a).symm.trans ha)⟩

/-- **The class of an isomorphism is a generator.** -/
theorem bijective_smul_fibreClass {x : X} (Γ : (κ → ℂ) ≃ₗ[ℝ] G.fiber x) :
    Function.Bijective fun a : K ↦ a • fibreClass hr K Γ := by
  let g : C(κ → ℂ, G.fiber x) := ⟨Γ, Γ.toLinearMap.continuous_of_finiteDimensional⟩
  let g' : C(G.fiber x, κ → ℂ) := ⟨Γ.symm, Γ.symm.toLinearMap.continuous_of_finiteDimensional⟩
  have h : Function.Bijective (supportPull (K := K) (A := {0}) (B := {0}) g
      (fun _ ↦ Γ.map_eq_zero_iff.1) (2 * r)) :=
    bijective_rel_of_inverse K (mapsTo_compl_of_preimage g fun _ ↦ Γ.map_eq_zero_iff.1)
      (mapsTo_compl_of_preimage g' fun _ ↦ Γ.symm.map_eq_zero_iff.1) Γ.symm_apply_apply
        Γ.apply_symm_apply _
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mp
    (h.comp (bijective_smul_fibreThom hr K x))
  exact map_smul (supportPull (K := K) g _ (2 * r)) a (hr.fibreThom K x)

variable {K}

/-- **The comparison of two isomorphisms.** Let `Γ : ℂ^κ → G_x` and `Γ' : ℂ^κ → G'_y` be real linear
isomorphisms, such that `Γ ∘ C` and `Γ' ∘ T⁻¹ ∘ C'` are complex linear for the conjugations `C` and
`C'` of some coordinates and a real linear operator `T`. Then the classes of `Γ` and `Γ'` differ by
the product of the signs of the determinants of `C`, `C'` and `T`. -/
theorem fibreClass_eq {x : X} {y : Y} (Γ : (κ → ℂ) ≃ₗ[ℝ] G.fiber x)
    (Γ' : (κ → ℂ) ≃ₗ[ℝ] G'.fiber y) (T : (κ → ℂ) →ₗ[ℝ] κ → ℂ) {P : Set ℕ} {k k' : κ → ℕ}
    (Λ : (κ → ℂ) →ₗ[ℂ] G.fiber x) (Λ' : (κ → ℂ) →ₗ[ℂ] G'.fiber y)
    (hΛ : ∀ z, Λ (conjCoord P k z) = Γ z) (hΛ' : ∀ z, Λ' (conjCoord P k' (T z)) = Γ' z) :
    fibreClass hr' K Γ' = (conjSign P k * conjSign P k' * (SignType.sign (LinearMap.det T) : ℤ)) •
      fibreClass hr K Γ := by
  have hΛb : Function.Bijective Λ := by
    have h : ⇑Λ = Γ ∘ conjCoord P k := funext fun z ↦ by
      rw [Function.comp_apply, ← hΛ, conjCoord_conjCoord]
    rw [h]
    exact Γ.bijective.comp (conjCoord P k).bijective
  have hT : Function.Injective T := fun v w h ↦ Γ'.injective (by rw [← hΛ', ← hΛ', h])
  have hTb : Function.Bijective T := ⟨hT, LinearMap.injective_iff_surjective.1 hT⟩
  have hΛb' : Function.Bijective Λ' := by
    refine (Function.Bijective.of_comp_iff Λ' ((conjCoord P k').bijective.comp hTb)).1 ?_
    rw [show ⇑Λ' ∘ (⇑(conjCoord P k') ∘ ⇑T) = Γ' from funext hΛ']
    exact Γ'.bijective
  let L : (κ → ℂ) ≃L[ℂ] G.fiber x := (LinearEquiv.ofBijective Λ hΛb).toContinuousLinearEquiv
  let L' : (κ → ℂ) ≃L[ℂ] G'.fiber y := (LinearEquiv.ofBijective Λ' hΛb').toContinuousLinearEquiv
  let A : G.fiber x ≃L[ℝ] G'.fiber y := (Γ.symm.trans Γ').toContinuousLinearEquiv
  let B : G.fiber x ≃L[ℂ] G'.fiber y := L.symm.trans L'
  have h₁ : fibreClass hr' K Γ' = supportPull (A := {0}) (B := {0})
      ⟨Γ, Γ.toLinearMap.continuous_of_finiteDimensional⟩ (fun _ ↦ Γ.map_eq_zero_iff.1) (2 * r)
        (PairLocalization.rel (ModuleCat.of K K) A.complZeroPairIso.hom (2 * r)
          (hr'.fibreThom K y)) := by
    rw [← supportMap_eq_complZeroPairIso A fun _ ↦ A.map_eq_zero_iff.1]
    exact (supportPull_comp (A := {0}) (B := {0}) (C := {0}) ⟨A, A.continuous⟩
      (fun _ ↦ A.map_eq_zero_iff.1) _ _ _ _ (fun z ↦ congrArg Γ' (Γ.symm_apply_apply z)) _ _).symm
  rw [h₁, hr.pullback_fibreThom hr' K A B, map_zsmul]
  congr 1
  let e : (κ → ℂ) ≃ₗ[ℝ] G.fiber x := (realEquiv L).toLinearEquiv
  have h₂ : (fibreAut G G' A B : G.fiber x →L[ℝ] G.fiber x).toLinearMap =
      e.toLinearMap ∘ₗ ((conjCoord P k').toLinearMap ∘ₗ T ∘ₗ (conjCoord P k).toLinearMap) ∘ₗ
        e.symm.toLinearMap := by
    refine LinearMap.ext fun v ↦ B.injective ((apply_fibreAut A B v).trans ?_)
    obtain ⟨z, rfl⟩ := Γ.surjective v
    have h₃ : e.symm (Γ z) = conjCoord P k z := by
      rw [LinearEquiv.symm_apply_eq]
      exact (hΛ z).symm
    change Γ' (Γ.symm (Γ z)) = L' (L.symm (L (conjCoord P k' (T (conjCoord P k (e.symm (Γ z)))))))
    rw [Γ.symm_apply_apply, L.symm_apply_apply, h₃, conjCoord_conjCoord]
    exact (hΛ' z).symm
  have h₃ : (fibreAut G G' A B : G.fiber x →L[ℝ] G.fiber x).det =
      conjSign P k' * (LinearMap.det T * conjSign P k) := by
    refine (congrArg LinearMap.det h₂).trans ((LinearMap.det_conj _ e).trans ?_)
    rw [LinearMap.det_comp, LinearMap.det_comp, det_conjCoord, det_conjCoord]
  have h₄ (k : κ → ℕ) : (SignType.sign ((conjSign P k : ℤ) : ℝ) : ℤ) = conjSign P k := by
    rcases mul_self_eq_one_iff.1 (conjSign_mul_self P k) with h | h <;> rw [h] <;> simp
  rw [h₃, sign_mul, sign_mul, SignType.coe_mul, SignType.coe_mul, h₄, h₄]
  ring

end TopComb.GenusLocalization
