module

public import TopComb.WreathSquare.PermutationClasses
public import TopComb.InvariantTheory.LinearAction
public import Mathlib.Data.ZMod.IntUnitsPower

/-!
# The cohomology of `(ℤ/2)^m` and the linear maps

The group `V_m = (ℤ/2)^m`, written as `Fin m → ℤˣ`, acts freely on the contractible space
`(S^∞)^m` with orbit space `(ℝP^∞)^m`. So `H*(V_m; 𝔽₂) = 𝔽₂[y_1, …, y_m]`
(`GroupCohomologyTwo.signsRingEquiv`), where `y_j` is the class of the `j`-th coordinate
`V_m → ℤ/2`.

* `GroupCohomologyTwo.characterClass χ`: the class in `H¹(G; 𝔽₂)` of a homomorphism `χ : G → ℤ/2`;
* `GroupCohomologyTwo.signsRingEquiv_characterClass`: the class of a homomorphism `χ : V_m → ℤ/2` is
  the linear form `∑ c_i y_i`, where `c_i` is the value of `χ` at the `i`-th generator;
* `GroupCohomologyTwo.matrixHom A`: the endomorphism `(e_i) ↦ (∏_i e_i^{A_ij})_j` of `V_m` for a
  matrix `A` over `𝔽₂`, and `GroupCohomologyTwo.signsRingEquiv_groupResRing_matrixHom`: it induces
  the linear substitution `y_j ↦ ∑_i A_ij y_i` of the polynomial ring.
-/

@[expose] public section

noncomputable section

open Module MulAction TauCeti Equiv Topology
open TopComb.Height TopComb.InvariantTheory
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

/-- A product of finitely many contractible spaces is contractible. -/
instance contractibleSpace_pi_fin {m : ℕ} (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    ContractibleSpace (Fin m → X) := by
  obtain ⟨x, ⟨h⟩⟩ := (contractible_iff_id_nullhomotopic X).1 inferInstance
  refine (contractible_iff_id_nullhomotopic _).2 ⟨fun _ ↦ x, ⟨?_⟩⟩
  exact
    { toFun := fun p j ↦ h (p.1, p.2 j)
      continuous_toFun := by fun_prop
      map_zero_left := fun f ↦ funext fun j ↦ h.map_zero_left (f j)
      map_one_left := fun f ↦ funext fun j ↦ h.map_one_left (f j) }

namespace Height

/-! ### The grading of the polynomial ring -/

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- The value of a homogeneous polynomial of degree `n` at classes of degree one is a class of
degree `n`. -/
theorem aeval_eq_cls_of_isHomogeneous {y : Fin m → HRing X} (hy : ∀ j, ∃ a, y j = cls 1 a) {n : ℕ}
    {p : MvPolynomial (Fin m) F} (hp : p.IsHomogeneous n) :
    MvPolynomial.aeval y p = cls n ((MvPolynomial.aeval y p : HRing X) n) := by
  choose a ha using hy
  suffices h : MvPolynomial.aeval y p ∈ LinearMap.range (cls (X := X) n) by
    obtain ⟨b, hb⟩ := h
    rw [← hb, cls_apply_same]
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he ↦ ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨b, hb⟩ := WreathTower.exists_prod_pow_eq_cls a e Finset.univ
  have h1 : ∑ i, e i • 1 = n := by
    rw [← hp (MvPolynomial.mem_support_iff.1 he)]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  subst h1
  refine ⟨b, ?_⟩
  rw [← hb, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [ha]

/-- The component of degree `n` of the value of a polynomial at classes of degree one is the value
of its homogeneous component of degree `n`. -/
theorem cls_aeval_apply {y : Fin m → HRing X} (hy : ∀ j, ∃ a, y j = cls 1 a)
    (p : MvPolynomial (Fin m) F) (n : ℕ) :
    cls n ((MvPolynomial.aeval y p : HRing X) n) =
      MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n p) := by
  have h (i : ℕ) := aeval_eq_cls_of_isHomogeneous hy
    (MvPolynomial.homogeneousComponent_isHomogeneous i p)
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  rw [DFinsupp.finsetSum_apply, map_sum, Finset.sum_eq_single n]
  · exact (h n).symm
  · intro i _ hi
    rw [h i, cls_apply_ne (Ne.symm hi), map_zero]
  · intro hn
    rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by simpa using hn), map_zero]
    exact map_zero _

/-- Constant maps induce zero in positive degrees. -/
theorem pull_const_eq_zero {Y : Type} [TopologicalSpace Y] (y : Y) {n : ℕ} (hn : n ≠ 0)
    (x : H Y n) : pull (.const X y) R n x = 0 := by
  have h1 : Subsingleton (H PUnit n) := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_contractibleSpace _ _ _ _ hn)
  have h : pull (ContinuousMap.const PUnit y) R n x = 0 := Subsingleton.elim _ _
  refine (pull_comp (ContinuousMap.const X PUnit.unit) (.const PUnit y) R n x).trans ?_
  rw [h, map_zero]

end Height

namespace GroupCohomologyTwo

open WreathTower

variable {G K : Type} [Group G] [Group K]

/-! ### The classes of homomorphisms to the group of order two -/

/-- The nonzero class in `H¹(ℤ/2; 𝔽₂)`. -/
def signClass : H (classifyingSpace ℤˣ) 1 :=
  (freeModelEquiv InfiniteSphere.isQuotientCoveringMap_projection 1).symm
    InfiniteSphere.projectiveClass

theorem freeModelEquiv_signClass :
    freeModelEquiv InfiniteSphere.isQuotientCoveringMap_projection 1 signClass =
      InfiniteSphere.projectiveClass := LinearEquiv.apply_symm_apply _ _

/-- **The class in `H¹(G; 𝔽₂)` of a homomorphism** `χ : G → ℤ/2`. -/
def characterClass (χ : G →* ℤˣ) : H (classifyingSpace G) 1 := groupRes χ 1 signClass

theorem groupRes_characterClass (φ : K →* G) (χ : G →* ℤˣ) :
    groupRes φ 1 (characterClass χ) = characterClass (χ.comp φ) :=
  (groupRes_comp χ φ 1 signClass).symm

theorem characterClass_id : characterClass (.id ℤˣ) = signClass := groupRes_id 1 _

theorem characterClass_one : characterClass (1 : ℤˣ →* ℤˣ) = 0 := by
  refine (freeModelEquiv InfiniteSphere.isQuotientCoveringMap_projection 1).injective ?_
  let s : InfiniteSphere := Classical.arbitrary _
  rw [map_zero, characterClass, ← pull_freeModelEquiv
    InfiniteSphere.isQuotientCoveringMap_projection
    InfiniteSphere.isQuotientCoveringMap_projection 1 (.const _ s) (fun _ _ ↦ (one_smul _ s).symm)
    (.const _ (InfiniteSphere.projection s)) (fun _ ↦ rfl)]
  exact pull_const_eq_zero _ one_ne_zero _

/-! ### The cohomology ring of `(ℤ/2)^m` -/

variable (m : ℕ)

/-- The projection `(S^∞)^m → (ℝP^∞)^m`. -/
def signsProj : C(Fin m → InfiniteSphere, Fin m → InfiniteProjective) :=
  ⟨Pi.map fun _ ↦ InfiniteSphere.projection, .piMap fun _ ↦ ContinuousMap.continuous _⟩

instance : ContinuousConstSMul (Fin m → ℤˣ) (Fin m → InfiniteSphere) :=
  ⟨fun e ↦ continuous_pi fun j ↦ (continuous_const_smul (e j)).comp (continuous_apply j)⟩

/-- The group `(ℤ/2)^m` acts on `(S^∞)^m` by a covering space action. -/
theorem isQuotientCoveringMap_signsProj :
    IsQuotientCoveringMap (signsProj m) (Fin m → ℤˣ) :=
  isQuotientCoveringMap_of_equivariant (isQuotientCoveringMap_elementaryProj m)
    (IsOpenQuotientMap.piMap fun _ ↦
      InfiniteSphere.isQuotientCoveringMap_projection.isOpenQuotientMap).isQuotientMap
    (fun x y ↦ by
      refine ⟨fun h ↦ ?_, ?_⟩
      · choose e he using fun j ↦
          InfiniteSphere.isQuotientCoveringMap_projection.apply_eq_iff_mem_orbit.1 (congrFun h j)
        exact ⟨e, funext he⟩
      · rintro ⟨e, rfl⟩
        exact funext fun j ↦ InfiniteSphere.isQuotientCoveringMap_projection.map_smul (e j))
    (signsHom m) (signsHom_injective m) (ofSpheres m) (ofSpheres_smul m)

/-- **The cohomology ring of `(ℤ/2)^m`** is the polynomial ring `𝔽₂[y_1, …, y_m]`. -/
def signsRingEquiv : HRing (classifyingSpace (Fin m → ℤˣ)) ≃ₐ[F] MvPolynomial (Fin m) F :=
  (freeModelRingEquiv (isQuotientCoveringMap_signsProj m)).trans (infiniteProjectiveEquiv m).symm

theorem aeval_signsRingEquiv (z : HRing (classifyingSpace (Fin m → ℤˣ))) :
    MvPolynomial.aeval infiniteProjectiveClass (signsRingEquiv m z) =
      freeModelRingEquiv (isQuotientCoveringMap_signsProj m) z :=
  (infiniteProjectiveEquiv m).apply_symm_apply _

variable {m}

/-- The inclusion `X → X^m` of the `i`-th factor, with the other coordinates equal to `x₀`. -/
def factorInclusion {X : Type} [TopologicalSpace X] (x₀ : X) (i : Fin m) : C(X, Fin m → X) :=
  ⟨fun x ↦ Function.update (fun _ ↦ x₀) i x, by fun_prop⟩

section FactorInclusion

variable {X : Type} [TopologicalSpace X] (x₀ : X) (i : Fin m) (x : X)

theorem factorInclusion_self : factorInclusion x₀ i x i = x := by
  simp [factorInclusion]

theorem factorInclusion_of_ne {j : Fin m} (h : j ≠ i) : factorInclusion x₀ i x j = x₀ := by
  simp [factorInclusion, h]

end FactorInclusion

/-- The inclusion `ℝP^∞ → (ℝP^∞)^m` of the `i`-th factor. -/
def projectiveSlice (i : Fin m) : C(InfiniteProjective, Fin m → InfiniteProjective) :=
  factorInclusion (InfiniteSphere.projection (Classical.arbitrary InfiniteSphere)) i

theorem pullRing_projectiveSlice (i j : Fin m) :
    pullRing (projectiveSlice i) (infiniteProjectiveClass j) =
      if j = i then cls 1 InfiniteSphere.projectiveClass else 0 := by
  rw [infiniteProjectiveClass, ← pullRing_comp]
  split_ifs with h
  · subst h
    have h1 : (ContinuousMap.eval j : C(Fin m → InfiniteProjective, InfiniteProjective)).comp
        (projectiveSlice j) = .id _ := ContinuousMap.ext fun x ↦ factorInclusion_self _ j x
    rw [h1, pullRing_id]
    rfl
  · have h1 : (ContinuousMap.eval j : C(Fin m → InfiniteProjective, InfiniteProjective)).comp
        (projectiveSlice i) =
          .const _ (InfiniteSphere.projection (Classical.arbitrary InfiniteSphere)) :=
      ContinuousMap.ext fun x ↦ factorInclusion_of_ne _ i x h
    rw [h1, pullRing_cls, pull_const_eq_zero _ one_ne_zero, map_zero]

/-- The restriction to the `i`-th factor of `(ℤ/2)^m`. -/
theorem pullRing_projectiveSlice_freeModelRingEquiv (i : Fin m)
    (z : HRing (classifyingSpace (Fin m → ℤˣ))) :
    pullRing (projectiveSlice i) (freeModelRingEquiv (isQuotientCoveringMap_signsProj m) z) =
      freeModelRingEquiv InfiniteSphere.isQuotientCoveringMap_projection
        (groupResRing (MonoidHom.mulSingle (fun _ : Fin m ↦ ℤˣ) i) z) := by
  refine pullRing_freeModelRingEquiv _ _ _
    (factorInclusion (Classical.arbitrary InfiniteSphere) i) (fun u x ↦ ?_) _ (fun x ↦ ?_) z
  · refine funext fun j ↦ ?_
    change factorInclusion _ i (u • x) j =
      (Pi.mulSingle i u : Fin m → ℤˣ) j • factorInclusion _ i x j
    by_cases h : j = i
    · subst h
      rw [factorInclusion_self, factorInclusion_self, Pi.mulSingle_eq_same]
    · rw [factorInclusion_of_ne _ _ _ h, factorInclusion_of_ne _ _ _ h, Pi.mulSingle_eq_of_ne h,
        one_smul]
  · refine funext fun j ↦ ?_
    change projectiveSlice i (InfiniteSphere.projection x) j =
      InfiniteSphere.projection (factorInclusion _ i x j)
    by_cases h : j = i
    · subst h
      rw [projectiveSlice, factorInclusion_self, factorInclusion_self]
    · rw [projectiveSlice, factorInclusion_of_ne _ _ _ h, factorInclusion_of_ne _ _ _ h]

/-- A homomorphism from `ℤ/2` to `ℤ/2` is trivial or the identity. -/
theorem signHom_eq (χ : ℤˣ →* ℤˣ) : χ = if χ (-1) = 1 then 1 else .id _ := by
  refine MonoidHom.ext fun u ↦ ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one, map_one]
  · split_ifs with h
    · exact h
    · exact (Int.units_eq_one_or _).resolve_left h

/-- **The class of a homomorphism** `χ : (ℤ/2)^m → ℤ/2` is the linear form `∑ c_i y_i`, where `c_i`
is zero if and only if `χ` vanishes on the `i`-th factor. -/
theorem signsRingEquiv_characterClass (χ : (Fin m → ℤˣ) →* ℤˣ) :
    signsRingEquiv m (cls 1 (characterClass χ)) =
      ∑ i, (if χ (Pi.mulSingle i (-1)) = 1 then 0 else 1 : F) • MvPolynomial.X i := by
  have hy (j : Fin m) : ∃ a, infiniteProjectiveClass j = cls 1 a := ⟨_, pullRing_cls _ _ _⟩
  have h1 : signsRingEquiv m (cls 1 (characterClass χ)) =
      MvPolynomial.homogeneousComponent 1 (signsRingEquiv m (cls 1 (characterClass χ))) := by
    refine (infiniteProjectiveEquiv m).injective ?_
    rw [infiniteProjectiveEquiv_apply, infiniteProjectiveEquiv_apply, ← cls_aeval_apply hy,
      aeval_signsRingEquiv, freeModelRingEquiv_cls, cls_apply_same]
  obtain ⟨c, hc⟩ : ∃ c : Fin m → F, ∑ i, c i • MvPolynomial.X i =
      signsRingEquiv m (cls 1 (characterClass χ)) := by
    rw [← Submodule.mem_span_range_iff_exists_fun,
      ← MvPolynomial.homogeneousSubmodule_one_eq_span_X, h1]
    exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • MvPolynomial.X i) ?_
  have h2 := congrArg (fun p ↦ pullRing (projectiveSlice i)
    (MvPolynomial.aeval infiniteProjectiveClass p)) hc
  simp only [map_sum, map_smul, MvPolynomial.aeval_X, ZMod.map_smul, pullRing_projectiveSlice,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
  rw [aeval_signsRingEquiv, pullRing_projectiveSlice_freeModelRingEquiv, groupResRing_cls,
    groupRes_characterClass, freeModelRingEquiv_cls, signHom_eq (χ.comp _)] at h2
  have h3 : (cls 1 InfiniteSphere.projectiveClass : HRing InfiniteProjective) ≠ 0 := by
    have h := DoubleCover.mono_w₁_ne_zero InfiniteSphere.isQuotientCoveringMap_projection 1
    rw [← map_ne_zero_iff _ (cls_injective 1), cls_mono, pow_one] at h
    exact h
  change _ = cls 1 (freeModelEquiv _ 1 (characterClass
    (if χ (Pi.mulSingle i (-1)) = 1 then 1 else .id _))) at h2
  split_ifs at h2 ⊢ with h
  · rw [characterClass_one, map_zero, map_zero] at h2
    exact (smul_eq_zero.1 h2).resolve_right h3
  · rw [characterClass_id, freeModelEquiv_signClass] at h2
    exact smul_left_injective F h3 (h2.trans (one_smul F _).symm)

/-! ### Linear maps -/

/-- The endomorphism `(e_i) ↦ (∏_i e_i^{A_ij})_j` of `(ℤ/2)^m` for a matrix `A` over `𝔽₂`. -/
def matrixHom (A : Matrix (Fin m) (Fin m) F) : (Fin m → ℤˣ) →* (Fin m → ℤˣ) where
  toFun e j := ∏ i, e i ^ A i j
  map_one' := funext fun j ↦ Finset.prod_eq_one fun i _ ↦ one_uzpow _
  map_mul' e e' := funext fun j ↦ by
    rw [Pi.mul_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ mul_uzpow _ _ _

theorem matrixHom_apply (A : Matrix (Fin m) (Fin m) F) (e : Fin m → ℤˣ) (j : Fin m) :
    matrixHom A e j = ∏ i, e i ^ A i j := rfl

theorem matrixHom_one : matrixHom (1 : Matrix (Fin m) (Fin m) F) = .id _ :=
  MonoidHom.ext fun e ↦ funext fun j ↦ by
    rw [matrixHom_apply, Finset.prod_eq_single j]
    · rw [Matrix.one_apply_eq, uzpow_one]
      rfl
    · intro i _ hi
      rw [Matrix.one_apply_ne hi, uzpow_zero]
    · exact fun h ↦ (h (Finset.mem_univ j)).elim

theorem matrixHom_mul (A B : Matrix (Fin m) (Fin m) F) (e : Fin m → ℤˣ) :
    matrixHom (A * B) e = matrixHom B (matrixHom A e) := by
  have h1 (s : Finset (Fin m)) (u : Fin m → ℤˣ) (x : F) : (∏ i ∈ s, u i) ^ x = ∏ i ∈ s, u i ^ x :=
    map_prod ({ toFun := fun v ↦ v ^ x
                map_one' := one_uzpow _
                map_mul' := fun _ _ ↦ mul_uzpow _ _ _ } : ℤˣ →* ℤˣ) u s
  have h2 (s : Finset (Fin m)) (u : ℤˣ) (x : Fin m → F) :
      u ^ (∑ i ∈ s, x i) = ∏ i ∈ s, u ^ x i := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, uzpow_zero]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, uzpow_add, ih]
  refine funext fun j ↦ ?_
  simp only [matrixHom_apply, Matrix.mul_apply, h1, h2, uzpow_mul]
  exact Finset.prod_comm

theorem matrixHom_bijective (g : GL (Fin m) F) :
    Function.Bijective (matrixHom (g : Matrix (Fin m) (Fin m) F)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨matrixHom ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F), fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [← matrixHom_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrixHom_one]
    rfl
  · rw [← matrixHom_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matrixHom_one]
    rfl

/-- **Linear maps in cohomology**: the endomorphism of `(ℤ/2)^m` given by a matrix `A` induces the
linear substitution `y_j ↦ ∑_i A_ij y_i` of `H*((ℤ/2)^m; 𝔽₂) = 𝔽₂[y_1, …, y_m]`. -/
theorem signsRingEquiv_groupResRing_matrixHom (A : Matrix (Fin m) (Fin m) F)
    (z : HRing (classifyingSpace (Fin m → ℤˣ))) :
    signsRingEquiv m (groupResRing (matrixHom A) z) = linSubst A (signsRingEquiv m z) := by
  have hX (j : Fin m) : signsRingEquiv m (cls 1 (characterClass
      (Pi.evalMonoidHom (fun _ ↦ ℤˣ) j))) = MvPolynomial.X j := by
    rw [signsRingEquiv_characterClass, Finset.sum_eq_single j]
    · rw [Pi.evalMonoidHom_apply, Pi.mulSingle_eq_same, ite_eq_right (by decide), one_smul]
    · intro i _ hi
      rw [Pi.evalMonoidHom_apply, Pi.mulSingle_eq_of_ne (Ne.symm hi), ite_eq_left rfl, zero_smul]
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  have h : ((signsRingEquiv m).toAlgHom.comp (groupResRing (matrixHom A))).comp
      (signsRingEquiv m).symm.toAlgHom = linSubst A := MvPolynomial.algHom_ext fun j ↦ by
    change signsRingEquiv m (groupResRing (matrixHom A)
      ((signsRingEquiv m).symm (MvPolynomial.X j))) = _
    rw [← hX, AlgEquiv.symm_apply_apply, groupResRing_cls, groupRes_characterClass,
      signsRingEquiv_characterClass, hX, linSubst_X]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • MvPolynomial.X i) ?_
    have h1 : matrixHom A (Pi.mulSingle i (-1)) j = (-1) ^ A i j := by
      rw [matrixHom_apply, Finset.prod_eq_single i]
      · rw [Pi.mulSingle_eq_same]
      · intro k _ hk
        rw [Pi.mulSingle_eq_of_ne hk, one_uzpow]
      · exact fun h ↦ (h (Finset.mem_univ i)).elim
    change (if matrixHom A (Pi.mulSingle i (-1)) j = 1 then 0 else 1 : F) = A i j
    rw [h1]
    rcases (by decide : ∀ a : F, a = 0 ∨ a = 1) (A i j) with h | h
    · rw [h, uzpow_zero, ite_eq_left rfl]
    · rw [h, uzpow_one, ite_eq_right (by decide)]
  exact (congrArg (fun z ↦ signsRingEquiv m (groupResRing (matrixHom A) z))
    ((signsRingEquiv m).symm_apply_apply z)).symm.trans (DFunLike.congr_fun h (signsRingEquiv m z))

end GroupCohomologyTwo

end TopComb
