module

public import TopComb.ChernClasses.MultiplicativeClasses
public import TopComb.StageTangent.HalfClasses
public import TopComb.StageTangent.StageWeights

/-!
# The local class of the fixed set of an element of the circle

Let the element `w` of the circle act trivially on the connected space `X`, and let `E` be an
equivariant complex vector bundle over `X`. The fibres are the direct sums of the eigenspaces of
`w`, and `E` is the sum of the bundles `E_λ` of the eigenspaces. For a number `λ` of absolute value
`1` let `ν(λ) = e^{i arg(λ) / 2}`, with `-π < arg(λ) ≤ π`. So `ν(λ)² = λ`, `ν(1) = 1` and
`ν(-1) = i`. The local class is the power series

`β = f_1(E_1)^{1/2} f_i(E_{-1})^{1/2} ∏ f_{ν(λ)}(E_λ)`,  `λ` with `Im λ > 0`,

over the even cohomology of the stage `X_N = S(ℂ^{N+1}) ×_{S¹} X`. Here `f_1(x) = (x/2) / sinh(x/2)`
and `f_ν(x) = 1 / (ν e^{x/2} - ν⁻¹ e^{-x/2})` for `ν ≠ 1`. The class is used for the bundles `E`
with a conjugation, for example `E = TM ⊗ ℂ`. Then `E_λ` and `E_{λ̄}` are conjugate, and only one of
them occurs in the product.

If the circle acts trivially on `X`, then `E` is the sum of the bundles `E_m` of the weights `m`.
Let `C_m` be the Chern polynomial over the stage of `E_m`, and let `r_m` be the rank. Then

`β = (-1)^s f_1(E_0)^{1/2} ∏_{m ≥ 1} f_{ν(wᵐ)}(E_m)`

where `s` is the sum of the `r_m` for the `m ≥ 1` with `Im wᵐ < 0`.

* `TopComb.StageTangent.rootOf`: the square root `ν(λ)`;
* `TopComb.StageTangent.CircleBundle.localClass`: the local class;
* `TopComb.StageTangent.CircleBundle.coeff_localClass_mem`: the coefficient of `xʲ` is of degree
  `2j`;
* `TopComb.StageTangent.CircleBundle.map_localClass_pullback`: naturality;
* `TopComb.StageTangent.RealStructure.localClass_of_trivial`: the formula for trivial actions.
-/

@[expose] public section

noncomputable section

open Set Function Module PowerSeries

open scoped ComplexConjugate

namespace TopComb.StageTangent

open ComplexProjectionBundle StageLocalization CircleSigns

/-! ### Square roots of numbers of absolute value one -/

/-- **The square root** `ν(λ) = e^{i arg(λ) / 2}` of the number `λ` of absolute value `1`, where
`-π < arg(λ) ≤ π`. -/
def rootOf (c : Circle) : ℂˣ := Circle.toUnits (Circle.exp (Complex.arg c / 2))

theorem rootOf_sq (c : Circle) : rootOf c ^ 2 = Circle.toUnits c := by
  rw [rootOf, ← map_pow, ← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_two,
    mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]

theorem toUnits_injective : Injective Circle.toUnits := fun _ _ h ↦
  Circle.coe_injective (congrArg Units.val h)

@[simp] theorem rootOf_one : rootOf 1 = 1 := by
  rw [rootOf, Circle.coe_one, Complex.arg_one, zero_div, Circle.exp_zero, map_one]

theorem rootOf_neg_one_sq : rootOf (-1) ^ 2 = -1 := by
  rw [rootOf_sq]
  exact Units.ext (Circle.coe_neg 1)

theorem rootOf_sq_ne_one {c : Circle} (hc : c ≠ 1) : rootOf c ^ 2 ≠ 1 := by
  rw [rootOf_sq]
  exact fun h ↦ hc (toUnits_injective (h.trans (map_one _).symm))

theorem rootOf_eq_one_or (c : Circle) : rootOf c = 1 ∨ rootOf c ^ 2 ≠ 1 := by
  rcases eq_or_ne c 1 with rfl | hc
  · exact .inl rootOf_one
  · exact .inr (rootOf_sq_ne_one hc)

theorem rootOf_inv {c : Circle} (hc : c ≠ -1) : rootOf c⁻¹ = (rootOf c)⁻¹ := by
  have h : Complex.arg c ≠ Real.pi := fun h ↦ hc (by
    rw [← Circle.exp_arg c, h]
    exact Circle.coe_injective ((Circle.coe_exp _).trans (Complex.exp_pi_mul_I.trans
      (Circle.coe_neg 1).symm)))
  rw [rootOf, Circle.coe_inv, Complex.arg_inv, ite_eq_right h, neg_div, Circle.exp_neg, map_inv,
    rootOf]

/-- **The sign** `ε` with `zᵐ = ε ν(z²ᵐ)`. -/
def signOf (z : Circle) (m : ℕ) : ℂ := ((z ^ m : Circle) : ℂ) * ((rootOf ((z ^ 2) ^ m))⁻¹ : ℂˣ)

theorem coe_zpow_eq_signOf_mul (z : Circle) (m : ℕ) :
    ((Circle.toUnits z ^ (m : ℤ) : ℂˣ) : ℂ) = signOf z m * rootOf ((z ^ 2) ^ m) := by
  rw [signOf, mul_assoc, Units.inv_mul, mul_one, zpow_natCast, ← map_pow]
  rfl

theorem signOf_mul_self (z : Circle) (m : ℕ) : signOf z m * signOf z m = 1 := by
  have h : ((Circle.toUnits (z ^ m)) * (rootOf ((z ^ 2) ^ m))⁻¹) ^ 2 = 1 := by
    rw [mul_pow, inv_pow, rootOf_sq, ← map_pow, ← pow_mul, ← pow_mul, mul_comm m 2, mul_inv_cancel]
  rw [← pow_two]
  exact congrArg Units.val h

theorem constantCoeff_localSeries_rootOf (c : Circle) :
    constantCoeff (localSeries (rootOf c)) ≠ 0 :=
  constantCoeff_localSeries_ne_zero _ (rootOf_eq_one_or c)

theorem constantCoeff_localSeries_one : constantCoeff (localSeries (1 : ℂˣ)) = 1 := by
  rw [localSeries, ite_eq_left rfl, TauCeti.constantCoeff_aHatSeries]

/-- A number of absolute value `1` is `1`, or `-1`, or its imaginary part is not zero. -/
theorem eq_one_or_neg_one_of_im {c : Circle} (h : (c : ℂ).im = 0) : c = 1 ∨ c = -1 := by
  have h₁ : c⁻¹ = c := Circle.coe_injective (by
    rw [Circle.coe_inv_eq_conj]
    exact Complex.conj_eq_iff_im.2 h)
  have h₂ : (c : ℂ) * c = 1 := by
    nth_rewrite 1 [← h₁]
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rcases mul_self_eq_one_iff.1 h₂ with h | h
  · exact .inl (Circle.coe_injective h)
  · exact .inr (Circle.coe_injective (h.trans (Circle.coe_neg 1).symm))

theorem circle_one_ne_neg_one : (1 : Circle) ≠ -1 := fun h ↦ by
  have h' := congrArg (fun c : Circle ↦ (c : ℂ).re) h
  rw [Circle.coe_neg, Circle.coe_one] at h'
  norm_num at h'

/-! ### Homogeneous power series -/

section Homogeneous

variable {k A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

omit [CharZero k] in
/-- Products of power series whose coefficients of `xʲ` have degree `j`. -/
theorem coeff_mul_mem {f g : A⟦X⟧} (hf : ∀ j, coeff j f ∈ 𝒜 j) (hg : ∀ j, coeff j g ∈ 𝒜 j)
    (j : ℕ) : coeff j (f * g) ∈ 𝒜 j := by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
  exact SetLike.mul_mem_graded (hf _) (hg _)

omit [CharZero k] in
theorem coeff_one_mem (j : ℕ) : coeff j (1 : A⟦X⟧) ∈ 𝒜 j := by
  rw [coeff_one]
  split_ifs with h
  · rw [h]
    exact SetLike.one_mem_graded 𝒜
  · exact Submodule.zero_mem _

omit [CharZero k] in
theorem coeff_prod_mem {ι : Type} (s : Finset ι) {f : ι → A⟦X⟧}
    (hf : ∀ i ∈ s, ∀ j, coeff j (f i) ∈ 𝒜 j) (j : ℕ) : coeff j (∏ i ∈ s, f i) ∈ 𝒜 j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => exact coeff_one_mem 𝒜 j
  | insert i s hi IH =>
    rw [Finset.prod_insert hi]
    exact coeff_mul_mem 𝒜 (hf i (Finset.mem_insert_self _ _))
      (fun j ↦ IH (fun l hl ↦ hf l (Finset.mem_insert_of_mem hl)) j) j

end Homogeneous

/-! ### Products of classes -/

section Products

variable {k A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A]

theorem fieldClass_prod {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) {ι : Type} (s : Finset ι)
    {P : ι → Polynomial A} (hP : ∀ i, (P i).Monic) :
    fieldClass f (∏ i ∈ s, P i) = ∏ i ∈ s, fieldClass f (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fieldClass_one hf
  | insert i s hi IH =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, fieldClass_mul hf (hP i)
      (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hP i), IH]

theorem halfClass_prod {f : k⟦X⟧} (hf : constantCoeff f ≠ 0) {ι : Type} (s : Finset ι)
    {P : ι → Polynomial A} (hP : ∀ i, (P i).Monic) (h : ∀ i, Even (P i).natDegree) :
    halfClass f (∏ i ∈ s, P i) = ∏ i ∈ s, halfClass f (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact halfClass_one hf
  | insert i s hi IH =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, halfClass_mul hf (hP i)
      (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hP i) (.inl (h i)), IH]

end Products

/-! ### Chern polynomials -/

section Poly

variable {X : Type} [TopologicalSpace X] [ConnectedSpace X] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem monic_polyOf (E : ComplexProjectionBundle X V) : (polyOf ℂ E).Monic := by
  obtain ⟨r, hr⟩ := E.exists_hasRank
  rw [polyOf_eq ℂ hr]
  exact (hr.isMonicOfRank_chernPoly ℂ).monic

theorem hasHomogeneousCoeff_polyOf (E : ComplexProjectionBundle X V) :
    HasHomogeneousCoeff (evenDegree ℂ (TopCat.of X)) (polyOf ℂ E) := fun i hi ↦ by
  obtain ⟨r, hr⟩ := E.exists_hasRank
  rw [polyOf_eq ℂ hr] at hi ⊢
  have h := hr.lowerCoeff_chernPoly ℂ i
  rw [CircleSigns.lowerCoeff, ite_eq_left hi] at h
  exact h ▸ ⟨_, rfl⟩

theorem polyOf_of_rank_zero {E : ComplexProjectionBundle X V} (h : E.HasRank 0) :
    polyOf ℂ E = 1 := (polyOf_eq ℂ h).trans (chernPoly_of_rank_zero ℂ h)

end Poly

namespace CircleBundle

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MulAction Circle X] (E : CircleBundle X n)
  (w : Circle) (hw : ∀ x : X, w • x = x) (N : ℕ)

theorem hasRank_part_zero {E : CircleBundle X n} {A : Set ℤ} (h : E.IsSplit A)
    (hA : ∀ i, E.weight i ∉ A) : (E.part A h).bundle.HasRank 0 := fun x ↦ by
  have h : (E.part A h).bundle.fiber x = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
    ext i
    exact coordProj_eq_self_iff.1 (mem_fiber_part.1 hv).2 i (hA i)
  rw [h, finrank_bot]

/-- The Chern polynomial over the stage of the bundle `E_λ` of the eigenspaces of `w` for `λ`. -/
def eigenPoly (c : Circle) :
    Polynomial (EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) X))) :=
  polyOf ℂ ((E.part {m | w ^ m = c} (isSplit_eigen w hw c)).stage N)

open Classical in
/-- The eigenvalues `λ` of `w` on `ℂⁿ` with `Im λ > 0`. -/
def upperValues : Finset Circle :=
  (Finset.univ.image fun i ↦ w ^ E.weight i).filter fun c ↦ 0 < (c : ℂ).im

/-- **The local class** `β = f_1(E_1)^{1/2} f_i(E_{-1})^{1/2} ∏_{Im λ > 0} f_{ν(λ)}(E_λ)` over the
stage. -/
def localClass : (EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) X)))⟦X⟧ :=
  halfClass (localSeries (rootOf 1)) (E.eigenPoly w hw N 1) *
    halfClass (localSeries (rootOf (-1))) (E.eigenPoly w hw N (-1)) *
      ∏ c ∈ E.upperValues w, fieldClass (localSeries (rootOf c)) (E.eigenPoly w hw N c)

variable [ConnectedSpace X]

theorem monic_polyOf_stage : (polyOf ℂ (E.stage N)).Monic := by
  obtain ⟨r, hr⟩ := E.bundle.exists_hasRank
  rw [polyOf_eq ℂ (hasRank_stage hr N)]
  exact ((hasRank_stage hr N).isMonicOfRank_chernPoly ℂ).monic

theorem hasHomogeneousCoeff_polyOf_stage :
    HasHomogeneousCoeff (evenDegree ℂ (TopCat.of (Stage (ScalarSphere N) X)))
      (polyOf ℂ (E.stage N)) := fun i hi ↦ by
  obtain ⟨r, hr⟩ := E.bundle.exists_hasRank
  rw [polyOf_eq ℂ (hasRank_stage hr N)] at hi ⊢
  have h := (hasRank_stage hr N).lowerCoeff_chernPoly ℂ i
  rw [CircleSigns.lowerCoeff, ite_eq_left hi] at h
  exact h ▸ ⟨_, rfl⟩

theorem polyOf_stage_of_rank_zero {E : CircleBundle X n} (h : E.bundle.HasRank 0) :
    polyOf ℂ (E.stage N) = 1 :=
  (polyOf_eq ℂ (hasRank_stage h N)).trans (chernPoly_of_rank_zero ℂ _)

/-- **The coefficient of** `xʲ` **of the local class is homogeneous** of degree `2j`. -/
theorem coeff_localClass_mem (j : ℕ) : coeff j (E.localClass w hw N) ∈
    evenDegree ℂ (TopCat.of (Stage (ScalarSphere N) X)) j :=
  coeff_mul_mem _ (coeff_mul_mem _
    (coeff_halfClass_mem _ (constantCoeff_localSeries_rootOf _) (monic_polyOf_stage _ _)
      (hasHomogeneousCoeff_polyOf_stage _ _))
    (coeff_halfClass_mem _ (constantCoeff_localSeries_rootOf _) (monic_polyOf_stage _ _)
      (hasHomogeneousCoeff_polyOf_stage _ _)))
    (coeff_prod_mem _ _ fun _ _ ↦ coeff_fieldClass_mem _ (constantCoeff_localSeries_rootOf _)
      (monic_polyOf_stage _ _) (hasHomogeneousCoeff_polyOf_stage _ _)) j

variable {E w N}

/-- The product in the definition of the local class can be extended over any finite set of numbers
with positive imaginary part that contains the eigenvalues. -/
theorem localClass_eq {S : Finset Circle} (hS : E.upperValues w ⊆ S)
    (hS' : ∀ c ∈ S, 0 < (c : ℂ).im) : E.localClass w hw N =
      halfClass (localSeries (rootOf 1)) (E.eigenPoly w hw N 1) *
        halfClass (localSeries (rootOf (-1))) (E.eigenPoly w hw N (-1)) *
          ∏ c ∈ S, fieldClass (localSeries (rootOf c)) (E.eigenPoly w hw N c) := by
  classical
  refine congrArg _ (Finset.prod_subset hS fun c hc hc' ↦ ?_)
  rw [eigenPoly, polyOf_stage_of_rank_zero N (hasRank_part_zero _ fun i hi ↦ hc' ?_),
    fieldClass_one (constantCoeff_localSeries_rootOf c)]
  exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩, hS' c hc⟩

section Pullback

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [ConnectedSpace Y] (f : C(Y, X))
  (hf : ∀ (g : Circle) y, f (g • y) = g • f y)

theorem polyOf_stage_pullback : polyOf ℂ ((E.pullback f hf).stage N) =
    (polyOf ℂ (E.stage N)).map
      (evenMap (TopCat.ofHom (stageMap (ScalarSphere N) f hf))).toRingHom := by
  obtain ⟨r, hr⟩ := E.bundle.exists_hasRank
  rw [stage_pullback]
  exact polyOf_fiberMap ℂ (FiberMap.ofPullback _ _) ((hasRank_stage hr N).pullback _)
    (hasRank_stage hr N)

/-- **Naturality of the local class.** -/
theorem map_localClass_pullback (hw' : ∀ y : Y, w • y = y) :
    PowerSeries.map (evenMap (TopCat.ofHom (stageMap (ScalarSphere N) f hf))).toRingHom
      (E.localClass w hw N) = (E.pullback f hf).localClass w hw' N := by
  let φ := evenMap (K := ℂ) (TopCat.ofHom (stageMap (ScalarSphere N) f hf))
  have h (c : Circle) : (E.eigenPoly w hw N c).map φ.toRingHom =
      (E.pullback f hf).eigenPoly w hw' N c :=
    (polyOf_stage_pullback (E := E.part {m | w ^ m = c} (isSplit_eigen w hw c)) f hf).symm
  have h₁ (c : Circle) := (map_halfClass φ (constantCoeff_localSeries_rootOf c)
    (monic_polyOf_stage _ _)).trans (congrArg (halfClass (localSeries (rootOf c))) (h c))
  rw [localClass, map_mul, map_mul, map_prod, localClass]
  refine congrArg₂ _ (congrArg₂ _ (h₁ 1) (h₁ (-1))) (Finset.prod_congr rfl fun c _ ↦ ?_)
  exact (map_fieldClass φ (constantCoeff_localSeries_rootOf c)
    (monic_polyOf_stage _ _)).trans (congrArg (fieldClass (localSeries (rootOf c))) (h c))

end Pullback

/-! ### Trivial actions -/

omit [ConnectedSpace X] in
/-- The parts of a part. -/
theorem part_part {E : CircleBundle X n} {A B C : Set ℤ} (hB : E.IsSplit B)
    (hA : (E.part B hB).IsSplit A) (hC : E.IsSplit C)
    (h : ∀ i, E.weight i ∈ C ↔ E.weight i ∈ A ∧ E.weight i ∈ B) :
    (E.part B hB).part A hA = E.part C hC := by
  have h₁ := fiber_part_part hB hA hC h
  have h₂ (F G : CircleBundle X n) (h : F.bundle = G.bundle) (h' : F.weight = G.weight) :
      F = G := by
    cases F
    cases G
    cases h
    cases h'
    rfl
  exact h₂ _ _ h₁ rfl

section Trivial

variable (hX : ∀ (g : Circle) (x : X), g • x = x) (N)

/-- The Chern polynomial over the stage of the part of the weight `m`. -/
def weightPoly (E : CircleBundle X n) (m : ℤ) :
    Polynomial (EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) X))) :=
  polyOf ℂ ((E.weightPart hX m).stage N)

/-- The weights `0`, `1, …, M` and `-1, …, -M`. -/
def signedWeight {M : ℕ} : Option (Fin M ⊕ Fin M) → ℤ
  | none => 0
  | some (.inl i) => ((i : ℕ) + 1 : ℕ)
  | some (.inr i) => -((i : ℕ) + 1 : ℕ)

omit [ConnectedSpace X] in
theorem existsUnique_signedWeight {M : ℕ} {m : ℤ} (hm : |m| ≤ M) :
    ∃! j : Option (Fin M ⊕ Fin M), signedWeight j = m := by
  have h := abs_le.1 hm
  have hu (j j' : Option (Fin M ⊕ Fin M)) (h : signedWeight j = signedWeight j') : j = j' := by
    rcases j with _ | i | i <;> rcases j' with _ | i' | i' <;> simp only [signedWeight] at h <;>
      first
      | rfl
      | (exfalso; omega)
      | (obtain rfl : i = i' := Fin.ext (by omega); rfl)
  suffices h : ∃ j : Option (Fin M ⊕ Fin M), signedWeight j = m by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, hj, fun j' hj' ↦ hu _ _ (hj'.trans hj.symm)⟩
  rcases lt_trichotomy m 0 with h₀ | h₀ | h₀
  · exact ⟨some (.inr ⟨m.natAbs - 1, by omega⟩), by simp only [signedWeight]; omega⟩
  · exact ⟨none, h₀.symm⟩
  · exact ⟨some (.inl ⟨m.natAbs - 1, by omega⟩), by simp only [signedWeight]; omega⟩

/-- **The eigenbundles as sums of the parts of the weights**: the Chern polynomial of `E_λ` is the
product of those of the `E_m` with `wᵐ = λ`. -/
theorem eigenPoly_of_trivial {M : ℕ} (hM : ∀ i, |E.weight i| ≤ M) (c : Circle) :
    E.eigenPoly w hw N c = ∏ j : Option (Fin M ⊕ Fin M), open Classical in
      if w ^ signedWeight j = c then E.weightPoly N hX (signedWeight j) else 1 := by
  classical
  have hs (j : Option (Fin M ⊕ Fin M)) :=
    (E.part {m | w ^ m = c} (isSplit_eigen w hw c)).isSplit_of_trivial hX {signedWeight j}
  choose r hr using fun j ↦
    ((E.part {m | w ^ m = c} (isSplit_eigen w hw c)).part _ (hs j)).bundle.exists_hasRank
  rw [eigenPoly, polyOf_stage_eq_prod ℂ hs (fun i ↦ ?_) hr]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [weightPoly, part_part _ _ (isSplit_of_trivial hX {signedWeight j}) fun i ↦ ?_]
      refine ⟨fun hi ↦ ⟨hi, ?_⟩, fun hi ↦ hi.1⟩
      rw [mem_singleton_iff.1 hi]
      exact h
    · refine polyOf_stage_of_rank_zero N fun x ↦ ?_
      have h₁ : (((E.part {m | w ^ m = c} (isSplit_eigen w hw c)).part _
          (hs j)).bundle.fiber x) = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
        obtain ⟨h₂, h₃⟩ := mem_fiber_part.1 hv
        ext i
        by_cases hi : E.weight i = signedWeight j
        · exact coordProj_eq_self_iff.1 (mem_fiber_part.1 h₂).2 i fun h' ↦ h (hi ▸ h')
        · exact coordProj_eq_self_iff.1 h₃ i hi
      rw [h₁, finrank_bot]
  · obtain ⟨j, hj, hu⟩ := existsUnique_signedWeight (hM i)
    exact ⟨j, hj.symm, fun j' hj' ↦ hu j' (Eq.symm hj')⟩

end Trivial

end CircleBundle

namespace RealStructure

open CircleBundle

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MulAction Circle X] [ConnectedSpace X]
  {E : CircleBundle X n} (J : RealStructure E) (hX : ∀ (g : Circle) (x : X), g • x = x) (N : ℕ)

include J in
/-- The parts of the weights `m` and `-m` are conjugate. -/
theorem weightPoly_neg (m : ℤ) : E.weightPoly N hX (-m) = conjPoly (E.weightPoly N hX m) := by
  obtain ⟨r, hr⟩ := (E.weightPart hX m).bundle.exists_hasRank
  have h' : E.IsSplit (Neg.neg ⁻¹' {m}) := isSplit_of_trivial hX _
  have h₁ : E.weightPart hX (-m) = E.part _ h' := by
    have h₂ : ({-m} : Set ℤ) = Neg.neg ⁻¹' {m} := by
      ext l
      exact neg_eq_iff_eq_neg.symm
    unfold CircleBundle.weightPart
    congr 1
  rcases subsingleton_or_nontrivial
    (EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) X))) with h | h
  · exact Subsingleton.elim _ _
  have h₃ : (E.weightPoly N hX m).natDegree = r := by
    rw [weightPoly, polyOf_eq ℂ (hasRank_stage hr N)]
    exact ((hasRank_stage hr N).isMonicOfRank_chernPoly ℂ).natDegree_eq
  rw [conjPoly, h₃, weightPoly, h₁]
  exact J.polyOf_stage_neg _ h' ℂ hr N

include J in
/-- **The local class for a trivial action.** Let the circle act trivially on `X`, let `E` have a
conjugation, and let `M` be a bound for the absolute values of the weights. Let `r_m` be the rank of
the part `E_m`, and let `C_m` be its Chern polynomial over the stage. Then
`β = (-1)^s f_1(C_0)^{1/2} ∏_{m = 1}^M f_{ν(wᵐ)}(C_m)`, where `s` is the sum of the `r_m` for the
`m = 1, …, M` with `Im wᵐ < 0`. -/
theorem localClass_of_trivial (w : Circle) {M : ℕ} (hM : ∀ i, |E.weight i| ≤ M) {r : Fin M → ℕ}
    (hr : ∀ i : Fin M, (E.weightPart hX ((i : ℕ) + 1 : ℕ)).bundle.HasRank (r i)) :
    E.localClass w (hX w) N =
      (-1) ^ (∑ i : Fin M, if ((w ^ ((i : ℕ) + 1) : Circle) : ℂ).im < 0 then r i else 0) *
        halfClass (localSeries (1 : ℂˣ)) (E.weightPoly N hX 0) *
          ∏ i : Fin M, fieldClass (localSeries (rootOf (w ^ ((i : ℕ) + 1))))
            (E.weightPoly N hX ((i : ℕ) + 1 : ℕ)) := by
  classical
  let Q (m : ℤ) := E.weightPoly N hX m
  have hQ (m : ℤ) : (Q m).Monic := monic_polyOf_stage _ N
  have hQ' (m : ℤ) : Q (-m) = conjPoly (Q m) := J.weightPoly_neg hX N m
  let a (i : Fin M) : ℤ := ((i : ℕ) + 1 : ℕ)
  let l (i : Fin M) : Circle := w ^ ((i : ℕ) + 1)
  have hl (i : Fin M) : w ^ a i = l i := zpow_natCast w _
  have hl' (i : Fin M) : w ^ (-a i) = (l i)⁻¹ := by rw [zpow_neg, hl]
  let G (c : Circle) (m : ℤ) := if w ^ m = c then Q m else 1
  have hG (c : Circle) (m : ℤ) : (G c m).Monic := by
    change (if w ^ m = c then Q m else 1).Monic
    split_ifs
    · exact hQ m
    · exact Polynomial.monic_one
  have he (c : Circle) : E.eigenPoly w (hX w) N c = G c 0 * ∏ i, (G c (a i) * G c (-a i)) := by
    rw [eigenPoly_of_trivial (hw := hX w) N hX hM, Fintype.prod_option, Fintype.prod_sum_type,
      ← Finset.prod_mul_distrib]
    rfl
  have him (i : Fin M) : 0 < (((l i)⁻¹ : Circle) : ℂ).im ↔ ((l i : Circle) : ℂ).im < 0 := by
    rw [Circle.coe_inv_eq_conj, Complex.conj_im, neg_pos]
  let S : Finset Circle := (Finset.univ.image fun j : Option (Fin M ⊕ Fin M) ↦
    w ^ signedWeight j).filter fun c ↦ 0 < (c : ℂ).im
  have hS₁ (m : ℤ) (hm : ∃ j : Option (Fin M ⊕ Fin M), signedWeight j = m) :
      w ^ m ∈ S ↔ 0 < ((w ^ m : Circle) : ℂ).im := by
    refine Finset.mem_filter.trans (and_iff_right ?_)
    obtain ⟨j, rfl⟩ := hm
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [localClass_eq (hX w) (S := S) (fun c hc ↦ ?_) fun c hc ↦ (Finset.mem_filter.1 hc).2]
  swap
  · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h₁
    exact (hS₁ _ (existsUnique_signedWeight (hM i)).exists).2 h₂
  have hev (c : Circle) (hc : c⁻¹ = c) (i : Fin M) : G c (a i) * G c (-a i) =
      if l i = c then Q (a i) * conjPoly (Q (a i)) else 1 := by
    change (if w ^ a i = c then Q (a i) else 1) * (if w ^ (-a i) = c then Q (-a i) else 1) = _
    rw [hl, hl', hQ']
    by_cases h : l i = c
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by rw [h, hc])]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h' ↦ h (by rw [← hc, ← h', inv_inv]),
        one_mul]
  have hev₁ (c : Circle) (hc : c⁻¹ = c) (i : Fin M) : (G c (a i) * G c (-a i)).Monic ∧
      Even (G c (a i) * G c (-a i)).natDegree := by
    refine ⟨(hG _ _).mul (hG _ _), ?_⟩
    rw [hev c hc]
    split_ifs
    · rcases subsingleton_or_nontrivial
        (EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) X))) with h | h
      · rw [Subsingleton.elim (Q (a i) * conjPoly (Q (a i))) 0, Polynomial.natDegree_zero]
        exact Even.zero
      · rw [(hQ _).natDegree_mul (monic_conjPoly (hQ _)), natDegree_conjPoly (hQ _)]
        exact ⟨_, rfl⟩
    · rw [Polynomial.natDegree_one]
      exact Even.zero
  have hhalf (c : Circle) (hc : c⁻¹ = c)
      (hr : PowerSeries.rescale (-1) (localSeries (rootOf c)) = localSeries (rootOf c)) :
      halfClass (localSeries (rootOf c)) (∏ i, (G c (a i) * G c (-a i))) =
        ∏ i, if l i = c then fieldClass (localSeries (rootOf c)) (Q (a i)) else 1 := by
    rw [halfClass_prod (constantCoeff_localSeries_rootOf c) _ (fun i ↦ (hev₁ c hc i).1)
      fun i ↦ (hev₁ c hc i).2]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hev c hc]
    split_ifs
    · exact halfClass_mul_conjPoly (constantCoeff_localSeries_rootOf c) hr (hQ _)
    · exact halfClass_one (constantCoeff_localSeries_rootOf c)
  have hmon (c : Circle) (s : Finset (Fin M)) : (∏ i ∈ s, (G c (a i) * G c (-a i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (hG _ _).mul (hG _ _)
  have h₁ : halfClass (localSeries (rootOf 1)) (E.eigenPoly w (hX w) N 1) =
      halfClass (localSeries (1 : ℂˣ)) (Q 0) *
        ∏ i, if l i = 1 then fieldClass (localSeries (rootOf 1)) (Q (a i)) else 1 := by
    rw [he, ← hhalf 1 inv_one (by rw [rootOf_one, rescale_localSeries_one]), mul_comm,
      halfClass_mul (constantCoeff_localSeries_rootOf 1) (hmon 1 _) (hG 1 0)
        (.inr (by rw [rootOf_one, constantCoeff_localSeries_one])), mul_comm, rootOf_one]
    refine congrArg (fun P ↦ halfClass (localSeries (1 : ℂˣ)) P * _) ?_
    exact ite_eq_left (zpow_zero w)
  have hone := circle_one_ne_neg_one
  have h₂ : halfClass (localSeries (rootOf (-1))) (E.eigenPoly w (hX w) N (-1)) =
      ∏ i, if l i = -1 then fieldClass (localSeries (rootOf (-1))) (Q (a i)) else 1 := by
    rw [he, ← hhalf (-1) (by rw [inv_neg, inv_one]) (rescale_localSeries_of_sq rootOf_neg_one_sq)]
    refine congrArg _ ((congrArg (· * _) ?_).trans (one_mul _))
    exact ite_eq_right ((zpow_zero w).trans_ne hone)
  have hprod (m : ℤ) (hm : ∃ j : Option (Fin M ⊕ Fin M), signedWeight j = m) :
      ∏ c ∈ S, fieldClass (localSeries (rootOf c)) (G c m) =
        if 0 < ((w ^ m : Circle) : ℂ).im then
          fieldClass (localSeries (rootOf (w ^ m))) (Q m) else 1 := by
    have h (c : Circle) : fieldClass (localSeries (rootOf c)) (G c m) =
        if w ^ m = c then fieldClass (localSeries (rootOf c)) (Q m) else 1 := by
      change fieldClass _ (if w ^ m = c then Q m else 1) = _
      split_ifs
      · rfl
      · exact fieldClass_one (constantCoeff_localSeries_rootOf c)
    rw [Finset.prod_congr rfl fun c _ ↦ h c, Finset.prod_ite_eq]
    exact if_congr (hS₁ m hm) rfl rfl
  have h₃ : ∏ c ∈ S, fieldClass (localSeries (rootOf c)) (E.eigenPoly w (hX w) N c) =
      ∏ i, ((if 0 < ((l i : Circle) : ℂ).im then
          fieldClass (localSeries (rootOf (l i))) (Q (a i)) else 1) *
        if 0 < (((l i)⁻¹ : Circle) : ℂ).im then
          fieldClass (localSeries (rootOf (l i)⁻¹)) (conjPoly (Q (a i))) else 1) := by
    have h (c : Circle) : fieldClass (localSeries (rootOf c)) (E.eigenPoly w (hX w) N c) =
        fieldClass (localSeries (rootOf c)) (G c 0) *
          ∏ i, (fieldClass (localSeries (rootOf c)) (G c (a i)) *
            fieldClass (localSeries (rootOf c)) (G c (-a i))) := by
      have hc := constantCoeff_localSeries_rootOf c
      rw [he, fieldClass_mul hc (hG c 0) (hmon c _), fieldClass_prod hc _ fun i ↦
        (hG c (a i)).mul (hG c (-a i))]
      exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ fieldClass_mul hc (hG _ _) (hG _ _))
    rw [Finset.prod_congr rfl fun c _ ↦ h c, Finset.prod_mul_distrib, hprod 0 ⟨none, rfl⟩,
      ite_eq_right (by rw [zpow_zero, Circle.coe_one, Complex.one_im]; exact lt_irrefl 0), one_mul,
      Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_mul_distrib, hprod (a i) ⟨some (.inl i), rfl⟩,
      hprod (-a i) ⟨some (.inr i), rfl⟩, hl, hl', hQ']
  have hsign : ((-1) ^ (∑ i : Fin M, if ((l i : Circle) : ℂ).im < 0 then r i else 0) :
      (EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) X)))⟦X⟧) =
        ∏ i, if ((l i : Circle) : ℂ).im < 0 then (-1) ^ r i else 1 := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · rfl
    · exact pow_zero _
  rw [h₁, h₂, h₃]
  refine Eq.trans ?_ (congrArg (fun q ↦ q * halfClass (localSeries (1 : ℂˣ)) (Q 0) *
    ∏ i, fieldClass (localSeries (rootOf (l i))) (Q (a i))) hsign.symm)
  rw [mul_right_comm _ (halfClass _ _), ← Finset.prod_mul_distrib, mul_comm _ (halfClass _ _),
    mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  rcases lt_trichotomy ((l i : Circle) : ℂ).im 0 with h | h | h
  · have hn₁ : l i ≠ 1 := fun h' ↦ by
      rw [h', Circle.coe_one, Complex.one_im] at h
      exact lt_irrefl _ h
    have hn₂ : l i ≠ -1 := fun h' ↦ by
      rw [h', Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, neg_zero] at h
      exact lt_irrefl _ h
    have hdeg : ((-1) ^ (Q (a i)).natDegree :
        EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) X))) = (-1) ^ r i := by
      rcases subsingleton_or_nontrivial
        (EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) X))) with h | h
      · exact Subsingleton.elim _ _
      · congr 1
        change (polyOf ℂ _).natDegree = _
        rw [polyOf_eq ℂ (hasRank_stage (hr i) N)]
        exact ((hasRank_stage (hr i) N).isMonicOfRank_chernPoly ℂ).natDegree_eq
    rw [ite_eq_right hn₁, ite_eq_right hn₂, ite_eq_right h.not_gt,
      ite_eq_left ((him i).2 h), ite_eq_left h, one_mul, one_mul, one_mul,
      rootOf_inv hn₂, fieldClass_localSeries_conjPoly ?_ (hQ _), inv_inv,
      hdeg, map_pow, map_neg, map_one]
    rw [← rootOf_inv hn₂]
    exact rootOf_sq_ne_one (inv_ne_one.2 hn₁)
  · rw [ite_eq_right h.not_gt, ite_eq_right ((him i).not.2 h.not_lt), ite_eq_right h.not_lt]
    simp only [one_mul, mul_one]
    rcases eq_one_or_neg_one_of_im h with h' | h'
    · rw [h', ite_eq_left rfl, ite_eq_right hone, mul_one]
    · rw [h', ite_eq_left rfl, ite_eq_right hone.symm, one_mul]
  · have hn₁ : l i ≠ 1 := fun h' ↦ by
      rw [h', Circle.coe_one, Complex.one_im] at h
      exact lt_irrefl _ h
    have hn₂ : l i ≠ -1 := fun h' ↦ by
      rw [h', Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, neg_zero] at h
      exact lt_irrefl _ h
    rw [ite_eq_right hn₁, ite_eq_right hn₂, ite_eq_left h,
      ite_eq_right ((him i).not.2 h.not_gt), ite_eq_right h.not_gt, one_mul, one_mul, one_mul,
      mul_one]

end RealStructure

end TopComb.StageTangent
