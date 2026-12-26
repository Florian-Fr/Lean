module

public import TopComb.FramedManifolds.Signature
public import TopComb.InvolutionInfiniteOrder.ConnectingMaps
public import TopComb.TransformationGroups.InvolutionOrder.OddSums
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The index of the form of an end

Let `T` be an involution of a space `S` and `U ⊆ S` an open set with `U ∪ T⁻¹(U) = S`. A linear
functional `ev` on `H^{2m+1}(S; ℝ)` defines the form `(x, y) ↦ ev(δ(x ∪ T^* y))` on `Hᵐ(U; ℝ)`,
where the product is taken on `U ∩ T⁻¹(U)` and `δ` is the connecting homomorphism of the covering
(`TopComb.InvolutionInfiniteOrder.endForm`).

If `S` is a closed manifold and `T` has a positive pairing (`TopComb.IsPositivePairing`) for closed
sets `A ⊆ U` and `B`, then the index of this form is not zero
(`TopComb.InvolutionInfiniteOrder.quadIndex_endForm_ne_zero_of_injective`): on the classes that
come from `Ȟᵐ(U; ℚ)` the form is a constant times a positive semidefinite rational form.
-/

noncomputable section

open Module Set Topology
open TopComb.TopObstruction TopComb.FramedManifolds TopComb.Cech

namespace TopComb.InvolutionInfiniteOrder

/-! ### Real forms with rational values -/

section Algebra

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- **Semidefinite forms**: a nonzero form with nonnegative values on a real vector space of finite
dimension has positive index. -/
theorem quadIndex_pos_of_nonneg [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ W)
    (h : ∀ w, 0 ≤ Q w) {w₀ : W} (h₀ : Q w₀ ≠ 0) : 0 < quadIndex Q := by
  classical
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hw (i) : 0 ≤ w i := by
    have h1 := h (e.symm (Pi.single i 1))
    rw [e.symm.map_app, QuadraticMap.weightedSumSquares_apply,
      Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at h1
    simpa using h1
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h1
    refine h₀ ?_
    rw [← e.map_app, QuadraticMap.weightedSumSquares_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [h1 i, zero_smul]
  rw [quadIndex_eq_of_equivalent ⟨e⟩, quadIndex_weightedSumSquares]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rcases (hw j).eq_or_lt with h1 | h1
    · simp [← h1]
    · simp [h1]
  · simp [(hw i).lt_of_ne hi.symm]

/-- **Density of rational vectors**: a bilinear form whose quadratic form is nonnegative on the
rational combinations of finitely many generators is positive semidefinite. -/
theorem nonneg_of_span {ι : Type*} [Finite ι] (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v : ι → W)
    (hv : Submodule.span ℝ (range v) = ⊤)
    (h : ∀ q : ι → ℚ, ∀ x, x = ∑ᶠ i, (q i : ℝ) • v i → 0 ≤ b x x) (x : W) : 0 ≤ b x x := by
  classical
  have := Fintype.ofFinite ι
  let F : (ι → ℝ) → ℝ := fun t => b (∑ i, t i • v i) (∑ i, t i • v i)
  have hF : Continuous F := by
    have e : F = fun t => ∑ i, t i * ∑ j, t j * b (v j) (v i) := by
      funext t
      simp only [F, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [e]
    fun_prop
  have hd : DenseRange fun (q : ι → ℚ) i => (q i : ℝ) := .piMap fun _ => Rat.denseRange_cast
  have h1 (t) : 0 ≤ F t := by
    refine hd.induction_on t (isClosed_le continuous_const hF) fun q => ?_
    exact h q _ (finsum_eq_sum_of_fintype _).symm
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hv ▸ Submodule.mem_top : x ∈ Submodule.span ℝ (range v))
  exact h1 t

/-- **Forms with semidefinite rational values**: let `ψ : V → W` be an additive map from a rational
vector space of finite dimension whose image spans the real vector space `W`, and let `b` be a
bilinear form on `W` such that `b(ψ x, ψ x)` is a constant times a nonnegative number and is not
zero for some `x`. Then the index of `b` is not zero. -/
theorem quadIndex_ne_zero_of_rational {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (ψ : V →+ W) (hψ : Submodule.span ℝ (range ψ) = ⊤)
    (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) {c : ℝ} {a : V → ℝ} (ha : ∀ x, 0 ≤ a x)
    (h : ∀ x, b (ψ x) (ψ x) = c * a x) {x₀ : V} (h₀ : b (ψ x₀) (ψ x₀) ≠ 0) :
    FiniteDimensional ℝ W ∧ quadIndex (LinearMap.BilinMap.toQuadraticMap b) ≠ 0 := by
  let z := finBasis ℚ V
  have hψs (q : ℚ) (x : V) : ψ (q • x) = (q : ℝ) • ψ x := map_ratCast_smul ψ ℚ ℝ q x
  have hsum (x : V) : ψ x = ∑ i, (z.repr x i : ℝ) • ψ (z i) := by
    conv_lhs => rw [← z.sum_repr x, map_sum]
    simp only [hψs]
  have hv : Submodule.span ℝ (range fun i => ψ (z i)) = ⊤ := by
    refine top_unique (hψ ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨x, rfl⟩
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : FiniteDimensional ℝ W := ⟨hv ▸ Submodule.fg_span (finite_range _)⟩
  have key (b' : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) {c' : ℝ} (hc : 0 ≤ c')
      (h' : ∀ x, b' (ψ x) (ψ x) = c' * a x) (h₀' : b' (ψ x₀) (ψ x₀) ≠ 0) :
      0 < quadIndex (LinearMap.BilinMap.toQuadraticMap b') := by
    refine quadIndex_pos_of_nonneg _ (nonneg_of_span b' _ hv fun q x hx => ?_) h₀'
    have : x = ψ (∑ i, q i • z i) := by
      rw [hx, finsum_eq_sum_of_fintype, map_sum]
      exact Finset.sum_congr rfl fun i _ => (hψs _ _).symm
    rw [this, h']
    exact mul_nonneg hc (ha _)
  refine ⟨hfin, ?_⟩
  rcases le_total 0 c with hc | hc
  · exact (key b hc h h₀).ne'
  · have h1 := key (-b) (neg_nonneg.2 hc) (fun x => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, h, neg_mul]) (by
      rw [LinearMap.neg_apply, LinearMap.neg_apply]
      exact neg_ne_zero.2 h₀)
    have h2 : LinearMap.BilinMap.toQuadraticMap (-b) = -LinearMap.BilinMap.toQuadraticMap b := rfl
    rw [h2, quadIndex_neg] at h1
    exact (neg_pos.1 h1).ne

end Algebra

/-! ### The form -/

section Form

variable {S : Type} [TopologicalSpace S]

/-- **The form of an end**: for a map `T : S → S`, an open set `U` with `U ∪ T⁻¹(U) = S` and a
linear functional `ev` on `H^{q+1}(S; ℝ)`, `q = 2m`, the form `(x, y) ↦ ev(δ(x ∪ T^* y))` on
`Hᵐ(U; ℝ)`, with the product on `U ∩ T⁻¹(U)` and the connecting homomorphism `δ` of the covering
`{U, T⁻¹(U)}`. -/
def endForm (T : C(S, S)) {U : Set S} (hU : IsOpen U) (hUT : U ∪ T ⁻¹' U = univ) {m q : ℕ}
    (hq : m + m = q) (ev : AbsH ℝ S (q + 1) →ₗ[ℝ] ℝ) : AbsH ℝ U m →ₗ[ℝ] AbsH ℝ U m →ₗ[ℝ] ℝ :=
  ((cohomologyCup (X := TopCat.of ↥(U ∩ T ⁻¹' U)) hq).compl₁₂
    (absRestrict ℝ m inter_subset_left)
    (absPull (mapsToMap (A := U ∩ T ⁻¹' U) (B := U) T fun _ h => h.2) m)).compr₂
    (ev ∘ₗ openConnecting ℝ hU (hU.preimage T.continuous) hUT q)

theorem endForm_apply (T : C(S, S)) {U : Set S} (hU : IsOpen U) (hUT : U ∪ T ⁻¹' U = univ)
    {m q : ℕ} (hq : m + m = q) (ev : AbsH ℝ S (q + 1) →ₗ[ℝ] ℝ) (x y : AbsH ℝ U m) :
    endForm T hU hUT hq ev x y = ev (openConnecting ℝ hU (hU.preimage T.continuous) hUT q
      (cohomologyCup (X := TopCat.of ↥(U ∩ T ⁻¹' U)) hq (absRestrict ℝ m inter_subset_left x)
        (absPull (mapsToMap (A := U ∩ T ⁻¹' U) (B := U) T fun _ h => h.2) m y))) := rfl

section Restrictions

variable {A B U : Set S} {T : C(S, S)} {m n : ℕ}

/-- The product of Čech classes with rational coefficients. -/
def fieldCup {X : Type} [TopologicalSpace X] (n : ℕ) (h : m + m = n) (x y : FieldCohomology ℚ m X) :
    FieldCohomology ℚ n X :=
  cup (G := PUnit.{1}) (M₁ := ModuleCat.of ℚ ℚ) (M₂ := ModuleCat.of ℚ ℚ) (M₃ := ModuleCat.of ℚ ℚ)
    (LinearMap.mul ℚ ℚ) (empty_subset (∅ ∪ ∅)) h x y

theorem fieldRestrict_cup {P Q : Set S} (hPQ : P ⊆ Q) (h : m + m = n)
    (x y : FieldCohomology ℚ m Q) : fieldRestrict ℚ n hPQ (fieldCup n h x y) =
      fieldCup n h (fieldRestrict ℚ m hPQ x) (fieldRestrict ℚ m hPQ y) :=
  Cech.cohomologyMap_cup (G := PUnit.{1}) (continuous_inclusion hPQ)
    (fun _ _ => rfl) (M₁ := ModuleCat.of ℚ ℚ) (M₂ := ModuleCat.of ℚ ℚ) (M₃ := ModuleCat.of ℚ ℚ)
    (LinearMap.mul ℚ ℚ) (empty_subset (∅ ∪ ∅)) (empty_subset (∅ ∪ ∅)) (empty_subset _)
    (empty_subset _) (empty_subset _) h x y

theorem restrict_restrict_left {V : Set S} (hAU : A ⊆ U) (hBV : B ⊆ V)
    (x : FieldCohomology ℚ m U) :
    fieldRestrict ℚ m (inter_subset_inter hAU hBV) (fieldRestrict ℚ m inter_subset_left x) =
      fieldRestrict ℚ m inter_subset_left (fieldRestrict ℚ m hAU x) :=
  (pullClass_pullClass (h := ⟨fun x => ⟨x.1, hAU x.2.1⟩, by fun_prop⟩)
    (fun _ => rfl) x).trans (pullClass_pullClass (fun _ => rfl) x).symm

theorem restrict_pullClass_right (hBA : MapsTo T B A) (hAU : A ⊆ U)
    (x : FieldCohomology ℚ m U) :
    fieldRestrict ℚ m (inter_subset_inter hAU (show B ⊆ T ⁻¹' U from fun _ h => hAU (hBA h)))
        (pullClass ℚ m (mapsToMap (A := U ∩ T ⁻¹' U) (B := U) T fun _ h => h.2) x) =
      fieldRestrict ℚ m inter_subset_right
        (pullClass ℚ m (mapsToMap T hBA) (fieldRestrict ℚ m hAU x)) := by
  let g : C(↥(A ∩ B), U) := ⟨fun x => ⟨T x.1, hAU (hBA x.2.2)⟩, by fun_prop⟩
  let g' : C(B, U) := ⟨fun x => ⟨T x.1, hAU (hBA x.2)⟩, by fun_prop⟩
  refine (pullClass_pullClass (h := g) (fun _ => rfl) x).trans ?_
  exact ((congrArg (fieldRestrict ℚ m inter_subset_right) (pullClass_pullClass
    (h := g') (fun _ => rfl) x)).trans (pullClass_pullClass (fun _ => rfl) x)).symm

end Restrictions

variable [T2Space S] [CompactSpace S]

/-- **The index of the form of an end**: suppose that `T` has a positive pairing on
`Ȟᵐ(A; ℚ)`, `m ≥ 1`, and let `U` be an open set with `A ⊆ U` such that `Ȟᵐ(U; ℚ)` has finite
dimension and `Ȟᵐ(U; ℚ) → Ȟᵐ(A; ℚ)` is onto. If Čech and singular cohomology agree on open sets,
then `Hᵐ(U; ℝ)` has finite dimension and the index of the form of `U` is not zero, for all injective
functionals. -/
theorem quadIndex_endForm_ne_zero_of_injective {m : ℕ} (hm : m ≠ 0) {T : C(S, S)} {A B : Set S}
    {ev : FieldCohomology ℚ (m + m + 1) S →ₗ[ℚ] ℚ} (D : IsPositivePairing m T A B ev)
    (hev : Function.Injective ev) {U : Set S} (hU : IsOpen U) (hAU : A ⊆ U)
    (hUT : U ∪ T ⁻¹' U = univ)
    (hC : ∀ W : Set S, IsOpen W → ∀ q, Function.Bijective (toSingular ℚ W q))
    [FiniteDimensional ℚ (FieldCohomology ℚ m U)]
    (hres : Function.Surjective (fieldRestrict ℚ m hAU))
    {ev' : AbsH ℝ S (m + m + 1) →ₗ[ℝ] ℝ} (hev' : Function.Injective ev') :
    FiniteDimensional ℝ (AbsH ℝ U m) ∧
      quadIndex (LinearMap.BilinMap.toQuadraticMap (endForm T hU hUT rfl ev')) ≠ 0 := by
  obtain ⟨hA, hB, hAB, hBA, hnt, hpos⟩ := D
  have hV := hU.preimage T.continuous
  have hBV : B ⊆ T ⁻¹' U := fun x hx => hAU (hBA hx)
  obtain ⟨c, hc, hcz⟩ := exists_openConnecting_compare (L := ℝ) hA hB hAB hU hV hUT hAU hBV
    (hC _ hU _).2 (hC _ hV _).2 (hC _ (hU.inter hV) _).1 hev hev'
  let a (x : FieldCohomology ℚ m U) : ℚ := ev (closedPairing ℚ m hA hB hAB (fieldRestrict ℚ m hAU x)
    (pullClass ℚ m (mapsToMap T hBA) (fieldRestrict ℚ m hAU x)))
  have ha (x) : 0 ≤ a x := by
    by_cases h0 : fieldRestrict ℚ m hAU x = 0
    · simp [a, h0]
    · exact (hpos _ h0).le
  have h (x : FieldCohomology ℚ m U) : endForm T hU hUT rfl ev' (compare ℚ ℝ U m x)
      (compare ℚ ℝ U m x) = c * (a x : ℝ) := by
    rw [endForm_apply, ← compare_fieldRestrict, ← compare_pullClass, ← compare_cup ℝ hm hm rfl, hcz]
    refine congrArg (fun w => c * algebraMap ℚ ℝ (ev w)) ?_
    rw [closedPairing_apply]
    refine congrArg (closedConnecting ℚ hA hB hAB (m + m)) ?_
    refine (fieldRestrict_cup _ rfl _ _).trans (congrArg₂ (fieldCup (m + m) rfl) ?_ ?_)
    · exact restrict_restrict_left hAU hBV x
    · exact restrict_pullClass_right hBA hAU x
  have hspan : Submodule.span ℝ (range (compare ℚ ℝ U m)) = ⊤ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have : FiniteDimensional ℚ (AbsH ℚ U (k + 1)) :=
      Module.Finite.equiv (LinearEquiv.ofBijective (toSingular ℚ U (k + 1)) (hC U hU _))
    refine top_unique ((span_range_coeffMap (K := ℚ) (L := ℝ) (X := U) (n := k)).ge.trans
      (Submodule.span_mono ?_))
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (hC U hU _).2 x
    exact ⟨y, rfl⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : FieldCohomology ℚ m A)
  obtain ⟨x, rfl⟩ := hres y
  exact quadIndex_ne_zero_of_rational (compare ℚ ℝ U m) hspan _ (a := fun x => (a x : ℝ))
    (fun x => by exact_mod_cast ha x) h (x₀ := x) (by
      rw [h]
      exact mul_ne_zero hc (by exact_mod_cast (hpos _ hy).ne'))

end Form

end TopComb.InvolutionInfiniteOrder
