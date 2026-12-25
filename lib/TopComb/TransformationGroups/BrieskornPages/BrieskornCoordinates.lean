module

public import TopComb.TransformationGroups.BrieskornPages.BrieskornCone
public import TopComb.TransformationGroups.BrieskornPages.NormRelation
public import TopComb.TransformationGroups.BrieskornPages.CyclotomicAction
public import TopComb.Cech.UnitSpheres

/-!
# The roots of unity on the cohomology of `P(∑ uⱼ^{aⱼ})`

Let `P = {u ≠ 0 | ∑ uⱼ^{aⱼ} ∈ [0, ∞)} ⊆ ℂ^κ`. A family `c = (cⱼ)` with `cⱼ^{aⱼ} = 1` acts on `P`
by `u ↦ (cⱼ uⱼ)` (`TopComb.WeightedCone.diagMap`), hence on `Ȟⁿ(P; M)`
(`TopComb.WeightedCone.diagEnd`).

* `TopComb.WeightedCone.sum_diagEnd_pow_eq_zero`: `1 + s + ⋯ + s^{a_i - 1} = 0` in positive degrees
  for the operator `s` of a primitive `a_i`-th root of unity on the `i`-th coordinate;
* `TopComb.WeightedCone.irreducible_three_five`: for the exponents `(3, 5, 2, …, 2)` the space
  `Ȟᵐ⁺¹(P; ℚ)` has dimension `8`, and the operator `h` of `(ω₃², ω₅², 1, …, 1)` satisfies
  `h¹⁵ = 1` and has no invariant subspaces except `0` and the whole space;
* `TopComb.WeightedCone.irreducible_three`: the same for `(3, 2, …, 2)`, the dimension `2` and
  `(ω₃², 1, …, 1)`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace CategoryTheory Module

namespace TopComb

/-- The absolute cohomology in positive degrees of a space with concentrated cohomology. -/
theorem IsConcentrated.finite_and_finrank {K : Type} [Field K] {X : Type} [TopologicalSpace X]
    [T2Space X] {m d : ℕ} (h : IsConcentrated K X m d) (j : ℕ) :
    Module.Finite K (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} K) (j + 1)) ∧
      finrank K (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} K) (j + 1)) =
        if j + 1 = m then d else 0 := by
  obtain ⟨x₀, hx⟩ := h
  let e := LinearEquiv.ofBijective _
    (Cech.bijective_restrictMap_singleton (Smith.fieldCoeff.{0, 0} K) x₀ j)
  have := (hx (j + 1)).1
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans (hx (j + 1)).2⟩

namespace WeightedCone

variable {κ : Type} [Fintype κ] {a : κ → ℕ} {ha : ∀ i, 1 ≤ a i}

theorem diag_mem_posSet {c : κ → ℂ} (hc : ∀ i, c i ^ a i = 1) {u : EuclideanSpace ℂ κ}
    (hu : u ∈ (brieskorn a ha).posSet) :
    (WithLp.toLp 2 fun i => c i * u i : EuclideanSpace ℂ κ) ∈ (brieskorn a ha).posSet := by
  have hc0 : ∀ i, c i ≠ 0 := fun i h => by
    have := hc i
    rw [h, zero_pow (by have := ha i; omega)] at this
    exact zero_ne_one this
  have hf : (brieskorn a ha).f (WithLp.toLp 2 fun i => c i * u i : EuclideanSpace ℂ κ) =
      (brieskorn a ha).f u := by
    rw [brieskorn_f, brieskorn_f]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (c i * u i) ^ a i = _
    rw [mul_pow, hc, one_mul]
  refine ⟨fun h => hu.1 ?_, by rw [hf]; exact hu.2⟩
  ext i
  exact (mul_eq_zero.1 (congrArg (fun v : EuclideanSpace ℂ κ => v i) h)).resolve_left (hc0 i)

/-- **The map `u ↦ (cⱼ uⱼ)`** of `P`, `cⱼ^{aⱼ} = 1`. -/
def diagMap (c : κ → ℂ) (hc : ∀ i, c i ^ a i = 1) :
    C(↥(brieskorn a ha).posSet, ↥(brieskorn a ha).posSet) where
  toFun u := ⟨WithLp.toLp 2 fun i => c i * u.1 i, diag_mem_posSet hc u.2⟩
  continuous_toFun := by fun_prop

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **The operator `u ↦ (cⱼ uⱼ)` induces on `Ȟⁿ(P; M)`.** -/
def diagEnd (c : κ → ℂ) (hc : ∀ i, c i ^ a i = 1) :
    End R (Cech.cohomology PUnit.{1} ↥(brieskorn a ha).posSet ∅ M n) :=
  (Cech.cohomologyMap .rel M n (diagMap (ha := ha) c hc).continuous (fun _ _ => rfl)
    (empty_subset _)).hom

theorem diagEnd_mul {c d : κ → ℂ} (hc : ∀ i, c i ^ a i = 1) (hd : ∀ i, d i ^ a i = 1) {e : κ → ℂ}
    (he : ∀ i, e i ^ a i = 1) (h : ∀ i, d i * c i = e i) :
    diagEnd (ha := ha) M n c hc * diagEnd M n d hd = diagEnd M n e he :=
  LinearMap.ext fun x => Cech.cohomologyMap_apply_comp (B := ∅) (B₁ := ∅) (B' := ∅)
    (diagMap (ha := ha) c hc).continuous (diagMap (ha := ha) d hd).continuous
    (diagMap (ha := ha) e he).continuous (fun u => Subtype.ext (PiLp.ext fun i => by
      change d i * (c i * u.1 i) = e i * u.1 i
      rw [← mul_assoc, h])) (empty_subset _) (empty_subset _) (empty_subset _) x

theorem diagEnd_commute {c d : κ → ℂ} (hc : ∀ i, c i ^ a i = 1) (hd : ∀ i, d i ^ a i = 1) :
    Commute (diagEnd (ha := ha) M n c hc) (diagEnd M n d hd) :=
  (diagEnd_mul M n hc hd (e := fun i => d i * c i) (fun i => by rw [mul_pow, hc, hd, one_mul])
    fun _ => rfl).trans (diagEnd_mul M n hd hc _ fun _ => mul_comm _ _).symm

section Coordinate

variable [DecidableEq κ] (i₀ : κ)

/-- The family with the entry `ω` at `i₀` and `1` elsewhere. -/
def single (ω : ℂ) : κ → ℂ := fun i => if i = i₀ then ω else 1

omit [Fintype κ] in
theorem single_pow {ω : ℂ} (hω : ω ^ a i₀ = 1) (i : κ) : single i₀ ω i ^ a i = 1 := by
  unfold single
  split_ifs with h
  · rw [h, hω]
  · exact one_pow _

/-- **The norm relation for a coordinate**: `1 + s + ⋯ + s^{a_i - 1} = 0` in positive degrees, for
the operator `s` of a primitive `a_i`-th root of unity on the `i`-th coordinate. -/
theorem sum_diagEnd_pow_eq_zero {N : ℕ} (hN : a i₀ = N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (j : ℕ) : ∑ i ∈ Finset.range N, diagEnd (ha := ha) M (j + 1) (single i₀ ζ)
      (single_pow i₀ (hN ▸ hζ.pow_eq_one)) ^ i = 0 := by
  subst hN
  let e := splitPosSet a ha i₀ (ha i₀) rfl
  let L := (Cech.cohomologyIsoOfHomeomorph .rel M (j + 1) e (A := ∅) (B := ∅) rfl).toLinearEquiv
  set s := diagEnd (ha := ha) M (j + 1) (single i₀ ζ) (single_pow i₀ hζ.pow_eq_one)
  let C := brieskorn (fun j : {j // j ≠ i₀} => a j.1) fun j => ha j.1
  set r := rootEnd (C := C) (ha := ha i₀) M (j + 1) ζ hζ.pow_eq_one
  have hc : ∀ x, s (L x) = L (r x) := fun x =>
    Cech.cohomologyMap_apply_eq_apply (B := ∅) (B₁ := ∅) (B₂ := ∅) (B' := ∅)
      (diagMap (ha := ha) (single i₀ ζ) (single_pow i₀ hζ.pow_eq_one)).continuous e.continuous
      e.continuous (rootMap (C := C) (ha := ha i₀) ζ hζ.pow_eq_one).continuous
      (fun u => Subtype.ext (Prod.ext (PiLp.ext fun j => by
          change single i₀ ζ j.1 * u.1 j.1 = u.1 j.1
          rw [single, ite_eq_right j.2, one_mul]) (by
          change single i₀ ζ i₀ * u.1 i₀ = ζ * u.1 i₀
          rw [single, ite_eq_left rfl])))
      (empty_subset _) (empty_subset _) (empty_subset _) (empty_subset _) x
  have hp : ∀ i x, (s ^ i) (L x) = L ((r ^ i) x) := fun i => by
    induction i with
    | zero => exact fun x => rfl
    | succ i ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hc]
  have h0 : ∑ i ∈ Finset.range (a i₀), r ^ i = 0 := sum_rootMap_pow_eq_zero M j hζ
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := L.surjective y
  rw [LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => hp i x, ← map_sum,
    ← LinearMap.sum_apply, h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end Coordinate

/-! ### The two families of exponents -/

/-- `s² t²` for the operators of two coordinates. -/
theorem diagEnd_eq_sq_mul_sq [DecidableEq κ] {u v : κ} (huv : u ≠ v) {ω η : ℂ}
    (hω : ω ^ a u = 1) (hη : η ^ a v = 1) {c : κ → ℂ} (hc : ∀ i, c i ^ a i = 1)
    (hu : c u = ω ^ 2) (hv : c v = η ^ 2) (h1 : ∀ i, i ≠ u → i ≠ v → c i = 1) :
    diagEnd (ha := ha) M n c hc =
      diagEnd M n (single u ω) (single_pow u hω) ^ 2 *
        diagEnd M n (single v η) (single_pow v hη) ^ 2 := by
  have hsq : ∀ {d : κ → ℂ}, (∀ i, d i ^ a i = 1) → ∀ i, (d i * d i) ^ a i = 1 := fun hd i => by
    rw [mul_pow, hd, one_mul]
  rw [sq, sq, diagEnd_mul M n _ _ (hsq (single_pow u hω)) fun _ => rfl,
    diagEnd_mul M n _ _ (hsq (single_pow v hη)) fun _ => rfl]
  refine (diagEnd_mul M n _ _ hc fun i => ?_).symm
  unfold single
  by_cases hiu : i = u
  · subst hiu
    simp [huv, hu, sq]
  · by_cases hiv : i = v
    · subst hiv
      simp [hiu, hv, sq]
    · simp [hiu, hiv, h1 i hiu hiv]

/-- **The exponents `(3, 5, 2, …, 2)`**, `m + 2` coordinates: `Ȟᵐ⁺¹(P; ℚ)` has dimension `8`, and
the operator `h` of `(ω₃², ω₅², 1, …, 1)` satisfies `h¹⁵ = 1` and has no invariant subspaces except
`0` and the whole space. -/
theorem irreducible_three_five {u v : κ} (huv : u ≠ v) (hu : a u = 3) (hv : a v = 5)
    (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2) {m : ℕ} (hm : Fintype.card κ = m + 2) {ω η : ℂ}
    (hω : IsPrimitiveRoot ω 3) (hη : IsPrimitiveRoot η 5) {c : κ → ℂ} (hc : ∀ i, c i ^ a i = 1)
    (hcu : c u = ω ^ 2) (hcv : c v = η ^ 2) (hc1 : ∀ i, i ≠ u → i ≠ v → c i = 1) :
    finrank ℚ (Cech.cohomology PUnit.{1} ↥(brieskorn a ha).posSet ∅
        (Smith.fieldCoeff.{0, 0} ℚ) (m + 1)) = 8 ∧
      diagEnd (ha := ha) (Smith.fieldCoeff.{0, 0} ℚ) (m + 1) c hc ^ 15 = 1 ∧
        ∀ L : Submodule ℚ (Cech.cohomology PUnit.{1} ↥(brieskorn a ha).posSet ∅
          (Smith.fieldCoeff.{0, 0} ℚ) (m + 1)),
          (∀ x ∈ L, diagEnd (ha := ha) _ (m + 1) c hc x ∈ L) → L = ⊥ ∨ L = ⊤ := by
  classical
  obtain ⟨hf, hr⟩ := (isConcentrated_brieskorn_three_five (K := ℚ) m ha huv hu hv h2
    hm).finite_and_finrank m
  rw [ite_eq_left rfl] at hr
  have hω' : ω ^ a u = 1 := hu ▸ hω.pow_eq_one
  have hη' : η ^ a v = 1 := hv ▸ hη.pow_eq_one
  have hs := sum_diagEnd_pow_eq_zero (ha := ha) (Smith.fieldCoeff.{0, 0} ℚ) u hu hω m
  have ht := sum_diagEnd_pow_eq_zero (ha := ha) (Smith.fieldCoeff.{0, 0} ℚ) v hv hη m
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hs ht
  have hst := diagEnd_commute (ha := ha) (Smith.fieldCoeff.{0, 0} ℚ) (m + 1)
    (single_pow u hω') (single_pow v hη')
  rw [diagEnd_eq_sq_mul_sq _ _ huv hω' hη' hc hcu hcv hc1]
  exact ⟨hr, (aeval_cyclotomic_fifteen hst hs ht).2,
    eq_bot_or_eq_top_of_three_five hst hs ht hr.le⟩

/-- **The exponents `(3, 2, …, 2)`**, `m + 2` coordinates: `Ȟᵐ⁺¹(P; ℚ)` has dimension `2`, and the
operator `h` of `(ω₃², 1, …, 1)` satisfies `h³ = 1` and has no invariant subspaces except `0` and
the whole space. -/
theorem irreducible_three {u : κ} (hu : a u = 3) (h2 : ∀ j, j ≠ u → a j = 2) {m : ℕ}
    (hm : Fintype.card κ = m + 2) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {c : κ → ℂ}
    (hc : ∀ i, c i ^ a i = 1) (hcu : c u = ω ^ 2) (hc1 : ∀ i, i ≠ u → c i = 1) :
    finrank ℚ (Cech.cohomology PUnit.{1} ↥(brieskorn a ha).posSet ∅
        (Smith.fieldCoeff.{0, 0} ℚ) (m + 1)) = 2 ∧
      diagEnd (ha := ha) (Smith.fieldCoeff.{0, 0} ℚ) (m + 1) c hc ^ 3 = 1 ∧
        ∀ L : Submodule ℚ (Cech.cohomology PUnit.{1} ↥(brieskorn a ha).posSet ∅
          (Smith.fieldCoeff.{0, 0} ℚ) (m + 1)),
          (∀ x ∈ L, diagEnd (ha := ha) _ (m + 1) c hc x ∈ L) → L = ⊥ ∨ L = ⊤ := by
  classical
  obtain ⟨hf, hr⟩ := (isConcentrated_brieskorn_three (K := ℚ) (m + 1) ha hu h2
    hm).finite_and_finrank m
  rw [ite_eq_left rfl] at hr
  have hω' : IsPrimitiveRoot (ω ^ 2) 3 := hω.pow_of_coprime 2 (by decide)
  have hs := sum_diagEnd_pow_eq_zero (ha := ha) (Smith.fieldCoeff.{0, 0} ℚ) u hu hω' m
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hs
  have e : c = single u (ω ^ 2) := funext fun i => by
    unfold single
    split_ifs with h
    · rw [h, hcu]
    · exact hc1 i h
  subst e
  refine ⟨hr, ?_, eq_bot_or_eq_top_of_three hs hr.le⟩
  set s := diagEnd (ha := ha) (Smith.fieldCoeff.{0, 0} ℚ) (m + 1) (single u (ω ^ 2)) hc
  have : s ^ 3 - 1 = (s - 1) * (1 + s + s ^ 2) := by noncomm_ring
  rw [hs, mul_zero] at this
  exact sub_eq_zero.1 this

end WeightedCone

end TopComb
