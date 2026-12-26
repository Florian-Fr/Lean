module

public import TopComb.Arrangement.OrlikSolomonAlgebra.CircleClasses
public import TopComb.Arrangement.OrlikSolomonAlgebra.Levels
public import TopComb.Arrangement.HyperplaneMatroid
public import TopComb.Arrangement.Formula
public import TopComb.Arrangement.OrlikSolomonAlgebra.Whitney
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Tori in the complement of a complex hyperplane arrangement

Let `M` be the complement of the hyperplanes `ker (l i)`, `i ∈ ι`, in a finite-dimensional complex
vector space, and let `S ⊆ ι` be a set for which the forms `l b`, `b ∈ S`, are linearly independent.
For a linear order of `ι` the set `S` defines a flag of flats. This module constructs a map from the
torus `(S¹) ^ S` to `M`,

`z ↦ v₀ + ∑ t b • z b • v b`,

with vectors `v b` for which `l c (v b) = 0` for `c ∈ S`, `c ≠ b`, a vector `v₀` on the hyperplanes
of `S` that does not lie on the hyperplanes outside the closure of `S`, and positive numbers `t b`
that decrease quickly. On this torus the class of `l i` is the class of the coordinate `b`, where
`b` is the level of `i` with respect to `S`, and it is zero if `i` does not belong to the closure of
`S`.

## Main definitions and results

* `complementForm hl i`: the linear form `l i` as a nowhere vanishing function on the complement.
* `exists_torusMap`: the torus of an independent set.

## References

* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992, Chapter 5.
* A. Dimca, S. Yuzvinsky, *Lectures on Orlik–Solomon algebras*, in: Arrangements, Local Systems and
  Singularities, Progress in Mathematics 283, Birkhäuser.
-/

@[expose] public section

noncomputable section

open Set Matroid Module TopComb.PolyhedralProducts

namespace TopComb

section Vectors

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Finite ι] {l : ι → V →ₗ[k] k}

/-- A form that does not belong to the closure of the forms of a set `I` does not vanish on the
common zeros of these forms. -/
theorem exists_ne_zero_of_notMem_closure {I : Set ι} {j : ι}
    (hj : j ∉ (linearMatroid (k := k) l).closure I) : ∃ x, (∀ i ∈ I, l i x = 0) ∧ l j x ≠ 0 := by
  by_contra! h
  refine hj (mem_closure_linearMatroid_iff.2 ?_)
  rw [image_eq_range]
  refine mem_span_of_iInf_ker_le_ker fun x hx => ?_
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
  exact h x fun i hi => hx ⟨i, hi⟩

/-- A form in the closure of the forms of `I` vanishes on their common zeros. -/
theorem eq_zero_of_mem_closure {I : Set ι} {j : ι} (hj : j ∈ (linearMatroid (k := k) l).closure I)
    {x : V} (hx : ∀ i ∈ I, l i x = 0) : l j x = 0 := by
  have h := mem_closure_linearMatroid_iff.1 hj
  generalize l j = g at h
  induction h using Submodule.span_induction with
  | mem g hg => obtain ⟨i, hi, rfl⟩ := hg; exact hx i hi
  | zero => rfl
  | add f g _ _ hf hg => rw [LinearMap.add_apply, hf, hg, add_zero]
  | smul c f _ hf => rw [LinearMap.smul_apply, hf, smul_zero]

/-- For independent forms there are vectors on which exactly one of them does not vanish. -/
theorem exists_vectors {S : Set ι} (hS : (linearMatroid (k := k) l).Indep S) :
    ∃ v : ι → V, ∀ b ∈ S, l b (v b) ≠ 0 ∧ ∀ c ∈ S, c ≠ b → l c (v b) = 0 := by
  have h : ∀ b, ∃ x, b ∈ S → l b x ≠ 0 ∧ ∀ c ∈ S, c ≠ b → l c x = 0 := fun b => by
    by_cases hb : b ∈ S
    · obtain ⟨x, hx, hx'⟩ := exists_ne_zero_of_notMem_closure (hS.notMem_closure_sdiff_of_mem hb)
      exact ⟨x, fun _ => ⟨hx', fun c hc hcb => hx c ⟨hc, hcb⟩⟩⟩
    · exact ⟨0, fun h => (hb h).elim⟩
  choose v hv using h
  exact ⟨v, hv⟩

/-- There is a common zero of the forms of `S` on which no form outside the closure of `S`
vanishes. -/
theorem exists_common_zero [Infinite k] (S : Set ι) :
    ∃ x, (∀ b ∈ S, l b x = 0) ∧ ∀ i ∉ (linearMatroid (k := k) l).closure S, l i x ≠ 0 := by
  obtain ⟨x, hx, hx'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (K := k)
    (⨅ b ∈ S, LinearMap.ker (l b))
    (fun i : {i // i ∉ (linearMatroid (k := k) l).closure S} => l i.1) fun i => by
      obtain ⟨x, hx, hx'⟩ := exists_ne_zero_of_notMem_closure i.2
      refine ⟨x, ?_, hx'⟩
      simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using hx
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
  exact ⟨x, hx, fun i hi => hx' ⟨i, hi⟩⟩

variable [LinearOrder ι] {S : Set ι} {v : ι → V}

/-- A form of level `b` vanishes on the vectors of the smaller elements of `S`. -/
theorem IsLevel.apply_eq_zero {i b c : ι} (h : IsLevel (linearMatroid (k := k) l) S i b)
    (hv : ∀ b ∈ S, l b (v b) ≠ 0 ∧ ∀ c ∈ S, c ≠ b → l c (v b) = 0) (hc : c ∈ S) (hcb : c < b) :
    l i (v c) = 0 :=
  eq_zero_of_mem_closure h.2.1 fun d hd => (hv c hc).2 d hd.1 (hcb.trans_le hd.2).ne'

/-- A form of level `b` does not vanish on the vector of `b`. -/
theorem IsLevel.apply_ne_zero {i b : ι} (h : IsLevel (linearMatroid (k := k) l) S i b)
    (hv : ∀ b ∈ S, l b (v b) ≠ 0 ∧ ∀ c ∈ S, c ≠ b → l c (v b) = 0) : l i (v b) ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hx'⟩ := exists_ne_zero_of_notMem_closure h.2.2
  refine hx' ?_
  have h1 : l i (x - (l b x / l b (v b)) • v b) = 0 := eq_zero_of_mem_closure h.2.1 fun c hc => by
    rw [map_sub, map_smul, smul_eq_mul]
    rcases eq_or_ne c b with rfl | hcb
    · rw [div_mul_cancel₀ _ (hv c h.1).1, sub_self]
    · rw [(hv b h.1).2 c hc.1 hcb, mul_zero, sub_zero,
        hx c ⟨hc.1, lt_of_le_of_ne hc.2 hcb.symm⟩]
  rwa [map_sub, map_smul, h0, smul_zero, sub_zero] at h1

end Vectors

section Estimate

variable {k : ℕ} {a : Fin k → ℂ} {ε : ℝ}

/-- A sum with coefficients `ε ^ (m + 1)` is small. -/
theorem norm_sum_mul_pow_le (hε : 0 ≤ ε) (hε' : ε ≤ 1) (z : Fin k → Circle) :
    ‖∑ m, a m * ((ε : ℂ) ^ ((m : ℕ) + 1) * z m)‖ ≤ ε * ∑ m, ‖a m‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε, Circle.norm_coe,
    mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hε hε' (Nat.succ_ne_zero _)) (norm_nonneg _)

/-- In a sum with coefficients `ε ^ (m + 1)` the first nonzero summand dominates. -/
theorem norm_sum_mul_pow_sub_lt (hε : 0 < ε) (hε' : ε ≤ 1) (z : Fin k → Circle) {j : Fin k}
    (h₀ : ∀ m < j, a m = 0) (h : ε * ∑ m, ‖a m‖ < ‖a j‖) :
    ‖∑ m, a m * ((ε : ℂ) ^ ((m : ℕ) + 1) * z m) - a j * ((ε : ℂ) ^ ((j : ℕ) + 1) * z j)‖ <
      ‖a j * ((ε : ℂ) ^ ((j : ℕ) + 1) * z j)‖ := by
  have hn : ∀ m : Fin k, ‖a m * ((ε : ℂ) ^ ((m : ℕ) + 1) * z m)‖ = ‖a m‖ * ε ^ ((m : ℕ) + 1) :=
    fun m => by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le,
        Circle.norm_coe, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left, hn]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h (pow_pos hε _))
  rw [mul_right_comm, Finset.mul_sum]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) fun m _ _ => by positivity)
  rw [hn]
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hm) with hmj | hmj
  · rw [h₀ m hmj, norm_zero, zero_mul, mul_zero]
  · rw [mul_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε.le hε' (by
      have : (j : ℕ) < m := hmj
      omega)) (norm_nonneg _)

end Estimate

variable {ι V : Type} [Finite ι] [LinearOrder ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (l : ι → V →ₗ[ℂ] ℂ)

omit [Finite ι] [LinearOrder ι] in
/-- Complex linear forms are continuous. -/
theorem continuous_complexLinearForm (i : ι) : Continuous (l i) := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  exact ((l i).restrictScalars ℝ).continuous_of_finiteDimensional

/-- The linear form `l i` as a nowhere vanishing function on the complement of the hyperplanes. -/
def complementForm (i : ι) : C(arrangementComplement fun i => LinearMap.ker (l i),
    PuncturedPlane) where
  toFun x := ⟨l i x.1, fun h => mem_arrangementComplement.1 x.2 i (LinearMap.mem_ker.2 h)⟩
  continuous_toFun := ((continuous_complexLinearForm l i).comp continuous_subtype_val).subtype_mk _

/-- **The torus of an independent set.** For a set `S` of `k` independent forms there is a map from
the torus `(S¹) ^ k` to the complement of the hyperplanes on which the class of the form `l i` is
the class of the coordinate of the level of `i`, and zero if `i` does not belong to the closure of
`S`. The coordinates are numbered by the order of `S`. -/
theorem exists_torusMap (hl : ∀ i, l i ≠ 0) (R : Type) [CommRing R] {S : Finset ι} {k : ℕ}
    (hk : S.card = k)
    (hS : (linearMatroid (k := ℂ) l).Indep S) :
    ∃ φ : C(Fin k → Circle, arrangementComplement fun i => LinearMap.ker (l i)),
      (∀ i j, IsLevel (linearMatroid (k := ℂ) l) S i (S.orderIsoOfFin hk j) →
        logClass R ((complementForm l i).comp φ) =
          torusClass R j) ∧
      ∀ i ∉ (linearMatroid (k := ℂ) l).closure S, logClass R ((complementForm l i).comp φ) = 0 := by
  obtain ⟨v, hv⟩ := exists_vectors hS
  obtain ⟨v₀, hv₀, hv₀'⟩ := exists_common_zero (l := l) (S : Set ι)
  have := loopless_linearMatroid (k := ℂ) hl
  let b : Fin k → ι := fun j => S.orderIsoOfFin hk j
  have hbS : ∀ j, b j ∈ (S : Set ι) := fun j => (S.orderIsoOfFin hk j).2
  let a : ι → Fin k → ℂ := fun i j => l i (v (b j))
  -- the choice of `ε`
  obtain ⟨ε, ⟨hε, hε'⟩, hεa⟩ : ∃ ε : ℝ, (0 < ε ∧ ε ≤ 1) ∧ ∀ i,
      (∀ j, a i j ≠ 0 → ε * ∑ m, ‖a i m‖ < ‖a i j‖) ∧
        (l i v₀ ≠ 0 → ε * ∑ m, ‖a i m‖ < ‖l i v₀‖) := by
    have key : ∀ A B : ℝ, 0 < B → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε * A < B := fun A B hB => by
      have h : Filter.Tendsto (fun ε : ℝ => ε * A) (nhdsWithin 0 (Ioi 0)) (nhds (0 * A)) :=
        ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at h
      exact h.eventually (gt_mem_nhds hB)
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε ∧ ε ≤ 1 :=
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (nhdsWithin_le_nhds (ge_mem_nhds one_pos))
    have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i,
        (∀ j, a i j ≠ 0 → ε * ∑ m, ‖a i m‖ < ‖a i j‖) ∧
          (l i v₀ ≠ 0 → ε * ∑ m, ‖a i m‖ < ‖l i v₀‖) := by
      refine Filter.eventually_all.2 fun i => Filter.Eventually.and
        (Filter.eventually_all.2 fun j => ?_) ?_
      · by_cases h : a i j = 0
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · exact (key _ _ (norm_pos_iff.2 h)).mono fun _ h' _ => h'
      · by_cases h : l i v₀ = 0
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · exact (key _ _ (norm_pos_iff.2 h)).mono fun _ h' _ => h'
    exact (h1.and h2).exists
  let F : (Fin k → Circle) → V := fun z =>
    v₀ + ∑ j : Fin k, ((ε : ℂ) ^ ((j : ℕ) + 1) * z j) • v (b j)
  have hF : ∀ i z, l i (F z) = l i v₀ + ∑ j, a i j * ((ε : ℂ) ^ ((j : ℕ) + 1) * z j) :=
      fun i z => by
    simp only [F, map_add, map_sum, map_smul, smul_eq_mul, a]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  -- the forms in the closure of `S`
  have hin : ∀ i j, IsLevel (linearMatroid (k := ℂ) l) S i (b j) → a i j ≠ 0 ∧ ∀ z,
      ‖l i (F z) - a i j * ((ε : ℂ) ^ ((j : ℕ) + 1) * z j)‖ <
        ‖a i j * ((ε : ℂ) ^ ((j : ℕ) + 1) * z j)‖ := fun i j h => by
    have hne := h.apply_ne_zero hv
    refine ⟨hne, fun z => ?_⟩
    rw [hF, eq_zero_of_mem_closure h.mem_closure hv₀, zero_add]
    refine norm_sum_mul_pow_sub_lt hε hε' z (fun m hm => ?_) ((hεa i).1 j hne)
    exact h.apply_eq_zero hv (hbS m) ((S.orderIsoOfFin hk).lt_iff_lt.2 hm)
  -- the forms outside the closure of `S`
  have hout : ∀ i ∉ (linearMatroid (k := ℂ) l).closure S, ∀ z, ‖l i (F z) - l i v₀‖ < ‖l i v₀‖ :=
    fun i hi z => by
      rw [hF, add_sub_cancel_left]
      exact (norm_sum_mul_pow_le hε.le hε' z).trans_lt ((hεa i).2 (hv₀' i hi))
  have hlev : ∀ i ∈ (linearMatroid (k := ℂ) l).closure S,
      ∃ j, IsLevel (linearMatroid (k := ℂ) l) S i (b j) := fun i hi => by
    obtain ⟨c, hc⟩ := exists_isLevel S.finite_toSet hi
    refine ⟨(S.orderIsoOfFin hk).symm ⟨c, hc.1⟩, ?_⟩
    rwa [show b ((S.orderIsoOfFin hk).symm ⟨c, hc.1⟩) = c from
      congrArg Subtype.val ((S.orderIsoOfFin hk).apply_symm_apply ⟨c, hc.1⟩)]
  have hmem : ∀ z, F z ∈ arrangementComplement fun i => LinearMap.ker (l i) := fun z => by
    rw [mem_arrangementComplement]
    intro i hi
    rw [LinearMap.mem_ker] at hi
    by_cases h : i ∈ (linearMatroid (k := ℂ) l).closure S
    · obtain ⟨j, hj⟩ := hlev i h
      have := (hin i j hj).2 z
      rw [hi, zero_sub, norm_neg] at this
      exact lt_irrefl _ this
    · have := hout i h z
      rw [hi, zero_sub, norm_neg] at this
      exact lt_irrefl _ this
  have hcont : Continuous F := by
    refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
    have h : Continuous (LinearMap.toSpanSingleton ℂ V (v (b j))) :=
      ((LinearMap.toSpanSingleton ℂ V (v (b j))).restrictScalars ℝ).continuous_of_finiteDimensional
    exact h.comp (f := fun z : Fin k → Circle => (ε : ℂ) ^ ((j : ℕ) + 1) * z j) (by fun_prop)
  let φ : C(Fin k → Circle, arrangementComplement fun i => LinearMap.ker (l i)) :=
    ⟨fun z => ⟨F z, hmem z⟩, hcont.subtype_mk _⟩
  refine ⟨φ, fun i j h => ?_, fun i hi => ?_⟩
  · obtain ⟨hne, hlt⟩ := hin i j h
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    let g : C(Fin k → Circle, PuncturedPlane) :=
      ⟨fun z => ⟨a i j * ((ε : ℂ) ^ ((j : ℕ) + 1) * z j),
        mul_ne_zero hne (mul_ne_zero (pow_ne_zero _ hε0) (z j).coe_ne_zero)⟩, by fun_prop⟩
    have h1 : logClass R g = logClass R ((complementForm l i).comp φ) :=
      logClass_eq_of_norm_sub_lt hlt
    have h2 : logClass R (circleToPuncturedPlane.comp
        (ContinuousMap.eval j : C(Fin k → Circle, Circle))) = logClass R g :=
      logClass_eq_of_eq_mul (c := a i j * (ε : ℂ) ^ ((j : ℕ) + 1))
        (mul_ne_zero hne (pow_ne_zero _ hε0)) fun z => (mul_assoc _ _ _).symm
    rw [← h1, ← h2, logClass_coordinate]
  · have h1 : logClass R (ContinuousMap.const (Fin k → Circle) ⟨l i v₀, hv₀' i hi⟩) =
        logClass R ((complementForm l i).comp φ) := logClass_eq_of_norm_sub_lt (hout i hi)
    rw [← h1, logClass_const]

end TopComb
