module

public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
public import TopComb.TransformationGroups.BasicExamples.SymmetricProductCircle
public import TopComb.TransformationGroups.FoundationExercises.ConvexBodyIsotopy

/-!
# The bundle of the symmetric product of the circle

The multiplication `(z₁, …, zₙ) ↦ z₁ ⋯ zₙ` induces a fibre bundle `d : SPⁿ(S¹) → S¹`
(`TopComb.symmetricProductDet`), whose fibre is a simplex.

* `TopComb.alcoveTorusMap`: `SPⁿ(S¹)` is obtained from `[0, 1] × K`, where `K` is a simplex with
  centre `0`, by the identification of `(1, v)` with `(0, R v)`, for the linear isometry `R` which
  permutes the vertices of `K` cyclically.
* `TopComb.isHomeomorphicTrivialFiberBundle_symmetricProductDet_iff`: for `n ≥ 1` the bundle `d` is
  trivial if and only if `n` is odd.
* `TopComb.closedMoebiusBandHomeomorph`: `SP²(S¹)` is homeomorphic to the closed Möbius band.

If the bundle is trivial, then `R` is isotopic to the identity on `K`, so that `det R = (-1)ⁿ⁻¹` is
positive. If `n` is odd, then `R` has odd order and is isotopic to the identity.

This is a part of Exercise 11 (i) of I.(2.19) of T. tom Dieck, *Transformation Groups*.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Filter unitInterval

namespace TopComb

variable {n : ℕ}

/-! ### The centred simplex and its rotation -/

/-- The subspace `{v ∈ ℝⁿ | ∑ vᵢ = 0}` of the Euclidean space. -/
def zeroSumSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' {v w} hv hw := by
    change ∑ i, (v i + w i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, v i = 0 from hv, show ∑ i, w i = 0 from hw, add_zero]
  zero_mem' := by simp
  smul_mem' c v hv := by
    change ∑ i, c * v i = 0
    rw [← Finset.mul_sum, show ∑ i, v i = 0 from hv, mul_zero]

theorem mem_zeroSumSubspace {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ zeroSumSubspace n ↔ ∑ i, v i = 0 := Iff.rfl

theorem continuous_zeroSumSubspace_apply (i : Fin n) :
    Continuous fun v : zeroSumSubspace n => v.1 i := by fun_prop

/-- The linear isometry `R(v)ᵢ = vᵢ₊₁` of the space `{v | ∑ vᵢ = 0}`, with `i` modulo `n`. -/
def alcoveRotation (n : ℕ) : zeroSumSubspace n ≃ₗᵢ[ℝ] zeroSumSubspace n where
  toFun v := ⟨.toLp 2 fun i => v.1 (finRotate n i), (Equiv.sum_comp (finRotate n) v.1).trans v.2⟩
  invFun v := ⟨.toLp 2 fun i => v.1 ((finRotate n).symm i),
    (Equiv.sum_comp (finRotate n).symm v.1).trans v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext (PiLp.ext fun i => congrArg v.1 ((finRotate n).apply_symm_apply i))
  right_inv v := Subtype.ext (PiLp.ext fun i => congrArg v.1 ((finRotate n).symm_apply_apply i))
  norm_map' v := by
    change ‖(WithLp.toLp 2 fun i => v.1 (finRotate n i) : EuclideanSpace ℝ (Fin n))‖ = ‖v.1‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Equiv.sum_comp (finRotate n) fun i => ‖v.1 i‖ ^ 2)

theorem alcoveRotation_apply (v : zeroSumSubspace n) (i : Fin n) :
    (alcoveRotation n v).1 i = v.1 (finRotate n i) := rfl

/-- The simplex `{v | ∑ vᵢ = 0, vᵢ₊₁ ≤ vᵢ + 1/n}` with centre `0`, with `i` modulo `n`. -/
def centeredAlcove (n : ℕ) : Set (zeroSumSubspace n) :=
  {v | ∀ i, v.1 (finRotate n i) ≤ v.1 i + (n : ℝ)⁻¹}

theorem alcoveRotation_mem_iff (v : zeroSumSubspace n) :
    alcoveRotation n v ∈ centeredAlcove n ↔ v ∈ centeredAlcove n :=
  (finRotate n).forall_congr_right (q := fun i => v.1 (finRotate n i) ≤ v.1 i + (n : ℝ)⁻¹)

theorem convex_centeredAlcove (n : ℕ) : Convex ℝ (centeredAlcove n) := by
  intro v hv w hw a b ha hb hab i
  change a * v.1 (finRotate n i) + b * w.1 (finRotate n i) ≤ a * v.1 i + b * w.1 i + (n : ℝ)⁻¹
  have h1 := mul_le_mul_of_nonneg_left (hv i) ha
  have h2 := mul_le_mul_of_nonneg_left (hw i) hb
  have h3 : a * (n : ℝ)⁻¹ + b * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by rw [← add_mul, hab, one_mul]
  linarith

theorem centeredAlcove_mem_nhds_zero (hn : n ≠ 0) : centeredAlcove n ∈ 𝓝 0 := by
  have h : ∀ i, ∀ᶠ v : zeroSumSubspace n in 𝓝 0, v.1 (finRotate n i) < v.1 i + (n : ℝ)⁻¹ :=
    fun i => (isOpen_lt (continuous_zeroSumSubspace_apply _)
      ((continuous_zeroSumSubspace_apply i).add continuous_const)).mem_nhds (by
        change (0 : ℝ) < 0 + (n : ℝ)⁻¹
        positivity)
  exact (eventually_all.2 h).mono fun v hv i => (hv i).le

/-- The coordinates `(n - 1 - 2 i) / 2n`, `0 ≤ i < n`, of the centre of the simplex
`x₀ ≥ x₁ ≥ … ≥ xₙ₋₁ ≥ x₀ - 1` in the hyperplane `∑ xᵢ = 0`. -/
def alcoveCenter (n : ℕ) (i : Fin n) : ℝ := (n - 1 - 2 * (i : ℕ)) / (2 * n)

theorem sum_alcoveCenter (n : ℕ) : ∑ i, alcoveCenter n i = 0 := by
  have h : ∑ i : Fin n, ((n : ℝ) - 1 - 2 * (i : ℕ)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) n,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := Finset.sum_range_id_mul_two n
    have h2 : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = n * (n - 1) := by
      obtain _ | m := n
      · simp
      · rw [Nat.add_sub_cancel] at h1
        have := congrArg (Nat.cast (R := ℝ)) h1
        push_cast at this ⊢
        linarith
    linarith
  simp only [alcoveCenter, ← Finset.sum_div, h, zero_div]

theorem finRotate_castSucc_eq (m : ℕ) (i : Fin m) : finRotate (m + 1) i.castSucc = i.succ := by
  simp

theorem alcoveCenter_castSucc (m : ℕ) (i : Fin m) :
    alcoveCenter (m + 1) i.castSucc =
      alcoveCenter (m + 1) i.succ + ((m + 1 : ℕ) : ℝ)⁻¹ := by
  simp only [alcoveCenter, Fin.val_castSucc, Fin.val_succ]
  push_cast
  field_simp
  ring

theorem alcoveCenter_last (m : ℕ) :
    alcoveCenter (m + 1) (Fin.last m) =
      alcoveCenter (m + 1) 0 + ((m + 1 : ℕ) : ℝ)⁻¹ - 1 := by
  simp only [alcoveCenter, Fin.val_last, Fin.val_zero]
  push_cast
  field_simp
  ring

/-- The translation `v ↦ v + c` by the centre of the simplex. -/
def alcoveTranslation (n : ℕ) : zeroSumSubspace n ≃ₜ ZeroSumHyperplane n where
  toFun v := ⟨fun i => v.1 i + alcoveCenter n i, by
    rw [Finset.sum_add_distrib, sum_alcoveCenter, add_zero]; exact v.2⟩
  invFun x := ⟨.toLp 2 fun i => x.1 i - alcoveCenter n i, by
    change ∑ i, (x.1 i - alcoveCenter n i) = 0
    rw [Finset.sum_sub_distrib, sum_alcoveCenter, sub_zero]; exact x.2⟩
  left_inv v := Subtype.ext (PiLp.ext fun i => add_sub_cancel_right _ _)
  right_inv x := Subtype.ext (funext fun i => sub_add_cancel _ _)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_zeroSumSubspace_apply i).add continuous_const) _
  continuous_invFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (continuous_zeroSumHyperplane_apply i).sub continuous_const)) _

theorem mem_centeredAlcove_iff (v : zeroSumSubspace n) :
    v ∈ centeredAlcove n ↔ alcoveTranslation n v ∈ circleAlcove n := by
  obtain _ | m := n
  · exact ⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩, fun _ i => i.elim0⟩
  have key : v ∈ centeredAlcove (m + 1) ↔
      (∀ i : Fin m, v.1 i.succ + alcoveCenter (m + 1) i.succ ≤
        v.1 i.castSucc + alcoveCenter (m + 1) i.castSucc) ∧
        v.1 0 + alcoveCenter (m + 1) 0 ≤
          v.1 (Fin.last m) + alcoveCenter (m + 1) (Fin.last m) + 1 := by
    refine Fin.forall_fin_succ'.trans (and_congr (forall_congr' fun i => ?_) ?_)
    · rw [finRotate_castSucc_eq, alcoveCenter_castSucc]
      constructor <;> intro h <;> linarith
    · rw [finRotate_last, alcoveCenter_last]
      constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : Antitone (alcoveTranslation (m + 1) v).1 := Fin.antitone_iff_succ_le.2 h1
    exact ⟨h3, fun i j => (h3 (Fin.zero_le i)).trans
      (h2.trans (add_le_add_left (h3 (Fin.le_last j)) 1))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Fin.antitone_iff_succ_le.1 h1, h2 0 (Fin.last m)⟩

theorem isCompact_centeredAlcove (n : ℕ) : IsCompact (centeredAlcove n) := by
  have h : centeredAlcove n = alcoveTranslation n ⁻¹' circleAlcove n :=
    Set.ext mem_centeredAlcove_iff
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_circleAlcove n

/-- The homeomorphism `v ↦ [exp 2πi (v₁ + c₁), …, exp 2πi (vₙ + cₙ)]` from the simplex with centre
`0` to the fibre `d⁻¹(1)`. -/
def centeredAlcoveHomeomorph (n : ℕ) : centeredAlcove n ≃ₜ SymmetricProductDetFiber n :=
  ((alcoveTranslation n).subtype mem_centeredAlcove_iff).trans (circleAlcoveHomeomorph n)

theorem coe_centeredAlcoveHomeomorph (v : centeredAlcove n) :
    (centeredAlcoveHomeomorph n v).1 =
      .mk fun i => Circle.exp (2 * Real.pi * (v.1.1 i + alcoveCenter n i)) := rfl

/-- The restriction of the rotation to the simplex. -/
def alcoveSelfMap (v : centeredAlcove n) : centeredAlcove n :=
  ⟨alcoveRotation n v.1, (alcoveRotation_mem_iff v.1).2 v.2⟩

/-! ### The symmetric product as a mapping torus -/

/-- The flow `s ↦ exp(2πi t/n) s` on `SPⁿ(S¹)`, which covers the rotation of `S¹` by `2π t`. -/
def symmetricProductFlow (t : ℝ) (s : SymmetricProduct (Fin n) Circle) :
    SymmetricProduct (Fin n) Circle :=
  circleMulSymmetricProduct (Circle.exp (2 * Real.pi * t / n)) s

theorem continuous_symmetricProductFlow : Continuous
    fun p : ℝ × SymmetricProduct (Fin n) Circle => symmetricProductFlow p.1 p.2 :=
  continuous_circleMulSymmetricProduct.comp
    (f := fun p : ℝ × SymmetricProduct (Fin n) Circle =>
      (Circle.exp (2 * Real.pi * p.1 / n), p.2)) (by fun_prop)

theorem symmetricProductFlow_add (t u : ℝ) (s : SymmetricProduct (Fin n) Circle) :
    symmetricProductFlow (t + u) s = symmetricProductFlow t (symmetricProductFlow u s) := by
  obtain ⟨z, rfl⟩ := SymmetricProduct.mk_surjective s
  simp only [symmetricProductFlow, circleMulSymmetricProduct_mk, ← mul_assoc, ← Circle.exp_add,
    mul_add, add_div]

theorem symmetricProductFlow_zero (s : SymmetricProduct (Fin n) Circle) :
    symmetricProductFlow 0 s = s := by
  obtain ⟨z, rfl⟩ := SymmetricProduct.mk_surjective s
  simp [symmetricProductFlow, circleMulSymmetricProduct_mk]

theorem symmetricProductFlow_neg (t : ℝ) (s : SymmetricProduct (Fin n) Circle) :
    symmetricProductFlow (-t) (symmetricProductFlow t s) = s := by
  rw [← symmetricProductFlow_add, neg_add_cancel, symmetricProductFlow_zero]

theorem symmetricProductFlow_injective (t : ℝ) :
    Function.Injective (symmetricProductFlow (n := n) t) :=
  Function.LeftInverse.injective (symmetricProductFlow_neg t)

theorem symmetricProductDet_flow (hn : n ≠ 0) (t : ℝ) (s : SymmetricProduct (Fin n) Circle) :
    symmetricProductDet n (symmetricProductFlow t s) =
      Circle.exp (2 * Real.pi * t) * symmetricProductDet n s := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [symmetricProductFlow, symmetricProductDet_circleMul, ← Circle.exp_natCast_mul,
    mul_div_cancel₀ _ hn']

theorem symmetricProductFlow_one (v : centeredAlcove n) :
    symmetricProductFlow 1 (centeredAlcoveHomeomorph n v).1 =
      (centeredAlcoveHomeomorph n (alcoveSelfMap v)).1 := by
  rw [coe_centeredAlcoveHomeomorph, coe_centeredAlcoveHomeomorph, symmetricProductFlow,
    circleMulSymmetricProduct_mk]
  refine (SymmetricProduct.mk_eq_mk_iff.2 ⟨finRotate n, funext fun i => ?_⟩).symm
  change Circle.exp (2 * Real.pi * 1 / n) *
    Circle.exp (2 * Real.pi * (v.1.1 (finRotate n i) + alcoveCenter n (finRotate n i))) =
      Circle.exp (2 * Real.pi * (v.1.1 (finRotate n i) + alcoveCenter n i))
  rw [← Circle.exp_add, Circle.exp_eq_exp]
  obtain _ | m := n
  · exact i.elim0
  induction i using Fin.lastCases with
  | last =>
    refine ⟨1, ?_⟩
    rw [finRotate_last, alcoveCenter_last]
    push_cast
    ring
  | cast i =>
    refine ⟨0, ?_⟩
    rw [finRotate_castSucc_eq, alcoveCenter_castSucc]
    push_cast
    ring

/-- The map `[0, 1] × K → SPⁿ(S¹)`, `(t, v) ↦ exp(2πi t/n) [exp 2πi (v₁ + c₁), …]`. It exhibits
`SPⁿ(S¹)` as the mapping torus of the rotation `R` of the simplex `K`. -/
def alcoveTorusMap (p : I × centeredAlcove n) : SymmetricProduct (Fin n) Circle :=
  symmetricProductFlow p.1 (centeredAlcoveHomeomorph n p.2).1

theorem continuous_alcoveTorusMap : Continuous (alcoveTorusMap (n := n)) :=
  continuous_symmetricProductFlow.comp
    (f := fun p : I × centeredAlcove n => (p.1.1, (centeredAlcoveHomeomorph n p.2).1))
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
      ((centeredAlcoveHomeomorph n).continuous.comp continuous_snd)))

theorem symmetricProductDet_alcoveTorusMap (hn : n ≠ 0) (p : I × centeredAlcove n) :
    symmetricProductDet n (alcoveTorusMap p) = Circle.exp (2 * Real.pi * p.1) := by
  rw [alcoveTorusMap, symmetricProductDet_flow hn, (centeredAlcoveHomeomorph n p.2).2, mul_one]

theorem exists_unitInterval_exp (w : Circle) : ∃ t : I, Circle.exp (2 * Real.pi * t) = w := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨⟨Int.fract (Complex.arg w / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ?_⟩
  rw [← Circle.exp_arg w, Circle.exp_eq_exp]
  refine ⟨-⌊Complex.arg w / (2 * Real.pi)⌋, ?_⟩
  rw [Circle.exp_arg]
  change 2 * Real.pi * Int.fract (Complex.arg w / (2 * Real.pi)) = _
  rw [Int.fract, mul_sub, mul_div_cancel₀ _ hpi]
  push_cast
  ring

theorem exp_unitInterval_eq_iff {t u : I} :
    Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * u) ↔
      t = u ∨ (t = 0 ∧ u = 1) ∨ t = 1 ∧ u = 0 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : t.1 = u.1 + m := mul_left_cancel₀ hpi (by rw [hm]; ring)
    have ht := t.2
    have hu := u.2
    have h2 : (-1 : ℝ) ≤ m := by linarith [ht.1, hu.2]
    have h3 : (m : ℝ) ≤ 1 := by linarith [ht.2, hu.1]
    have h2' : -1 ≤ m := by exact_mod_cast h2
    have h3' : m ≤ 1 := by exact_mod_cast h3
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · push_cast at h1
      exact .inr (.inl ⟨Subtype.ext (show t.1 = 0 by linarith [ht.1, hu.2]),
        Subtype.ext (show u.1 = 1 by linarith [ht.1, hu.2])⟩)
    · exact .inl (Subtype.ext (by simpa using h1))
    · push_cast at h1
      exact .inr (.inr ⟨Subtype.ext (show t.1 = 1 by linarith [ht.2, hu.1]),
        Subtype.ext (show u.1 = 0 by linarith [ht.2, hu.1])⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩

theorem alcoveTorusMap_one (v : centeredAlcove n) :
    alcoveTorusMap (1, v) = alcoveTorusMap (0, alcoveSelfMap v) := by
  change symmetricProductFlow 1 _ = symmetricProductFlow 0 _
  rw [symmetricProductFlow_zero, symmetricProductFlow_one]

theorem alcoveTorusMap_injective (t : I) :
    Function.Injective fun v : centeredAlcove n => alcoveTorusMap (t, v) := fun _ _ h =>
  (centeredAlcoveHomeomorph n).injective (Subtype.ext (symmetricProductFlow_injective t.1 h))

theorem alcoveTorusMap_surjective (hn : n ≠ 0) :
    Function.Surjective (alcoveTorusMap (n := n)) := by
  intro s
  obtain ⟨t, ht⟩ := exists_unitInterval_exp (symmetricProductDet n s)
  have h : symmetricProductDet n (symmetricProductFlow (-t.1) s) = 1 := by
    rw [symmetricProductDet_flow hn, ← ht, ← Circle.exp_add]
    simp
  refine ⟨(t, (centeredAlcoveHomeomorph n).symm ⟨_, h⟩), ?_⟩
  rw [alcoveTorusMap, Homeomorph.apply_symm_apply]
  have := symmetricProductFlow_neg (-t.1) s
  rwa [neg_neg] at this

/-- **The symmetric product as a mapping torus.** Two points of `[0, 1] × K` have the same image in
`SPⁿ(S¹)` exactly if they are equal or of the form `(1, v)`, `(0, R v)`. -/
theorem alcoveTorusMap_eq_iff (hn : n ≠ 0) {p q : I × centeredAlcove n} :
    alcoveTorusMap p = alcoveTorusMap q ↔ p = q ∨
      (p.1 = 0 ∧ q.1 = 1 ∧ p.2 = alcoveSelfMap q.2) ∨
        p.1 = 1 ∧ q.1 = 0 ∧ q.2 = alcoveSelfMap p.2 := by
  obtain ⟨t, v⟩ := p
  obtain ⟨u, w⟩ := q
  constructor
  · intro h
    have h1 := congrArg (symmetricProductDet n) h
    rw [symmetricProductDet_alcoveTorusMap hn, symmetricProductDet_alcoveTorusMap hn,
      exp_unitInterval_eq_iff] at h1
    obtain h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ := h1 <;> dsimp only at h1
    · subst h1
      exact .inl (Prod.ext rfl (alcoveTorusMap_injective t h))
    · dsimp only at h2
      subst h1 h2
      exact .inr (.inl ⟨rfl, rfl, alcoveTorusMap_injective 0 (h.trans (alcoveTorusMap_one w))⟩)
    · dsimp only at h2
      subst h1 h2
      exact .inr (.inr ⟨rfl, rfl,
        alcoveTorusMap_injective 0 (h.symm.trans (alcoveTorusMap_one v))⟩)
  · rintro (h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rw [h]
    all_goals
      dsimp only at h1 h2 h3
      subst h1 h2 h3
    · exact (alcoveTorusMap_one w).symm
    · exact alcoveTorusMap_one v

instance compactSpace_centeredAlcove : CompactSpace (centeredAlcove n) :=
  isCompact_iff_compactSpace.1 (isCompact_centeredAlcove n)

theorem isQuotientMap_alcoveTorusMap (hn : n ≠ 0) :
    IsQuotientMap (alcoveTorusMap (n := n)) :=
  continuous_alcoveTorusMap.isClosedMap.isQuotientMap continuous_alcoveTorusMap
    (alcoveTorusMap_surjective hn)

/-! ### The determinant and the order of the rotation -/

theorem alcoveRotation_pow (k : ℕ) (v : zeroSumSubspace n) (i : Fin n) :
    (((alcoveRotation n : zeroSumSubspace n →L[ℝ] zeroSumSubspace n) ^ k) v).1 i =
      v.1 ((finRotate n ^ k) i) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ']
    rfl

theorem alcoveRotation_pow_eq_one (n : ℕ) :
    (alcoveRotation n : zeroSumSubspace n →L[ℝ] zeroSumSubspace n) ^ n = 1 := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext (PiLp.ext fun i => ?_)
  rw [alcoveRotation_pow]
  have h : finRotate n ^ n = 1 := by
    obtain _ | _ | m := n
    · exact pow_zero _
    · exact Equiv.ext fun _ => Subsingleton.elim (α := Fin 1) _ _
    · have h1 := (isCycle_finRotate (n := m)).orderOf
      rw [support_finRotate, Finset.card_univ, Fintype.card_fin] at h1
      exact orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq h1)
  rw [h]
  rfl

/-- The decomposition of `ℝⁿ` into `{v | ∑ vᵢ = 0}` and the constant vectors. -/
def zeroSumDecomposition (hn : n ≠ 0) : (zeroSumSubspace n × ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun p i := p.1.1 i + p.2
  invFun x := (⟨.toLp 2 fun i => x i - (∑ j, x j) / n, by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    change ∑ i, (x i - (∑ j, x j) / n) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hn', sub_self]⟩, (∑ j, x j) / n)
  map_add' p q := funext fun i => add_add_add_comm (p.1.1 i) (q.1.1 i) p.2 q.2
  map_smul' c p := funext fun i => (mul_add c (p.1.1 i) p.2).symm
  left_inv p := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h : (∑ j, (p.1.1 j + p.2)) / n = p.2 := by
      rw [Finset.sum_add_distrib, mem_zeroSumSubspace.1 p.1.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, zero_add, mul_div_cancel_left₀ _ hn']
    refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) h
    change p.1.1 i + p.2 - (∑ j, (p.1.1 j + p.2)) / n = _
    rw [h, add_sub_cancel_right]
  right_inv x := funext fun i => sub_add_cancel _ _

/-- The rotation has the determinant `(-1)ⁿ⁻¹`. -/
theorem det_alcoveRotation (hn : n ≠ 0) :
    LinearMap.det (alcoveRotation n).toLinearIsometry.toLinearMap = (-1) ^ (n - 1) := by
  have h1 : LinearMap.det (((finRotate n).permMatrix ℝ).toLin') = (-1 : ℝ) ^ (n - 1) := by
    rw [LinearMap.det_toLin', Matrix.det_permutation, sign_finRotate]
    push_cast
    rfl
  have h2 : ((finRotate n).permMatrix ℝ).toLin' =
      (zeroSumDecomposition hn).toLinearMap ∘ₗ
        ((alcoveRotation n).toLinearIsometry.toLinearMap.prodMap LinearMap.id) ∘ₗ
          (zeroSumDecomposition hn).symm.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨p, rfl⟩ := (zeroSumDecomposition hn).surjective x
    rw [Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  rw [← h1, h2, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

/-! ### Triviality of the bundle -/

/-- **The bundle `d : SPⁿ(S¹) → S¹` is trivial for odd `n`.** -/
theorem isHomeomorphicTrivialFiberBundle_symmetricProductDet (hn : Odd n) :
    IsHomeomorphicTrivialFiberBundle (SymmetricProductDetFiber n) (symmetricProductDet n) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  -- an isotopy from the identity to `R⁻¹ = Rⁿ⁻¹`
  let R : zeroSumSubspace n →L[ℝ] zeroSumSubspace n := alcoveRotation n
  have hRn : R ^ n = 1 := alcoveRotation_pow_eq_one n
  have hR : ∀ (k : ℕ) (v), (R ^ k) v ∈ centeredAlcove n ↔ v ∈ centeredAlcove n := by
    intro k
    induction k with
    | zero => exact fun _ => Iff.rfl
    | succ k ih =>
      intro v
      rw [pow_succ, mul_apply_eq_comp, ih]
      exact alcoveRotation_mem_iff v
  obtain ⟨H, hHc, hHb, hH0, hH1⟩ := exists_isotopy_of_pow_eq_one (convex_centeredAlcove n)
    (isCompact_centeredAlcove n) (centeredAlcove_mem_nhds_zero hn0) (R ^ (n - 1)) hn
    (by rw [← pow_mul, mul_comm, pow_mul, hRn, one_pow]) (hR (n - 1))
  have hRH : ∀ v, alcoveSelfMap (H (1, v)) = v := fun v => Subtype.ext (by
    change R (H (1, v)).1 = v.1
    rw [hH1, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0),
      hRn]
    rfl)
  let f : I × centeredAlcove n → SymmetricProduct (Fin n) Circle := fun p =>
    alcoveTorusMap (p.1, H p)
  have hf : Continuous f := continuous_alcoveTorusMap.comp (continuous_fst.prodMk hHc)
  have hfs : Function.Surjective f := fun s => by
    obtain ⟨⟨t, w⟩, rfl⟩ := alcoveTorusMap_surjective hn0 s
    obtain ⟨v, hv⟩ := (hHb t).2 w
    exact ⟨(t, v), congrArg (fun w => alcoveTorusMap (t, w)) hv⟩
  let q : I × centeredAlcove n → Circle × SymmetricProductDetFiber n := fun p =>
    (Circle.exp (2 * Real.pi * p.1), centeredAlcoveHomeomorph n p.2)
  have hq : Continuous q := by
    refine Continuous.prodMk ?_ ((centeredAlcoveHomeomorph n).continuous.comp continuous_snd)
    fun_prop
  have hqs : Function.Surjective q := fun ⟨w, s⟩ => by
    obtain ⟨t, ht⟩ := exists_unitInterval_exp w
    exact ⟨(t, (centeredAlcoveHomeomorph n).symm s), Prod.ext ht (Homeomorph.apply_symm_apply _ s)⟩
  have hfq : ∀ p p', f p = f p' ↔ q p = q p' := by
    rintro ⟨t, v⟩ ⟨u, w⟩
    rw [Prod.ext_iff, (centeredAlcoveHomeomorph n).injective.eq_iff, exp_unitInterval_eq_iff]
    refine (alcoveTorusMap_eq_iff hn0).trans ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
      · exact ⟨.inl rfl, (hHb _).1 h⟩
      · rw [hH0, hRH] at h
        exact ⟨.inr (.inl ⟨rfl, rfl⟩), h⟩
      · rw [hH0, hRH] at h
        exact ⟨.inr (.inr ⟨rfl, rfl⟩), h.symm⟩
    · rintro ⟨rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl, by rw [hH0, hRH]⟩)
      · exact .inr (.inr ⟨rfl, rfl, by rw [hH0, hRH]⟩)
  have : CompactSpace (SymmetricProduct (Fin n) Circle) := ⟨by
    rw [← range_eq_univ.2 hfs]
    exact isCompact_range hf⟩
  have hfQ : IsQuotientMap f := hf.isClosedMap.isQuotientMap hf hfs
  obtain ⟨g, hg⟩ : ∃ g : C(SymmetricProduct (Fin n) Circle, Circle × SymmetricProductDetFiber n),
      ∀ p, g (f p) = q p := by
    have hfQ' : IsQuotientMap (⟨f, hf⟩ : C(_, _)) := hfQ
    have h1 : Function.FactorsThrough (⟨q, hq⟩ : C(_, _)) (⟨f, hf⟩ : C(_, _)) :=
      fun p p' h => (hfq p p').1 h
    exact ⟨hfQ'.lift ⟨q, hq⟩ h1, fun p => DFunLike.congr_fun (hfQ'.lift_comp ⟨q, hq⟩ h1) p⟩
  have hgb : Function.Bijective g := by
    constructor
    · intro s s' h
      obtain ⟨p, rfl⟩ := hfs s
      obtain ⟨p', rfl⟩ := hfs s'
      rw [hg, hg] at h
      exact (hfq p p').2 h
    · intro y
      obtain ⟨p, rfl⟩ := hqs y
      exact ⟨f p, hg p⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) g.continuous,
    fun s => ?_⟩
  obtain ⟨p, rfl⟩ := hfs s
  change (g (f p)).1 = _
  rw [hg]
  exact (symmetricProductDet_alcoveTorusMap hn0 (p.1, H p)).symm

/-- If the bundle `d : SPⁿ(S¹) → S¹` is trivial, then the rotation of the simplex `K` is isotopic to
the identity. -/
theorem exists_isotopy_alcoveSelfMap (hn : n ≠ 0)
    (h : IsHomeomorphicTrivialFiberBundle (SymmetricProductDetFiber n) (symmetricProductDet n)) :
    ∃ H : I × centeredAlcove n → centeredAlcove n, Continuous H ∧
      (∀ t, IsHomeomorph fun v => H (t, v)) ∧ (∀ v, H (0, v) = v) ∧
        ∀ v, H (1, v) = alcoveSelfMap v := by
  obtain ⟨e, he⟩ := h
  -- the homeomorphisms of the fibre given by the flow and the trivialization
  obtain ⟨a, ha⟩ : ∃ a : I × centeredAlcove n → SymmetricProductDetFiber n,
      ∀ p, a p = (e (alcoveTorusMap p)).2 := ⟨_, fun _ => rfl⟩
  have hac : Continuous a := by
    rw [funext ha]
    exact continuous_snd.comp (e.continuous.comp continuous_alcoveTorusMap)
  have hfst : ∀ p : I × centeredAlcove n,
      (e (alcoveTorusMap p)).1 = Circle.exp (2 * Real.pi * p.1) :=
    fun p => by rw [he, symmetricProductDet_alcoveTorusMap hn]
  have hab : ∀ t, Function.Bijective fun v => a (t, v) := fun t => by
    constructor
    · intro v w h
      simp only [ha] at h
      exact alcoveTorusMap_injective t
        (e.injective (Prod.ext ((hfst (t, v)).trans (hfst (t, w)).symm) h))
    · intro s
      have hy : symmetricProductDet n (e.symm (Circle.exp (2 * Real.pi * t), s)) =
          Circle.exp (2 * Real.pi * t) := by
        rw [← he, Homeomorph.apply_symm_apply]
      have h1 : symmetricProductDet n
          (symmetricProductFlow (-t.1) (e.symm (Circle.exp (2 * Real.pi * t), s))) = 1 := by
        rw [symmetricProductDet_flow hn, hy, ← Circle.exp_add]
        simp
      refine ⟨(centeredAlcoveHomeomorph n).symm ⟨_, h1⟩, ?_⟩
      have h2 := symmetricProductFlow_neg (-t.1) (e.symm (Circle.exp (2 * Real.pi * t), s))
      rw [neg_neg] at h2
      simp only [ha, alcoveTorusMap, Homeomorph.apply_symm_apply, h2]
  have hah : ∀ t, ∃ b : centeredAlcove n ≃ₜ SymmetricProductDetFiber n, ∀ v, b v = a (t, v) :=
    fun t => ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hab t))
      (hac.comp (continuous_const.prodMk continuous_id)), fun _ => rfl⟩
  obtain ⟨b, hb⟩ := hah 0
  refine ⟨fun p => b.symm (a p), b.symm.continuous.comp hac, fun t => ?_, fun v => ?_, fun v => ?_⟩
  · obtain ⟨c, hc⟩ := hah t
    rw [show (fun v => b.symm (a (t, v))) = c.trans b.symm from
      funext fun v => congrArg b.symm (hc v).symm]
    exact Homeomorph.isHomeomorph _
  · change b.symm (a (0, v)) = v
    rw [← hb, Homeomorph.symm_apply_apply]
  · change b.symm (a (1, v)) = _
    rw [ha, alcoveTorusMap_one, ← ha, ← hb, Homeomorph.symm_apply_apply]

theorem nontrivial_zeroSumSubspace (hn : 1 < n) : Nontrivial (zeroSumSubspace n) := by
  refine ⟨⟨⟨.toLp 2 (Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, hn⟩ 1), ?_⟩, 0, fun h => ?_⟩⟩
  · rw [mem_zeroSumSubspace]
    simp [Finset.sum_sub_distrib]
  · have h1 := congrArg (fun v : zeroSumSubspace n => v.1 ⟨0, by omega⟩) h
    simp at h1

/-- **If the bundle `d : SPⁿ(S¹) → S¹` is trivial, then `n` is odd.** -/
theorem odd_of_isHomeomorphicTrivialFiberBundle (hn : n ≠ 0)
    (h : IsHomeomorphicTrivialFiberBundle (SymmetricProductDetFiber n) (symmetricProductDet n)) :
    Odd n := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  have hn2 : 1 < n := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  have := nontrivial_zeroSumSubspace hn2
  obtain ⟨H, hH, hHh, hH0, hH1⟩ := exists_isotopy_alcoveSelfMap hn h
  have hdet := det_pos_of_isotopy (convex_centeredAlcove n) (isCompact_centeredAlcove n)
    (centeredAlcove_mem_nhds_zero hn) (alcoveRotation n).toLinearIsometry H hH hHh hH0
    fun v => congrArg Subtype.val (hH1 v)
  rw [det_alcoveRotation hn, (Nat.Even.sub_odd hn2.le hodd odd_one).neg_one_pow] at hdet
  linarith

/-- **The bundle `d : SPⁿ(S¹) → S¹` is trivial if and only if `n` is odd** (tom Dieck,
*Transformation Groups*, Exercise I.(2.19).11 (i)), for `n ≥ 1`. -/
theorem isHomeomorphicTrivialFiberBundle_symmetricProductDet_iff (hn : n ≠ 0) :
    IsHomeomorphicTrivialFiberBundle (SymmetricProductDetFiber n) (symmetricProductDet n) ↔
      Odd n :=
  ⟨odd_of_isHomeomorphicTrivialFiberBundle hn,
    isHomeomorphicTrivialFiberBundle_symmetricProductDet⟩

/-! ### The Möbius band -/

/-- **The closed Möbius band**: the quotient of `[0, 1] × [-1, 1]` in which `(0, y)` is identified
with `(1, -y)`. -/
abbrev ClosedMoebiusBand : Type :=
  Quot fun p q : I × Icc (-1 : ℝ) 1 => p.1 = 0 ∧ q.1 = 1 ∧ q.2.1 = -p.2.1

/-- The interval `[-1, 1]` as the simplex `K` for `n = 2`. -/
def intervalAlcoveHomeomorph : Icc (-1 : ℝ) 1 ≃ₜ centeredAlcove 2 where
  toFun y := ⟨⟨.toLp 2 ![y.1 / 4, -(y.1 / 4)], by
      change ∑ i, ![y.1 / 4, -(y.1 / 4)] i = 0
      simp [Fin.sum_univ_two]⟩, by
    have hy := y.2
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · change -(y.1 / 4) ≤ y.1 / 4 + ((2 : ℕ) : ℝ)⁻¹
      norm_num
      linarith [hy.1]
    · change y.1 / 4 ≤ -(y.1 / 4) + ((2 : ℕ) : ℝ)⁻¹
      norm_num
      linarith [hy.2]⟩
  invFun v := ⟨4 * v.1.1 0, by
    have h0 : v.1.1 0 + v.1.1 1 = 0 := by
      rw [← Fin.sum_univ_two (f := v.1.1)]
      exact v.1.2
    have h1 : v.1.1 1 ≤ v.1.1 0 + ((2 : ℕ) : ℝ)⁻¹ := v.2 0
    have h2 : v.1.1 0 ≤ v.1.1 1 + ((2 : ℕ) : ℝ)⁻¹ := v.2 1
    norm_num at h1 h2
    constructor <;> linarith⟩
  left_inv y := Subtype.ext (mul_div_cancel₀ y.1 four_ne_zero)
  right_inv v := by
    have h0 : v.1.1 0 + v.1.1 1 = 0 := by
      rw [← Fin.sum_univ_two (f := v.1.1)]
      exact v.1.2
    refine Subtype.ext (Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    · change 4 * v.1.1 0 / 4 = v.1.1 0
      ring
    · change -(4 * v.1.1 0 / 4) = v.1.1 1
      linarith
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) _) _
    · exact continuous_subtype_val.div_const 4
    · exact (continuous_subtype_val.div_const 4).neg
  continuous_invFun := by
    have h : Continuous fun v : centeredAlcove 2 => 4 * v.1.1 0 :=
      ((continuous_zeroSumSubspace_apply 0).comp continuous_subtype_val).const_mul 4
    exact h.subtype_mk _

theorem alcoveSelfMap_interval {y z : Icc (-1 : ℝ) 1} (h : z.1 = -y.1) :
    alcoveSelfMap (intervalAlcoveHomeomorph y) = intervalAlcoveHomeomorph z := by
  refine Subtype.ext (Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
  · change -(y.1 / 4) = z.1 / 4
    rw [h]; ring
  · change y.1 / 4 = -(z.1 / 4)
    rw [h]; ring

/-- The map `[0, 1] × [-1, 1] → SP²(S¹)`. -/
def moebiusSquareMap (p : I × Icc (-1 : ℝ) 1) : SymmetricProduct (Fin 2) Circle :=
  alcoveTorusMap (p.1, intervalAlcoveHomeomorph p.2)

theorem moebiusSquareMap_eq_iff {p q : I × Icc (-1 : ℝ) 1} :
    moebiusSquareMap p = moebiusSquareMap q ↔ p = q ∨
      (p.1 = 0 ∧ q.1 = 1 ∧ q.2.1 = -p.2.1) ∨ q.1 = 0 ∧ p.1 = 1 ∧ p.2.1 = -q.2.1 := by
  have key : ∀ y z : Icc (-1 : ℝ) 1, intervalAlcoveHomeomorph y =
      alcoveSelfMap (intervalAlcoveHomeomorph z) ↔ z.1 = -y.1 := fun y z => by
    have hz : -z.1 ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg z.2.2, by linarith [z.2.1]⟩
    rw [alcoveSelfMap_interval (z := ⟨-z.1, hz⟩) rfl, intervalAlcoveHomeomorph.injective.eq_iff,
      Subtype.ext_iff]
    change y.1 = -z.1 ↔ _
    rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm]
  refine (alcoveTorusMap_eq_iff two_ne_zero).trans ?_
  simp only [Prod.ext_iff, key, intervalAlcoveHomeomorph.injective.eq_iff]
  tauto

/-- **`SP²(S¹)` is the Möbius band** (tom Dieck, *Transformation Groups*, Exercise
I.(2.19).11 (i)). -/
def closedMoebiusBandHomeomorph : ClosedMoebiusBand ≃ₜ SymmetricProduct (Fin 2) Circle := by
  have hc : Continuous moebiusSquareMap := continuous_alcoveTorusMap.comp
    (continuous_fst.prodMk (intervalAlcoveHomeomorph.continuous.comp continuous_snd))
  let f : ClosedMoebiusBand → SymmetricProduct (Fin 2) Circle :=
    Quot.lift moebiusSquareMap fun _ _ h => moebiusSquareMap_eq_iff.2 (.inr (.inl h))
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨?_, ?_⟩)
    (continuous_quot_lift _ hc)
  · rintro ⟨p⟩ ⟨q⟩ h
    obtain h | h | h := moebiusSquareMap_eq_iff.1 h
    · exact congrArg _ h
    · exact Quot.sound h
    · exact Eq.symm (Quot.sound (r := fun p q : I × Icc (-1 : ℝ) 1 =>
        p.1 = 0 ∧ q.1 = 1 ∧ q.2.1 = -p.2.1) h)
  · intro s
    obtain ⟨⟨t, v⟩, rfl⟩ := alcoveTorusMap_surjective two_ne_zero s
    exact ⟨Quot.mk _ (t, intervalAlcoveHomeomorph.symm v),
      congrArg (fun v => alcoveTorusMap (t, v)) (intervalAlcoveHomeomorph.apply_symm_apply v)⟩

theorem closedMoebiusBandHomeomorph_mk (p : I × Icc (-1 : ℝ) 1) :
    closedMoebiusBandHomeomorph (Quot.mk _ p) = moebiusSquareMap p := rfl

theorem symmetricProductDet_moebiusSquareMap (p : I × Icc (-1 : ℝ) 1) :
    symmetricProductDet 2 (moebiusSquareMap p) = Circle.exp (2 * Real.pi * p.1) :=
  symmetricProductDet_alcoveTorusMap two_ne_zero _

end TopComb
