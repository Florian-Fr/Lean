module

public import TopComb.TransformationGroups.SigmaHomology.PlumbingCoordinates
public import TopComb.TransformationGroups.KnotSpaceHalfBall
public import TopComb.TransformationGroups.KnotSpaceChart
public import TopComb.TransformationGroups.SigmaSpaceOrbit

/-!
# The orbit space of the plumbing is the half ball

For Exercise V.5 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 294: for `n ≥ 2`, `m ≥ 1` the plumbing `P^{2n}(A_m)` is an `O(n)`-space over the half ball
`D³₊`. The orbit map is an explicit map in the coordinates `(s, t, u)` of `PlumbingCoordinates`. The
orbit type is `O(n)/O(n)` over `m + 1` points of the spherical part `B` of the boundary,
`O(n)/O(n - 1)` over the other points of `B` and `O(n)/O(n - 2)` elsewhere; the boundary of the
plumbing is the part over the flat part `D²` of the boundary.
-/

@[expose] public section

noncomputable section

open MulAction Matrix Metric Set Function TopComb.PlumbingPlane

open scoped RealInnerProductSpace

namespace TopComb

variable {n m : ℕ}

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### The change of coordinates -/

namespace PlumbingPlane

/-- The square of the factor of the last two coordinates in `toHalf`. -/
def weight (K v : ℝ) : ℝ := (1 + |v|) * (max (1 - |v|) (1 / K) / 4)

/-- **The coordinates of the half ball**: `(v, t, u) ↦ (v + i c u, √(1 - v² - c² t²))`, where
`c² = (1 + |v|) max(1 - |v|, 1/K) / 4`. -/
def toHalf (K : ℝ) (q : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (⟨q.1, √(weight K q.1) * q.2.2⟩, √(1 - q.1 ^ 2 - weight K q.1 * q.2.1 ^ 2))

/-- The triples `(v, t, u)` corresponding to the points of the half ball. -/
def halfRegion (K : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | 0 ≤ q.2.1 ∧ q.2.1 ^ 2 ≤ 4 ∧ q.2.2 ^ 2 ≤ q.2.1 ^ 2 ∧ q.2.1 ^ 2 / 4 ≤ K * (1 - |q.1|)}

variable {K : ℝ} {q q' : ℝ × ℝ × ℝ}

theorem weight_pos (hK : 0 < K) (v : ℝ) : 0 < weight K v := by
  have : 0 < max (1 - |v|) (1 / K) := lt_max_of_lt_right (by positivity)
  unfold weight
  positivity

@[fun_prop]
theorem continuous_weight : Continuous (weight K) := by unfold weight; fun_prop

theorem continuous_toHalf : Continuous (toHalf K) := by
  refine Continuous.prodMk ?_ (by fun_prop)
  have : (fun q : ℝ × ℝ × ℝ => (⟨q.1, √(weight K q.1) * q.2.2⟩ : ℂ)) =
      fun q => (q.1 : ℂ) + ((√(weight K q.1) * q.2.2 : ℝ) : ℂ) * Complex.I := by
    funext q
    apply Complex.ext <;> simp
  rw [this]
  fun_prop

/-- The bound for the last coordinate, with the case of equality. -/
theorem weight_mul_le (hK : 0 < K) (hq : q ∈ halfRegion K) :
    weight K q.1 * q.2.1 ^ 2 ≤ 1 - q.1 ^ 2 ∧
      (weight K q.1 * q.2.1 ^ 2 = 1 - q.1 ^ 2 ↔
        q.2.1 ^ 2 = 4 ∨ q.2.1 ^ 2 / 4 = K * (1 - |q.1|)) := by
  obtain ⟨-, h₁, -, h₂⟩ := hq
  have h₀ : 0 < 1 + |q.1| := by positivity
  have e : 1 - q.1 ^ 2 - weight K q.1 * q.2.1 ^ 2 =
      (1 + |q.1|) * (1 - |q.1| - max (1 - |q.1|) (1 / K) * (q.2.1 ^ 2 / 4)) := by
    rw [weight, ← sq_abs q.1]
    ring
  have hc : 0 ≤ q.2.1 ^ 2 / 4 := by positivity
  have hc₁ : q.2.1 ^ 2 / 4 ≤ 1 := by linarith
  have h₄ : q.2.1 ^ 2 = 4 ↔ q.2.1 ^ 2 / 4 = 1 := by constructor <;> intro h <;> linarith
  rw [h₄, ← sub_nonneg, eq_comm, ← sub_eq_zero (a := 1 - q.1 ^ 2), e, mul_nonneg_iff_of_pos_left h₀,
    mul_eq_zero, or_iff_right h₀.ne', sub_nonneg, sub_eq_zero, eq_comm]
  clear e h₄
  generalize 1 - |q.1| = x at *
  generalize q.2.1 ^ 2 / 4 = c at *
  have hx₀ : 0 ≤ x := nonneg_of_mul_nonneg_right (hc.trans h₂) hK
  have hKK : K * (1 / K) = 1 := mul_one_div_cancel hK.ne'
  rcases le_total (1 / K) x with h | h
  · rw [max_eq_left h]
    have : 1 ≤ K * x := hKK ▸ mul_le_mul_of_nonneg_left h hK.le
    have hx₁ : 0 < x := (by positivity : 0 < 1 / K).trans_le h
    refine ⟨by nlinarith, fun h' => .inl ?_, ?_⟩
    · exact mul_left_cancel₀ hx₁.ne' (h'.trans (mul_one x).symm)
    · rintro (rfl | h')
      · exact mul_one x
      · rw [le_antisymm hc₁ (h' ▸ this), mul_one]
  · rw [max_eq_right h, one_div_mul_eq_div, div_le_iff₀' hK, div_eq_iff hK.ne', mul_comm x]
    refine ⟨h₂, .inr, ?_⟩
    rintro (rfl | h')
    · exact le_antisymm h₂ (hKK ▸ mul_le_mul_of_nonneg_left h hK.le)
    · exact h'

theorem sqNorm_toHalf (hK : 0 < K) (hq : q ∈ halfRegion K) :
    sqNorm (toHalf K q) = 1 - weight K q.1 * (q.2.1 ^ 2 - q.2.2 ^ 2) := by
  have h := (weight_mul_le hK hq).1
  rw [sqNorm, toHalf, Real.sq_sqrt (by linarith), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_mk]
  have h₁ := Real.mul_self_sqrt (weight_pos hK q.1).le
  linear_combination q.2.2 ^ 2 * h₁

theorem injOn_toHalf (hK : 0 < K) : InjOn (toHalf K) (halfRegion K) := by
  rintro q hq q' hq' h
  have h₁ : q.1 = q'.1 := congrArg (fun p => p.1.re) h
  have h₂ : √(weight K q.1) * q.2.2 = √(weight K q'.1) * q'.2.2 := congrArg (fun p => p.1.im) h
  have h₃ : √(1 - q.1 ^ 2 - weight K q.1 * q.2.1 ^ 2) =
    √(1 - q'.1 ^ 2 - weight K q'.1 * q'.2.1 ^ 2) := congrArg Prod.snd h
  have h₄ := weight_pos hK q'.1
  rw [Real.sqrt_inj (by linarith [(weight_mul_le hK hq).1])
    (by linarith [(weight_mul_le hK hq').1]), h₁] at h₃
  rw [h₁] at h₂
  have h₅ : q.2.1 ^ 2 = q'.2.1 ^ 2 := mul_left_cancel₀ h₄.ne' (by linarith)
  exact Prod.ext h₁ (Prod.ext ((pow_left_inj₀ hq.1 hq'.1 two_ne_zero).1 h₅)
    (mul_left_cancel₀ (Real.sqrt_pos.2 h₄).ne' h₂))

theorem exists_toHalf_eq (hK : 0 < K) (p : HalfBall) : ∃ q ∈ halfRegion K, toHalf K q = p.1 := by
  obtain ⟨⟨⟨v, w⟩, z⟩, h, hz⟩ := p
  have h : ‖(⟨v, w⟩ : ℂ)‖ ^ 2 + z ^ 2 ≤ 1 := h
  have hz : 0 ≤ z := hz
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk] at h
  have h₀ := weight_pos hK v
  have h₁ : 0 ≤ (1 - v ^ 2 - z ^ 2) / weight K v := div_nonneg (by nlinarith) h₀.le
  have h₂ := Real.sq_sqrt h₁
  have h₃ : weight K v * ((1 - v ^ 2 - z ^ 2) / weight K v) = 1 - v ^ 2 - z ^ 2 :=
    mul_div_cancel₀ _ h₀.ne'
  have hv : |v| ≤ 1 := (sq_le_one_iff_abs_le_one v).1 (by nlinarith)
  have h₄ : weight K v * ((1 - v ^ 2 - z ^ 2) / weight K v) ≤ (1 + |v|) * (1 - |v|) := by
    rw [h₃, ← sq_abs v]
    nlinarith
  generalize (1 - v ^ 2 - z ^ 2) / weight K v = c at *
  have h₅ : max (1 - |v|) (1 / K) * (c / 4) ≤ 1 - |v| := by
    refine le_of_mul_le_mul_left (?_ : (1 + |v|) * _ ≤ (1 + |v|) * _) (by positivity)
    refine le_trans (le_of_eq ?_) h₄
    rw [weight]
    ring
  have hc : 0 ≤ c / 4 := by linarith
  have h₆ := (mul_le_mul_of_nonneg_right (le_max_left (1 - |v|) (1 / K)) hc).trans h₅
  have h₇ := (mul_le_mul_of_nonneg_right (le_max_right (1 - |v|) (1 / K)) hc).trans h₅
  rw [one_div_mul_eq_div, div_le_iff₀' hK] at h₇
  have hs := Real.sqrt_pos.2 h₀
  refine ⟨(v, √c, w / √(weight K v)), ⟨Real.sqrt_nonneg _, ?_, ?_, ?_⟩, Prod.ext ?_ ?_⟩
  · change √c ^ 2 ≤ 4
    rw [h₂]
    rcases (sub_nonneg.2 hv).eq_or_lt with h₈ | h₈
    · rw [← h₈, mul_zero] at h₇
      linarith
    · linarith [(mul_le_iff_le_one_right h₈).1 h₆]
  · change (w / √(weight K v)) ^ 2 ≤ √c ^ 2
    rw [h₂, div_pow, Real.sq_sqrt h₀.le, div_le_iff₀ h₀]
    nlinarith
  · change √c ^ 2 / 4 ≤ K * (1 - |v|)
    rwa [h₂]
  · change (⟨v, √(weight K v) * (w / √(weight K v))⟩ : ℂ) = ⟨v, w⟩
    rw [mul_div_cancel₀ _ hs.ne']
  · change √(1 - v ^ 2 - weight K v * √c ^ 2) = z
    rw [h₂, h₃, sub_sub_cancel, Real.sqrt_sq hz]

end PlumbingPlane

/-! ### The orbit map -/

namespace Plumbing

open HalfBall

/-- The number `K = 3m/2 + 1`. -/
def width (m : ℕ) : ℝ := 3 * m / 2 + 1

theorem width_pos (m : ℕ) : 0 < width m := by unfold width; positivity

/-- The change of the first coordinate `s ↦ (s - 3(m-1)/2) / K`. -/
def rescale (m : ℕ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := ((q.1 - 3 * (m - 1) / 2) / width m, q.2)

theorem width_mul (m : ℕ) (q : ℝ × ℝ × ℝ) : width m * (1 - |(rescale m q).1|) =
    3 * m / 2 + 1 - |q.1 - 3 * (m - 1) / 2| := by
  have h := width_pos m
  rw [rescale, abs_div, abs_of_pos h, mul_sub, mul_div_cancel₀ _ h.ne', mul_one, width]

theorem rescale_mem {q : ℝ × ℝ × ℝ} : rescale m q ∈ halfRegion (width m) ↔ q ∈ region m := by
  rw [halfRegion, mem_ofPred_eq, width_mul, region, mem_ofPred_eq, le_sub_comm]
  rfl

theorem rescale_mem_coord (z : Plumbing n m) : rescale m (coord z) ∈ halfRegion (width m) :=
  rescale_mem.2 (coord_mem z)

/-- **The orbit map** of the plumbing onto the half ball `D³₊`. -/
def orbitMap : C(Plumbing n m, HalfBall) where
  toFun z := ⟨toHalf (width m) (rescale m (coord z)), by
    rw [sqNorm_toHalf (width_pos m) (rescale_mem_coord z)]
    have := mul_nonneg (weight_pos (width_pos m) (rescale m (coord z)).1).le
      (sub_nonneg.2 (rescale_mem_coord z).2.2.1)
    linarith, Real.sqrt_nonneg _⟩
  continuous_toFun := by
    have h : Continuous fun z : Plumbing n m => rescale m (coord z) := by
      unfold rescale
      fun_prop
    exact (continuous_toHalf.comp h).subtype_mk _

theorem orbitMap_eq_iff {z w : Plumbing n m} : orbitMap z = orbitMap w ↔ coord z = coord w := by
  refine ⟨fun h => ?_, fun h => Subtype.ext (by change toHalf _ _ = toHalf _ _; rw [h])⟩
  have h₁ := injOn_toHalf (width_pos m) (rescale_mem_coord z) (rescale_mem_coord w)
    (congrArg Subtype.val h)
  have h₂ := congrArg Prod.fst h₁
  exact Prod.ext (sub_left_injective ((div_left_inj₀ (width_pos m).ne').1 h₂))
    (congrArg (fun q => q.2) h₁)

theorem surjective_orbitMap (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Surjective (orbitMap : Plumbing n m → HalfBall) := fun p => by
  obtain ⟨⟨v, q⟩, hq, hp⟩ := exists_toHalf_eq (width_pos m) p
  have h : rescale m (v * width m + 3 * (m - 1) / 2, q) = (v, q) := by
    rw [rescale, add_sub_cancel_right, mul_div_cancel_right₀ _ (width_pos m).ne']
  obtain ⟨z, hz⟩ := exists_coord_eq hn hm (rescale_mem.1 (h ▸ hq))
  exact ⟨z, Subtype.ext (by change toHalf _ (rescale m (coord z)) = _; rw [hz, h, hp])⟩

/-- **The points over the spherical part of the boundary.** -/
theorem orbitMap_mem_cap {z : Plumbing n m} :
    orbitMap z ∈ cap ↔ (coord z).2.2 ^ 2 = (coord z).2.1 ^ 2 := by
  change sqNorm (toHalf _ _) = 1 ↔ _
  rw [sqNorm_toHalf (width_pos m) (rescale_mem_coord z), sub_eq_self, mul_eq_zero,
    or_iff_right (weight_pos (width_pos m) _).ne', sub_eq_zero, eq_comm]
  rfl

/-- **The points over the flat part of the boundary** are those of the boundary of the
plumbing. -/
theorem orbitMap_mem_flat {z : Plumbing n m} : orbitMap z ∈ flat ↔ z ∈ plumbingBoundary n m := by
  obtain ⟨h₁, h₂⟩ := weight_mul_le (width_pos m) (rescale_mem_coord z)
  obtain ⟨p, rfl⟩ := surjective_mk z
  have e : orbitMap (mk p) ∈ flat ↔ p.2.tau ^ 2 = 4 ∨
      |3 * ((p.1 : ℕ) : ℝ) + p.2.sigma - 3 * (m - 1) / 2| =
        3 * m / 2 + 1 - p.2.tau ^ 2 / 4 := by
    change √(_ - _) = 0 ↔ _
    rw [Real.sqrt_eq_zero (sub_nonneg.2 h₁), sub_eq_zero, eq_comm, h₂, width_mul, eq_sub_iff_add_eq,
      eq_sub_iff_add_eq, add_comm (|_|)]
    rfl
  have h₃ := sig_le p.2.height_sq_add (norm_nonneg _) p.2.len_nonneg p.2.len_le_one
  have h₄ := sig_le p.2.reflect.height_sq_add (norm_nonneg _) p.2.reflect.len_nonneg
    p.2.reflect.len_le_one
  have h₅ : p.2.tau ^ 2 = 4 ↔ _ :=
    tau_sq_eq_iff p.2.height_sq_add (norm_nonneg _) p.2.len_nonneg p.2.len_le_one
  change p.2.sigma ≤ 5 / 2 - p.2.tau ^ 2 / 4 ∧ (p.2.sigma = 5 / 2 - p.2.tau ^ 2 / 4 ↔ _) at h₃
  change p.2.reflect.sigma ≤ 5 / 2 - p.2.reflect.tau ^ 2 / 4 ∧
    (p.2.reflect.sigma = 5 / 2 - p.2.reflect.tau ^ 2 / 4 ↔ _) at h₄
  rw [TangentDisk.sigma_reflect, TangentDisk.tau_reflect, TangentDisk.len_reflect,
    TangentDisk.height_reflect] at h₄
  rw [e, mk_mem_plumbingBoundary_iff, TangentDisk.isUnit_iff_len, h₅]
  have hi : ((p.1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.1.2
  have hi₀ : (0 : ℝ) ≤ (p.1 : ℕ) := Nat.cast_nonneg _
  have h₆ := TangentDisk.abs_height_le p.2
  have h₁₁ : p.2.tau ^ 2 ≤ 4 :=
    tau_sq_le (norm_nonneg p.2.base) p.2.len_nonneg p.2.len_le_one
  constructor
  · rintro (⟨h, h', h''⟩ | h)
    · exact ⟨h, fun _ => h', fun _ => h''⟩
    · rcases le_total 0 (3 * ((p.1 : ℕ) : ℝ) + p.2.sigma - 3 * (m - 1) / 2) with h₇ | h₇
      · rw [abs_of_nonneg h₇] at h
        obtain ⟨hr, ha⟩ := h₃.2.1 (by linarith)
        refine ⟨hr, fun h₈ => ?_, fun _ => by linarith⟩
        have : ((p.1 : ℕ) : ℝ) + 1 < m := by exact_mod_cast h₈
        linarith
      · rw [abs_of_nonpos h₇] at h
        obtain ⟨hr, ha⟩ := h₄.2.1 (by linarith)
        refine ⟨hr, fun _ => by linarith, fun h₈ => ?_⟩
        have : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast h₈
        linarith
  · rintro ⟨hr, h₇, h₈⟩
    by_cases ha : -(4 / 5) ≤ p.2.height
    · by_cases ha' : p.2.height ≤ 4 / 5
      · exact .inl ⟨hr, ha, ha'⟩
      · have h₉ : ((p.1 : ℕ) : ℝ) = 0 := by
          exact_mod_cast Nat.eq_zero_of_not_pos fun h => ha' (h₈ h)
        have h₁₀ := h₄.2.2 ⟨hr, by linarith⟩
        right
        rw [h₉, abs_of_nonpos] <;> linarith
    · have h₉ : ((p.1 : ℕ) : ℝ) + 1 = m := by
        have := not_lt.1 fun h => ha (h₇ h)
        exact_mod_cast le_antisymm p.1.2 this
      have h₁₀ := h₃.2.2 ⟨hr, by linarith⟩
      right
      rw [abs_of_nonneg] <;> linarith

/-! ### The orbit types -/

theorem stabilizer_mk (p : PlumbingPieces n m) : stabilizer (orthogonalGroup (Fin n) ℝ) (mk p) =
    stabilizer (orthogonalGroup (Fin n) ℝ) ((p.2.base, p.2.val.2.2) : FramePair n) := by
  ext A
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_mk, mk_eq_iff]
  constructor
  · rintro (h | h | h)
    · exact congrArg (fun q : PlumbingPieces n m => (q.2.base, q.2.val.2.2)) h
    · exact absurd h.1 (Nat.succ_ne_self _)
    · exact absurd h.1 (Nat.succ_ne_self _)
  · intro h
    have h₁ : A • p.2.val.1.2 = p.2.val.1.2 := congrArg Prod.fst h
    have h₂ : A • p.2.val.2.2 = p.2.val.2.2 := congrArg Prod.snd h
    exact .inl (Prod.ext rfl (TangentDisk.val_injective (Prod.ext (Prod.ext rfl h₁)
      (Prod.ext rfl h₂))))

/-- The points of the half ball under the fixed points of `O(n)`. -/
def poles (n m : ℕ) : Set HalfBall :=
  orbitMap '' fixedPoints (orthogonalGroup (Fin n) ℝ) (Plumbing n m)

theorem orbitMap_mem_poles {z : Plumbing n m} :
    orbitMap z ∈ poles n m ↔ z ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) (Plumbing n m) := by
  refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
  rintro ⟨w, hw, h⟩
  obtain ⟨A, rfl⟩ := exists_smul_eq (orbitMap_eq_iff.1 h)
  rwa [hw A]

theorem mk_mem_fixedPoints_iff {p : PlumbingPieces n m} :
    mk p ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) (Plumbing n m) ↔
      p.2.base = 0 ∧ p.2.val.2.2 = 0 := by
  have h₁ : mk p ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) (Plumbing n m) ↔
      ∀ A : orthogonalGroup (Fin n) ℝ, A ∈ stabilizer (orthogonalGroup (Fin n) ℝ) (mk p) := Iff.rfl
  rw [h₁, stabilizer_mk]
  refine (pairGram_fst_eq_zero_iff _).symm.trans ?_
  change ‖p.2.base‖ ^ 2 + ‖p.2.val.2.2‖ ^ 2 = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero]

/-- **The orbit types of the plumbing.** -/
theorem orbitTypeOf_eq (hn : 2 ≤ n) (z : Plumbing n m) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) z = knotStructure n cap (poles n m) (orbitMap z) := by
  obtain ⟨p, rfl⟩ := surjective_mk z
  let M : FramePair n := (p.2.base, p.2.val.2.2)
  have h₀ : orbitTypeOf (orthogonalGroup (Fin n) ℝ) (mk p) = coneStructure n (pairGram M) :=
    (congrArg OrbitType.mk (stabilizer_mk p)).trans (orbitTypeOf_framePair hn M)
  have h₁ : (pairGram M).1 = 0 ↔ orbitMap (mk p) ∈ poles n m := by
    rw [orbitMap_mem_poles, pairGram_fst_eq_zero_iff]
    change _ ↔ ∀ A : orthogonalGroup (Fin n) ℝ, A ∈ stabilizer (orthogonalGroup (Fin n) ℝ) (mk p)
    rw [stabilizer_mk]
    rfl
  have h₂ : ‖(pairGram M).2‖ = (pairGram M).1 ↔ orbitMap (mk p) ∈ cap := by
    have e₁ : ‖(pairGram M).2‖ ^ 2 =
        (‖M.1‖ ^ 2 - ‖M.2‖ ^ 2) ^ 2 + (2 * ⟪M.1, M.2⟫) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      change Complex.normSq ⟨_, _⟩ = _
      rw [Complex.normSq_mk]
      ring
    have e₂ : (pairGram M).1 = ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2 := rfl
    have e₃ := max_pos ‖p.2.base‖
    rw [orbitMap_mem_cap]
    change _ ↔ ((-1) ^ (p.1 : ℕ) * p.2.kappa) ^ 2 = p.2.tau ^ 2
    rw [neg_one_pow_mul_sq, eq_comm (a := p.2.kappa ^ 2), ← sub_eq_zero (a := p.2.tau ^ 2),
      p.2.sub_kappa_sq, ← p.2.gram_det, mul_eq_zero, or_iff_right (by positivity),
      ← pow_left_inj₀ (norm_nonneg _) (by rw [e₂]; positivity) two_ne_zero, e₁, e₂]
    constructor <;> intro h
    · change ‖M.1‖ ^ 2 * ‖M.2‖ ^ 2 - ⟪M.1, M.2⟫ ^ 2 = 0
      linarith
    · change ‖M.1‖ ^ 2 * ‖M.2‖ ^ 2 - ⟪M.1, M.2⟫ ^ 2 = 0 at h
      linarith
  rw [h₀, coneStructure, knotStructure]
  classical exact if_congr h₁ rfl (if_congr h₂ rfl rfl)

/-- **The plumbing `P^{2n}(A_m)` as an `O(n)`-space over the half ball `D³₊`**. -/
def spaceOver (hn : 2 ≤ n) (hm : 1 ≤ m) :
    SpaceOver (knotStructure n cap (poles n m)) (Plumbing n m) where
  homeo := orbitHomeomorphOfFibers orbitMap
    (fun A z => orbitMap_eq_iff.2 (coord_smul A z))
    (fun _ _ h => exists_smul_eq (orbitMap_eq_iff.1 h)) (surjective_orbitMap hn hm)
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with | h z => ?_
    rw [orbitStructure_mk, orbitTypeOf_eq hn]
    rfl

/-- **The coordinates of the fixed points**: `s = 3 j - 3/2`, `t = u = 0`, `0 ≤ j ≤ m`. -/
theorem mem_fixedPoints_iff {z : Plumbing n m} :
    z ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) (Plumbing n m) ↔
      ∃ j ≤ m, coord z = (3 * (j : ℝ) - 3 / 2, 0, 0) := by
  obtain ⟨p, rfl⟩ := surjective_mk z
  have h := p.2.height_sq_add
  have hl := p.2.len_sq
  rw [mk_mem_fixedPoints_iff, coord_mk, pieceCoord]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h₁, norm_zero] at h
    have h₃ : p.2.val.2.1 = 0 := by
      have h₄ := p.2.mul_add_inner
      rw [h₁, inner_zero_left, add_zero, mul_eq_zero] at h₄
      refine h₄.resolve_left fun h₅ => ?_
      rw [h₅] at h
      norm_num at h
    have h₄ : p.2.len = 0 := by
      rw [h₂, h₃, norm_zero] at hl
      exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    have h₅ : fraction ‖p.2.base‖ = 0 := by rw [h₁, norm_zero, fraction, zero_div]
    have h₆ : p.2.tau = 0 := by rw [TangentDisk.tau, PlumbingPlane.tau, h₄, mul_zero, zero_mul]
    have h₇ : p.2.kappa = 0 := by rw [TangentDisk.kappa, h₃, mul_zero, zero_div]
    rw [h₆, h₇, mul_zero, TangentDisk.sigma, sig, h₄, h₅]
    rcases cases p.2.height_sq_add (norm_nonneg _) with h₈ | ⟨-, h₈, -⟩ | ⟨-, h₈, -⟩
    · rw [h₅] at h₈
      exact absurd h₈.2.2.2 (by norm_num)
    · refine ⟨p.1 + 1, p.1.2, Prod.ext ?_ rfl⟩
      rw [h₈]
      push_cast
      ring
    · refine ⟨p.1, p.1.2.le, Prod.ext ?_ rfl⟩
      rw [h₈]
      ring
  · rintro ⟨j, -, hj⟩
    have h₁ : 3 * ((p.1 : ℕ) : ℝ) + p.2.sigma = 3 * j - 3 / 2 := congrArg Prod.fst hj
    have h₂ : p.2.tau = 0 := congrArg (fun q => q.2.1) hj
    have h₃ := p.2.abs_sigma_le
    rw [h₂] at h₃
    have h₄ := abs_le.1 h₃
    have h₅ : |p.2.sigma| = 3 / 2 := by
      have h₆ : (j : ℕ) = p.1 ∨ (j : ℕ) = p.1 + 1 := by
        have h₇ : (j : ℝ) < (p.1 : ℕ) + 2 := by linarith
        have h₈ : ((p.1 : ℕ) : ℝ) < j + 1 := by linarith
        have h₉ : j < (p.1 : ℕ) + 2 := by exact_mod_cast h₇
        have h₁₀ : (p.1 : ℕ) < j + 1 := by exact_mod_cast h₈
        omega
      rcases h₆ with rfl | rfl
      · rw [show p.2.sigma = -(3 / 2) by linarith, abs_neg, abs_of_pos (by norm_num)]
      · push_cast at h₁
        rw [show p.2.sigma = 3 / 2 by linarith, abs_of_pos (by norm_num)]
    obtain ⟨h₆, h₇⟩ := eq_zero_of_tau_eq_zero h (norm_nonneg _) h₅ h₂
    rw [h₇] at hl
    exact ⟨norm_eq_zero.1 h₆, norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (by nlinarith [sq_nonneg p.2.val.2.1, sq_nonneg ‖p.2.val.2.2‖]))⟩

/-- **There are `m + 1` points of `D³₊` under the fixed points.** -/
theorem finite_poles_and_ncard (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (poles n m).Finite ∧ (poles n m).ncard = m + 1 := by
  have h₁ (j : Fin (m + 1)) :
      ∃ z : Plumbing n m, coord z = (3 * ((j : ℕ) : ℝ) - 3 / 2, 0, 0) := by
    have hj' : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    have hj₀ : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    refine exists_coord_eq hn hm ⟨le_rfl, by norm_num, le_rfl, ?_⟩
    exact abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  choose f hf using h₁
  have h₂ : poles n m = range fun j => orbitMap (f j) := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, hj, h⟩ := mem_fixedPoints_iff.1 hz
      exact ⟨⟨j, Nat.lt_succ_iff.2 hj⟩, orbitMap_eq_iff.2 ((hf _).trans h.symm)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, mem_fixedPoints_iff.2 ⟨j, Nat.lt_succ_iff.1 j.2, hf j⟩, rfl⟩
  have h₃ : Injective fun j => orbitMap (f j) := fun i j h => by
    have h := congrArg Prod.fst (((hf i).symm.trans (orbitMap_eq_iff.1 h)).trans (hf j))
    have h' : ((i : ℕ) : ℝ) = (j : ℕ) := by dsimp only at h; linarith
    exact Fin.ext (by exact_mod_cast h')
  rw [h₂]
  refine ⟨finite_range _, ?_⟩
  rw [ncard_eq_toFinset_card', toFinset_range, Finset.card_image_of_injective _ h₃,
    Finset.card_univ, Fintype.card_fin]

theorem poles_subset_cap : poles n m ⊆ cap := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨j, -, h⟩ := mem_fixedPoints_iff.1 hz
  rw [orbitMap_mem_cap, h]

/-- The points under the fixed points lie off the flat part of the boundary. -/
theorem pos_of_mem_poles {a : HalfBall} (ha : a ∈ poles n m) : 0 < a.1.2 := by
  obtain ⟨z, hz, rfl⟩ := ha
  refine lt_of_le_of_ne (orbitMap z).2.2 fun h => ?_
  have h₁ : z ∈ plumbingBoundary n m := orbitMap_mem_flat.1 h.symm
  obtain ⟨p, rfl⟩ := surjective_mk z
  obtain ⟨h₂, h₃⟩ := mk_mem_fixedPoints_iff.1 hz
  have h₄ := p.2.mul_add_inner
  have h₅ := p.2.height_sq_add
  have h₆ : p.2.val.2.1 ^ 2 + ‖p.2.val.2.2‖ ^ 2 = 1 := h₁ p rfl
  rw [h₂, inner_zero_left, add_zero] at h₄
  rw [h₂, norm_zero] at h₅
  rw [h₃, norm_zero] at h₆
  have h₇ : (p.2.height * p.2.val.2.1) ^ 2 = 1 := by
    rw [mul_pow, show p.2.height ^ 2 = 1 by linarith, show p.2.val.2.1 ^ 2 = 1 by linarith, one_mul]
  rw [h₄] at h₇
  norm_num at h₇

end Plumbing

end TopComb
