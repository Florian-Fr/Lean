module

public import TopComb.Arrangement.ManyCells.Maximum
public import TopComb.Cuttings.CuttingLemma

/-!
# Points on lines as small cells

Every line of an arrangement in the plane is replaced by two parallel lines at the distance `ε` from
it. If `ε` is sufficiently small, then a point on `k ≥ 2` of the given lines lies in a cell of the
arrangement of the parallel lines that has at least `2 k` vertices, and different points lie in
different cells.

Let the point be the origin and let the lines be given by unit vectors. Each of the `2 k` parallel
lines close to the origin is given by a unit vector `v`, and contains the point `ε v`. This point
belongs to the closed cell. Starting from it, the parallel line is followed in the positive
direction until it leaves the closed cell; this happens at a vertex `ε (v + t J v)`, where `J` is
the rotation by a right angle and `t > 0`. The vector `v` can be recovered from the vertex, since
the norm of the vertex determines `t`.

## Main results

* `AffineArrangement.exists_normalized_form`: a line as the zero set of a form with a unit normal
  vector.
* `AffineArrangement.exists_cells_of_points`: **the cells that belong to points on at least two
  lines**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.1.
-/

@[expose] public section

open Module Filter Topology
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

/-- The euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A line in the plane is the zero set of an affine form with a normal vector of length one. -/
theorem exists_normalized_form (ℓ : AffineSubspace ℝ ℝ²) (h : finrank ℝ ℓ.direction = 1) :
    ∃ (f : ℝ² →ᵃ[ℝ] ℝ) (a b : ℝ), a ^ 2 + b ^ 2 = 1 ∧ (∀ v, f.linear v = a * v 0 + b * v 1) ∧
      ∀ x, x ∈ ℓ ↔ f x = 0 := by
  have hd : finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin
  have hne : (ℓ : Set ℝ²).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    rw [AffineSubspace.direction_bot, finrank_bot] at h
    omega
  obtain ⟨g, ⟨z, hz⟩, hg⟩ := Cuttings.exists_eq_setOf_eq_zero ℓ hne (by rw [h, hd])
  set a := g.linear (EuclideanSpace.single 0 1)
  set b := g.linear (EuclideanSpace.single 1 1)
  have h1 : ∀ v, g.linear v = a * v 0 + b * v 1 := fun v => by
    have h2 : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
        v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : 0 < a ^ 2 + b ^ 2 := by
    by_contra! h2
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    obtain ⟨y, hy⟩ := hne
    rw [hg] at hy
    have h3 := linear_sub g z y
    rw [h1, ha, hb, show g y = 0 from hy] at h3
    exact hz (by linarith)
  set c := (√(a ^ 2 + b ^ 2))⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 h2).ne'
  refine ⟨c • g, c * a, c * b, ?_, fun v => ?_, fun x => ?_⟩
  · rw [mul_pow, mul_pow, ← mul_add, hc, inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']
  · change c * g.linear v = _
    rw [h1]
    ring
  · change x ∈ (ℓ : Set ℝ²) ↔ c * g x = 0
    rw [hg, mul_eq_zero, or_iff_right hc0]
    rfl

/-- The point `v + t J v` for the unit vector `v = s (a, b)`. -/
private noncomputable def corner (a b s t : ℝ) : ℝ² := !₂[s * (a - t * b), s * (b + t * a)]

private theorem corner_zero (a b s t : ℝ) : corner a b s t 0 = s * (a - t * b) := by simp [corner]

private theorem corner_one (a b s t : ℝ) : corner a b s t 1 = s * (b + t * a) := by simp [corner]

/-- Unit vectors are determined by the vertices that are assigned to them. -/
private theorem eq_of_corner_eq {a b s t a' b' s' t' : ℝ} (h1 : a ^ 2 + b ^ 2 = 1)
    (h1' : a' ^ 2 + b' ^ 2 = 1) (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (ht : 0 < t) (ht' : 0 < t')
    (h : corner a b s t = corner a' b' s' t') : s * a = s' * a' ∧ s * b = s' * b' := by
  have h2 := congrArg (· 0) h
  have h3 := congrArg (· 1) h
  simp only [corner_zero, corner_one] at h2 h3
  have h4 : ∀ a b s t : ℝ, a ^ 2 + b ^ 2 = 1 → s ^ 2 = 1 →
      (s * (a - t * b)) ^ 2 + (s * (b + t * a)) ^ 2 = 1 + t ^ 2 := fun a b s t h h' => by
    linear_combination (a ^ 2 + b ^ 2) * (1 + t ^ 2) * h' + (1 + t ^ 2) * h
  have h5 : t ^ 2 = t' ^ 2 := by
    have h6 := h4 a b s t h1 hs
    rw [h2, h3, h4 a' b' s' t' h1' hs'] at h6
    linarith
  obtain rfl : t = t' := by
    rwa [sq_eq_sq₀ ht.le ht'.le] at h5
  have h7 : (1 + t ^ 2) ≠ 0 := by positivity
  constructor
  · refine mul_left_cancel₀ h7 ?_
    linear_combination h2 + t * h3
  · refine mul_left_cancel₀ h7 ?_
    linear_combination h3 - t * h2

/-- For numbers `α j`, `β j ≠ 0` with `α j ^ 2 + β j ^ 2 = 1` there is a number `t > 0` such that
`|α j + t β j| ≤ 1` for all `j`, with equality for some `j`. -/
private theorem exists_exit {κ : Type*} {T : Finset κ} (hT : T.Nonempty) {α β : κ → ℝ}
    (h1 : ∀ j ∈ T, α j ^ 2 + β j ^ 2 = 1) (h2 : ∀ j ∈ T, β j ≠ 0) :
    ∃ t > 0, (∀ j ∈ T, |α j + t * β j| ≤ 1) ∧ ∃ j ∈ T, |α j + t * β j| = 1 := by
  have hα : ∀ j ∈ T, |α j| < 1 := fun j hj => by
    rw [← sq_lt_one_iff_abs_lt_one]
    have := h1 j hj
    have := sq_pos_of_ne_zero (h2 j hj)
    linarith
  let e : κ → ℝ := fun j => if 0 < β j then (1 - α j) / β j else (-1 - α j) / β j
  have he : ∀ j ∈ T, 0 < e j ∧ (∀ t, 0 ≤ t → t ≤ e j → |α j + t * β j| ≤ 1) ∧
      |α j + e j * β j| = 1 := fun j hj => by
    obtain ⟨h3, h4⟩ := abs_lt.1 (hα j hj)
    by_cases h5 : 0 < β j
    · have h6 : e j = (1 - α j) / β j := ite_eq_left h5
      refine ⟨h6 ▸ div_pos (by linarith) h5, fun t ht ht' => ?_, ?_⟩
      · rw [h6, le_div_iff₀ h5] at ht'
        exact abs_le.2 ⟨by nlinarith, by linarith⟩
      · rw [h6, div_mul_cancel₀ _ h5.ne']
        simp
    · have h7 : β j < 0 := lt_of_le_of_ne (not_lt.1 h5) (h2 j hj)
      have h6 : e j = (-1 - α j) / β j := ite_eq_right h5
      refine ⟨h6 ▸ div_pos_of_neg_of_neg (by linarith) h7, fun t ht ht' => ?_, ?_⟩
      · rw [h6, le_div_iff_of_neg h7] at ht'
        exact abs_le.2 ⟨by linarith, by nlinarith⟩
      · rw [h6, div_mul_cancel₀ _ h7.ne]
        simp
  obtain ⟨j, hj, hmin⟩ := T.exists_min_image e hT
  exact ⟨e j, (he j hj).1, fun k hk => (he k hk).2.1 _ (he j hj).1.le (hmin k hk), j, hj,
    (he j hj).2.2⟩

/-! ### The doubled arrangement -/

/-- The sign `1` or `-1`. -/
private def side (c : Bool) : ℝ := bif c then 1 else -1

private theorem side_sq (c : Bool) : side c ^ 2 = 1 := by cases c <;> simp [side]

/-- The lines parallel to the lines `f i = 0`. -/
private noncomputable def doubled {ι : Type*} (f : ι → ℝ² →ᵃ[ℝ] ℝ) (ε : ℝ) :
    ι × Bool → ℝ² →ᵃ[ℝ] ℝ := fun q => f q.1 - AffineMap.const ℝ ℝ² (ε * side q.2)

variable {ι : Type*} {f : ι → ℝ² →ᵃ[ℝ] ℝ} {a b : ι → ℝ}

private theorem doubled_apply (ε : ℝ) (q : ι × Bool) (x : ℝ²) :
    doubled f ε q x = f q.1 x - ε * side q.2 := rfl

private theorem doubled_add (ε : ℝ) (q : ι × Bool) (p w : ℝ²) :
    doubled f ε q (p + ε • w) = f q.1 p + ε * ((f q.1).linear w - side q.2) := by
  rw [doubled_apply, map_add_smul]
  ring

private theorem eventually_sign {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), SignType.sign (c + ε * d) = SignType.sign c := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_sign_add hc d
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact h ε (by rw [abs_of_pos hε.1]; exact hε.2.le)

section Lines

variable (h1 : ∀ i, a i ^ 2 + b i ^ 2 = 1) (hl : ∀ i v, (f i).linear v = a i * v 0 + b i * v 1)
  (hinj : Function.Injective fun i => hyperplane (f i))
include h1 hl hinj

/-- Different lines through a point are not parallel. -/
private theorem det_ne_zero {i j : ι} (hij : i ≠ j) {p : ℝ²} (hi : f i p = 0) (hj : f j p = 0) :
    a i * b j - b i * a j ≠ 0 := by
  intro h
  refine hij (hinj ?_)
  -- the unit vectors are parallel
  have h2 : ∀ x, f j x = (a i * a j + b i * b j) * f i x := fun x => by
    have h3 := linear_sub (f i) x p
    have h4 := linear_sub (f j) x p
    rw [hl, hi, sub_zero] at h3
    rw [hl, hj, sub_zero] at h4
    rw [← h3, ← h4]
    linear_combination (-(a j * (x - p) 0 + b j * (x - p) 1)) * h1 i -
      (b i * (x - p) 0 - a i * (x - p) 1) * h
  have h3 : (a i * a j + b i * b j) ≠ 0 := fun h3 => by
    have h4 : (a i * b j - b i * a j) ^ 2 + (a i * a j + b i * b j) ^ 2 = 1 := by
      linear_combination (a j ^ 2 + b j ^ 2) * h1 i + h1 j
    rw [h, h3] at h4
    norm_num at h4
  ext x
  change x ∈ hyperplane (f i) ↔ x ∈ hyperplane (f j)
  rw [mem_hyperplane, mem_hyperplane, h2, mul_eq_zero, or_iff_right h3]

omit h1 hinj in
/-- A point is determined by the values of two forms that are not parallel. -/
private theorem eq_of_apply_eq {i j : ι} (h : a i * b j - b i * a j ≠ 0) {x y : ℝ²}
    (hi : f i x = f i y) (hj : f j x = f j y) : x = y := by
  have h3 := linear_sub (f i) x y
  have h4 := linear_sub (f j) x y
  rw [hl, hi, sub_self] at h3
  rw [hl, hj, sub_self] at h4
  have h5 : (x - y) 0 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left h
    linear_combination b j * h3 - b i * h4
  have h6 : (x - y) 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left h
    linear_combination a i * h4 - a j * h3
  rw [← sub_eq_zero]
  ext k
  fin_cases k
  exacts [h5, h6]

variable [Fintype ι]

/-- **A point on `k ≥ 2` lines** lies in a cell of the doubled arrangement with at least `2 k`
vertices. -/
private theorem eventually_two_mul_card_le {p : ℝ²} (hp : 2 ≤ (zeroIndices f p).card) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * (zeroIndices f p).card ≤
      (cellFaces (doubled f ε) 0 (signVector (doubled f ε) p)).ncard := by
  classical
  -- the vertices
  have key : ∀ q : ι × Bool, ∃ t : ℝ, q.1 ∈ zeroIndices f p → 0 < t ∧
      (∀ j ∈ zeroIndices f p, |(f j).linear (corner (a q.1) (b q.1) (side q.2) t)| ≤ 1) ∧
      ∃ j ∈ zeroIndices f p, j ≠ q.1 ∧
        |(f j).linear (corner (a q.1) (b q.1) (side q.2) t)| = 1 := by
    rintro ⟨i, c⟩
    by_cases hi : i ∈ zeroIndices f p
    · have hs := side_sq c
      have h2 : ∀ j t, (f j).linear (corner (a i) (b i) (side c) t) =
          side c * (a i * a j + b i * b j) + t * (side c * (a i * b j - b i * a j)) :=
        fun j t => by
          rw [hl, corner_zero, corner_one]
          ring
      obtain ⟨t, ht, h3, j, hj, h4⟩ := exists_exit (T := (zeroIndices f p).erase i)
        (α := fun j => side c * (a i * a j + b i * b j))
        (β := fun j => side c * (a i * b j - b i * a j))
        (by rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega)
        (fun j _ => by
          linear_combination ((a i ^ 2 + b i ^ 2) * (a j ^ 2 + b j ^ 2)) * hs +
            (a j ^ 2 + b j ^ 2) * h1 i + h1 j)
        (fun j hj => mul_ne_zero (fun h => by rw [h] at hs; norm_num at hs)
          (det_ne_zero h1 hl hinj (Finset.ne_of_mem_erase hj).symm (mem_zeroIndices.1 hi)
            (mem_zeroIndices.1 (Finset.mem_of_mem_erase hj))))
      refine ⟨t, fun _ => ⟨ht, fun j hj => ?_, j, Finset.mem_of_mem_erase hj,
        Finset.ne_of_mem_erase hj, by rw [h2]; exact h4⟩⟩
      by_cases hji : j = i
      · subst hji
        rw [h2]
        have h5 : side c * (a j * a j + b j * b j) + t * (side c * (a j * b j - b j * a j)) =
            side c := by linear_combination side c * h1 j
        rw [h5]
        cases c <;> simp [side]
      · rw [h2]
        exact h3 j (Finset.mem_erase.2 ⟨hji, hj⟩)
    · exact ⟨0, fun h => absurd h hi⟩
  choose t ht using key
  let W : ι × Bool → ℝ² := fun q => corner (a q.1) (b q.1) (side q.2) (t q)
  -- the lines that do not contain `p`
  have hfar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, f j p ≠ 0 → (∀ c, SignType.sign (doubled f ε (j, c) p) =
      SignType.sign (f j p)) ∧ ∀ c q, SignType.sign (doubled f ε (j, c) (p + ε • W q)) =
        SignType.sign (f j p) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : f j p = 0
    · exact .of_forall fun ε h => absurd hj h
    · have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, SignType.sign (doubled f ε (j, c) p) =
          SignType.sign (f j p) := eventually_all.2 fun c => by
        filter_upwards [eventually_sign hj (-side c)] with ε hε
        rw [doubled_apply, ← hε]
        congr 1
        ring
      have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c q, SignType.sign (doubled f ε (j, c) (p + ε • W q)) =
          SignType.sign (f j p) := eventually_all.2 fun c => eventually_all.2 fun q => by
        filter_upwards [eventually_sign hj ((f j).linear (W q) - side c)] with ε hε
        rw [doubled_add]
        exact hε
      filter_upwards [h2, h3] with ε h2 h3 _ using ⟨h2, h3⟩
  filter_upwards [hfar, self_mem_nhdsWithin] with ε hfar hε
  have hε : 0 < ε := hε
  -- the values at the vertices on the lines through `p`
  have hval : ∀ q j c, j ∈ zeroIndices f p →
      doubled f ε (j, c) (p + ε • W q) = ε * ((f j).linear (W q) - side c) := fun q j c hj => by
    rw [doubled_add, mem_zeroIndices.1 hj, zero_add]
  have hself : ∀ q : ι × Bool, (f q.1).linear (W q) = side q.2 := fun q => by
    rw [hl]
    change _ * corner _ _ _ _ 0 + _ * corner _ _ _ _ 1 = _
    rw [corner_zero, corner_one]
    linear_combination side q.2 * h1 q.1
  -- each vertex lies on two lines that are not parallel
  have htwo : ∀ q : ι × Bool, q.1 ∈ zeroIndices f p → ∃ j c, a q.1 * b j - b q.1 * a j ≠ 0 ∧
      doubled f ε q (p + ε • W q) = 0 ∧ doubled f ε (j, c) (p + ε • W q) = 0 := fun q hq => by
    obtain ⟨-, -, j, hj, hne, h2⟩ := ht q hq
    have h3 : ∃ c, (f j).linear (W q) = side c := by
      rcases eq_or_eq_neg_of_abs_eq h2 with h2 | h2
      · exact ⟨true, h2⟩
      · exact ⟨false, h2⟩
    obtain ⟨c, h3⟩ := h3
    refine ⟨j, c, det_ne_zero h1 hl hinj hne.symm (mem_zeroIndices.1 hq) (mem_zeroIndices.1 hj),
      ?_, ?_⟩
    · exact (hval q q.1 q.2 hq).trans (by rw [hself, sub_self, mul_zero])
    · rw [hval q j c hj, h3, sub_self, mul_zero]
  have huniq : ∀ q : ι × Bool, q.1 ∈ zeroIndices f p → ∀ x,
      (∀ r, doubled f ε r (p + ε • W q) = 0 → doubled f ε r x = 0) → x = p + ε • W q := by
    intro q hq x hx
    obtain ⟨j, c, hdet, h2, h3⟩ := htwo q hq
    refine eq_of_apply_eq hl hdet ?_ ?_
    · have h4 := hx _ h2
      rw [doubled_apply] at h2 h4
      linarith
    · have h4 := hx _ h3
      rw [doubled_apply] at h3 h4
      linarith
  rw [← show ((zeroIndices f p) ×ˢ (Finset.univ : Finset Bool)).card =
    2 * (zeroIndices f p).card by rw [Finset.card_product, Finset.card_univ, Fintype.card_bool,
      mul_comm], ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun q => signVector (doubled f ε) (p + ε • W q))
    (fun q hq => ?_) (fun q hq q' hq' he => ?_) (Set.toFinite _)
  · have hq := (Finset.mem_product.1 (Finset.mem_coe.1 hq)).1
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · rintro ⟨j, c⟩ hjc
      have hjc := fun h => hjc (signVector_eq_zero_iff.2 h)
      by_cases hj : f j p = 0
      · have h2 := (ht q hq).2.1 j (mem_zeroIndices.2 hj)
        have h3 := hval q j c (mem_zeroIndices.2 hj)
        rw [h3] at hjc
        change SignType.sign _ = SignType.sign _
        rw [h3, doubled_apply, hj]
        obtain ⟨h4, h5⟩ := abs_le.1 h2
        change -1 ≤ (f j).linear (W q) at h4
        change (f j).linear (W q) ≤ 1 at h5
        have h6 := right_ne_zero_of_mul hjc
        cases c
        · have h7 : 0 < (f j).linear (W q) - side false := by
            refine lt_of_le_of_ne ?_ h6.symm
            simp only [side, Bool.cond_false]
            linarith
          rw [sign_pos (mul_pos hε h7), sign_pos (by simpa [side] using hε)]
        · have h7 : (f j).linear (W q) - side true < 0 := by
            refine lt_of_le_of_ne ?_ h6
            simp only [side, Bool.cond_true]
            linarith
          rw [sign_neg (mul_neg_of_pos_of_neg hε h7), sign_neg (by simpa [side] using hε)]
      · exact ((hfar j hj).2 c q).trans ((hfar j hj).1 c).symm
    · rw [faceDim, Submodule.finrank_eq_zero, eq_bot_iff]
      intro v hv
      have h2 : p + ε • W q ∈ faceSpan (doubled f ε) (signVector (doubled f ε) (p + ε • W q)) :=
        faceSet_subset_faceSpan rfl
      have h3 := AffineSubspace.vadd_mem_of_mem_direction hv h2
      have h4 := huniq q hq _ fun r hr => mem_faceSpan.1 h3 r (signVector_eq_zero_iff.2 hr)
      simpa using h4
  · have hq := (Finset.mem_product.1 (Finset.mem_coe.1 hq)).1
    have hq' := (Finset.mem_product.1 (Finset.mem_coe.1 hq')).1
    have h2 := huniq q hq (p + ε • W q') fun r hr => signVector_eq_zero_iff.1
      ((congrFun he r).symm.trans (signVector_eq_zero_iff.2 hr))
    have h3 : W q' = W q := smul_right_injective _ hε.ne' (add_left_cancel h2)
    obtain ⟨h4, h5⟩ := eq_of_corner_eq (h1 _) (h1 _) (side_sq _) (side_sq _) (ht q' hq').1
      (ht q hq).1 h3
    have hs := side_sq q.2
    have hs' := side_sq q'.2
    have h6 : q'.1 = q.1 := by
      by_contra hne
      have hs0 : side q'.2 * side q.2 ≠ 0 := mul_ne_zero
        (fun h => by rw [h] at hs'; norm_num at hs') fun h => by rw [h] at hs; norm_num at hs
      refine det_ne_zero h1 hl hinj hne (mem_zeroIndices.1 hq') (mem_zeroIndices.1 hq)
        ((mul_eq_zero.1 ?_).resolve_left hs0)
      linear_combination (side q.2 * b q.1) * h4 - (side q.2 * a q.1) * h5
    rw [h6] at h4 h5
    have h7 : side q'.2 = side q.2 := by
      linear_combination a q.1 * h4 + b q.1 * h5 - (side q'.2 - side q.2) * h1 q.1
    refine Prod.ext h6.symm ?_
    revert h7
    cases q.2 <;> cases q'.2 <;> norm_num [side]

/-- **Points on lines as cells.** The lines `f i = 0` are different, and the forms have normal
vectors `(a i, b i)` of length one. For each finite set `P` of points that lie on at least two of
the lines there are an arrangement of `2 n` lines and different cells of this arrangement for the
points of `P`, such that the cell of a point on `k` of the given lines has at least `2 k`
vertices. -/
theorem exists_cells_of_points (P : Finset ℝ²) (hP : ∀ p ∈ P, 2 ≤ (zeroIndices f p).card) :
    ∃ (F : ι × Bool → ℝ² →ᵃ[ℝ] ℝ) (c : ℝ² → ι × Bool → SignType), Set.InjOn c P ∧
      (∀ p ∈ P, c p ∈ regions F) ∧
        ∀ p ∈ P, 2 * (zeroIndices f p).card ≤ (cellFaces F 0 (c p)).ncard := by
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ P, 2 * (zeroIndices f p).card ≤
      (cellFaces (doubled f ε) 0 (signVector (doubled f ε) p)).ncard :=
    (eventually_all_finset P).2 fun p hp => eventually_two_mul_card_le h1 hl hinj (hP p hp)
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ j, f j p ≠ 0 → ∀ c,
      SignType.sign (doubled f ε (j, c) p) = SignType.sign (f j p) := by
    refine (eventually_all_finset P).2 fun p _ => eventually_all.2 fun j => ?_
    by_cases hj : f j p = 0
    · exact .of_forall fun ε h => absurd hj h
    · have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, SignType.sign (doubled f ε (j, c) p) =
          SignType.sign (f j p) := eventually_all.2 fun c => by
        filter_upwards [eventually_sign hj (-side c)] with ε hε
        rw [doubled_apply, ← hε]
        congr 1
        ring
      exact h4.mono fun ε h _ => h
  obtain ⟨ε, ⟨h2, h3⟩, hε⟩ := ((h2.and h3).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have h4 : ∀ p j, f j p = 0 → SignType.sign (doubled f ε (j, true) p) = -1 ∧
      SignType.sign (doubled f ε (j, false) p) = 1 := fun p j hj => by
    rw [doubled_apply, doubled_apply, hj, sign_eq_neg_one_iff, sign_eq_one_iff]
    simpa [side] using hε
  refine ⟨doubled f ε, signVector (doubled f ε), fun p hp p' hp' he => ?_, fun p hp => ?_, h2⟩
  · by_contra hne
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (hP p hp)
    rw [mem_zeroIndices] at hi hj
    have h5 : ∃ k, f k p = 0 ∧ f k p' ≠ 0 := by
      by_contra! h5
      exact hne (eq_of_apply_eq hl (det_ne_zero h1 hl hinj hij hi hj)
        (hi.trans (h5 i hi).symm) (hj.trans (h5 j hj).symm))
    obtain ⟨k, hk, hk'⟩ := h5
    have h6 := h3 p' hp' k hk'
    have h7 := (h6 true).trans (h6 false).symm
    have h8 := congrFun he (k, true)
    have h9 := congrFun he (k, false)
    change SignType.sign _ = SignType.sign _ at h8 h9
    rw [(h4 p k hk).1] at h8
    rw [(h4 p k hk).2] at h9
    rw [← h8, ← h9] at h7
    exact absurd h7 (by decide)
  · refine mem_regions_iff.2 ⟨⟨p, rfl⟩, ?_⟩
    rintro ⟨j, c⟩ h0
    change SignType.sign _ = 0 at h0
    by_cases hj : f j p = 0
    · cases c
      · rw [(h4 p j hj).2] at h0
        exact absurd h0 (by decide)
      · rw [(h4 p j hj).1] at h0
        exact absurd h0 (by decide)
    · rw [h3 p hp j hj c, sign_eq_zero_iff] at h0
      exact hj h0

end Lines

end TopComb.AffineArrangement
