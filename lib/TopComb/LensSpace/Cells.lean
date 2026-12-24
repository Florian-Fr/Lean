module

public import TopComb.LensSpace.Sphere
public import TopComb.LensSpace.FreeCell
public import TopComb.GCW.Basic

/-!
# A cell structure on the unit sphere of a free representation of `ℤ/m`

The sphere `S(ℓ₁, …, ℓₙ) ⊆ ℂⁿ` with its free action of `ℤ/m` (`TopComb.LensSphere`) is a
`ℤ/m`-complex with one free cell `ℤ/m × Dᵈ` in each dimension `d = 0, …, 2n - 1`
(`TopComb.LensSphere.gcwComplex`). The skeleta are, for `j = 0, …, n - 1` and coordinates
`z₀, …, z_{n-1}`,

* `X_{2j-1} = {z | zᵢ = 0 for i ≥ j}`, the unit sphere of `ℂʲ`;
* `X_{2j} = {z | zᵢ = 0 for i > j, and zⱼ ∈ ℝ≥0 · μₘ}`, the join of `X_{2j-1}` and the group `μₘ`
  of the `m`-th roots of unity.

The `2j`-cell is `w ↦ (w, √(1 - |w|²), 0, …)` on the unit ball of `ℂʲ`, and the `(2j+1)`-cell is
`(w, t) ↦ (w, √(1 - |w|²) exp(2πit/m), 0, …)` with `t ∈ [0, 1]`.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti Set

namespace TopComb

section Angle

variable (m : ℕ) [NeZero m]

/-- The point `exp(2πit/m)` of the circle. -/
def rootAngle (t : ℝ) : Circle := Circle.exp (2 * Real.pi * (t / m))

omit [NeZero m] in
@[fun_prop]
theorem continuous_rootAngle : Continuous (rootAngle m) := by unfold rootAngle; fun_prop

omit [NeZero m] in
@[simp]
theorem rootAngle_zero : rootAngle m 0 = 1 := by simp [rootAngle]

omit [NeZero m] in
theorem rootAngle_add (s t : ℝ) : rootAngle m (s + t) = rootAngle m s * rootAngle m t := by
  rw [rootAngle, rootAngle, rootAngle, ← Circle.exp_add]
  congr 1
  ring

theorem rootAngle_intCast (b : ℤ) : rootAngle m b = ZMod.toCircle (b : ZMod m) := by
  refine Circle.ext ?_
  rw [ZMod.toCircle_intCast, rootAngle, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- Every point of the circle is `exp(2πib/m) exp(2πit/m)` with `b ∈ ℤ/m` and `t ∈ [0, 1)`. -/
theorem exists_eq_toCircle_mul_rootAngle (c : Circle) :
    ∃ b : ZMod m, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ c = ZMod.toCircle b * rootAngle m t := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  let u : ℝ := θ * m / (2 * Real.pi)
  refine ⟨(⌊u⌋ : ℤ), Int.fract u, Int.fract_nonneg u, Int.fract_lt_one u, ?_⟩
  rw [← rootAngle_intCast, ← rootAngle_add, Int.floor_add_fract, rootAngle]
  congr 1
  simp only [u]
  field_simp

/-- The representation `exp(2πib/m) exp(2πit/m)` with `b ∈ ℤ/m` and `t ∈ [0, 1)` is unique. -/
theorem eq_zero_of_toCircle_mul_rootAngle {b : ZMod m} {t t' : ℝ} (h0 : 0 ≤ t) (h1 : t < 1)
    (h0' : 0 ≤ t') (h1' : t' < 1) (h : ZMod.toCircle b * rootAngle m t = rootAngle m t') :
    b = 0 ∧ t = t' := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hb : ((b.val : ℤ) : ZMod m) = b := by simp
  rw [← hb, ← rootAngle_intCast, ← rootAngle_add, rootAngle, rootAngle, Circle.exp_eq_exp] at h
  obtain ⟨q, hq⟩ := h
  have hπ := Real.pi_pos
  have hq' : (b.val : ℝ) + t = t' + q * m := by
    have h2 : 2 * Real.pi * (((b.val : ℝ) + t) / m) = 2 * Real.pi * ((t' + q * m) / m) := by
      push_cast at hq
      rw [hq]
      field_simp
    have h3 := mul_left_cancel₀ (by positivity) h2
    field_simp at h3
    linarith
  have hv : (b.val : ℝ) + 1 ≤ m := by exact_mod_cast b.val_lt
  have hv0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have hq0 : q = 0 := by
    have h2 : (q : ℝ) < 1 := by
      by_contra! h
      nlinarith
    have h3 : (-1 : ℝ) < q := by
      by_contra! h
      nlinarith
    have h2' : q < 1 := by exact_mod_cast h2
    have h3' : -1 < q := by exact_mod_cast h3
    omega
  rw [hq0, Int.cast_zero, zero_mul, add_zero] at hq'
  have h4 : b.val = 0 := by
    have h5 : (b.val : ℝ) < 1 := by linarith
    have h6 : b.val < 1 := by exact_mod_cast h5
    omega
  refine ⟨(ZMod.val_eq_zero b).1 h4, ?_⟩
  rw [h4] at hq'
  simpa using hq'

end Angle

namespace LensSphere

variable {m k : ℕ} {ℓ : Fin (k + 1) → (ZMod m)ˣ}

section CellPoint

/-- The vector `(w₁, …, wⱼ, z, 0, …, 0)`. -/
def cellVector (k j : ℕ) (w : EuclideanSpace ℂ (Fin j)) (z : ℂ) :
    EuclideanSpace ℂ (Fin (k + 1)) :=
  WithLp.toLp 2 fun i ↦ if h : i.val < j then w ⟨i, h⟩ else if i.val = j then z else 0

variable {j : ℕ} (w : EuclideanSpace ℂ (Fin j)) (z : ℂ)

theorem cellVector_apply_of_lt {i : Fin (k + 1)} (h : i.val < j) :
    cellVector k j w z i = w ⟨i, h⟩ := dite_eq_left h

theorem cellVector_apply_self (h : j < k + 1) : cellVector k j w z ⟨j, h⟩ = z := by
  simp [cellVector]

theorem cellVector_apply_of_gt {i : Fin (k + 1)} (h : j < i.val) :
    cellVector k j w z i = 0 := by
  have h1 : ¬ i.val < j := by omega
  have h2 : i.val ≠ j := by omega
  simp [cellVector, h1, h2]

theorem norm_cellVector_sq (h : j < k + 1) : ‖cellVector k j w z‖ ^ 2 = ‖w‖ ^ 2 + ‖z‖ ^ 2 := by
  let g (i : ℕ) : ℝ := if h : i < j then ‖w ⟨i, h⟩‖ ^ 2 else if i = j then ‖z‖ ^ 2 else 0
  have h1 (i : Fin (k + 1)) : ‖cellVector k j w z i‖ ^ 2 = g i := by
    simp only [cellVector, g]
    split_ifs <;> simp
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_congr rfl fun i _ ↦ h1 i, Fin.sum_univ_eq_sum_range,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_iff.2 h)), Finset.sum_range_succ,
    EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g j]
  · congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.2
    · simp [g]
  · intro i _ hi
    have h2 : j + 1 ≤ i := by simpa using hi
    have h3 : ¬ i < j := by omega
    have h4 : i ≠ j := by omega
    simp [g, h3, h4]

theorem continuous_cellVector {T : Type*} [TopologicalSpace T] {f : T → EuclideanSpace ℂ (Fin j)}
    {g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ cellVector k j (f x) (g x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases h : i.val < j
  · simp only [h, dite_true]
    fun_prop
  · by_cases h' : i.val = j
    · simp only [h', lt_irrefl, dite_false, ite_true]
      fun_prop
    · simp only [h, h', dite_false, ite_false]
      fun_prop

/-- The point `(w, √(1 - |w|²) c, 0, …, 0)` of the sphere, for `|w| ≤ 1` and `|c| = 1`. -/
def cellPoint (ℓ : Fin (k + 1) → (ZMod m)ˣ) (hj : j < k + 1) (w : closedBall
    (0 : EuclideanSpace ℂ (Fin j)) 1) (c : Circle) : LensSphere m ℓ :=
  ofCoord (cellVector k j w (Real.sqrt (1 - ‖(w : EuclideanSpace ℂ (Fin j))‖ ^ 2) * c)) (by
    have hw : ‖(w : EuclideanSpace ℂ (Fin j))‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have h1 : 0 ≤ 1 - ‖(w : EuclideanSpace ℂ (Fin j))‖ ^ 2 := by
      nlinarith [norm_nonneg (w : EuclideanSpace ℂ (Fin j))]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_cellVector_sq _ _ hj, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h1]
    ring)

variable (hj : j < k + 1) (v : closedBall (0 : EuclideanSpace ℂ (Fin j)) 1) (c : Circle)

theorem coord_cellPoint_of_lt {i : Fin (k + 1)} (h : i.val < j) :
    (cellPoint ℓ hj v c).coord i = v.1 ⟨i, h⟩ := cellVector_apply_of_lt _ _ h

theorem coord_cellPoint_self : (cellPoint ℓ hj v c).coord ⟨j, hj⟩ =
    Real.sqrt (1 - ‖(v : EuclideanSpace ℂ (Fin j))‖ ^ 2) * c := cellVector_apply_self _ _ hj

theorem coord_cellPoint_of_gt {i : Fin (k + 1)} (h : j < i.val) :
    (cellPoint ℓ hj v c).coord i = 0 := cellVector_apply_of_gt _ _ h

theorem continuous_cellPoint {T : Type*} [TopologicalSpace T]
    {f : T → closedBall (0 : EuclideanSpace ℂ (Fin j)) 1} {g : T → Circle} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ cellPoint ℓ hj (f x) (g x) := by
  refine (toSphere ℓ).isInducing.continuous_iff.2 (continuous_induced_rng.2 ?_)
  exact continuous_cellVector (f := fun x ↦ ((f x : _) : EuclideanSpace ℂ (Fin j)))
    (g := fun x ↦ ((Real.sqrt (1 - ‖(f x : EuclideanSpace ℂ (Fin j))‖ ^ 2) : ℝ) : ℂ) * (g x : ℂ))
    (by fun_prop) (by fun_prop)

theorem coord_cellPoint_self_ne_zero (h : ‖(v : EuclideanSpace ℂ (Fin j))‖ < 1) :
    0 < Real.sqrt (1 - ‖(v : EuclideanSpace ℂ (Fin j))‖ ^ 2) := by
  refine Real.sqrt_pos.2 ?_
  nlinarith [norm_nonneg (v : EuclideanSpace ℂ (Fin j))]

end CellPoint

variable [NeZero m]

variable (ℓ) in
/-- The skeleton `X_{2j-1}`, the unit sphere of the first `j` coordinates. -/
def oddSkeleton (j : ℕ) : Set (LensSphere m ℓ) := {x | ∀ i : Fin (k + 1), j ≤ i.val → x.coord i = 0}

variable (ℓ) in
/-- The skeleton `X_{2j}`: the points of `X_{2j+1}` whose last coordinate has the argument of an
`m`-th root of unity. -/
def evenSkeleton (j : ℕ) : Set (LensSphere m ℓ) :=
  {x | x ∈ oddSkeleton ℓ (j + 1) ∧ ∀ i : Fin (k + 1), i.val = j →
    ∃ (b : ZMod m) (s : ℝ), 0 ≤ s ∧ x.coord i = s * ZMod.toCircle b}

theorem smul_mem_oddSkeleton {j : ℕ} (a : Multiplicative (ZMod m)) {x : LensSphere m ℓ}
    (hx : x ∈ oddSkeleton ℓ j) : a • x ∈ oddSkeleton ℓ j := fun i hi ↦ by
  rw [coord_smul, hx i hi, mul_zero]

theorem smul_mem_evenSkeleton {j : ℕ} (a : Multiplicative (ZMod m)) {x : LensSphere m ℓ}
    (hx : x ∈ evenSkeleton ℓ j) : a • x ∈ evenSkeleton ℓ j := by
  refine ⟨smul_mem_oddSkeleton a hx.1, fun i hi ↦ ?_⟩
  obtain ⟨b, s, hs, h⟩ := hx.2 i hi
  refine ⟨(ℓ i : ZMod m) * a.toAdd + b, s, hs, ?_⟩
  rw [coord_smul, h, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

theorem oddSkeleton_subset_evenSkeleton (j : ℕ) : oddSkeleton ℓ j ⊆ evenSkeleton ℓ j :=
  fun _ hx ↦ ⟨fun i hi ↦ hx i (by omega), fun i hi ↦ ⟨0, 0, le_rfl, by simp [hx i hi.ge]⟩⟩

theorem evenSkeleton_subset_oddSkeleton (j : ℕ) : evenSkeleton ℓ j ⊆ oddSkeleton ℓ (j + 1) :=
  fun _ hx ↦ hx.1

omit [NeZero m] in
theorem oddSkeleton_zero : oddSkeleton ℓ 0 = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦
    x.exists_coord_ne_zero.elim fun i hi ↦ hi (hx i (Nat.zero_le _))

omit [NeZero m] in
theorem oddSkeleton_eq_univ {j : ℕ} (hj : k + 1 ≤ j) : oddSkeleton ℓ j = univ :=
  eq_univ_of_forall fun _ i hi ↦ by omega

/-- Two translates of points of cells in the same dimension only agree if the points agree. -/
theorem cellPoint_injective {j : ℕ} (hj : j < k + 1) (a : Multiplicative (ZMod m))
    {v v' : closedBall (0 : EuclideanSpace ℂ (Fin j)) 1} {t t' : ℝ}
    (hv' : ‖(v' : EuclideanSpace ℂ (Fin j))‖ < 1) (h0 : 0 ≤ t) (h1 : t < 1) (h0' : 0 ≤ t')
    (h1' : t' < 1) (h : a • cellPoint ℓ hj v (rootAngle m t) = cellPoint ℓ hj v' (rootAngle m t')) :
    a = 1 ∧ v = v' ∧ t = t' := by
  have h2 := congrArg (fun y ↦ coord y ⟨j, hj⟩) h
  simp only [coord_smul, coord_cellPoint_self] at h2
  have h3 := congrArg (fun z : ℂ ↦ ‖z‖) h2
  simp only [norm_mul, Circle.norm_coe, one_mul, mul_one, Complex.norm_real] at h3
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h3
  have h4 : ((Real.sqrt (1 - ‖(v' : EuclideanSpace ℂ (Fin j))‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (coord_cellPoint_self_ne_zero v' hv').ne'
  rw [h3, mul_left_comm] at h2
  have h5 := eq_zero_of_toCircle_mul_rootAngle m h0 h1 h0' h1'
    (Circle.ext (mul_left_cancel₀ h4 h2))
  have h6 : a = 1 := by
    simpa using h5.1
  refine ⟨h6, Subtype.ext (PiLp.ext fun i ↦ ?_), h5.2⟩
  rw [h6, one_smul] at h
  have hi : i.val < k + 1 := i.2.trans hj
  have h7 := congrArg (fun y ↦ coord y ⟨i, hi⟩) h
  exact (coord_cellPoint_of_lt (i := ⟨i, hi⟩) hj v _ i.2).symm.trans
    (h7.trans (coord_cellPoint_of_lt (i := ⟨i, hi⟩) hj v' _ i.2))

/-- Every point of `X_{2j+1} ∖ X_{2j-1}` is a translate of a point of a cell. -/
theorem exists_smul_cellPoint {j : ℕ} (hj : j < k + 1) {y : LensSphere m ℓ}
    (hy : y ∈ oddSkeleton ℓ (j + 1)) (hy' : y.coord ⟨j, hj⟩ ≠ 0) {b : ZMod m} {c : Circle}
    (hb : y.coord ⟨j, hj⟩ = ‖y.coord ⟨j, hj⟩‖ * (ZMod.toCircle b * c : Circle)) :
    ∃ (a : Multiplicative (ZMod m)) (v : closedBall (0 : EuclideanSpace ℂ (Fin j)) 1),
      ‖(v : EuclideanSpace ℂ (Fin j))‖ < 1 ∧ a • cellPoint ℓ hj v c = y := by
  let u : (ZMod m)ˣ := ℓ ⟨j, hj⟩
  let a : Multiplicative (ZMod m) := Multiplicative.ofAdd (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * b)
  have ha : (ℓ ⟨j, hj⟩ : ZMod m) * a.toAdd = b := u.mul_inv_cancel_left b
  let y' := a⁻¹ • y
  have h1 : y'.coord ⟨j, hj⟩ = ‖y.coord ⟨j, hj⟩‖ * c := by
    have h2 : (ℓ ⟨j, hj⟩ : ZMod m) * (a⁻¹).toAdd = -b := by rw [toAdd_inv, mul_neg, ha]
    rw [coord_smul, h2]
    conv_lhs => rw [hb]
    have h3 : (ZMod.toCircle (-b) : Circle) * (ZMod.toCircle b * c) = c := by
      rw [← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
    rw [mul_left_comm, ← Circle.coe_mul, h3]
  have hy1 : y' ∈ oddSkeleton ℓ (j + 1) := smul_mem_oddSkeleton _ hy
  let w : EuclideanSpace ℂ (Fin j) := WithLp.toLp 2 fun i ↦ y'.coord ⟨i, by omega⟩
  have h2 : y'.coord = cellVector k j w (y'.coord ⟨j, hj⟩) := by
    refine PiLp.ext fun i ↦ ?_
    rcases lt_trichotomy i.val j with h | h | h
    · exact (cellVector_apply_of_lt w (y'.coord ⟨j, hj⟩) h).symm
    · obtain rfl : i = ⟨j, hj⟩ := Fin.ext h
      exact (cellVector_apply_self _ _ hj).symm
    · rw [cellVector_apply_of_gt _ _ h, hy1 i h]
  have h3 : ‖w‖ ^ 2 + ‖y.coord ⟨j, hj⟩‖ ^ 2 = 1 := by
    have h4 := norm_cellVector_sq w (y'.coord ⟨j, hj⟩) hj
    rw [← h2, norm_coord, h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm,
      one_pow] at h4
    exact h4.symm
  have h4 : 0 < ‖y.coord ⟨j, hj⟩‖ := norm_pos_iff.2 hy'
  have h5 : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
  refine ⟨a, ⟨w, mem_closedBall_zero_iff.2 h5.le⟩, h5, ?_⟩
  refine (inv_smul_eq_iff.1 ?_).symm
  refine Eq.symm ((toSphere ℓ).injective (Subtype.ext ?_))
  refine Eq.trans ?_ h2.symm
  change cellVector k j w (Real.sqrt (1 - ‖w‖ ^ 2) * c) = _
  rw [h1, ← h3, add_sub_cancel_left, Real.sqrt_sq h4.le]

variable (ℓ) in
/-- The characteristic map `w ↦ (w, √(1 - |w|²), 0, …, 0)` of the `2j`-cell. -/
def evenCell {j : ℕ} (hj : j < k + 1) :
    C(closedBall (0 : EuclideanSpace ℂ (Fin j)) 1, LensSphere m ℓ) :=
  ⟨fun v ↦ cellPoint ℓ hj v (rootAngle m 0),
    continuous_cellPoint hj continuous_id continuous_const⟩

omit [NeZero m] in
theorem evenCell_apply {j : ℕ} (hj : j < k + 1) (v : closedBall (0 : EuclideanSpace ℂ (Fin j)) 1) :
    evenCell ℓ hj v = cellPoint ℓ hj v (rootAngle m 0) := rfl

theorem evenCell_mem {j : ℕ} (hj : j < k + 1) (v : closedBall (0 : EuclideanSpace ℂ (Fin j)) 1) :
    evenCell ℓ hj v ∈ evenSkeleton ℓ j := by
  rw [evenCell_apply]
  refine ⟨fun i hi ↦ coord_cellPoint_of_gt hj _ _ hi, fun i hi ↦ ?_⟩
  obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi
  exact ⟨0, Real.sqrt (1 - ‖(v : EuclideanSpace ℂ (Fin j))‖ ^ 2), Real.sqrt_nonneg _,
    (coord_cellPoint_self hj _ _).trans (by simp)⟩

omit [NeZero m] in
theorem evenCell_mem_iff {j : ℕ} (hj : j < k + 1)
    (v : closedBall (0 : EuclideanSpace ℂ (Fin j)) 1) :
    evenCell ℓ hj v ∈ oddSkeleton ℓ j ↔ ¬ ‖(v : EuclideanSpace ℂ (Fin j))‖ < 1 := by
  rw [evenCell_apply]
  constructor
  · intro h hv
    have h1 := (coord_cellPoint_self (ℓ := ℓ) hj v (rootAngle m 0)).symm.trans (h ⟨j, hj⟩ le_rfl)
    rw [mul_eq_zero, Complex.ofReal_eq_zero] at h1
    exact h1.elim (coord_cellPoint_self_ne_zero v hv).ne' (Circle.coe_ne_zero _)
  · intro hv i hi
    have hv' : ‖(v : EuclideanSpace ℂ (Fin j))‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 v.2) (not_lt.1 hv)
    rcases hi.eq_or_lt with hi | hi
    · obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi.symm
      exact (coord_cellPoint_self hj _ _).trans (by simp [hv'])
    · exact coord_cellPoint_of_gt hj _ _ hi

theorem exists_smul_evenCell {j : ℕ} (hj : j < k + 1) {y : LensSphere m ℓ}
    (hy : y ∈ evenSkeleton ℓ j) (hy' : y ∉ oddSkeleton ℓ j) :
    ∃ (a : Multiplicative (ZMod m)) (v : closedBall (0 : EuclideanSpace ℂ (Fin j)) 1),
      ‖(v : EuclideanSpace ℂ (Fin j))‖ < 1 ∧ a • evenCell ℓ hj v = y := by
  obtain ⟨b, s, hs, h⟩ := hy.2 ⟨j, hj⟩ rfl
  have h0 : y.coord ⟨j, hj⟩ ≠ 0 := fun h0 ↦ hy' fun i hi ↦ by
    rcases hi.eq_or_lt with hi | hi
    · obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi.symm
      exact h0
    · exact hy.1 i hi
  refine exists_smul_cellPoint hj hy.1 h0 (b := b) (c := rootAngle m 0) ?_
  rw [rootAngle_zero, mul_one, h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hs]

/-- The cell of dimension `2j`. -/
theorem isGCellAttachment_even (j : ℕ) : IsGCellAttachment (Multiplicative (ZMod m))
    (oddSkeleton ℓ j) (evenSkeleton ℓ j) (2 * j) := by
  by_cases hj : j < k + 1
  swap
  · have h1 : oddSkeleton ℓ j = univ := oddSkeleton_eq_univ (by omega)
    have h2 : evenSkeleton ℓ j = univ :=
      univ_subset_iff.1 (h1.symm.subset.trans (oddSkeleton_subset_evenSkeleton j))
    rw [h1, h2]
    exact (GCellAttachment.empty.{0, 0, 0} _ _ (fun _ _ _ ↦ mem_univ _) _).isGCellAttachment
  exact isGCellAttachment_of_freeCell (finrank_real_euclideanSpace_complex j)
    (oddSkeleton_subset_evenSkeleton j) (fun a _ h ↦ smul_mem_oddSkeleton a h)
    (fun a _ h ↦ smul_mem_evenSkeleton a h)
    (evenCell ℓ hj) (evenCell_mem hj) (fun v hv ↦ (evenCell_mem_iff hj v).2 hv.not_lt)
    (fun v hv h ↦ (evenCell_mem_iff hj v).1 h hv)
    (fun a v v' _ hv' h ↦ (cellPoint_injective hj a hv' le_rfl zero_lt_one le_rfl zero_lt_one
      h).imp_right And.left)
    fun y hy hy' ↦ exists_smul_evenCell hj hy hy'

theorem norm_half_add_lt {t : ℝ} (ht : ‖t‖ < 1) : 0 < (1 + t) / 2 ∧ (1 + t) / 2 < 1 := by
  rw [Real.norm_eq_abs, abs_lt] at ht
  constructor <;> linarith

theorem fst_mem_closedBall {j : ℕ} (x : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1) :
    x.1.1 ∈ closedBall (0 : EuclideanSpace ℂ (Fin j)) 1 :=
  mem_closedBall_zero_iff.2 ((norm_fst_le x.1).trans (mem_closedBall_zero_iff.1 x.2))

variable (ℓ) in
/-- The characteristic map `(w, t) ↦ (w, √(1 - |w|²) exp(πi(1 + t)/m), 0, …, 0)`, `t ∈ [-1, 1]`, of
the `(2j+1)`-cell. -/
def oddCell {j : ℕ} (hj : j < k + 1) :
    C(closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1, LensSphere m ℓ) :=
  ⟨fun x ↦ cellPoint ℓ hj ⟨x.1.1, fst_mem_closedBall x⟩ (rootAngle m ((1 + x.1.2) / 2)),
    continuous_cellPoint hj (by fun_prop) (by fun_prop)⟩

section OddCell

variable {j : ℕ} (hj : j < k + 1)

omit [NeZero m] in
theorem oddCell_apply (x : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1) :
    oddCell ℓ hj x =
      cellPoint ℓ hj ⟨x.1.1, fst_mem_closedBall x⟩ (rootAngle m ((1 + x.1.2) / 2)) := rfl

omit [NeZero m] in
theorem coord_oddCell_self (x : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1) :
    (oddCell ℓ hj x).coord ⟨j, hj⟩ =
      Real.sqrt (1 - ‖x.1.1‖ ^ 2) * rootAngle m ((1 + x.1.2) / 2) := coord_cellPoint_self hj _ _

omit [NeZero m] in
theorem oddCell_mem (x : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1) :
    oddCell ℓ hj x ∈ oddSkeleton ℓ (j + 1) := by
  rw [oddCell_apply]
  exact fun i hi ↦ coord_cellPoint_of_gt hj _ _ hi

theorem oddCell_mem_evenSkeleton {x : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1}
    (hx : ‖(x : EuclideanSpace ℂ (Fin j) × ℝ)‖ = 1) : oddCell ℓ hj x ∈ evenSkeleton ℓ j := by
  refine ⟨oddCell_mem hj x, fun i hi ↦ ?_⟩
  obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi
  rw [coord_oddCell_self]
  rw [Prod.norm_def] at hx
  rcases max_choice ‖x.1.1‖ ‖x.1.2‖ with h | h
  · rw [h] at hx
    exact ⟨0, 0, le_rfl, by simp [hx]⟩
  · rw [h, Real.norm_eq_abs, abs_eq zero_le_one] at hx
    rcases hx with hx | hx
    · refine ⟨(1 : ℤ), Real.sqrt (1 - ‖x.1.1‖ ^ 2), Real.sqrt_nonneg _, ?_⟩
      rw [← rootAngle_intCast, hx]
      norm_num
    · refine ⟨0, Real.sqrt (1 - ‖x.1.1‖ ^ 2), Real.sqrt_nonneg _, ?_⟩
      rw [hx]
      simp

theorem oddCell_notMem_evenSkeleton {x : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1}
    (hx : ‖(x : EuclideanSpace ℂ (Fin j) × ℝ)‖ < 1) : oddCell ℓ hj x ∉ evenSkeleton ℓ j := by
  intro h
  obtain ⟨b, s, hs, h1⟩ := h.2 ⟨j, hj⟩ rfl
  rw [coord_oddCell_self] at h1
  have h2 : 0 < Real.sqrt (1 - ‖x.1.1‖ ^ 2) :=
    coord_cellPoint_self_ne_zero ⟨x.1.1, fst_mem_closedBall x⟩ ((norm_fst_le x.1).trans_lt hx)
  have h3 := congrArg (fun z : ℂ ↦ ‖z‖) h1
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real] at h3
  rw [Real.norm_of_nonneg h2.le, Real.norm_of_nonneg hs] at h3
  rw [← h3] at h1
  have h4 := Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h2.ne') h1)
  have h5 : ZMod.toCircle (-b) * rootAngle m ((1 + x.1.2) / 2) = rootAngle m 0 := by
    rw [h4, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, rootAngle_zero]
  have h6 := norm_half_add_lt ((norm_snd_le x.1).trans_lt hx)
  exact h6.1.ne' (eq_zero_of_toCircle_mul_rootAngle m h6.1.le h6.2 le_rfl zero_lt_one h5).2

theorem oddCell_injective (a : Multiplicative (ZMod m))
    {x x' : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1}
    (hx : ‖(x : EuclideanSpace ℂ (Fin j) × ℝ)‖ < 1)
    (hx' : ‖(x' : EuclideanSpace ℂ (Fin j) × ℝ)‖ < 1)
    (h : a • oddCell ℓ hj x = oddCell ℓ hj x') : a = 1 ∧ x = x' := by
  have h6 := norm_half_add_lt ((norm_snd_le x.1).trans_lt hx)
  have h7 := norm_half_add_lt ((norm_snd_le x'.1).trans_lt hx')
  have h8 : a • cellPoint ℓ hj ⟨x.1.1, fst_mem_closedBall x⟩ (rootAngle m ((1 + x.1.2) / 2)) =
      cellPoint ℓ hj ⟨x'.1.1, fst_mem_closedBall x'⟩ (rootAngle m ((1 + x'.1.2) / 2)) :=
    ((congrArg (a • ·) (oddCell_apply hj x)).symm.trans h).trans (oddCell_apply hj x')
  have h9 : ‖x'.1.1‖ < 1 := (norm_fst_le x'.1).trans_lt hx'
  obtain ⟨h1, h2, h3⟩ := cellPoint_injective hj a (v := ⟨x.1.1, fst_mem_closedBall x⟩)
    (v' := ⟨x'.1.1, fst_mem_closedBall x'⟩) h9 h6.1.le h6.2 h7.1.le h7.2 h8
  exact ⟨h1, Subtype.ext (Prod.ext (congrArg Subtype.val h2) (by linarith))⟩

theorem exists_smul_oddCell {y : LensSphere m ℓ} (hy : y ∈ oddSkeleton ℓ (j + 1))
    (hy' : y ∉ evenSkeleton ℓ j) :
    ∃ (a : Multiplicative (ZMod m)) (x : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1),
      ‖(x : EuclideanSpace ℂ (Fin j) × ℝ)‖ < 1 ∧ a • oddCell ℓ hj x = y := by
  have h0 : y.coord ⟨j, hj⟩ ≠ 0 := fun h0 ↦ hy' ⟨hy, fun i hi ↦ by
    obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi
    exact ⟨0, 0, le_rfl, by simp [h0]⟩⟩
  have hn : (‖y.coord ⟨j, hj⟩‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  let c : Circle := ⟨y.coord ⟨j, hj⟩ / ‖y.coord ⟨j, hj⟩‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)])⟩
  have hc : y.coord ⟨j, hj⟩ = ‖y.coord ⟨j, hj⟩‖ * (c : ℂ) := (mul_div_cancel₀ _ hn).symm
  obtain ⟨b, t, ht0, ht1, hbt⟩ := exists_eq_toCircle_mul_rootAngle m c
  rw [hbt] at hc
  have ht : 0 < t := by
    refine ht0.lt_of_ne fun ht ↦ hy' ⟨hy, fun i hi ↦ ?_⟩
    obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi
    refine ⟨b, ‖y.coord ⟨j, hj⟩‖, norm_nonneg _, ?_⟩
    rwa [← ht, rootAngle_zero, mul_one] at hc
  obtain ⟨a, v, hv, h⟩ := exists_smul_cellPoint hj hy h0 (b := b) (c := rootAngle m t) hc
  have hx : ‖((v : EuclideanSpace ℂ (Fin j)), 2 * t - 1)‖ < 1 := by
    rw [Prod.norm_def, max_lt_iff]
    refine ⟨hv, ?_⟩
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  refine ⟨a, ⟨((v : EuclideanSpace ℂ (Fin j)), 2 * t - 1), mem_closedBall_zero_iff.2 hx.le⟩,
    hx, ?_⟩
  rw [← h, oddCell_apply]
  have h1 : (1 + (2 * t - 1)) / 2 = t := by ring
  exact congrArg (fun u ↦ a • cellPoint ℓ hj v (rootAngle m u)) h1

end OddCell

/-- The cell of dimension `2j + 1`. -/
theorem isGCellAttachment_odd (j : ℕ) : IsGCellAttachment (Multiplicative (ZMod m))
    (evenSkeleton ℓ j) (oddSkeleton ℓ (j + 1)) (2 * j + 1) := by
  by_cases hj : j < k + 1
  swap
  · have h1 : oddSkeleton ℓ j = univ := oddSkeleton_eq_univ (by omega)
    have h2 : evenSkeleton ℓ j = univ :=
      univ_subset_iff.1 (h1.symm.subset.trans (oddSkeleton_subset_evenSkeleton j))
    rw [h2, oddSkeleton_eq_univ (by omega)]
    exact (GCellAttachment.empty.{0, 0, 0} _ _ (fun _ _ _ ↦ mem_univ _) _).isGCellAttachment
  have hE : finrank ℝ (EuclideanSpace ℂ (Fin j) × ℝ) = 2 * j + 1 := by
    rw [finrank_prod, finrank_real_euclideanSpace_complex, finrank_self]
  exact isGCellAttachment_of_freeCell hE (evenSkeleton_subset_oddSkeleton j)
    (fun a _ h ↦ smul_mem_evenSkeleton a h) (fun a _ h ↦ smul_mem_oddSkeleton a h) (oddCell ℓ hj)
    (oddCell_mem hj) (fun _ hx ↦ oddCell_mem_evenSkeleton hj hx)
    (fun _ hx ↦ oddCell_notMem_evenSkeleton hj hx)
    (fun a _ _ hx hx' h ↦ oddCell_injective hj a hx hx' h)
    fun _ hy hy' ↦ exists_smul_oddCell hj hy hy'

variable (ℓ) in
/-- The skeleta `X_{d-1}` of the sphere. -/
def skeletonLT (d : ℕ) : Set (LensSphere m ℓ) :=
  if Even d then oddSkeleton ℓ (d / 2) else evenSkeleton ℓ (d / 2)

theorem skeletonLT_two_mul (j : ℕ) : skeletonLT ℓ (2 * j) = oddSkeleton ℓ j := by
  rw [skeletonLT, ite_eq_left (even_two_mul j), Nat.mul_div_cancel_left j two_pos]

theorem skeletonLT_two_mul_add_one (j : ℕ) : skeletonLT ℓ (2 * j + 1) = evenSkeleton ℓ j := by
  rw [skeletonLT, ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j))]
  congr 1
  omega

theorem skeletonLT_eq_univ : skeletonLT ℓ (2 * k + 2) = univ := by
  rw [show 2 * k + 2 = 2 * (k + 1) by ring, skeletonLT_two_mul, oddSkeleton_eq_univ le_rfl]

variable (ℓ) in
/-- **The sphere `S(ℓ₁, …, ℓₙ)` is a `ℤ/m`-complex** with one free cell in each dimension
`0, …, 2n - 1`. -/
def gcwComplex : GCWComplex (Multiplicative (ZMod m)) (univ : Set (LensSphere m ℓ)) where
  skeletonLT := skeletonLT ℓ
  skeletonLT_zero := (skeletonLT_two_mul 0).trans oddSkeleton_zero
  isGCellAttachment d := by
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' d
    · rw [skeletonLT_two_mul, skeletonLT_two_mul_add_one]
      exact isGCellAttachment_even j
    · rw [skeletonLT_two_mul_add_one, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, skeletonLT_two_mul]
      exact isGCellAttachment_odd j
  isClosed_base := isClosed_empty
  iUnion_skeletonLT := univ_subset_iff.1
    (skeletonLT_eq_univ.symm.subset.trans (subset_iUnion (skeletonLT ℓ) (2 * k + 2)))
  isClosed_of_inter S _ h := by
    have h1 := h (2 * k + 2)
    rwa [skeletonLT_eq_univ, inter_univ] at h1

theorem gcwComplex_skeletonLT_eq_univ : (gcwComplex ℓ).skeletonLT (2 * k + 2) = univ :=
  skeletonLT_eq_univ

end LensSphere

end TopComb
