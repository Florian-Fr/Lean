module

public import AdmissiblePrescribable.RegNbhd.StarBody
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Wedges: thickened simplices at an apex (C3(b))

For an apex `a` and linearly independent vectors `u₀, …, u_{k-1}` of `ℝ^d` (`k ≤ d`), the simplex
`{a + ∑ cᵢ uᵢ | cᵢ ≥ 0, ∑ cᵢ ≤ 1}` is the zero set of the PL *wedge function*: in coordinates
`y = L (x - a)` with `L uᵢ = eᵢ`,
`wedgeFn x = max (0, ∑_{j<k} y_j - 1, max_{j<k} (-y_j), max_{j≥k} |y_j|)`.
Its sublevel set `{wedgeFn ≤ ε}` is `a + {wedgeGauge ε ≤ 1}` for a homogeneous PL gauge, positive
off `0` (`wedgeFn_le_iff`, `wedgeGauge_pos`). Minima of wedge functions at a common apex thus have
star-body sublevel sets.
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable.RegNbhd

variable {d : ℕ}

/-- Linearly independent vectors are the images of the first standard basis vectors under a
linear automorphism. -/
theorem exists_linearEquiv_castLE {k : ℕ} (hkd : k ≤ d) {v : Fin k → Fin d → ℝ}
    (hv : LinearIndependent ℝ v) :
    ∃ B : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ), ∀ i, B (Pi.single (Fin.castLE hkd i) 1) = v i := by
  have hext : ∀ j, k ≤ j → j ≤ d → ∃ f : Fin j → Fin d → ℝ, LinearIndependent ℝ f ∧
      ∀ (h : k ≤ j) (i : Fin k), f (Fin.castLE h i) = v i := by
    intro j
    induction j with
    | zero =>
      intro hk _
      refine ⟨fun _ => 0, ?_, fun _ i => absurd i.2 (by omega)⟩
      exact linearIndependent_empty_type
    | succ j ih =>
      intro hk hj
      rcases Nat.lt_or_ge j k with hjk | hjk
      · have hkj : k = j + 1 := by omega
        subst hkj
        exact ⟨v, hv, fun _ i => by simp⟩
      obtain ⟨f, hf, hfv⟩ := ih hjk (by omega)
      obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_finrank hf (by simp; omega)
      refine ⟨Fin.snoc f z, hz, fun h i => ?_⟩
      rw [← hfv hjk i]
      exact Fin.snoc_castSucc (α := fun _ => Fin d → ℝ) z f (Fin.castLE hjk i)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨LinearEquiv.refl ℝ _, fun i => absurd i.2 (by omega)⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨f, hf, hfv⟩ := hext d hkd le_rfl
  let b := basisOfLinearIndependentOfCardEqFinrank hf (by simp)
  refine ⟨b.equivFun.symm, fun i => ?_⟩
  rw [Module.Basis.equivFun_symm_apply]
  simp [Pi.single_apply, b, hfv hkd i]

variable (L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (k : ℕ) (a : Fin d → ℝ)

/-- The sum of the first `k` coordinates. -/
def headSum (y : Fin d → ℝ) : ℝ := ∑ j : Fin d, if j.val < k then y j else 0

/-- The `j`-th "outward" coordinate: `-y_j` for `j < k`, `|y_j|` otherwise. -/
def outCoord (y : Fin d → ℝ) (j : Fin d) : ℝ := if j.val < k then -y j else |y j|

/-- The wedge function. -/
def wedgeFn (x : Fin d → ℝ) : ℝ :=
  max (max 0 (headSum k (L (x - a)) - 1))
    ((Finset.univ : Finset (Fin d)).fold max 0 fun j => outCoord k (L (x - a)) j)

/-- The gauge of the `ε`-sublevel set of the wedge function, about the apex. -/
def wedgeGauge (ε : ℝ) (v : Fin d → ℝ) : ℝ :=
  max (headSum k (L v) / (1 + ε))
    ((Finset.univ : Finset (Fin d)).fold max 0 fun j => outCoord k (L v) j / ε)

theorem wedgeFn_nonneg (x : Fin d → ℝ) : 0 ≤ wedgeFn L k a x :=
  le_max_of_le_left (le_max_left _ _)

theorem wedgeFn_le_iff {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) :
    wedgeFn L k a x ≤ ε ↔ wedgeGauge L k ε (x - a) ≤ 1 := by
  simp only [wedgeFn, wedgeGauge, max_le_iff, Finset.fold_max_le, Finset.mem_univ,
    true_implies, zero_le_one, hε.le, true_and]
  rw [div_le_one (by linarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, fun j => (div_le_one hε).2 (h2 j)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, fun j => (div_le_one hε).1 (h2 j)⟩

theorem wedgeFn_lt_iff {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) :
    wedgeFn L k a x < ε ↔ wedgeGauge L k ε (x - a) < 1 := by
  simp only [wedgeFn, wedgeGauge, max_lt_iff, Finset.fold_max_lt, Finset.mem_univ,
    true_implies, zero_lt_one, hε, true_and]
  rw [div_lt_one (by linarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, fun j => (div_lt_one hε).2 (h2 j)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, fun j => (div_lt_one hε).1 (h2 j)⟩

theorem headSum_smul (t : ℝ) (y : Fin d → ℝ) : headSum k (t • y) = t * headSum k y := by
  simp only [headSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem outCoord_smul {t : ℝ} (ht : 0 ≤ t) (y : Fin d → ℝ) (j : Fin d) :
    outCoord k (t • y) j = t * outCoord k y j := by
  simp only [outCoord]
  split_ifs
  · simp
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]

theorem fold_max_mul {t : ℝ} (ht : 0 ≤ t) (f : Fin d → ℝ) :
    (Finset.univ : Finset (Fin d)).fold max 0 (fun j => t * f j) =
      t * (Finset.univ : Finset (Fin d)).fold max 0 f := by
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.fold_insert hi, Finset.fold_insert hi, ih, mul_max_of_nonneg _ _ ht]

theorem wedgeGauge_smul {ε : ℝ} {t : ℝ} (ht : 0 ≤ t) (v : Fin d → ℝ) :
    wedgeGauge L k ε (t • v) = t * wedgeGauge L k ε v := by
  simp only [wedgeGauge, map_smul, headSum_smul, outCoord_smul k ht]
  have : (fun j => t * outCoord k (L v) j / ε) = fun j => t * (outCoord k (L v) j / ε) :=
    funext fun j => mul_div_assoc _ _ _
  rw [this, fold_max_mul ht, mul_div_assoc, mul_max_of_nonneg _ _ ht]

theorem wedgeGauge_pos {ε : ℝ} (hε : 0 < ε) {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < wedgeGauge L k ε v := by
  by_contra hle
  rw [not_lt] at hle
  simp only [wedgeGauge, max_le_iff, Finset.fold_max_le, Finset.mem_univ, true_implies,
    le_refl, true_and] at hle
  obtain ⟨h1, h2⟩ := hle
  have h2' : ∀ j, outCoord k (L v) j ≤ 0 := fun j => by
    have := h2 j
    rwa [div_le_iff₀ hε, zero_mul] at this
  have hhead : headSum k (L v) ≤ 0 := by
    have := h1
    rwa [div_le_iff₀ (by linarith), zero_mul] at this
  apply hv
  apply L.injective
  rw [map_zero]
  funext j
  have hj := h2' j
  simp only [outCoord] at hj
  split_ifs at hj with hjk
  · -- the head coordinates are nonnegative with nonpositive sum
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (if i.val < k then L v i else 0) :=
      fun i _ => by
        have := h2' i
        simp only [outCoord] at this
        split_ifs at this ⊢ with hi
        · linarith
        · exact le_rfl
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm hhead (Finset.sum_nonneg hnn)) j (Finset.mem_univ j)
    rw [ite_eq_left hjk] at hsum
    exact hsum
  · exact abs_nonpos_iff.1 hj

/-- Coordinates of `L` are affine functions. -/
theorem isPiecewiseAffineOn_coord (j : Fin d) (b : Fin d → ℝ) (V : Set (Fin d → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (fun x => L (x - b) j) V := by
  have : (fun x => L (x - b) j) = fun x =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
        (LinearMap.toContinuousLinearMap (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))).toContinuousAffineMap x
        - L b j := funext fun x => by simp [map_sub]
  rw [this]
  exact (TauCeti.isPiecewiseAffineOn_continuousAffineMap _ V).sub
    (TauCeti.isPiecewiseAffineOn_const _ V)

theorem isPiecewiseAffineOn_fold_max (f : Fin d → (Fin d → ℝ) → ℝ) (V : Set (Fin d → ℝ))
    (hf : ∀ j, TauCeti.IsPiecewiseAffineOn (f j) V) :
    TauCeti.IsPiecewiseAffineOn (fun x => (Finset.univ : Finset (Fin d)).fold max 0
      fun j => f j x) V := by
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simpa using TauCeti.isPiecewiseAffineOn_const 0 V
  | insert i s hi ih =>
    simp only [Finset.fold_insert hi]
    exact (hf i).max ih

theorem isPiecewiseAffineOn_headSum (b : Fin d → ℝ) (V : Set (Fin d → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (fun x => headSum k (L (x - b))) V := by
  unfold headSum
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simpa using TauCeti.isPiecewiseAffineOn_const 0 V
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine TauCeti.IsPiecewiseAffineOn.add ?_ ih
    split_ifs
    · exact isPiecewiseAffineOn_coord L i b V
    · exact TauCeti.isPiecewiseAffineOn_const 0 V

theorem isPiecewiseAffineOn_outCoord (j : Fin d) (b : Fin d → ℝ) (V : Set (Fin d → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (fun x => outCoord k (L (x - b)) j) V := by
  unfold outCoord
  split_ifs
  · exact (isPiecewiseAffineOn_coord L j b V).neg
  · exact (isPiecewiseAffineOn_coord L j b V).max (isPiecewiseAffineOn_coord L j b V).neg

theorem isPiecewiseAffineOn_wedgeFn (V : Set (Fin d → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (wedgeFn L k a) V :=
  ((TauCeti.isPiecewiseAffineOn_const 0 V).max ((isPiecewiseAffineOn_headSum L k a V).sub
    (TauCeti.isPiecewiseAffineOn_const 1 V))).max
    (isPiecewiseAffineOn_fold_max _ V fun j => isPiecewiseAffineOn_outCoord L k j a V)

/-- Dividing a PL function by a constant. -/
theorem isPiecewiseAffineOn_div_const {f : (Fin d → ℝ) → ℝ} {V : Set (Fin d → ℝ)}
    (hf : TauCeti.IsPiecewiseAffineOn f V) (c : ℝ) :
    TauCeti.IsPiecewiseAffineOn (fun x => f x / c) V := by
  have := (TauCeti.isPiecewiseAffineOn_continuousAffineMap
    ((ContinuousLinearMap.id ℝ ℝ).smulRight c⁻¹).toContinuousAffineMap univ).comp hf
    (mapsTo_univ _ _)
  convert this using 1
  funext x
  simp [div_eq_mul_inv]

theorem isPiecewiseAffineOn_wedgeGauge {ε : ℝ} (V : Set (Fin d → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (wedgeGauge L k ε) V := by
  have h1 := isPiecewiseAffineOn_div_const (isPiecewiseAffineOn_headSum L k 0 V) (1 + ε)
  have h2 := isPiecewiseAffineOn_fold_max _ V fun j =>
    isPiecewiseAffineOn_div_const (isPiecewiseAffineOn_outCoord L k j 0 V) ε
  simp only [sub_zero] at h1 h2
  exact h1.max h2

/-- Sums over the first `k` coordinates. -/
theorem sum_castLE {k : ℕ} (hkd : k ≤ d) (f : Fin d → ℝ) :
    ∑ i : Fin k, f (Fin.castLE hkd i) = ∑ j : Fin d, if j.val < k then f j else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => Fin.castLE hkd i) (fun i _ => by simp) (fun i _ j _ h => ?_)
    (fun j hj => ⟨⟨j.val, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Fin.castLE_injective hkd h

/-- A vector supported on the first `k` coordinates. -/
theorem eq_sum_single_castLE {k : ℕ} (hkd : k ≤ d) {y : Fin d → ℝ}
    (hy : ∀ j : Fin d, k ≤ j.val → y j = 0) :
    y = ∑ i : Fin k, y (Fin.castLE hkd i) • Pi.single (Fin.castLE hkd i) (1 : ℝ) := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rcases Nat.lt_or_ge j.val k with hj | hj
  · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      exact hb (Fin.ext (congrArg Fin.val h).symm)
    · simp
  · rw [hy j hj, Finset.sum_eq_zero]
    intro i _
    rw [ite_eq_right]
    intro h
    have := i.2
    rw [h] at hj
    simp at hj
    omega

theorem apply_sum_single_castLE {k : ℕ} (hkd : k ≤ d) (c : Fin k → ℝ) (j : Fin d) :
    (∑ i : Fin k, c i • Pi.single (Fin.castLE hkd i) (1 : ℝ)) j =
      if h : j.val < k then c ⟨j.val, h⟩ else 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      exact hb (Fin.ext (congrArg Fin.val h).symm)
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right]
    intro h
    exact hj (h ▸ i.2)

/-- **The zero set of a wedge function** is the simplex `{a + ∑ cᵢ uᵢ | c ≥ 0, ∑ c ≤ 1}`. -/
theorem wedgeFn_eq_zero_iff {k : ℕ} (hkd : k ≤ d) {u : Fin k → Fin d → ℝ}
    (hL : ∀ i, L (u i) = Pi.single (Fin.castLE hkd i) 1) (a x : Fin d → ℝ) :
    wedgeFn L k a x = 0 ↔
      ∃ c : Fin k → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ 1 ∧ x = a + ∑ i, c i • u i := by
  have hLsum : ∀ c : Fin k → ℝ, L (∑ i, c i • u i) =
      ∑ i : Fin k, c i • Pi.single (Fin.castLE hkd i) (1 : ℝ) := fun c => by
    simp [map_sum, hL]
  constructor
  · intro h
    have h0 := h.le
    simp only [wedgeFn, max_le_iff, Finset.fold_max_le, Finset.mem_univ, true_implies,
      le_refl, true_and] at h0
    obtain ⟨hhead, hout⟩ := h0
    set y := L (x - a)
    have hy : ∀ j : Fin d, k ≤ j.val → y j = 0 := fun j hj => by
      have := hout j
      simp only [outCoord, show ¬ j.val < k by omega, ite_false] at this
      exact abs_nonpos_iff.1 this
    refine ⟨fun i => y (Fin.castLE hkd i), fun i => ?_, ?_, ?_⟩
    · have := hout (Fin.castLE hkd i)
      simp only [outCoord, Fin.val_castLE, i.2, ite_true] at this
      linarith
    · rw [sum_castLE hkd y]
      have : headSum k y - 1 ≤ 0 := hhead
      unfold headSum at this
      linarith
    · have := eq_sum_single_castLE hkd hy
      rw [← hLsum] at this
      have := L.injective this
      rw [← this]
      abel
  · rintro ⟨c, hc0, hc1, rfl⟩
    have hy : L (a + ∑ i, c i • u i - a) = ∑ i : Fin k, c i • Pi.single (Fin.castLE hkd i) (1 : ℝ) := by
      rw [add_sub_cancel_left, hLsum]
    refine le_antisymm ?_ (wedgeFn_nonneg L k a _)
    simp only [wedgeFn, max_le_iff, Finset.fold_max_le, Finset.mem_univ, true_implies,
      le_refl, true_and, hy]
    refine ⟨?_, fun j => ?_⟩
    · have : headSum k (∑ i : Fin k, c i • Pi.single (Fin.castLE hkd i) (1 : ℝ)) = ∑ i, c i := by
        unfold headSum
        rw [← sum_castLE hkd]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [apply_sum_single_castLE, dite_eq_left (by simp)]
        rfl
      linarith
    · simp only [outCoord, apply_sum_single_castLE]
      split_ifs with h1
      · linarith [hc0 ⟨j.val, h1⟩]
      · simp

end AdmissiblePrescribable.RegNbhd
