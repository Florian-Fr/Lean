module

public import TopComb.Mackey.OrdinaryTheory.OrbitHomology
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex

/-!
# A compact `G`-space for which Bredon homology is not the homology of the orbit space

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, Exercise II (9.16.4), asks whether the
isomorphism `H_*(X, A; M) ≅ H_*(X/G, A/G; K)` of (9.9) for `G`-complexes holds for general
`G`-spaces. This file contains an example of a compact subset `X` of the plane, with an action of
the group `G` with two elements, for which it does not hold in degree `1` for `K = ℤ/2`
(`isEmpty_equiv_reflectedWave`).

Let `w(t) = t sin (π/t)` and `X = {(t, y) | 0 ≤ t ≤ 1, |y| = |w(t)|}`, with the reflection
`(t, y) ↦ (t, -y)`. It is a sequence of circles, each of which touches the next, which converges to
the point `(0, 0)`; the circle with the number `m` lies over the interval `[1/(m+1), 1/m]`. The
orbit space is the interval `[0, 1]`. The two paths `t ↦ (t, w(t))` and `t ↦ (t, |w(t)|)` have the
same end points, and hence their difference is a cycle in the Bredon chains. It is not a boundary:
for a path `σ` in `X` let `aₘ(σ) ∈ ℤ/2` be the number of times `σ` traverses the upper half of the
circle `m`, made precise by the lift to `ℝ` of a map `X → ℝ/ℤ` of degree one on this circle, and
let `bₙ = a₂ₙ₊₂ + a₂ₙ₊₃`. For every path `σ` the numbers `bₙ` of `σ` and of the reflected path agree
for almost all `n`. A linear form on the space of sequences in `ℤ/2` which vanishes on the
sequences with finite support and has the value one on the constant sequence one therefore gives a
cocycle on the Bredon chains. Its value on the cycle is one.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction TopPair Function Filter Set

open Convexity (StdSimplex)

namespace TopComb

open GSpacePair

/-! ### Lifts to the line -/

/-- Maps of contractible spaces to the circle `ℝ/ℤ` lift to the line. -/
theorem exists_addCircle_lift {A : Type*} [TopologicalSpace A] [ContractibleSpace A]
    (f : C(A, AddCircle (1 : ℝ))) : ∃ F : C(A, ℝ), ∀ a, (F a : AddCircle (1 : ℝ)) = f a := by
  obtain ⟨c, ⟨H⟩⟩ := ((contractible_iff_id_nullhomotopic A).1 inferInstance)
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (f c)
  let K : C(unitInterval × A, AddCircle (1 : ℝ)) := f.comp H.symm.toContinuousMap
  have hK (a : A) : K (0, a) = ((ContinuousMap.const A r) a : AddCircle (1 : ℝ)) :=
    (congrArg f (H.symm.map_zero_left a)).trans hr.symm
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  refine ⟨(cov.liftHomotopy K _ hK).comp ⟨fun a ↦ (1, a), by fun_prop⟩, fun a ↦ ?_⟩
  exact (congr_fun (cov.liftHomotopy_lifts K _ hK) (1, a)).trans
    (congrArg f (H.symm.map_one_left a))

theorem addCircle_coe_int (k : ℤ) : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
  AddCircle.coe_eq_zero_iff (1 : ℝ) |>.2 ⟨k, by simp⟩

/-- Two lifts to the line differ by an integer. -/
theorem exists_int_of_addCircle_lift {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    [Nonempty A] (F F' : C(A, ℝ)) (h : ∀ a, (F a : AddCircle (1 : ℝ)) = F' a) :
    ∃ k : ℤ, ∀ a, F a = F' a + k := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := F a₀ - F' a₀)).1 (by
    rw [AddCircle.coe_sub, h, sub_self])
  refine ⟨k, fun a ↦ congr_fun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
    (g₂ := fun a ↦ F' a + k) F.continuous (by fun_prop) (funext fun a ↦ ?_) a₀ ?_) a⟩
  · change (F a : AddCircle (1 : ℝ)) = ((F' a + k : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, addCircle_coe_int, add_zero, h]
  · change F a₀ = F' a₀ + k
    have : (k : ℝ) = F a₀ - F' a₀ := by simpa using hk
    rw [this, add_sub_cancel]

/-- The change of the integral part between the ends of a `1`-simplex. -/
def floorChange (F : C(StdSimplex ℝ (Fin 2), ℝ)) : ℤ :=
  ⌊F (.single 1)⌋ - ⌊F (.single 0)⌋

theorem floorChange_eq (F F' : C(StdSimplex ℝ (Fin 2), ℝ))
    (h : ∀ a, (F a : AddCircle (1 : ℝ)) = F' a) : floorChange F = floorChange F' := by
  obtain ⟨k, hk⟩ := exists_int_of_addCircle_lift F F' h
  rw [floorChange, floorChange, hk, hk, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

/-! ### The space -/

/-- The function `w(t) = t sin (π/t)`. -/
def waveHeight (t : ℝ) : ℝ := t * Real.sin (Real.pi / t)

theorem continuous_waveHeight : Continuous waveHeight := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have h0 : waveHeight 0 = 0 := by simp [waveHeight]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) (fun t ↦ ?_) (by
      simpa using (continuous_abs.tendsto (0 : ℝ)))
    rw [Real.norm_eq_abs, waveHeight, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp
      (continuousAt_const.div continuousAt_id ht))

/-- The set `{(t, y) | 0 ≤ t ≤ 1, |y| = |t sin (π/t)|}` in the plane. -/
def ReflectedWave : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ |p.2| = |waveHeight p.1|}

theorem isCompact_reflectedWave : IsCompact ReflectedWave := by
  refine (isCompact_Icc (a := ((0 : ℝ), (-1 : ℝ))) (b := (1, 1))).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_eq (by fun_prop)
      (continuous_waveHeight.comp continuous_fst).abs)
  · rintro ⟨t, y⟩ ⟨⟨h0, h1⟩, hy⟩
    have : |y| ≤ 1 := by
      rw [show |y| = |waveHeight t| from hy, waveHeight, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (by rwa [abs_of_nonneg h0])
    exact ⟨⟨h0, (abs_le.1 this).1⟩, ⟨h1, (abs_le.1 this).2⟩⟩

instance : CompactSpace ReflectedWave := isCompact_iff_compactSpace.1 isCompact_reflectedWave

/-- The group with two elements acts by the reflection `(t, y) ↦ (t, -y)`. -/
instance : MulAction ℤˣ ReflectedWave where
  smul u p := ⟨(p.1.1, (u : ℤ) * p.1.2), p.2.1, by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simpa using p.2.2⟩
  one_smul p := Subtype.ext (Prod.ext rfl (by simp [HSMul.hSMul]))
  mul_smul u v p := Subtype.ext (Prod.ext rfl (by simp [HSMul.hSMul, mul_assoc]))

theorem coe_neg_one_smul_wave (p : ReflectedWave) :
    (((-1 : ℤˣ) • p : ReflectedWave) : ℝ × ℝ) = (p.1.1, -p.1.2) :=
  Prod.ext rfl (by change ((-1 : ℤˣ) : ℤ) * p.1.2 = _; simp)

/-- The set `X` with the reflection. -/
def wavePair : GSpacePair ℤˣ where
  carrier := ReflectedWave
  continuousAction := ⟨fun u ↦ by
    refine Continuous.subtype_mk (f := fun p : ReflectedWave ↦ (p.1.1, (u : ℤ) * p.1.2)) ?_ _
    fun_prop⟩
  sub := ∅
  smul_mem _ _ h := h.elim

/-! ### The cocycle -/

section Cocycle

variable (R : C(ℝ, ℝ)) (hR : ∀ t ∈ Icc (0 : ℝ) 1, waveHeight t = 0 → ∃ k : ℤ, R t = k)

/-- The map `X → ℝ/ℤ` which is `R(t)` on the upper half and zero on the lower half of `X`. -/
def waveCircleMap : C(ReflectedWave, AddCircle (1 : ℝ)) where
  toFun p := if 0 ≤ p.1.2 then (R p.1.1 : AddCircle (1 : ℝ)) else 0
  continuous_toFun := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_const (by fun_prop) ?_
    intro p hp
    obtain ⟨k, hk⟩ := hR p.1.1 p.2.1 (abs_eq_zero.1 (p.2.2.symm.trans (by rw [← hp, abs_zero])))
    rw [hk]
    exact addCircle_coe_int k

/-- The values of the map at a point and its reflection add up to `R(t)`. -/
theorem waveCircleMap_smul (p : ReflectedWave) :
    waveCircleMap R hR ((-1 : ℤˣ) • p) + waveCircleMap R hR p = (R p.1.1 : AddCircle (1 : ℝ)) := by
  change (if 0 ≤ (((-1 : ℤˣ) • p : ReflectedWave) : ℝ × ℝ).2 then
    (R (((-1 : ℤˣ) • p : ReflectedWave) : ℝ × ℝ).1 : AddCircle (1 : ℝ)) else 0) +
      (if 0 ≤ p.1.2 then (R p.1.1 : AddCircle (1 : ℝ)) else 0) = _
  rw [coe_neg_one_smul_wave]
  rcases lt_trichotomy p.1.2 0 with h | h | h
  · simp [h.le, h.not_ge]
  · obtain ⟨k, hk⟩ := hR p.1.1 p.2.1 (abs_eq_zero.1 (p.2.2.symm.trans (by rw [h, abs_zero])))
    simp [h, hk, addCircle_coe_int]
  · simp [h.le, h.not_ge]

/-- The number of times a path in `X` runs through the upper half of `X`, measured with `R`. -/
def waveDegree (σ : wavePair.Simplex 1) : ℤ :=
  floorChange (exists_addCircle_lift ((waveCircleMap R hR).comp σ)).choose

theorem waveDegree_eq (σ : wavePair.Simplex 1) (F : C(StdSimplex ℝ (Fin 2), ℝ))
    (h : ∀ a, (F a : AddCircle (1 : ℝ)) = waveCircleMap R hR (σ a)) :
    waveDegree R hR σ = floorChange F :=
  floorChange_eq _ _ fun a ↦
    ((exists_addCircle_lift ((waveCircleMap R hR).comp σ)).choose_spec a).trans (h a).symm

/-- The numbers of a path and of the reflected path add up to a number which only depends on the
end points. -/
theorem waveDegree_smul (σ : wavePair.Simplex 1) :
    waveDegree R hR ((-1 : ℤˣ) • σ) + waveDegree R hR σ =
      ⌊R (σ (.single 1)).1.1⌋ - ⌊R (σ (.single 0)).1.1⌋ := by
  obtain ⟨F, hF⟩ := exists_addCircle_lift ((waveCircleMap R hR).comp σ)
  let S : C(StdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun a ↦ R (σ a).1.1, R.continuous.comp (continuous_fst.comp
      (continuous_subtype_val.comp σ.continuous))⟩
  have h₁ (a) : ((S - F) a : AddCircle (1 : ℝ)) = waveCircleMap R hR (((-1 : ℤˣ) • σ) a) := by
    rw [ContinuousMap.sub_apply, AddCircle.coe_sub, hF]
    exact sub_eq_of_eq_add (waveCircleMap_smul R hR (σ a)).symm
  have h₂ (a) : ⌊(S - F) a⌋ + ⌊F a⌋ = ⌊S a⌋ := by
    have h : (F a : AddCircle (1 : ℝ)) = 0 ∨ ((S a - F a : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      by_cases hp : 0 ≤ (σ a).1.2
      · refine .inr ?_
        rw [AddCircle.coe_sub, hF, sub_eq_zero]
        exact (ite_eq_left hp).symm
      · exact .inl ((hF a).trans (ite_eq_right hp))
    rw [ContinuousMap.sub_apply]
    rcases h with h | h
    · obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
      rw [show F a = k by simpa using hk.symm, Int.floor_sub_intCast, Int.floor_intCast,
        sub_add_cancel]
    · obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
      have hk' : S a = F a + k := by
        have : (k : ℝ) = S a - F a := by simpa using hk
        rw [this, add_sub_cancel]
      rw [hk', add_sub_cancel_left, Int.floor_intCast, Int.floor_add_intCast, add_comm]
  rw [waveDegree_eq R hR _ (S - F) h₁, waveDegree_eq R hR σ F hF, floorChange, floorChange]
  have e₁ := h₂ (.single 1)
  have e₀ := h₂ (.single 0)
  change _ = ⌊S (.single 1)⌋ - ⌊S (.single 0)⌋
  lia

/-- The cocycle condition. -/
theorem waveDegree_face (τ : wavePair.Simplex 2) :
    waveDegree R hR (wavePair.face 1 0 τ) - waveDegree R hR (wavePair.face 1 1 τ) +
      waveDegree R hR (wavePair.face 1 2 τ) = 0 := by
  obtain ⟨F, hF⟩ := exists_addCircle_lift ((waveCircleMap R hR).comp τ)
  have h (i : Fin 3) : waveDegree R hR (wavePair.face 1 i τ) =
      ⌊F (.single (i.succAbove 1))⌋ - ⌊F (.single (i.succAbove 0))⌋ := by
    rw [waveDegree_eq R hR _ (F.comp ⟨StdSimplex.map i.succAbove, by fun_prop⟩) fun a ↦ hF _,
      floorChange, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
    exact congrArg₂ (fun a b ↦ ⌊F a⌋ - ⌊F b⌋) (StdSimplex.map_single 1 i.succAbove)
      (StdSimplex.map_single 0 i.succAbove)
  rw [h, h, h]
  change (⌊F (.single 2)⌋ - ⌊F (.single 1)⌋) - (⌊F (.single 2)⌋ - ⌊F (.single 0)⌋) +
    (⌊F (.single 1)⌋ - ⌊F (.single 0)⌋) = 0
  ring

end Cocycle

/-! ### The step functions -/

/-- The function which is zero for `t ≤ 1/(m+1)`, one for `t ≥ 1/m`, and linear between. -/
def waveStep (m : ℕ) : C(ℝ, ℝ) :=
  ⟨fun t ↦ max 0 (min 1 (m * (m + 1) * t - m)), by fun_prop⟩

theorem waveStep_eq_zero {m : ℕ} {t : ℝ} (h : (m + 1) * t ≤ 1) : waveStep m t = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem waveStep_eq_one {m : ℕ} {t : ℝ} (h : 1 ≤ m * t) : waveStep m t = 1 := by
  have h1 : (1 : ℝ) ≤ m * (m + 1) * t - m := by
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  change max 0 (min 1 (m * (m + 1) * t - m)) = 1
  rw [min_eq_left h1, max_eq_right zero_le_one]

theorem waveStep_cases (m : ℕ) (t : ℝ) :
    (∃ k : ℤ, waveStep m t = k) ∨ m * t < 1 ∧ 1 < (m + 1) * t := by
  by_cases h : (m + 1) * t ≤ 1
  · exact .inl ⟨0, by simpa using waveStep_eq_zero h⟩
  · by_cases h' : 1 ≤ m * t
    · exact .inl ⟨1, by simpa using waveStep_eq_one h'⟩
    · exact .inr ⟨not_le.1 h', not_le.1 h⟩

/-- The sign of `t sin (π/t)` on the interval with the number `m`. -/
theorem waveHeight_sign {m : ℕ} {t : ℝ} (h1 : m * t < 1) (h2 : 1 < (m + 1) * t) :
    0 < (-1) ^ m * waveHeight t := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht : 0 < t := by
    by_contra h
    nlinarith [mul_nonneg hm (neg_nonneg.2 (not_lt.1 h))]
  have hs : 0 < Real.sin (Real.pi / t - m * Real.pi) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · rw [sub_pos, lt_div_iff₀ ht]
      nlinarith [Real.pi_pos]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ ht]
      nlinarith [Real.pi_pos]
  rw [Real.sin_sub_nat_mul_pi] at hs
  rw [waveHeight, mul_left_comm]
  exact mul_pos ht hs

/-- The sum of the step functions with the numbers `2n + 2` and `2n + 3`. -/
def waveSteps (n : ℕ) : C(ℝ, ℝ) := waveStep (2 * n + 2) + waveStep (2 * n + 3)

theorem waveSteps_int (n : ℕ) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (h : waveHeight t = 0) :
    ∃ k : ℤ, waveSteps n t = k := by
  have key (m : ℕ) : ∃ k : ℤ, waveStep m t = k := (waveStep_cases m t).resolve_right fun h' ↦ by
    simpa [h] using waveHeight_sign h'.1 h'.2
  obtain ⟨a, ha⟩ := key (2 * n + 2)
  obtain ⟨b, hb⟩ := key (2 * n + 3)
  exact ⟨a + b, by rw [waveSteps, ContinuousMap.add_apply, ha, hb, Int.cast_add]⟩

theorem eventually_floor_waveSteps {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n in atTop, ((⌊waveSteps n t⌋ : ℤ) : ZMod 2) = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · refine .of_forall fun n ↦ ?_
    rw [waveSteps, ContinuousMap.add_apply, waveStep_eq_zero (by simp), waveStep_eq_zero (by simp)]
    simp
  · obtain ⟨N, hN⟩ := exists_nat_ge (1 / t)
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have h1 : 1 ≤ N * t := (div_le_iff₀ ht).1 hN
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    rw [waveSteps, ContinuousMap.add_apply, waveStep_eq_one (by push_cast; nlinarith),
      waveStep_eq_one (by push_cast; nlinarith)]
    norm_num
    rfl

/-- The sequence of the numbers modulo two of a path. -/
def waveSequence (σ : wavePair.Simplex 1) (n : ℕ) : ZMod 2 :=
  (waveDegree (waveSteps n) (waveSteps_int n) σ : ZMod 2)

/-- The sequences of a path and of the reflected path agree for almost all numbers. -/
theorem eventually_waveSequence_smul (σ : wavePair.Simplex 1) :
    ∀ᶠ n in atTop, waveSequence ((-1 : ℤˣ) • σ) n - waveSequence σ n = 0 := by
  filter_upwards [eventually_floor_waveSteps (σ (.single 1)).2.1.1,
    eventually_floor_waveSteps (σ (.single 0)).2.1.1] with n h1 h0
  have h := congrArg (Int.cast : ℤ → ZMod 2) (waveDegree_smul (waveSteps n) (waveSteps_int n) σ)
  rw [Int.cast_add, Int.cast_sub, h1, h0, sub_zero] at h
  rw [CharTwo.sub_eq_add]
  exact h

/-- There is a linear form on the sequences in `ℤ/2` which vanishes on the sequences with finite
support and has the value one on the constant sequence one. -/
theorem exists_linearForm_sequences : ∃ L : (ℕ → ZMod 2) →ₗ[ZMod 2] ZMod 2,
    L 1 = 1 ∧ ∀ b : ℕ → ZMod 2, (∀ᶠ n in atTop, b n = 0) → L b = 0 := by
  let p : Submodule (ZMod 2) (ℕ → ZMod 2) :=
    { carrier := {b | ∀ᶠ n in atTop, b n = 0}
      zero_mem' := .of_forall fun _ ↦ rfl
      add_mem' := fun {a b} ha hb ↦ by
        filter_upwards [ha, hb] with n h h'
        rw [Pi.add_apply, h, h', add_zero]
      smul_mem' := fun c b hb ↦ by
        filter_upwards [hb] with n h
        rw [Pi.smul_apply, h, smul_zero] }
  have h1 : (1 : ℕ → ZMod 2) ∉ p := fun h ↦ by
    obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, (1 : ℕ → ZMod 2) n = 0 from h).exists
    exact one_ne_zero hn
  obtain ⟨L, hL, hp⟩ := Submodule.exists_le_ker_of_notMem h1
  refine ⟨L, ?_, fun b hb ↦ hp hb⟩
  exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hL

/-- A linear form as in `exists_linearForm_sequences`. -/
def tailForm : (ℕ → ZMod 2) →ₗ[ZMod 2] ZMod 2 := exists_linearForm_sequences.choose

/-- The value of the linear form on the sequence of a path, a function on the orbits of paths. -/
def waveInvariant : orbitRel.Quotient ℤˣ (wavePair.Simplex 1) → ZMod 2 :=
  Quotient.lift (fun σ ↦ tailForm (waveSequence σ)) fun σ τ h ↦ by
    obtain ⟨u, rfl⟩ := h
    change tailForm (waveSequence (u • τ)) = tailForm (waveSequence τ)
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [one_smul]
    · rw [← sub_eq_zero, ← map_sub]
      exact exists_linearForm_sequences.choose_spec.2 _ (eventually_waveSequence_smul τ)

/-- The Mackey functor `S ↦ Abb(S/G, ℤ/2)`. -/
local notation "𝐌" => MackeyFunctor.orbitFunctions ℤˣ (ZMod 2)

/-- The cocycle on the Bredon chains. -/
def waveCocycle : ((𝐌).bredonChains.obj wavePair).X 1 →+ ZMod 2 :=
  orbitClassLift (fun C ↦ AddMonoidHom.mulRight (waveInvariant C))
    fun _ hσ ↦ (hσ (.single 0)).elim

theorem waveCocycle_class (C : orbitRel.Quotient ℤˣ (wavePair.Simplex 1)) (k : ZMod 2) :
    waveCocycle (orbitClass (ZMod 2) wavePair 1 C k) = k * waveInvariant C :=
  orbitClassLift_class _ _ C k

theorem waveCocycle_d (x : ((𝐌).bredonChains.obj wavePair).X 2) :
    waveCocycle (((𝐌).bredonChains.obj wavePair).d 2 1 x) = 0 := by
  refine DFunLike.congr_fun (orbitClass_hom_ext
    (φ := waveCocycle.comp (((𝐌).bredonChains.obj wavePair).d 2 1).hom.toAddMonoidHom)
    (ψ := 0) fun C k ↦ ?_) x
  refine (congrArg waveCocycle (orbitClass_d C k)).trans ?_
  rw [map_sum]
  simp only [map_zsmul, waveCocycle_class]
  induction C using Quotient.inductionOn with
  | h σ =>
    refine (Fin.sum_univ_three fun i : Fin 3 ↦ (-1 : ℤ) ^ (i : ℕ) •
      (k * waveInvariant (OrbitFunction.map (wavePair.face 1 i) (Quotient.mk _ σ)))).trans ?_
    have h : waveSequence (wavePair.face 1 0 σ) - waveSequence (wavePair.face 1 1 σ) +
        waveSequence (wavePair.face 1 2 σ) = 0 := funext fun n ↦ by
      have h := congrArg (Int.cast : ℤ → ZMod 2)
        (waveDegree_face (waveSteps n) (waveSteps_int n) σ)
      rw [Int.cast_add, Int.cast_sub, Int.cast_zero] at h
      exact h
    have h' := congrArg tailForm h
    rw [map_add, map_sub, map_zero] at h'
    change (-1 : ℤ) ^ 0 • (k * tailForm (waveSequence (wavePair.face 1 0 σ))) +
      (-1 : ℤ) ^ 1 • (k * tailForm (waveSequence (wavePair.face 1 1 σ))) +
      (-1 : ℤ) ^ 2 • (k * tailForm (waveSequence (wavePair.face 1 2 σ))) = 0
    simp only [pow_zero, pow_one, one_smul, neg_smul, even_two, Even.neg_pow, one_pow]
    linear_combination k * h'

/-! ### The cycle -/

/-- The parameter of a point of the `1`-simplex. -/
def simplexParameter (z : StdSimplex ℝ (Fin 2)) : ℝ := z.weights 1

theorem continuous_simplexParameter : Continuous simplexParameter :=
  StdSimplex.continuous_weights_apply ℝ 1

theorem simplexParameter_mem (z : StdSimplex ℝ (Fin 2)) : simplexParameter z ∈ Icc (0 : ℝ) 1 := by
  exact ⟨z.nonneg 1, StdSimplex.weights_apply_le_one z 1⟩

theorem simplexParameter_one : simplexParameter (.single 1) = 1 := by
  simp [simplexParameter]

theorem simplexParameter_zero : simplexParameter (.single 0) = 0 := by
  simp [simplexParameter]

/-- The path `t ↦ (t, w(t))`. -/
def wavePath : wavePair.Simplex 1 :=
  ⟨fun z ↦ (⟨(simplexParameter z, waveHeight (simplexParameter z)), simplexParameter_mem z, rfl⟩ :
    ReflectedWave), ((continuous_simplexParameter.prodMk (continuous_waveHeight.comp
      continuous_simplexParameter))).subtype_mk _⟩

/-- The path `t ↦ (t, |w(t)|)`. -/
def upperPath : wavePair.Simplex 1 :=
  ⟨fun z ↦ (⟨(simplexParameter z, |waveHeight (simplexParameter z)|), simplexParameter_mem z,
    abs_abs _⟩ : ReflectedWave), ((continuous_simplexParameter.prodMk (continuous_waveHeight.comp
      continuous_simplexParameter).abs)).subtype_mk _⟩

theorem waveSequence_wavePath : waveSequence wavePath = 1 := funext fun n ↦ by
  let F : C(StdSimplex ℝ (Fin 2), ℝ) :=
    (waveStep (2 * n + 2)).comp ⟨simplexParameter, continuous_simplexParameter⟩
  have h : waveDegree (waveSteps n) (waveSteps_int n) wavePath = floorChange F := by
    refine waveDegree_eq _ _ _ _ fun z ↦ ?_
    change (waveStep (2 * n + 2) (simplexParameter z) : AddCircle (1 : ℝ)) =
      if 0 ≤ waveHeight (simplexParameter z) then
        (waveSteps n (simplexParameter z) : AddCircle (1 : ℝ)) else 0
    generalize simplexParameter z = t
    split_ifs with ht
    · rcases waveStep_cases (2 * n + 3) t with ⟨k, hk⟩ | ⟨h1, h2⟩
      · rw [waveSteps, ContinuousMap.add_apply, hk, AddCircle.coe_add, addCircle_coe_int, add_zero]
      · have := waveHeight_sign h1 h2
        rw [Odd.neg_one_pow ⟨n + 1, by ring⟩] at this
        linarith
    · rcases waveStep_cases (2 * n + 2) t with ⟨k, hk⟩ | ⟨h1, h2⟩
      · rw [hk, addCircle_coe_int]
      · have := waveHeight_sign h1 h2
        rw [Even.neg_one_pow ⟨n + 1, by ring⟩, one_mul] at this
        exact absurd this.le ht
  have h1 : F (.single 1) = 1 := by
    change waveStep (2 * n + 2) (simplexParameter (.single 1)) = 1
    rw [simplexParameter_one]
    exact waveStep_eq_one (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h0 : F (.single 0) = 0 := by
    change waveStep (2 * n + 2) (simplexParameter (.single 0)) = 0
    rw [simplexParameter_zero]
    exact waveStep_eq_zero (by simp)
  rw [waveSequence, h, floorChange, h1, h0]
  simp

theorem waveSequence_upperPath : waveSequence upperPath = 0 := funext fun n ↦ by
  let F : C(StdSimplex ℝ (Fin 2), ℝ) :=
    (waveSteps n).comp ⟨simplexParameter, continuous_simplexParameter⟩
  have h : waveDegree (waveSteps n) (waveSteps_int n) upperPath = floorChange F :=
    waveDegree_eq _ _ _ _ fun z ↦ (ite_eq_left (abs_nonneg _)).symm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : F (.single 1) = ((2 : ℤ) : ℝ) := by
    change waveSteps n (simplexParameter (.single 1)) = _
    rw [simplexParameter_one, waveSteps, ContinuousMap.add_apply,
      waveStep_eq_one (by push_cast; linarith), waveStep_eq_one (by push_cast; linarith)]
    norm_num
  have h0 : F (.single 0) = 0 := by
    change waveSteps n (simplexParameter (.single 0)) = 0
    rw [simplexParameter_zero, waveSteps, ContinuousMap.add_apply, waveStep_eq_zero (by simp),
      waveStep_eq_zero (by simp), add_zero]
  rw [waveSequence, h, floorChange, h1, h0, Int.floor_intCast, Int.floor_zero, sub_zero]
  rfl

/-- The two paths have the same end points. -/
theorem face_wavePath (i : Fin 2) : wavePair.face 0 i wavePath = wavePair.face 0 i upperPath := by
  refine ContinuousMap.ext fun z ↦ ?_
  obtain rfl : z = .single 0 := Subsingleton.elim (α := StdSimplex ℝ (Fin 1)) _ _
  rw [face_apply, face_apply, StdSimplex.map_single]
  refine Subtype.ext (Prod.ext rfl ?_)
  change waveHeight (simplexParameter _) = |waveHeight (simplexParameter _)|
  have h : waveHeight (simplexParameter (.single (i.succAbove 0))) = 0 := by
    fin_cases i
    · exact (congrArg waveHeight simplexParameter_one).trans (by simp [waveHeight])
    · exact (congrArg waveHeight simplexParameter_zero).trans (by simp [waveHeight])
  rw [h, abs_zero]

/-- The difference of the two paths. -/
def waveChain : ((𝐌).bredonChains.obj wavePair).X 1 :=
  orbitClass (ZMod 2) wavePair 1 (Quotient.mk _ wavePath) 1 -
    orbitClass (ZMod 2) wavePair 1 (Quotient.mk _ upperPath) 1

theorem d_waveChain : ((𝐌).bredonChains.obj wavePair).d 1 0 waveChain = 0 := by
  refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
  refine (orbitClass_d _ _).trans (Eq.trans ?_ (orbitClass_d _ _).symm)
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  exact congrArg (fun σ ↦ orbitClass (ZMod 2) wavePair 0 (Quotient.mk _ σ) 1) (face_wavePath i)

theorem waveCocycle_waveChain : waveCocycle waveChain = 1 := by
  rw [waveChain, map_sub, waveCocycle_class, waveCocycle_class, one_mul, one_mul]
  change tailForm (waveSequence wavePath) - tailForm (waveSequence upperPath) = 1
  rw [waveSequence_wavePath, waveSequence_upperPath, map_zero, sub_zero]
  exact exists_linearForm_sequences.choose_spec.1

/-- The class of the difference of the two paths in `H_1(X; M)`. -/
def waveClass : ((𝐌).bredonHomology 1).obj wavePair :=
  ((𝐌).bredonChains.obj wavePair).homologyπ 1
    (((𝐌).bredonChains.obj wavePair).moduleCatCyclesMk _ 0 (by simp) d_waveChain)

theorem waveClass_ne_zero : waveClass ≠ 0 := by
  intro h
  obtain ⟨y, hy⟩ := (((𝐌).bredonChains.obj wavePair).moduleCat_homologyπ_eq_zero_iff
    (m := 2) (by simp) _).1 h
  have h1 := congrArg (((𝐌).bredonChains.obj wavePair).iCycles 1) hy
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at h1
  have h2 := (waveCocycle_d y).symm.trans (congrArg waveCocycle h1)
  rw [waveCocycle_waveChain] at h2
  exact zero_ne_one h2

/-! ### The orbit space -/

/-- The orbit space of `X` is the interval `[0, 1]`. -/
def waveOrbitHomeomorph : orbitRel.Quotient ℤˣ ReflectedWave ≃ₜ Icc (0 : ℝ) 1 :=
  let f : orbitRel.Quotient ℤˣ ReflectedWave → Icc (0 : ℝ) 1 :=
    Quotient.lift (fun p ↦ ⟨p.1.1, p.2.1⟩) fun p q h ↦ by
      obtain ⟨u, rfl⟩ := h
      rfl
  have hf : Continuous f := Continuous.quotient_lift
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _) _
  have hb : Bijective f := by
    constructor
    · intro C D h
      induction C using Quotient.inductionOn with
      | h p =>
      induction D using Quotient.inductionOn with
      | h q =>
        have h1 : p.1.1 = q.1.1 := congrArg Subtype.val h
        have h2 : |p.1.2| = |q.1.2| := p.2.2.trans ((congrArg (fun t ↦ |waveHeight t|) h1).trans
          q.2.2.symm)
        rcases abs_eq_abs.1 h2 with h2 | h2
        · exact congrArg _ (Subtype.ext (Prod.ext h1 h2))
        · refine Quotient.sound ⟨-1, Subtype.ext ?_⟩
          exact (coe_neg_one_smul_wave q).trans (Prod.ext h1.symm h2.symm)
    · intro t
      exact ⟨Quotient.mk _ ⟨(t.1, waveHeight t.1), t.2, rfl⟩, rfl⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf

/-- **`H_1(X; M)` and `H_1(X/G; K)` are not isomorphic** for the compact set
`X = {(t, y) | 0 ≤ t ≤ 1, |y| = |t sin (π/t)|}` in the plane with the reflection
`(t, y) ↦ (t, -y)` and `K = ℤ/2`, `M(S) = Abb(S/G, K)` (tom Dieck, *Transformation Groups*,
Exercise II (9.16.4)). -/
theorem isEmpty_equiv_reflectedWave : IsEmpty (((𝐌).bredonHomology 1).obj wavePair ≃+
    orbitHomology (ZMod 2) 1 wavePair) := by
  refine ⟨fun e ↦ waveClass_ne_zero (e.injective ?_)⟩
  have : ContractibleSpace (TopPair.fst (X := (orbitPair ℤˣ).obj wavePair)) := by
    have : ContractibleSpace (Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    exact waveOrbitHomeomorph.contractibleSpace
  have : IsEmpty (TopPair.snd (X := (orbitPair ℤˣ).obj wavePair)) :=
    ⟨fun x ↦ Quotient.inductionOn x fun y ↦ y.2.elim⟩
  have h : IsZero (orbitHomology (ZMod 2) 1 wavePair) :=
    (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (coeffModule (ZMod 2))
      (TopPair.fst (X := (orbitPair ℤˣ).obj wavePair)) one_ne_zero).of_iso
      (asIso (((orbitPair ℤˣ).obj wavePair).singularHomologyπ (coeffModule (ZMod 2)) 1)).symm
  exact (ModuleCat.subsingleton_of_isZero h).elim _ _

end TopComb
