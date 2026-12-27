module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Homeomorphisms that preserve vertical lines

Let `f i` and `g i` be finitely many continuous functions on a space `A` that have the same order
over every point: `f i x < f j x` if and only if `g i x < g j x`. Then there is a homeomorphism of
`A × ℝ` over `A` that carries the graph of `f i` onto the graph of `g i` for all `i`. On each line
`{x} × ℝ` it is the piecewise linear increasing map that sends the values `f i x` to the values
`g i x` and has slope `1` outside. The breakpoints, that is, the values `f i x` in increasing order,
depend continuously on `x`.

## Main results

* `TopComb.exists_homeomorph_of_strictMono`: a continuous family of increasing bijections of `ℝ` is
  a homeomorphism.
* `TopComb.continuous_apply_sort`: the `k`-th smallest of finitely many continuous functions is
  continuous.
* `TopComb.exists_homeomorph_over_of_lt_iff`: **the homeomorphism over `A`**.
-/

@[expose] public section

noncomputable section

open Set Function Filter Topology

namespace TopComb

variable {A : Type*} [TopologicalSpace A]

/-- A family of strictly increasing surjective functions `s x : ℝ → ℝ` that is continuous in both
variables gives a homeomorphism `(x, y) ↦ (x, s x y)`. -/
theorem exists_homeomorph_of_strictMono {s : A → ℝ → ℝ} (hs : Continuous fun p : A × ℝ => s p.1 p.2)
    (hm : ∀ x, StrictMono (s x)) (hsurj : ∀ x, Surjective (s x)) :
    ∃ φ : A × ℝ ≃ₜ A × ℝ, ∀ p, φ p = (p.1, s p.1 p.2) := by
  let t : A → ℝ → ℝ := fun x => ((hm x).orderIsoOfSurjective _ (hsurj x)).symm
  have h1 : ∀ x y, s x (t x y) = y := fun x y =>
    ((hm x).orderIsoOfSurjective _ (hsurj x)).apply_symm_apply y
  have h2 : ∀ x y, t x (s x y) = y := fun x y =>
    ((hm x).orderIsoOfSurjective _ (hsurj x)).symm_apply_apply y
  have h3 : Continuous fun p : A × ℝ => t p.1 p.2 := by
    refine OrderTopology.continuous_iff.2 fun c => ⟨?_, ?_⟩
    · have h4 : (fun p : A × ℝ => t p.1 p.2) ⁻¹' Ioi c = {p | s p.1 c < p.2} := by
        ext p
        rw [mem_preimage, mem_Ioi, mem_ofPred_eq, ← (hm p.1).lt_iff_lt, h1]
      rw [h4]
      exact isOpen_lt (hs.comp (continuous_fst.prodMk continuous_const)) continuous_snd
    · have h4 : (fun p : A × ℝ => t p.1 p.2) ⁻¹' Iio c = {p | p.2 < s p.1 c} := by
        ext p
        rw [mem_preimage, mem_Iio, mem_ofPred_eq, ← (hm p.1).lt_iff_lt, h1]
      rw [h4]
      exact isOpen_lt continuous_snd (hs.comp (continuous_fst.prodMk continuous_const))
  exact ⟨{ toFun := fun p => (p.1, s p.1 p.2)
           invFun := fun p => (p.1, t p.1 p.2)
           left_inv := fun p => Prod.ext rfl (h2 _ _)
           right_inv := fun p => Prod.ext rfl (h1 _ _)
           continuous_toFun := continuous_fst.prodMk hs
           continuous_invFun := continuous_fst.prodMk h3 }, fun _ => rfl⟩

/-! ### The values in increasing order -/

/-- **The `k`-th smallest of finitely many continuous functions is continuous.** -/
theorem continuous_apply_sort {n : ℕ} {f : Fin n → A → ℝ} (hf : ∀ i, Continuous (f i)) (k : Fin n) :
    Continuous fun x => f (Tuple.sort (fun i => f i x) k) x := by
  have hmono : ∀ x, Monotone fun k => f (Tuple.sort (fun i => f i x) k) x := fun x =>
    Tuple.monotone_sort fun i => f i x
  refine OrderTopology.continuous_iff.2 fun c => ⟨?_, ?_⟩
  · have h1 : (fun x => f (Tuple.sort (fun i => f i x) k) x) ⁻¹' Ioi c =
        ⋃ S ∈ {S : Finset (Fin n) | S.card = n - k}, ⋂ i ∈ S, {x | c < f i x} := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
      constructor
      · intro h
        refine ⟨(Finset.Ici k).map (Tuple.sort fun i => f i x).toEmbedding, by simp, fun i hi => ?_⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
        exact h.trans_le (hmono x (Finset.mem_Ici.1 hj))
      · rintro ⟨S, hS, h⟩
        by_contra h2
        have h3 : S ⊆ (Finset.Ioi k).map (Tuple.sort fun i => f i x).toEmbedding := fun i hi => by
          refine Finset.mem_map.2 ⟨(Tuple.sort fun i => f i x).symm i, Finset.mem_Ioi.2 ?_, by simp⟩
          by_contra h4
          have h5 := hmono x (not_lt.1 h4)
          simp only [Equiv.apply_symm_apply] at h5
          exact h2 ((h i hi).trans_le h5)
        have h4 := Finset.card_le_card h3
        rw [hS, Finset.card_map, Fin.card_Ioi] at h4
        omega
    rw [h1]
    exact isOpen_biUnion fun S _ =>
      isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (hf i)
  · have h1 : (fun x => f (Tuple.sort (fun i => f i x) k) x) ⁻¹' Iio c =
        ⋃ S ∈ {S : Finset (Fin n) | S.card = k + 1}, ⋂ i ∈ S, {x | f i x < c} := by
      ext x
      simp only [mem_preimage, mem_Iio, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
      constructor
      · intro h
        refine ⟨(Finset.Iic k).map (Tuple.sort fun i => f i x).toEmbedding, by simp, fun i hi => ?_⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
        exact (hmono x (Finset.mem_Iic.1 hj)).trans_lt h
      · rintro ⟨S, hS, h⟩
        by_contra h2
        have h3 : S ⊆ (Finset.Iio k).map (Tuple.sort fun i => f i x).toEmbedding := fun i hi => by
          refine Finset.mem_map.2 ⟨(Tuple.sort fun i => f i x).symm i, Finset.mem_Iio.2 ?_, by simp⟩
          by_contra h4
          have h5 := hmono x (not_lt.1 h4)
          simp only [Equiv.apply_symm_apply] at h5
          exact h2 (h5.trans_lt (h i hi))
        have h4 := Finset.card_le_card h3
        rw [hS, Finset.card_map, Fin.card_Iio] at h4
        omega
    rw [h1]
    exact isOpen_biUnion fun S _ =>
      isOpen_biInter_finset fun i _ => isOpen_lt (hf i) continuous_const

/-! ### Piecewise linear interpolation -/

/-- The function that increases linearly from `0` to `c` between `u` and `v` and is constant
elsewhere. -/
def linearStep (u v c y : ℝ) : ℝ := c * max 0 (min 1 ((y - u) / (v - u)))

private theorem monotone_linearStep {u v c : ℝ} (huv : u ≤ v) (hc : 0 ≤ c) :
    Monotone (linearStep u v c) := fun y z h => by
  unfold linearStep
  have : 0 ≤ v - u := sub_nonneg.2 huv
  gcongr

private theorem linearStep_of_le {u v c y : ℝ} (huv : u ≤ v) (h : y ≤ u) :
    linearStep u v c y = 0 := by
  have h1 : (y - u) / (v - u) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 huv)
  rw [linearStep, max_eq_left ((min_le_right _ _).trans h1), mul_zero]

private theorem linearStep_of_ge {u v c y : ℝ} (huv : u ≤ v) (hc : u = v → c = 0) (h : v ≤ y) :
    linearStep u v c y = c := by
  rcases huv.eq_or_lt with h1 | h1
  · rw [linearStep, hc h1, zero_mul]
  · have h2 : 1 ≤ (y - u) / (v - u) := by
      rw [le_div_iff₀ (sub_pos.2 h1)]
      linarith
    rw [linearStep, min_eq_left h2, max_eq_right zero_le_one, mul_one]

private theorem linearStep_lt {u v c y z : ℝ} (hc : u < v → 0 < c) (h1 : u ≤ y) (h2 : y < v)
    (h3 : y < z) : linearStep u v c y < linearStep u v c z := by
  have huv : 0 < v - u := by linarith
  have h4 : (y - u) / (v - u) < 1 := (div_lt_one huv).2 (by linarith)
  have h5 : 0 ≤ (y - u) / (v - u) := div_nonneg (by linarith) huv.le
  have h6 : (y - u) / (v - u) < (z - u) / (v - u) :=
    (div_lt_div_iff_of_pos_right huv).2 (by linarith)
  unfold linearStep
  refine mul_lt_mul_of_pos_left ?_ (hc (by linarith))
  rw [min_eq_right h4.le, max_eq_right h5]
  exact lt_max_of_lt_right (lt_min h4 h6)

private theorem continuous_linearStep {u v c : A → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hc : Continuous c) (h : ∀ x, u x = v x → c x = 0) :
    Continuous fun p : A × ℝ => linearStep (u p.1) (v p.1) (c p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨x, y⟩ => ?_
  by_cases hx : u x = v x
  · have h1 : linearStep (u x) (v x) (c x) y = 0 := by rw [linearStep, h x hx, zero_mul]
    change Tendsto _ _ (𝓝 (linearStep (u x) (v x) (c x) y))
    rw [h1]
    refine squeeze_zero_norm (a := fun p : A × ℝ => ‖c p.1‖) (fun p => ?_) ?_
    · rw [linearStep, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    · have h2 : Tendsto (fun p : A × ℝ => ‖c p.1‖) (𝓝 (x, y)) (𝓝 ‖c x‖) :=
        ((hc.comp continuous_fst).norm).tendsto _
      rwa [h x hx, norm_zero] at h2
  · have h1 : v x - u x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    unfold linearStep
    fun_prop (disch := exact h1)

/-- The piecewise linear function that maps `a k` to `b k` for `k ≤ N` and has slope `1` outside
`[a 0, a N]`. -/
def interpolation (N : ℕ) (a b : ℕ → ℝ) (y : ℝ) : ℝ :=
  b 0 + min (y - a 0) 0 + max (y - a N) 0 +
    ∑ k ∈ Finset.range N, linearStep (a k) (a (k + 1)) (b (k + 1) - b k) y

section Interpolation

variable {N : ℕ} {a b : ℕ → ℝ}

private theorem interpolation_apply (ha : Monotone a) (h : ∀ k, a k < a (k + 1) ↔ b k < b (k + 1))
    (hb : Monotone b) {k : ℕ} (hk : k ≤ N) : interpolation N a b (a k) = b k := by
  have h1 : ∑ l ∈ Finset.range N, linearStep (a l) (a (l + 1)) (b (l + 1) - b l) (a k) =
      ∑ l ∈ Finset.range k, (b (l + 1) - b l) := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hk) fun l _ hl => linearStep_of_le
      (ha l.le_succ) (ha (not_lt.1 fun h2 => hl (Finset.mem_range.2 h2)))]
    refine Finset.sum_congr rfl fun l hl => linearStep_of_ge (ha l.le_succ) (fun h2 => ?_)
      (ha (Finset.mem_range.1 hl))
    exact sub_eq_zero.2 (le_antisymm (not_lt.1 fun h3 => ((h l).2 h3).ne h2) (hb l.le_succ))
  rw [interpolation, h1, Finset.sum_range_sub, min_eq_right (sub_nonneg.2 (ha k.zero_le)),
    max_eq_right (sub_nonpos.2 (ha hk))]
  ring

private theorem strictMono_interpolation (ha : Monotone a) (hb : Monotone b)
    (h : ∀ k, a k < a (k + 1) ↔ b k < b (k + 1)) : StrictMono (interpolation N a b) := by
  intro y z hyz
  have h1 : ∀ k ∈ Finset.range N, linearStep (a k) (a (k + 1)) (b (k + 1) - b k) y ≤
      linearStep (a k) (a (k + 1)) (b (k + 1) - b k) z := fun k _ =>
    monotone_linearStep (ha k.le_succ) (sub_nonneg.2 (hb k.le_succ)) hyz.le
  have h2 := Finset.sum_le_sum h1
  have h3 : min (y - a 0) 0 ≤ min (z - a 0) 0 := min_le_min_right _ (by linarith)
  have h4 : max (y - a N) 0 ≤ max (z - a N) 0 := max_le_max_right _ (by linarith)
  unfold interpolation
  rcases lt_or_ge y (a 0) with h5 | h5
  · have h6 : min (y - a 0) 0 < min (z - a 0) 0 := by
      rw [min_eq_left (by linarith)]
      exact lt_min (by linarith) (by linarith)
    linarith
  rcases le_or_gt (a N) y with h6 | h6
  · have h7 : max (y - a N) 0 < max (z - a N) 0 := by
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    linarith
  -- `y` lies between two consecutive breakpoints
  obtain ⟨k, hk, h7, h8⟩ : ∃ k < N, a k ≤ y ∧ y < a (k + 1) := by
    by_contra! h7
    have h8 : ∀ k ≤ N, a k ≤ y := fun k => by
      induction k with
      | zero => exact fun _ => h5
      | succ k ih => exact fun hk => h7 k hk (ih (Nat.le_of_succ_le hk))
    exact absurd (h8 N le_rfl) (not_le.2 h6)
  have h9 := Finset.sum_lt_sum h1 ⟨k, Finset.mem_range.2 hk,
    linearStep_lt (fun h9 => sub_pos.2 ((h k).1 h9)) h7 h8 hyz⟩
  linarith

private theorem surjective_interpolation (ha : Monotone a) (hb : Monotone b)
    (hc : Continuous (interpolation N a b)) : Surjective (interpolation N a b) := by
  refine hc.surjective ?_ ?_
  · have h1 : ∀ᶠ y in atTop, b 0 + (y - a N) ≤ interpolation N a b y := by
      filter_upwards [eventually_ge_atTop (a 0)] with y hy
      have h2 : 0 ≤ ∑ k ∈ Finset.range N, linearStep (a k) (a (k + 1)) (b (k + 1) - b k) y :=
        Finset.sum_nonneg fun k _ => mul_nonneg (sub_nonneg.2 (hb k.le_succ)) (le_max_left _ _)
      rw [interpolation, min_eq_right (sub_nonneg.2 hy)]
      linarith [le_max_left (y - a N) 0]
    refine tendsto_atTop_mono' _ h1 (tendsto_atTop_add_const_left _ _ ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  · have h1 : ∀ᶠ y in atBot, interpolation N a b y ≤ b 0 + (y - a 0) := by
      filter_upwards [eventually_le_atBot (a 0)] with y hy
      have h2 : ∑ k ∈ Finset.range N, linearStep (a k) (a (k + 1)) (b (k + 1) - b k) y = 0 :=
        Finset.sum_eq_zero fun k _ =>
          linearStep_of_le (ha k.le_succ) (hy.trans (ha k.zero_le))
      rw [interpolation, h2, max_eq_right (sub_nonpos.2 (hy.trans (ha N.zero_le))),
        min_eq_left (sub_nonpos.2 hy)]
      linarith
    refine tendsto_atBot_mono' _ h1 (tendsto_atBot_add_const_left _ _ ?_)
    exact tendsto_atBot_add_const_right _ _ tendsto_id

private theorem continuous_interpolation {a b : A → ℕ → ℝ} (ha : ∀ k, Continuous fun x => a x k)
    (hb : ∀ k, Continuous fun x => b x k) (hab : ∀ x k, a x k = a x (k + 1) → b x k = b x (k + 1)) :
    Continuous fun p : A × ℝ => interpolation N (a p.1) (b p.1) p.2 := by
  have h1 : ∀ k, Continuous fun p : A × ℝ => a p.1 k := fun k => (ha k).comp continuous_fst
  have h2 : Continuous fun p : A × ℝ => b p.1 0 := (hb 0).comp continuous_fst
  unfold interpolation
  refine ((h2.add ((continuous_snd.sub (h1 0)).min continuous_const)).add
    ((continuous_snd.sub (h1 N)).max continuous_const)).add (continuous_finsetSum _ fun k _ => ?_)
  exact continuous_linearStep (ha k) (ha (k + 1)) ((hb (k + 1)).sub (hb k)) fun x hx =>
    sub_eq_zero.2 (hab x k hx).symm

end Interpolation

/-! ### The homeomorphism -/

/-- The values of `f` in increasing order, and the values of `g` in the same order. -/
private theorem exists_breakpoints {N : ℕ} {f g : Fin (N + 1) → A → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (h : ∀ x i j, f i x < f j x ↔ g i x < g j x) :
    ∃ a b : A → ℕ → ℝ, (∀ k, Continuous fun x => a x k) ∧ (∀ k, Continuous fun x => b x k) ∧
      (∀ x, Monotone (a x)) ∧ (∀ x, Monotone (b x)) ∧
      (∀ x k, a x k < a x (k + 1) ↔ b x k < b x (k + 1)) ∧
      ∀ x i, ∃ k ≤ N, a x k = f i x ∧ b x k = g i x := by
  -- the breakpoints are continued by the largest one
  obtain ⟨e, he, he'⟩ : ∃ e : ℕ → Fin (N + 1), Monotone e ∧ ∀ k : Fin (N + 1), e k = k :=
    ⟨fun k => ⟨min k N, by omega⟩, fun k l hkl => Fin.mk_le_mk.2 (min_le_min_right _ hkl),
      fun k => Fin.ext (min_eq_left (Nat.lt_succ_iff.1 k.2))⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : A → Equiv.Perm (Fin (N + 1)), σ = fun x => Tuple.sort fun i => f i x :=
    ⟨_, rfl⟩
  have ha0 : ∀ x, Monotone fun k => f (σ x k) x := fun x => by
    rw [hσ]
    exact Tuple.monotone_sort fun i => f i x
  have hb0 : ∀ x, Monotone fun k => g (σ x k) x := fun x k l hkl =>
    not_lt.1 fun h1 => ((h x (σ x l) (σ x k)).2 h1).not_ge (ha0 x hkl)
  refine ⟨fun x k => f (σ x (e k)) x, fun x k => g (σ x (e k)) x, fun k => ?_, fun k => ?_,
    fun x => (ha0 x).comp he, fun x => (hb0 x).comp he, fun x k => h x _ _, fun x i => ?_⟩
  · rw [hσ]
    exact continuous_apply_sort hf (e k)
  · have h1 : (fun x => g (σ x (e k)) x) = fun x => g (Tuple.sort (fun i => g i x) (e k)) x := by
      funext x
      exact congrFun (Tuple.comp_sort_eq_comp_iff_monotone (f := fun i => g i x) (σ := σ x) |>.2
        (hb0 x)) (e k)
    rw [h1]
    exact continuous_apply_sort hg (e k)
  · refine ⟨(σ x).symm i, Nat.lt_succ_iff.1 ((σ x).symm i).2, ?_, ?_⟩ <;>
      simp only [he', Equiv.apply_symm_apply]

private theorem exists_homeomorph_over_fin {n : ℕ} {f g : Fin n → A → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (h : ∀ x i j, f i x < f j x ↔ g i x < g j x) :
    ∃ φ : A × ℝ ≃ₜ A × ℝ, (∀ p, (φ p).1 = p.1) ∧ ∀ p i,
      SignType.sign ((φ p).2 - g i (φ p).1) = SignType.sign (p.2 - f i p.1) := by
  rcases n with _ | N
  · exact ⟨.refl _, fun _ => rfl, fun _ i => i.elim0⟩
  obtain ⟨a, b, hac, hbc, ha, hb, hlt, hval⟩ := exists_breakpoints hf hg h
  have hs := continuous_interpolation (N := N) hac hbc fun x k hk =>
    le_antisymm (hb x k.le_succ) (not_lt.1 fun h1 => ((hlt x k).2 h1).ne hk)
  have hm : ∀ x, StrictMono (interpolation N (a x) (b x)) := fun x =>
    strictMono_interpolation (ha x) (hb x) (hlt x)
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_strictMono hs hm fun x =>
    surjective_interpolation (ha x) (hb x) (hs.comp (continuous_const.prodMk continuous_id))
  refine ⟨φ, fun p => by rw [hφ], fun p i => ?_⟩
  obtain ⟨k, hk, h1, h2⟩ := hval p.1 i
  have h3 : interpolation N (a p.1) (b p.1) (f i p.1) = g i p.1 := by
    rw [← h1, ← h2]
    exact interpolation_apply (ha p.1) (hlt p.1) (hb p.1) hk
  rw [hφ]
  dsimp only
  rw [← h3]
  rcases lt_trichotomy p.2 (f i p.1) with h1 | h1 | h1
  · rw [sign_neg (sub_neg.2 h1), sign_neg (sub_neg.2 (hm p.1 h1))]
  · rw [h1, sub_self, sub_self]
  · rw [sign_pos (sub_pos.2 h1), sign_pos (sub_pos.2 (hm p.1 h1))]

/-- **The homeomorphism over `A`.** Let `f i` and `g i` be finitely many continuous functions on `A`
with the same order over every point. Then there is a homeomorphism of `A × ℝ` that preserves the
first coordinate and carries the points above, on and below the graph of `f i` to the points above,
on and below the graph of `g i`, for every `i`. -/
theorem exists_homeomorph_over_of_lt_iff {ι : Type*} [Finite ι] {f g : ι → A → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (h : ∀ x i j, f i x < f j x ↔ g i x < g j x) :
    ∃ φ : A × ℝ ≃ₜ A × ℝ, (∀ p, (φ p).1 = p.1) ∧ ∀ p i,
      SignType.sign ((φ p).2 - g i (φ p).1) = SignType.sign (p.2 - f i p.1) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨φ, h1, h2⟩ := exists_homeomorph_over_fin (f := fun i => f (e.symm i))
    (g := fun i => g (e.symm i)) (fun i => hf _) (fun i => hg _) fun x i j => h x _ _
  exact ⟨φ, h1, fun p i => by simpa using h2 p (e i)⟩

end TopComb
