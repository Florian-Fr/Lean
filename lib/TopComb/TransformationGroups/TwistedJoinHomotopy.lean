module

public import TopComb.TransformationGroups.TwistedJoin
public import TopComb.TransformationGroups.StructureBundle
public import Mathlib.Topology.Homotopy.Basic

/-!
# Uniqueness of equivariant maps to a countable join

The homotopy of tom Dieck, *Transformation Groups*, I(6.14), used in I(8.12)(ii).
Move a label from slot `n` to `e n`, where `e n ≥ 2 n + 1`. Its progress at time `t`
is `2(n + 1)t - 1` clipped to the unit interval. Thus slot `e n` is already empty
when the new label starts moving into it. The two shifts `2 n + 1` and `2 n + 2`
have disjoint images, so one can interpolate linearly between the shifted maps.
-/

@[expose] public section

noncomputable section

open Function Set Topology unitInterval

namespace TopComb.MilnorJoin

variable {L X K : Type*} [TopologicalSpace L] [TopologicalSpace X]
  [Group K] [MulAction K L] [MulAction K X]

section Interpolation

variable (f g : C(X, MilnorJoin L)) (u v : I × X → ℕ → ℝ)
  (hu : ∀ z n, 0 < u z n → 0 < (f z.2).weight n)
  (hv : ∀ z n, 0 < v z n → 0 < (g z.2).weight n)
  (h0 : ∀ z n, 0 ≤ u z n ∧ 0 ≤ v z n)
  (hs : ∀ z, HasSum (fun n => u z n + v z n) 1)

private def blend (z : I × X) : MilnorJoin L where
  weight n := u z n + v z n
  nonneg n := add_nonneg (h0 z n).1 (h0 z n).2
  finite := ((f z.2).finite.union (g z.2).finite).subset (by
    intro n hn
    have hp := lt_of_le_of_ne (add_nonneg (h0 z n).1 (h0 z n).2) (Ne.symm hn)
    by_cases h : 0 < u z n
    · exact .inl (hu z n h).ne'
    · exact .inr (hv z n (by linarith)).ne')
  sum := hs z
  label n hp :=
    if h : 0 < u z n then (f z.2).label n (hu z n h)
    else (g z.2).label n (hv z n (by linarith))

private theorem continuous_blend
    (hc : ∀ n, Continuous fun z => u z n) (hd : ∀ n, Continuous fun z => v z n)
    (dis : ∀ z n, 0 < v z n → ¬ 0 < u z n) :
    Continuous (blend f g u v hu hv h0 hs) := by
  refine MilnorJoin.continuous ?_ ?_
  · intro n
    change Continuous fun z => u z n + v z n
    exact (hc n).add (hd n)
  intro n
  let S := {z : I × X // 0 < u z n + v z n}
  apply continuous_of_forall_isOpen
  intro z
  by_cases hz : 0 < u z.val n
  · let A := {x : S | 0 < u x.val n}
    refine ⟨A, isOpen_lt continuous_const ((hc n).comp continuous_subtype_val), hz, ?_⟩
    let r : A → {x : MilnorJoin L // 0 < x.weight n} :=
      fun x => ⟨f x.val.val.2, hu _ _ x.2⟩
    have hr : Continuous r := (f.continuous.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
    refine Continuous.congr ((continuous_label n).comp hr) ?_
    intro x
    dsimp only [domRestrict, blend]
    rw [dite_eq_left (show 0 < u x.val.val n from x.2)]
    rfl
  · have hvz : 0 < v z.val n := by
      have : 0 < u z.val n + v z.val n := z.2
      linarith
    let A := {x : S | 0 < v x.val n}
    refine ⟨A, isOpen_lt continuous_const ((hd n).comp continuous_subtype_val), hvz, ?_⟩
    let r : A → {x : MilnorJoin L // 0 < x.weight n} :=
      fun x => ⟨g x.val.val.2, hv _ _ x.2⟩
    have hr : Continuous r := (g.continuous.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
    refine Continuous.congr ((continuous_label n).comp hr) ?_
    intro x
    dsimp only [domRestrict, blend]
    rw [dite_eq_right (dis _ _ x.2)]
    rfl

private theorem equivariant_label {p : C(X, MilnorJoin L)}
    (hp : ∀ (k : K) x, p (k • x) = k • p x) (k : K) (x : X) (n : ℕ) (hx hy) :
    (p (k • x)).label n hx = k • (p x).label n hy := by
  revert hx
  rw [hp]
  exact fun _ => rfl

include hu hv h0 hs in
private theorem interpolate
    (hf : ∀ (k : K) x, f (k • x) = k • f x) (hg : ∀ (k : K) x, g (k • x) = k • g x)
    (hc : ∀ n, Continuous fun z => u z n) (hd : ∀ n, Continuous fun z => v z n)
    (dis : ∀ z n, 0 < v z n → ¬ 0 < u z n)
    (hstart : ∀ x n, u (0, x) n = (f x).weight n ∧ v (0, x) n = 0)
    (hend : ∀ x n, u (1, x) n = 0 ∧ v (1, x) n = (g x).weight n)
    (hi : ∀ t (k : K) x n, u (t, k • x) n = u (t, x) n ∧ v (t, k • x) n = v (t, x) n) :
    f.HomotopicWith g (fun p => ∀ (k : K) x, p (k • x) = k • p x) := by
  let H := blend f g u v hu hv h0 hs
  refine ⟨⟨⟨⟨H, continuous_blend _ _ _ _ _ _ _ _ hc hd dis⟩, ?_, ?_⟩, ?_⟩⟩
  · intro x
    refine ext (fun n => ?_) (fun n hx hy => ?_)
    · exact ((congrArg₂ (· + ·) (hstart x n).1 (hstart x n).2).trans (add_zero _))
    · have h : 0 < u (0, x) n := by rw [(hstart x n).1]; exact hy
      change (H (0, x)).label n _ = _
      dsimp only [H, blend]
      rw [dite_eq_left h]
  · intro x
    refine ext (fun n => ?_) (fun n hx hy => ?_)
    · exact ((congrArg₂ (· + ·) (hend x n).1 (hend x n).2).trans (zero_add _))
    · have h : ¬ 0 < u (1, x) n := by rw [(hend x n).1]; exact lt_irrefl _
      change (H (1, x)).label n _ = _
      dsimp only [H, blend]
      rw [dite_eq_right h]
  · intro t k x
    change H (t, k • x) = k • H (t, x)
    refine ext (fun n => congrArg₂ (· + ·) (hi t k x n).1 (hi t k x n).2)
      (fun n hx hy => ?_)
    rw [label_smul]
    dsimp only [H, blend]
    by_cases hn : 0 < u (t, x) n
    · rw [dite_eq_left (show 0 < u (t, k • x) n by rw [(hi t k x n).1]; exact hn),
        dite_eq_left hn]
      exact equivariant_label hf k x n _ _
    · rw [dite_eq_right (show ¬ 0 < u (t, k • x) n by rw [(hi t k x n).1]; exact hn),
        dite_eq_right hn]
      exact equivariant_label hg k x n _ _

end Interpolation

section Shifts

variable (e : ℕ → ℕ) (he : Injective e)

private theorem pos_extend {w : ℕ → ℝ} {n : ℕ} (hn : 0 < extend e w 0 n) :
    ∃ i, e i = n := by
  by_contra h
  rw [extend_apply' _ _ _ h] at hn
  exact lt_irrefl (0 : ℝ) hn

include he in
private theorem ext_pos {w : ℕ → ℝ} {n : ℕ} (hn : 0 < extend e w 0 n) :
    0 < w (invFun e n) := by
  obtain ⟨i, rfl⟩ := pos_extend e hn
  rw [leftInverse_invFun he i]
  rwa [he.extend_apply] at hn

private def shift (x : MilnorJoin L) : MilnorJoin L where
  weight := extend e x.weight 0
  nonneg n := by
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h
      rw [he.extend_apply]
      exact x.nonneg i
    · rw [extend_apply' _ _ _ h]
      exact le_rfl
  finite := by rw [support_extend_zero he]; exact x.finite.image e
  sum := (hasSum_extend_zero he).mpr x.sum
  label n hn := x.label _ (ext_pos e he hn)

include he in
private theorem continuous_extend {A : Type*} [TopologicalSpace A] {w : A → ℕ → ℝ}
    (hw : ∀ n, Continuous fun a => w a n) (n : ℕ) :
    Continuous fun a => extend e (w a) 0 n := by
  by_cases h : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := h
    simp only [he.extend_apply]
    exact hw i
  · simp only [extend_apply' _ _ _ h]
    exact continuous_const

private def shifted (f : C(X, MilnorJoin L)) : C(X, MilnorJoin L) where
  toFun x := shift e he (f x)
  continuous_toFun := by
    refine MilnorJoin.continuous ?_ ?_
    · exact continuous_extend e he (w := fun x => (f x).weight)
        (fun n => (continuous_weight n).comp f.continuous)
    · intro n
      let r : {x : X // 0 < (shift e he (f x)).weight n} →
          {y : MilnorJoin L // 0 < y.weight (invFun e n)} :=
        fun x => ⟨f x.val, ext_pos e he x.2⟩
      exact (continuous_label _).comp (f := r)
        ((f.continuous.comp continuous_subtype_val).subtype_mk _)

include he in
private theorem shifted_smul {f : C(X, MilnorJoin L)} (hf : ∀ (k : K) x, f (k • x) = k • f x)
    (k : K) (x : X) : shifted e he f (k • x) = k • shifted e he f x := by
  change shift e he (f (k • x)) = k • shift e he (f x)
  rw [hf]
  exact ext (fun _ => rfl) (fun _ _ _ => rfl)

private def elapsed (t : I) (n : ℕ) : ℝ :=
  min 1 (max 0 (2 * ((n : ℝ) + 1) * t.val - 1))

private theorem elapsed_zero (n : ℕ) : elapsed 0 n = 0 := by norm_num [elapsed]
private theorem elapsed_one (n : ℕ) : elapsed 1 n = 1 := by
  apply min_eq_left
  apply le_max_of_le_right
  change (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) * 1 - 1
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem elapsed_nonneg (t : I) (n : ℕ) : 0 ≤ elapsed t n :=
  le_min zero_le_one (le_max_left _ _)

private theorem elapsed_le_one (t : I) (n : ℕ) : elapsed t n ≤ 1 := min_le_left _ _

private theorem continuous_elapsed (n : ℕ) : Continuous fun t : I => elapsed t n := by
  unfold elapsed
  fun_prop

private theorem elapsed_disjoint (hle : ∀ n, 2 * n + 1 ≤ e n) (t : I) (n : ℕ)
    (h : 0 < elapsed t n) : elapsed t (e n) = 1 := by
  apply min_eq_left
  apply le_max_of_le_right
  have hh : 0 < 2 * ((n : ℝ) + 1) * t.val - 1 := by
    by_contra! hh
    exact h.not_ge (min_le_of_right_le (max_le le_rfl hh))
  have hn : 2 * (n : ℝ) + 1 ≤ e n := by exact_mod_cast hle n
  nlinarith [mul_le_mul_of_nonneg_right hn t.2.1]

end Shifts

/-- Moving the labels into the slots of a sufficiently fast injection is homotopic to
the original map, through equivariant maps. -/
private theorem homotopic_shift (e : ℕ → ℕ) (he : Injective e)
    (hle : ∀ n, 2 * n + 1 ≤ e n) {f : C(X, MilnorJoin L)}
    (hf : ∀ (k : K) x, f (k • x) = k • f x) :
    f.HomotopicWith (shifted e he f) (fun p => ∀ (k : K) x, p (k • x) = k • p x) := by
  let a (z : I × X) (n : ℕ) := elapsed z.1 n * (f z.2).weight n
  let u (z : I × X) (n : ℕ) := (f z.2).weight n - a z n
  let v (z : I × X) := extend e (a z) 0
  have hu (z : I × X) (n : ℕ) (h : 0 < u z n) : 0 < (f z.2).weight n :=
    lt_of_le_of_lt (mul_nonneg (elapsed_nonneg _ _) ((f z.2).nonneg n)) (sub_pos.mp h)
  have hv (z : I × X) (n : ℕ) (h : 0 < v z n) : 0 < (shifted e he f z.2).weight n := by
    obtain ⟨i, rfl⟩ := pos_extend e h
    change 0 < extend e (f z.2).weight 0 (e i)
    rw [he.extend_apply]
    rw [show v z (e i) = a z i from he.extend_apply _ _ _] at h
    exact pos_of_mul_pos_right h (elapsed_nonneg _ _)
  have h0 (z : I × X) (n : ℕ) : 0 ≤ u z n ∧ 0 ≤ v z n := by
    refine ⟨sub_nonneg.mpr (mul_le_of_le_one_left ((f z.2).nonneg n) (elapsed_le_one _ _)), ?_⟩
    unfold v
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := hn
      rw [he.extend_apply]
      exact mul_nonneg (elapsed_nonneg _ _) ((f z.2).nonneg _)
    · rw [extend_apply' _ _ _ hn]
      exact le_rfl
  have hs (z : I × X) : HasSum (fun n => u z n + v z n) 1 := by
    have ha : Summable (a z) := by
      refine summable_of_ne_finset_zero (s := (f z.2).finite.toFinset) fun n hn => ?_
      have hw : (f z.2).weight n = 0 := by
        by_contra h
        exact hn ((f z.2).finite.mem_toFinset.mpr h)
      exact mul_eq_zero_of_right _ hw
    have hsum := ((f z.2).sum.sub ha.hasSum).add ((hasSum_extend_zero he).mpr ha.hasSum)
    rw [sub_add_cancel] at hsum
    exact hsum
  have hw (n : ℕ) : Continuous fun z : I × X => (f z.2).weight n :=
    (continuous_weight n).comp (f.continuous.comp continuous_snd)
  have ha (n : ℕ) : Continuous fun z => a z n :=
    ((continuous_elapsed n).comp continuous_fst).mul (hw n)
  refine interpolate f (shifted e he f) u v hu hv h0 hs hf (shifted_smul e he hf)
    (fun n => (hw n).sub (ha n)) (continuous_extend e he ha) ?_ ?_ ?_ ?_
  · intro z n hn
    obtain ⟨i, rfl⟩ := pos_extend e hn
    rw [show v z (e i) = a z i from he.extend_apply _ _ _] at hn
    have hi : 0 < elapsed z.1 i := pos_of_mul_pos_left hn ((f z.2).nonneg _)
    simp [u, a, elapsed_disjoint e hle z.1 i hi]
  · intro x n
    have hzero : a (0, x) = 0 := funext fun j => by simp [a, elapsed_zero]
    simp [u, v, hzero]
  · intro x n
    have hone : a (1, x) = (f x).weight := funext fun j => by simp [a, elapsed_one]
    simp only [u, v, hone, sub_self]
    exact ⟨trivial, rfl⟩
  · intro t k x n
    have haeq : a (t, k • x) = a (t, x) := funext fun j => by simp [a, hf]
    simp [u, v, haeq, hf]

/-- Disjointly supported maps can be linearly interpolated, including at the endpoints. -/
private theorem homotopic_disjoint {f g : C(X, MilnorJoin L)}
    (hf : ∀ (k : K) x, f (k • x) = k • f x) (hg : ∀ (k : K) x, g (k • x) = k • g x)
    (hd : ∀ x n, 0 < (g x).weight n → ¬ 0 < (f x).weight n) :
    f.HomotopicWith g (fun p => ∀ (k : K) x, p (k • x) = k • p x) := by
  let u (z : I × X) (n : ℕ) := (1 - z.1.val) * (f z.2).weight n
  let v (z : I × X) (n : ℕ) := z.1.val * (g z.2).weight n
  have hu (z : I × X) (n : ℕ) (h : 0 < u z n) : 0 < (f z.2).weight n :=
    pos_of_mul_pos_right h (sub_nonneg.mpr z.1.2.2)
  have hv (z : I × X) (n : ℕ) (h : 0 < v z n) : 0 < (g z.2).weight n :=
    pos_of_mul_pos_right h z.1.2.1
  refine interpolate f g u v hu hv
    (fun z n => ⟨mul_nonneg (sub_nonneg.mpr z.1.2.2) ((f z.2).nonneg n),
      mul_nonneg z.1.2.1 ((g z.2).nonneg n)⟩) ?_ hf hg ?_ ?_
    (fun z n h h' => hd _ _ (hv z n h) (hu z n h'))
    (fun x n => by simp [u, v]) (fun x n => by simp [u, v]) (fun t k x n => by simp [u, v, hf, hg])
  · intro z
    have h := ((f z.2).sum.mul_left (1 - z.1.val)).add ((g z.2).sum.mul_left z.1.val)
    rw [mul_one, mul_one, sub_add_cancel] at h
    exact h
  · exact fun n => (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_weight n).comp (f.continuous.comp continuous_snd))
  · exact fun n => (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_weight n).comp (g.continuous.comp continuous_snd))

/-- **Uniqueness up to equivariant homotopy** (tom Dieck, *Transformation Groups*, I(6.14)).
Any two equivariant maps into Milnor's countable join are equivariantly homotopic. -/
theorem equivariant_homotopy {f g : C(X, MilnorJoin L)}
    (hf : ∀ (k : K) x, f (k • x) = k • f x) (hg : ∀ (k : K) x, g (k • x) = k • g x) :
    f.HomotopicWith g (fun p => ∀ (k : K) x, p (k • x) = k • p x) := by
  let e (n : ℕ) := 2 * n + 1
  let d (n : ℕ) := 2 * n + 2
  have he : Injective e := by intro i j h; unfold e at h; omega
  have hd : Injective d := by intro i j h; unfold d at h; omega
  refine (homotopic_shift e he (fun _ => le_rfl) hf).trans
    ((homotopic_disjoint (shifted_smul e he hf) (shifted_smul d hd hg) ?_).trans
      (homotopic_shift d hd (fun n => by unfold d; omega) hg).symm)
  intro x n hn hm
  obtain ⟨i, hi⟩ := pos_extend d (w := (g x).weight) hn
  obtain ⟨j, hj⟩ := pos_extend e (w := (f x).weight) hm
  unfold d at hi
  unfold e at hj
  omega

end TopComb.MilnorJoin
