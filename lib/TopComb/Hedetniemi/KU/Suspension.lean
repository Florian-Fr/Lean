module

public import TopComb.Hedetniemi.Product.NullFamily
public import TopComb.Hedetniemi.KU.Geometry

/-!
# The suspension of a family of nullhomotopies over a sphere

Let `f` be an odd map from a unit sphere `S(E)` to the space of based nullhomotopies of `b` in sign
dimension `K`. Its values are extended over the unit ball of `E` by running each nullhomotopy only
up to the time `‖w‖` (`ballExtension`). With a further sign coordinate in the parameter space and in
the target this gives an odd map from `S(E × ℝ)` to the nullhomotopies in sign dimension `K + 1`
(`exists_suspension`). In the language of representation spheres this is the smash product with
`S^σ`.
-/

@[expose] public section

noncomputable section
open Set hiding inclusion
open Metric Topology Filter
open scoped unitInterval
open TopComb.Hedetniemi.Height

namespace TopComb.Hedetniemi.NullFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : FixedCircle} {b : C(FixedCircle, FixedCircle)} {K : ℕ}

/-- The extension of a family of nullhomotopies over the unit sphere to the whole space: at the
point `w` the nullhomotopy of the direction of `w` is evaluated at the time `min ‖w‖ 1`. -/
def ballExtension (f : C(UnitSphere E, NullSpace p b K)) (w : E) (x : FixedCircle) :
    ModelSphere K := by
  classical
  exact if h : w = 0 then inclusion (b x) else
    (f (normalized w h)).val (x, projIcc 0 1 zero_le_one ‖w‖)

theorem ballExtension_zero (f : C(UnitSphere E, NullSpace p b K)) (x : FixedCircle) :
    ballExtension f 0 x = inclusion (b x) := dite_eq_left rfl

theorem ballExtension_of_ne_zero (f : C(UnitSphere E, NullSpace p b K)) {w : E} (h : w ≠ 0)
    (x : FixedCircle) :
    ballExtension f w x = (f (normalized w h)).val (x, projIcc 0 1 zero_le_one ‖w‖) :=
  dite_eq_right h

theorem ballExtension_of_one_le (f : C(UnitSphere E, NullSpace p b K)) {w : E} (h : 1 ≤ ‖w‖)
    (x : FixedCircle) : ballExtension f w x = inclusion p := by
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [ballExtension_of_ne_zero f hw, projIcc_of_right_le _ h]
  exact (f _).2.2.1 x

theorem ballExtension_base (hb : b p = p) (f : C(UnitSphere E, NullSpace p b K)) (w : E) :
    ballExtension f w p = inclusion p := by
  by_cases hw : w = 0
  · rw [hw, ballExtension_zero, hb]
  · rw [ballExtension_of_ne_zero f hw]
    exact (f _).2.2.2 _

theorem ballExtension_neg (f : C(UnitSphere E, NullSpace p b K))
    (hf : ∀ z, f (-z) = Height.flip (f z)) (w : E) (x : FixedCircle) :
    ballExtension f (-w) x = reflect (ballExtension f w x) := by
  by_cases hw : w = 0
  · rw [hw, neg_zero, ballExtension_zero, reflect_inclusion]
  · have hn : normalized (-w) (neg_ne_zero.mpr hw) = -normalized w hw :=
      Subtype.ext (NormedSpace.normalize_neg _)
    rw [ballExtension_of_ne_zero f (neg_ne_zero.mpr hw), ballExtension_of_ne_zero f hw, hn, hf,
      norm_neg]
    rfl

theorem continuous_ballExtension [ProperSpace E] (f : C(UnitSphere E, NullSpace p b K)) :
    Continuous fun q : E × FixedCircle => ballExtension f q.1 q.2 := by
  have hF : Continuous fun q : UnitSphere E × (FixedCircle × I) => (f q.1).val q.2 :=
    continuous_eval.comp ((continuous_subtype_val.comp (f.continuous.comp continuous_fst)).prodMk
      continuous_snd)
  rw [continuous_iff_continuousAt]
  rintro ⟨w, x⟩
  by_cases hw : w = 0
  · subst w
    let G : C(FixedCircle × I, C(UnitSphere E, ModelSphere K)) :=
      ContinuousMap.curry ⟨fun q => (f q.2).val q.1, hF.comp continuous_swap⟩
    have hG : ∀ y, G (y, 0) = ContinuousMap.const _ (inclusion (b y)) := by
      intro y
      ext1 z
      exact (f z).2.1 y
    have hT : Tendsto (fun q : E × FixedCircle => dist (G (q.2, projIcc 0 1 zero_le_one ‖q.1‖))
        (ContinuousMap.const _ (inclusion (b x)))) (𝓝 (0, x)) (𝓝 0) := by
      have hc : Continuous fun q : E × FixedCircle =>
          dist (G (q.2, projIcc 0 1 zero_le_one ‖q.1‖))
            (ContinuousMap.const _ (inclusion (b x))) :=
        (G.continuous.comp (continuous_snd.prodMk
          (continuous_projIcc.comp continuous_fst.norm))).dist continuous_const
      have h := hc.tendsto ((0 : E), x)
      have h0 : projIcc (0 : ℝ) 1 zero_le_one ‖(0 : E)‖ = 0 := by
        rw [norm_zero]
        exact projIcc_left zero_le_one
      simp only [h0, hG, dist_self] at h
      exact h
    have hT' : Tendsto (fun q : E × FixedCircle =>
        dist (inclusion (k := K) (b q.2)) (inclusion (b x))) (𝓝 (0, x)) (𝓝 0) := by
      have hi : Continuous (inclusion (k := K)) :=
        (continuous_subtype_val.prodMk continuous_const).subtype_mk _
      have h := (((hi.comp (b.continuous.comp continuous_snd)).dist continuous_const).tendsto
        ((0 : E), x) : Tendsto (fun q : E × FixedCircle =>
          dist (inclusion (k := K) (b q.2)) (inclusion (b x))) _ _)
      simpa using h
    change Tendsto _ _ (𝓝 (ballExtension f 0 x))
    rw [ballExtension_zero, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) (by simpa using hT.add hT')
    by_cases hq : q.1 = 0
    · rw [hq, ballExtension_zero]
      exact le_add_of_nonneg_left dist_nonneg
    · rw [ballExtension_of_ne_zero f hq]
      refine le_trans ?_ (le_add_of_nonneg_right dist_nonneg)
      exact ContinuousMap.dist_apply_le_dist (f := G (q.2, projIcc 0 1 zero_le_one ‖q.1‖))
        (g := ContinuousMap.const _ (inclusion (b x))) (normalized q.1 hq)
  · have hU : IsOpen {q : E × FixedCircle | q.1 ≠ 0} :=
      isOpen_ne_fun continuous_fst continuous_const
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hw)
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun q : {q : E × FixedCircle | q.1 ≠ 0} =>
        (f (normalized q.val.1 q.2)).val (q.val.2, projIcc 0 1 zero_le_one ‖q.val.1‖) := by
      have h1 : Continuous fun q : {q : E × FixedCircle | q.1 ≠ 0} => q.val.1 :=
        continuous_subtype_val.fst
      exact hF.comp ((((h1.norm.inv₀ fun q => norm_ne_zero_iff.mpr q.2).smul h1).subtype_mk
        _).prodMk (continuous_subtype_val.snd.prodMk (continuous_projIcc.comp h1.norm)))
    exact hc.congr fun q => (ballExtension_of_ne_zero f q.2 _).symm

section Suspension

/-- The weight of the base point in the suspended family. -/
def suspensionWeight (s : ℝ) (t : I) : ℝ := (t : ℝ) * min 1 (2 * |s|)

/-- The suspended family before normalization: the convex combination of the extended family and the
base point, with a bump in the further sign coordinate. -/
def suspensionVector (T : (Height.W K × ℝ) ≃L[ℝ] Height.W (K + 1))
    (f : C(UnitSphere E, NullSpace p b K)) (w : E) (s : ℝ) (x : FixedCircle) (t : I) :
    Height.V × Height.W (K + 1) :=
  let q := (ballExtension f ((2 * (t : ℝ)) • w) x).val
  let l := suspensionWeight s t
  ((1 - l) • q.1 + l • p.val,
    T ((1 - l) • q.2, s * ((t : ℝ) * (1 - (t : ℝ)) * ‖q - (inclusion (k := K) p).val‖)))

variable (T : (Height.W K × ℝ) ≃L[ℝ] Height.W (K + 1)) (f : C(UnitSphere E, NullSpace p b K))

theorem continuous_suspensionVector [ProperSpace E] :
    Continuous fun u : (E × ℝ) × (FixedCircle × I) =>
      suspensionVector T f u.1.1 u.1.2 u.2.1 u.2.2 := by
  have t : Continuous fun u : (E × ℝ) × (FixedCircle × I) => (u.2.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd.snd
  have hq : Continuous fun u : (E × ℝ) × (FixedCircle × I) =>
      (ballExtension f ((2 * (u.2.2 : ℝ)) • u.1.1) u.2.1).val :=
    continuous_subtype_val.comp ((continuous_ballExtension f).comp
      (((continuous_const.mul t).smul continuous_fst.fst).prodMk continuous_snd.fst))
  have hl : Continuous fun u : (E × ℝ) × (FixedCircle × I) => suspensionWeight u.1.2 u.2.2 :=
    t.mul (continuous_const.min (continuous_const.mul continuous_fst.snd.abs))
  exact (((continuous_const.sub hl).smul hq.fst).add (hl.smul continuous_const)).prodMk
    (T.continuous.comp (((continuous_const.sub hl).smul hq.snd).prodMk
      (continuous_fst.snd.mul ((t.mul (continuous_const.sub t)).mul
        (hq.sub continuous_const).norm))))

theorem suspensionVector_of_eq_base {w : E} {s : ℝ} {x : FixedCircle} {t : I}
    (h : ballExtension f ((2 * (t : ℝ)) • w) x = inclusion p) :
    suspensionVector T f w s x t = (inclusion p).val := by
  simp only [suspensionVector, h, sub_self, norm_zero, mul_zero]
  simp [inclusion, ← add_smul]

theorem suspensionVector_time_zero (w : E) (s : ℝ) (x : FixedCircle) :
    suspensionVector T f w s x 0 = (inclusion (b x)).val := by
  simp [suspensionVector, suspensionWeight, ballExtension_zero, inclusion]

theorem suspensionVector_time_one {w : E} {s : ℝ} (h : ‖(w, s)‖ = 1) (x : FixedCircle) :
    suspensionVector T f w s x 1 = (inclusion p).val := by
  by_cases hw : 1 ≤ 2 * ‖w‖
  · apply suspensionVector_of_eq_base
    apply ballExtension_of_one_le
    simpa [norm_smul] using hw
  · have hs : |s| = 1 := by
      rw [Prod.norm_def, Real.norm_eq_abs] at h
      rcases max_choice ‖w‖ |s| with h' | h' <;> rw [h'] at h
      · linarith
      · exact h
    simp [suspensionVector, suspensionWeight, hs, inclusion]

theorem suspensionVector_ne_zero {w : E} {s : ℝ} (h : ‖(w, s)‖ = 1) (x : FixedCircle) (t : I) :
    suspensionVector T f w s x t ≠ 0 := by
  have hne : ∀ y : ModelSphere K, y.val ≠ 0 := fun y => unitSphere_val_ne_zero y
  have hne' : ∀ y : ModelSphere (K + 1), y.val ≠ 0 := fun y => unitSphere_val_ne_zero y
  by_cases hq : ballExtension f ((2 * (t : ℝ)) • w) x = inclusion p
  · rw [suspensionVector_of_eq_base T f hq]
    exact hne' _
  by_cases ht0 : t = 0
  · rw [ht0, suspensionVector_time_zero]
    exact hne' _
  by_cases ht1 : t = 1
  · rw [ht1, suspensionVector_time_one T f h]
    exact hne' _
  intro he
  have h2 := T.injective ((congrArg Prod.snd he).trans (map_zero T).symm)
  have hs : s = 0 := by
    have h3 := congrArg Prod.snd h2
    refine (mul_eq_zero.mp h3).resolve_right (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    · exact fun h => ht0 (Subtype.ext h)
    · exact fun h => ht1 (Subtype.ext (sub_eq_zero.mp h).symm)
    · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hq (Subtype.ext h))
  subst s
  refine hne (ballExtension f ((2 * (t : ℝ)) • w) x) (Prod.ext ?_ ?_)
  · simpa [suspensionVector, suspensionWeight] using congrArg Prod.fst he
  · simpa [suspensionWeight] using congrArg Prod.fst h2

theorem suspensionVector_neg (hf : ∀ z, f (-z) = Height.flip (f z)) (w : E) (s : ℝ)
    (x : FixedCircle) (t : I) :
    suspensionVector T f (-w) (-s) x t =
      ((suspensionVector T f w s x t).1, -(suspensionVector T f w s x t).2) := by
  have hn : ∀ y : ModelSphere K, ‖(reflect y).val - (inclusion (k := K) p).val‖ =
      ‖y.val - (inclusion (k := K) p).val‖ := by
    intro y
    simp only [reflect, inclusion, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, norm_neg]
  simp only [suspensionVector, smul_neg, ballExtension_neg f hf, hn, suspensionWeight, abs_neg]
  refine Prod.ext rfl ?_
  change T _ = -T _
  rw [← map_neg]
  congr 1
  exact Prod.ext (smul_neg _ _) (neg_mul _ _)

variable (E) in
/-- An odd map from the unit sphere of `E` to the nullhomotopies of `b` in sign dimension `K`
gives an odd map from the unit sphere of `E × ℝ` to the nullhomotopies in sign dimension
`K + 1`. -/
theorem exists_suspension [ProperSpace E] (hb : b p = p) (f : C(UnitSphere E, NullSpace p b K))
    (hf : ∀ z, f (-z) = Height.flip (f z)) :
    ∃ g : C(UnitSphere (E × ℝ), NullSpace p b (K + 1)), ∀ z, g (-z) = Height.flip (g z) := by
  let T : (Height.W K × ℝ) ≃L[ℝ] Height.W (K + 1) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Height.W])).toContinuousLinearEquiv
  let F : C(UnitSphere (E × ℝ) × (FixedCircle × I), ModelSphere (K + 1)) :=
    normalizedFamily (fun u => suspensionVector T f u.1.val.1 u.1.val.2 u.2.1 u.2.2)
      ((continuous_suspensionVector T f).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (fun u => suspensionVector_ne_zero T f (norm_eq_of_mem_sphere u.1) _ _)
  have hF : ∀ z x t (y : ModelSphere (K + 1)),
      suspensionVector T f z.val.1 z.val.2 x t = y.val → F (z, (x, t)) = y := by
    intro z x t y hy
    apply Subtype.ext
    change NormedSpace.normalize (suspensionVector T f z.val.1 z.val.2 x t) = y.val
    rw [hy, NormedSpace.normalize, norm_eq_of_mem_sphere y, inv_one, one_smul]
  refine ⟨⟨fun z => ⟨F.curry z, fun x => hF _ _ _ _ (suspensionVector_time_zero T f _ _ x),
    fun x => hF _ _ _ _ (suspensionVector_time_one T f (norm_eq_of_mem_sphere z) x),
    fun t => hF _ _ _ _ (suspensionVector_of_eq_base T f (ballExtension_base hb f _))⟩,
    F.curry.continuous.subtype_mk _⟩, fun z => ?_⟩
  apply Subtype.ext
  ext1 u
  apply Subtype.ext
  change NormedSpace.normalize (suspensionVector T f (-z.val.1) (-z.val.2) u.1 u.2) =
    ((NormedSpace.normalize (suspensionVector T f z.val.1 z.val.2 u.1 u.2)).1,
      -(NormedSpace.normalize (suspensionVector T f z.val.1 z.val.2 u.1 u.2)).2)
  rw [suspensionVector_neg T f hf]
  simp only [NormedSpace.normalize, Prod.norm_def, norm_neg, Prod.smul_mk, smul_neg, Prod.smul_fst,
    Prod.smul_snd]

end Suspension

end TopComb.Hedetniemi.NullFamily
