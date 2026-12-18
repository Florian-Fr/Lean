module

public import TopComb.Manifold.Surface.A2Disk
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Embedded circles and arcs, and cones over circle homeomorphisms

Tools of half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of
arXiv:2107.09816): the attaching maps of the handles of a Morse function are arbitrary embeddings
of circles and arcs into the boundary of a sublevel set, and they are compared here with the
parametrizations of the boundary circles of the polygon models.

* `angleFrom t₀`: a continuous angle (in turns) on the unit circle minus the point `circ t₀`, with
  values in `(t₀, t₀ + 1)`.
* `not_injective_of_continuous_circle_real`: there is no continuous injection of the circle into
  `ℝ`; hence a continuous injection of the circle into itself is onto
  (`surjective_of_injective_circle`).
* `exists_lift_arc`: a continuous injection of `[-1, 1]` into the circle is `circ ∘ λ` for a
  strictly monotone or antitone continuous `λ` with values in an interval `(t₀, t₀ + 1)`.
* `circLift g`: a `1`-periodic continuous map `g : ℝ → Z`, injective on `[0, 1)`, as a map of the
  circle; `exists_homeomorph_of_range_subset` and `exists_lift_of_range_subset` compare embedded
  circles and arcs in its image with it.
* `coneHomeomorph ψ`: the cone `z ↦ ‖z‖ ψ (z / ‖z‖)` over a homeomorphism `ψ` of the unit circle,
  a homeomorphism of the closed disc extending `ψ`.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

namespace TopComb.Surface

/-! ### The unit circle -/

/-- The unit circle of `ℂ`. -/
abbrev S1 : Type := Metric.sphere (0 : ℂ) 1

/-- The point of the unit circle at angle `t` turns. -/
def circS (t : ℝ) : S1 := ⟨circ t, by simp [norm_circ]⟩

@[simp]
theorem coe_circS (t : ℝ) : (circS t : ℂ) = circ t := rfl

theorem continuous_circS : Continuous circS := continuous_circ.subtype_mk _

theorem circS_eq_circS_iff {t t' : ℝ} : circS t = circS t' ↔ ∃ k : ℤ, t = t' + k := by
  rw [Subtype.ext_iff]; exact circ_eq_circ_iff

theorem circS_add_int (t : ℝ) (k : ℤ) : circS (t + k) = circS t :=
  circS_eq_circS_iff.2 ⟨k, rfl⟩

theorem circ_add (a b : ℝ) : circ (a + b) = circ a * circ b := by
  unfold circ
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem circ_zero : circ 0 = 1 := by simp [circ]

theorem circ_half : circ (1 / 2) = -1 := by
  unfold circ
  have : ((2 * π * (1 / 2) : ℝ) : ℂ) * Complex.I = π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

theorem circ_arg_div {w : ℂ} (hw : ‖w‖ = 1) : circ (Complex.arg w / (2 * π)) = w := by
  unfold circ
  have : ((2 * π * (Complex.arg w / (2 * π)) : ℝ) : ℂ) = (Complex.arg w : ℂ) := by
    congr 1; field_simp
  rw [this]
  have := Complex.norm_mul_exp_arg_mul_I w
  rwa [hw, Complex.ofReal_one, one_mul] at this

/-! ### An angle on the circle minus a point -/

/-- An angle, in turns, on the unit circle minus the point `circ t₀`, with values in
`(t₀, t₀ + 1)`. -/
def angleFrom (t₀ : ℝ) (z : ℂ) : ℝ :=
  t₀ + 1 / 2 + Complex.arg (-(z * circ (-t₀))) / (2 * π)

theorem circ_angleFrom (t₀ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : circ (angleFrom t₀ z) = z := by
  have hw : ‖-(z * circ (-t₀))‖ = 1 := by rw [norm_neg, norm_mul, hz, norm_circ, one_mul]
  unfold angleFrom
  rw [circ_add, circ_add, circ_arg_div hw, circ_half]
  have : circ t₀ * circ (-t₀) = 1 := by rw [← circ_add, add_neg_cancel, circ_zero]
  linear_combination z * this

theorem angleFrom_mem (t₀ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ circ t₀) :
    angleFrom t₀ z ∈ Ioo t₀ (t₀ + 1) := by
  have hpi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg (-(z * circ (-t₀)))
  have h2 := Complex.arg_le_pi (-(z * circ (-t₀)))
  unfold angleFrom
  refine ⟨?_, lt_of_le_of_ne ?_ ?_⟩
  · have : -(1 / 2 : ℝ) < Complex.arg (-(z * circ (-t₀))) / (2 * π) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  · have : Complex.arg (-(z * circ (-t₀))) / (2 * π) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · intro h
    apply hne
    have h' := circ_angleFrom t₀ hz
    unfold angleFrom at h'
    rw [h, circ_eq_circ_iff.2 ⟨1, by push_cast; ring⟩] at h'
    exact h'.symm

theorem continuousAt_angleFrom (t₀ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ circ t₀) :
    ContinuousAt (angleFrom t₀) z := by
  have hslit : -(z * circ (-t₀)) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    push Not at h
    have hw : ‖-(z * circ (-t₀))‖ = 1 := by rw [norm_neg, norm_mul, hz, norm_circ, one_mul]
    set w := -(z * circ (-t₀)) with hwdef
    have hre : w.re = -1 := by
      have h3 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hw, h.2] at h3
      nlinarith
    have hw1 : w = -1 := Complex.ext (by simp [hre]) (by simp [h.2])
    apply hne
    have h4 : z * circ (-t₀) = 1 := by rw [← neg_neg (z * circ (-t₀)), ← hwdef, hw1, neg_neg]
    have : circ (-t₀) * circ t₀ = 1 := by rw [← circ_add, neg_add_cancel, circ_zero]
    linear_combination circ t₀ * h4 - z * this
  unfold angleFrom
  refine continuousAt_const.add (ContinuousAt.div_const ?_ _)
  exact ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => -(w * circ (-t₀)))
    (Complex.continuousAt_arg hslit) (by fun_prop)

theorem angleFrom_circ {t₀ t : ℝ} (ht : t ∈ Ioo t₀ (t₀ + 1)) : angleFrom t₀ (circ t) = t := by
  have hne : circ t ≠ circ t₀ := by
    intro h
    obtain ⟨k, hk⟩ := circ_eq_circ_iff.1 h
    have h1 : (0 : ℝ) < k := by linarith [ht.1]
    have h2 : (k : ℝ) < 1 := by linarith [ht.2]
    have h1' : (0 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hm := angleFrom_mem t₀ (norm_circ t) hne
  obtain ⟨k, hk⟩ := circ_eq_circ_iff.1 (circ_angleFrom t₀ (norm_circ t))
  have h1 : (-1 : ℝ) < k := by linarith [ht.1, ht.2, hm.1, hm.2]
  have h2 : (k : ℝ) < 1 := by linarith [ht.1, ht.2, hm.1, hm.2]
  have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < (1 : ℤ) := by exact_mod_cast h2
  have : k = 0 := by omega
  rw [hk, this]; simp

/-! ### Continuous injections of the circle and of an interval -/

/-- There is no continuous injection of the circle into `ℝ`. -/
theorem not_injective_of_continuous_circle_real {f : S1 → ℝ} (hf : Continuous f) :
    ¬ Injective f := by
  intro hinj
  let φ : ℝ → ℝ := fun t => f (circS t) - f (circS (t + 1 / 2))
  have hφ : Continuous φ :=
    (hf.comp continuous_circS).sub (hf.comp (continuous_circS.comp (continuous_id.add continuous_const)))
  have h0 : φ (1 / 2) = -φ 0 := by
    simp only [φ, zero_add]
    rw [show (1 / 2 : ℝ) + 1 / 2 = 0 + ((1 : ℤ) : ℝ) by push_cast; ring, circS_add_int]
    ring
  have hmem : (0 : ℝ) ∈ uIcc (φ 0) (φ (1 / 2)) := by
    rw [h0, mem_uIcc]
    rcases le_total 0 (φ 0) with h | h
    · exact Or.inr ⟨by linarith, h⟩
    · exact Or.inl ⟨h, by linarith⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hφ.continuousOn hmem
  have := hinj (sub_eq_zero.1 ht)
  obtain ⟨k, hk⟩ := circS_eq_circS_iff.1 this
  have hk' : (k : ℝ) = -(1 / 2) := by linarith
  have h1 : (-1 : ℝ) < k := by linarith
  have h2 : (k : ℝ) < 0 := by linarith
  have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < (0 : ℤ) := by exact_mod_cast h2
  omega

/-- A continuous injection of the circle into itself is onto. -/
theorem surjective_of_injective_circle {f : S1 → S1} (hf : Continuous f) (hinj : Injective f) :
    Surjective f := by
  intro z₀
  by_contra hz
  push Not at hz
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, circ t₀ = z₀ := by
    refine ⟨Complex.arg z₀ / (2 * π), circ_arg_div ?_⟩
    simp
  have hne : ∀ z, (f z : ℂ) ≠ circ t₀ := fun z h => hz z (Subtype.ext (h.trans ht₀))
  have hnorm : ∀ z, ‖(f z : ℂ)‖ = 1 := fun z => by simp
  apply not_injective_of_continuous_circle_real (f := fun z => angleFrom t₀ (f z))
  · refine continuous_iff_continuousAt.2 fun z => ?_
    exact ContinuousAt.comp (g := angleFrom t₀) (f := fun w => (f w : ℂ))
      (continuousAt_angleFrom t₀ (hnorm z) (hne z)) (continuous_subtype_val.comp hf).continuousAt
  · intro a b h
    apply hinj
    apply Subtype.ext
    rw [← circ_angleFrom t₀ (hnorm a), ← circ_angleFrom t₀ (hnorm b)]
    exact congrArg circ h

/-- A continuous injection of `[-1, 1]` into the circle misses a point. -/
theorem exists_notMem_range_arc {f : ℝ → S1} (hf : ContinuousOn f (Icc (-1) 1))
    (hinj : InjOn f (Icc (-1) 1)) : ∃ z, ∀ s ∈ Icc (-1 : ℝ) 1, f s ≠ z := by
  by_contra hcon
  push Not at hcon
  let g : Icc (-1 : ℝ) 1 → S1 := fun s => f s
  have hg : Continuous g := hf.domRestrict
  have hgi : Injective g := fun a b h => Subtype.ext (hinj a.2 b.2 h)
  have hgs : Surjective g := fun z => by
    obtain ⟨s, hs, rfl⟩ := hcon z
    exact ⟨⟨s, hs⟩, rfl⟩
  let G : Icc (-1 : ℝ) 1 ≃ₜ S1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hg
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set z := f 0 with hzdef
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, circS t₀ = z := by
    refine ⟨Complex.arg (z : ℂ) / (2 * π), Subtype.ext (circ_arg_div ?_)⟩
    simp
  -- the circle minus `z` is connected
  have hU : IsPreconnected (circS '' Ioo t₀ (t₀ + 1)) :=
    isPreconnected_Ioo.image _ continuous_circS.continuousOn
  have hU' : circS '' Ioo t₀ (t₀ + 1) = {w | w ≠ z} := by
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩ h
      rw [← ht₀] at h
      obtain ⟨k, hk⟩ := circS_eq_circS_iff.1 h
      have h1 : (0 : ℝ) < k := by linarith [ht.1]
      have h2 : (k : ℝ) < 1 := by linarith [ht.2]
      have h1' : (0 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    · intro hw
      have hw1 : ‖(w : ℂ)‖ = 1 := by simp
      have hwne : (w : ℂ) ≠ circ t₀ := fun h => hw (Subtype.ext (h.trans (congrArg Subtype.val ht₀)))
      exact ⟨angleFrom t₀ w, angleFrom_mem t₀ hw1 hwne,
        Subtype.ext (circ_angleFrom t₀ hw1)⟩
  have hV : IsPreconnected ((fun s : Icc (-1 : ℝ) 1 => (s : ℝ)) '' (G.symm '' {w | w ≠ z})) := by
    rw [← hU']
    exact ((hU.image _ G.symm.continuous.continuousOn).image _
      continuous_subtype_val.continuousOn)
  have hm1 : (-1 : ℝ) ∈ (fun s : Icc (-1 : ℝ) 1 => (s : ℝ)) '' (G.symm '' {w | w ≠ z}) := by
    refine ⟨⟨-1, ⟨le_rfl, by norm_num⟩⟩, ⟨g ⟨-1, ⟨le_rfl, by norm_num⟩⟩, ?_, G.symm_apply_apply _⟩,
      rfl⟩
    intro h
    have := hinj ⟨le_rfl, by norm_num⟩ h0 h
    norm_num at this
  have hp1 : (1 : ℝ) ∈ (fun s : Icc (-1 : ℝ) 1 => (s : ℝ)) '' (G.symm '' {w | w ≠ z}) := by
    refine ⟨⟨1, ⟨by norm_num, le_rfl⟩⟩, ⟨g ⟨1, ⟨by norm_num, le_rfl⟩⟩, ?_, G.symm_apply_apply _⟩,
      rfl⟩
    intro h
    have := hinj ⟨by norm_num, le_rfl⟩ h0 h
    norm_num at this
  obtain ⟨s, ⟨w, hw, hws⟩, hs⟩ := hV.Icc_subset hm1 hp1 (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1) 1)
  apply hw
  have : s = ⟨0, h0⟩ := Subtype.ext hs
  rw [← G.apply_symm_apply w, hws, this]
  rfl

/-- **Continuous injections of an interval into the circle.** A continuous injection `f` of
`[-1, 1]` into the circle is `circ ∘ λ` for a continuous, strictly monotone or strictly antitone
`λ` with values in an interval `(t₀, t₀ + 1)`. -/
theorem exists_lift_arc {f : ℝ → S1} (hf : ContinuousOn f (Icc (-1) 1))
    (hinj : InjOn f (Icc (-1) 1)) :
    ∃ (t₀ : ℝ) (lam : ℝ → ℝ), ContinuousOn lam (Icc (-1) 1) ∧
      (StrictMonoOn lam (Icc (-1) 1) ∨ StrictAntiOn lam (Icc (-1) 1)) ∧
      MapsTo lam (Icc (-1) 1) (Ioo t₀ (t₀ + 1)) ∧ ∀ s ∈ Icc (-1 : ℝ) 1, circS (lam s) = f s := by
  obtain ⟨z, hz⟩ := exists_notMem_range_arc hf hinj
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, circ t₀ = z := by
    refine ⟨Complex.arg (z : ℂ) / (2 * π), circ_arg_div ?_⟩
    simp
  have hnorm : ∀ s, ‖(f s : ℂ)‖ = 1 := fun s => by simp
  have hne : ∀ s ∈ Icc (-1 : ℝ) 1, (f s : ℂ) ≠ circ t₀ := fun s hs h =>
    hz s hs (Subtype.ext (h.trans ht₀))
  have hcirc : ∀ s ∈ Icc (-1 : ℝ) 1, circS (angleFrom t₀ (f s)) = f s := fun s _ =>
    Subtype.ext (circ_angleFrom t₀ (hnorm s))
  have hc : ContinuousOn (fun s => angleFrom t₀ (f s)) (Icc (-1) 1) := by
    intro s hs
    exact ContinuousAt.comp_continuousWithinAt (g := angleFrom t₀) (f := fun w => (f w : ℂ))
      (continuousAt_angleFrom t₀ (hnorm s) (hne s hs))
      (ContinuousAt.comp_continuousWithinAt (g := Subtype.val) (f := f)
        continuous_subtype_val.continuousAt (hf s hs))
  have hi : InjOn (fun s => angleFrom t₀ (f s)) (Icc (-1) 1) := fun a ha b hb h => by
    apply hinj ha hb
    rw [← hcirc a ha, ← hcirc b hb]
    exact congrArg circS h
  exact ⟨t₀, _, hc, ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) hc hi,
    fun s hs => angleFrom_mem t₀ (hnorm s) (hne s hs), hcirc⟩

/-! ### Periodic curves as maps of the circle -/

section Curve

variable {Z : Type*} [TopologicalSpace Z] {g : ℝ → Z}

/-- A `1`-periodic map `g : ℝ → Z` as a map of the circle. -/
def circLift (g : ℝ → Z) (z : S1) : Z := g (angleFrom 0 z)

omit [TopologicalSpace Z] in
theorem periodic_int (hper : ∀ t, g (t + 1) = g t) (t : ℝ) (k : ℤ) : g (t + k) = g t := by
  have hnat : ∀ (t : ℝ) (n : ℕ), g (t + n) = g t := by
    intro t n
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, hper, ih]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact_mod_cast hnat t n
  · have := hnat (t + -(n : ℝ)) n
    simp only [neg_add_cancel_right] at this
    push_cast
    exact this.symm

omit [TopologicalSpace Z] in
theorem circLift_circS (hper : ∀ t, g (t + 1) = g t) (t : ℝ) : circLift g (circS t) = g t := by
  obtain ⟨k, hk⟩ := circ_eq_circ_iff.1 (circ_angleFrom 0 (norm_circ t))
  unfold circLift
  change g (angleFrom 0 (circ t)) = g t
  rw [hk, periodic_int hper]

theorem continuous_circLift (hper : ∀ t, g (t + 1) = g t) (hg : Continuous g) :
    Continuous (circLift g) := by
  let q : Icc (0 : ℝ) 1 → S1 := fun t => circS t
  have hq : IsQuotientMap q := by
    refine isQuotientMap_of_compact (continuous_circS.comp continuous_subtype_val) ?_
    intro z
    obtain ⟨r, hr, t, ht, hz⟩ := exists_polarD ⟨z, Metric.sphere_subset_closedBall z.2⟩
    have hr1 : r = 1 := by
      have := congrArg (fun w : Disk => ‖(w : ℂ)‖) hz
      simp only [coe_polarD, norm_polar hr.1] at this
      rw [← this]; simp
    subst hr1
    refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
    have := congrArg Subtype.val hz
    simp only [coe_polarD, polar, Complex.ofReal_one, one_mul] at this
    exact this.symm
  rw [hq.continuous_iff]
  refine hg.comp continuous_subtype_val |>.congr fun t => ?_
  simp only [comp_apply, q]
  rw [circLift_circS hper]

omit [TopologicalSpace Z] in
theorem injective_circLift (hper : ∀ t, g (t + 1) = g t) (hinj : InjOn g (Ico 0 1)) :
    Injective (circLift g) := by
  intro a b h
  obtain ⟨s, rfl⟩ : ∃ s, circS s = a := ⟨angleFrom 0 a, Subtype.ext (circ_angleFrom 0
    (by simp))⟩
  obtain ⟨t, rfl⟩ : ∃ t, circS t = b := ⟨angleFrom 0 b, Subtype.ext (circ_angleFrom 0
    (by simp))⟩
  rw [circLift_circS hper, circLift_circS hper] at h
  have hfr : ∀ u : ℝ, u = Int.fract u + ((⌊u⌋ : ℤ) : ℝ) := fun u => by rw [Int.fract]; ring
  have key : ∀ u, g u = g (Int.fract u) := fun u => by
    conv_lhs => rw [hfr u]
    exact periodic_int hper _ _
  have hc : ∀ u, circS u = circS (Int.fract u) := fun u => by
    conv_lhs => rw [hfr u]
    exact circS_add_int _ _
  rw [hc s, hc t]
  congr 1
  apply hinj ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  rw [← key, ← key, h]

omit [TopologicalSpace Z] in
theorem range_circLift (hper : ∀ t, g (t + 1) = g t) : range (circLift g) = range g := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨circS t, circLift_circS hper t⟩

variable [T2Space Z]

/-- **Embedded circles in a periodic curve.** A continuous injection `h` of the circle into the
image of a `1`-periodic continuous curve `g`, injective on `[0, 1)`, is `circLift g` up to a
homeomorphism of the circle. -/
theorem exists_homeomorph_of_range_subset (hper : ∀ t, g (t + 1) = g t) (hg : Continuous g)
    (hinj : InjOn g (Ico 0 1)) {h : S1 → Z} (hh : Continuous h) (hhi : Injective h)
    (hrange : range h ⊆ range g) : ∃ ψ : S1 ≃ₜ S1, ∀ z, h (ψ z) = circLift g z := by
  have hΓ : IsClosedEmbedding (circLift g) :=
    (continuous_circLift hper hg).isClosedEmbedding (injective_circLift hper hinj)
  let Γ : S1 ≃ₜ range (circLift g) := hΓ.isEmbedding.toHomeomorph
  have hmem : ∀ z, h z ∈ range (circLift g) := fun z => by
    rw [range_circLift hper]; exact hrange ⟨z, rfl⟩
  let h' : S1 → S1 := fun z => Γ.symm ⟨h z, hmem z⟩
  have hc : Continuous h' := Γ.symm.continuous.comp (hh.subtype_mk _)
  have hi : Injective h' := fun a b hab => hhi (congrArg Subtype.val (Γ.symm.injective hab))
  have hs := surjective_of_injective_circle hc hi
  let H : S1 ≃ₜ S1 := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h' ⟨hi, hs⟩) hc
  refine ⟨H.symm, fun z => ?_⟩
  have h1 : h' (H.symm z) = z := H.apply_symm_apply z
  have h2 : (Γ (h' (H.symm z)) : Z) = h (H.symm z) := by
    simp only [h', Homeomorph.apply_symm_apply]
  rw [← h2, h1]
  rfl

/-- **Embedded arcs in a periodic curve.** A continuous injection `h` of `[-1, 1]` into the image
of a `1`-periodic continuous curve `g`, injective on `[0, 1)`, is `g ∘ λ` for a continuous,
strictly monotone or antitone `λ` with values in an interval `(t₀, t₀ + 1)`. -/
theorem exists_lift_of_range_subset (hper : ∀ t, g (t + 1) = g t) (hg : Continuous g)
    (hinj : InjOn g (Ico 0 1)) {h : ℝ → Z} (hh : ContinuousOn h (Icc (-1) 1))
    (hhi : InjOn h (Icc (-1) 1)) (hrange : h '' Icc (-1) 1 ⊆ range g) :
    ∃ (t₀ : ℝ) (lam : ℝ → ℝ), ContinuousOn lam (Icc (-1) 1) ∧
      (StrictMonoOn lam (Icc (-1) 1) ∨ StrictAntiOn lam (Icc (-1) 1)) ∧
      MapsTo lam (Icc (-1) 1) (Ioo t₀ (t₀ + 1)) ∧ ∀ s ∈ Icc (-1 : ℝ) 1, h s = g (lam s) := by
  have hΓ : IsClosedEmbedding (circLift g) :=
    (continuous_circLift hper hg).isClosedEmbedding (injective_circLift hper hinj)
  let Γ : S1 ≃ₜ range (circLift g) := hΓ.isEmbedding.toHomeomorph
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hmem : ∀ s, h (projIcc (-1) 1 hab s) ∈ range (circLift g) := fun s => by
    rw [range_circLift hper]
    exact hrange ⟨_, (projIcc (-1) 1 hab s).2, rfl⟩
  let h' : ℝ → S1 := fun s => Γ.symm ⟨h (projIcc (-1) 1 hab s), hmem s⟩
  have hc : Continuous h' := by
    refine Γ.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact hh.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s => (projIcc (-1) 1 hab s).2
  have hproj : ∀ s ∈ Icc (-1 : ℝ) 1, ((projIcc (-1) 1 hab s : Icc (-1 : ℝ) 1) : ℝ) = s :=
    fun s hs => by rw [projIcc_of_mem hab hs]
  have hi : InjOn h' (Icc (-1) 1) := fun a ha b hb hab' => by
    have := congrArg Subtype.val (Γ.symm.injective hab')
    simp only at this
    rw [hproj a ha, hproj b hb] at this
    exact hhi ha hb this
  obtain ⟨t₀, lam, hlc, hlm, hlr, hl⟩ := exists_lift_arc hc.continuousOn hi
  refine ⟨t₀, lam, hlc, hlm, hlr, fun s hs => ?_⟩
  have h1 : circLift g (h' s) = h (projIcc (-1) 1 hab s) := by
    have := Γ.apply_symm_apply ⟨h (projIcc (-1) 1 hab s), hmem s⟩
    exact congrArg Subtype.val this
  rw [← circLift_circS hper, hl s hs, h1, hproj s hs]

end Curve

/-! ### Cones over homeomorphisms of the circle -/

/-- The direction of a nonzero complex number (`1` for `0`). -/
def direction (z : ℂ) : S1 :=
  if h : z = 0 then ⟨1, by simp⟩ else ⟨(‖z‖ : ℂ)⁻¹ * z, by
    simp [norm_inv, h]⟩

theorem coe_direction {z : ℂ} (hz : z ≠ 0) : (direction z : ℂ) = (‖z‖ : ℂ)⁻¹ * z := by
  simp [direction, hz]

theorem direction_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (direction z : ℂ) = z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [coe_direction hz0, hz]; simp

theorem continuousAt_direction {z : ℂ} (hz : z ≠ 0) : ContinuousAt direction z := by
  rw [IsInducing.subtypeVal.continuousAt_iff]
  have hev : (fun w : ℂ => (‖w‖ : ℂ)⁻¹ * w) =ᶠ[𝓝 z] (Subtype.val ∘ direction) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [direction, hw]
  refine ContinuousAt.congr ?_ hev
  exact ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.inv₀
    (by simpa using hz)).mul continuousAt_id

theorem norm_coe_S1 (u : S1) : ‖(u : ℂ)‖ = 1 := by simp

/-- The cone over a map of the circle: `z ↦ ‖z‖ ψ (z / ‖z‖)`. -/
def coneFun (ψ : S1 → S1) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (ψ (direction z) : ℂ)

theorem norm_coneFun (ψ : S1 → S1) (z : ℂ) : ‖coneFun ψ z‖ = ‖z‖ := by
  simp [coneFun]

theorem continuous_coneFun {ψ : S1 → S1} (hψ : Continuous ψ) : Continuous (coneFun ψ) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : coneFun ψ 0 = 0 := by simp [coneFun]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_coneFun]
    exact continuous_norm.tendsto' 0 0 norm_zero
  · exact (Complex.continuous_ofReal.comp continuous_norm).continuousAt.mul
      (continuous_subtype_val.continuousAt.comp (hψ.continuousAt.comp (continuousAt_direction hz)))

theorem direction_coneFun (ψ : S1 → S1) {z : ℂ} (hz : z ≠ 0) :
    direction (coneFun ψ z) = ψ (direction z) := by
  have hc : coneFun ψ z ≠ 0 := fun h => by
    have := norm_coneFun ψ z
    rw [h, norm_zero] at this
    exact hz (norm_eq_zero.1 this.symm)
  apply Subtype.ext
  rw [coe_direction hc, norm_coneFun, coneFun, ← mul_assoc, inv_mul_cancel₀
    (by simpa using hz), one_mul]

theorem coneFun_coneFun (ψ : S1 ≃ₜ S1) (z : ℂ) : coneFun ψ.symm (coneFun ψ z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [coneFun]
  · rw [coneFun, direction_coneFun _ hz, norm_coneFun, Homeomorph.symm_apply_apply,
      coe_direction hz, ← mul_assoc, mul_inv_cancel₀ (by simpa using hz), one_mul]

theorem coneFun_mem (ψ : S1 → S1) (z : Disk) : coneFun ψ z ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_coneFun]; exact mem_closedBall_zero_iff.1 z.2

/-- **The cone over a homeomorphism of the circle**, a homeomorphism of the closed disc. -/
def coneHomeomorph (ψ : S1 ≃ₜ S1) : Disk ≃ₜ Disk where
  toFun z := ⟨coneFun ψ z, coneFun_mem ψ z⟩
  invFun z := ⟨coneFun ψ.symm z, coneFun_mem ψ.symm z⟩
  left_inv z := Subtype.ext (coneFun_coneFun ψ z)
  right_inv z := Subtype.ext (by simpa using coneFun_coneFun ψ.symm z)
  continuous_toFun := ((continuous_coneFun ψ.continuous).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_coneFun ψ.symm.continuous).comp continuous_subtype_val).subtype_mk _

theorem coneHomeomorph_of_norm (ψ : S1 ≃ₜ S1) (z : Disk) (hz : ‖(z : ℂ)‖ = 1) :
    (coneHomeomorph ψ z : ℂ) = ψ ⟨z, by simpa using hz⟩ := by
  change coneFun ψ z = _
  rw [coneFun, hz, Complex.ofReal_one, one_mul]
  congr 2
  exact Subtype.ext (direction_of_norm_eq_one hz)

theorem norm_coneHomeomorph (ψ : S1 ≃ₜ S1) (z : Disk) :
    ‖(coneHomeomorph ψ z : ℂ)‖ = ‖(z : ℂ)‖ := norm_coneFun ψ z

end TopComb.Surface
