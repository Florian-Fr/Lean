module

public import TopComb.Manifold.Surface.Model
public import TopComb.Manifold.Surface.A2Quotient
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Homeomorphisms of the closed disc for the polygon models

Tools for the polygon models with free edges (half A2 of the normal form of closed surfaces).
Points of the closed unit disc `Disk` of `ℂ` are written in polar coordinates with the angle
measured in turns, `polar r t = r · exp (2 π i t)`.

* An **angle map** `g : AngleMap` is an order isomorphism of `ℝ` with `g (t + 1) = g t + 1`, a lift
  of an orientation-preserving homeomorphism of the circle. It induces the homeomorphism
  `g.diskHomeomorph` of the disc, `polar r t ↦ polar r (g t)` (the cone over the circle
  homeomorphism).
* `AngleMap.pl a b`: the piecewise linear angle map carrying the breakpoints `a 0 = 0 < a 1 < … <
  a m = 1` to the breakpoints `b 0 = 0 < … < b m = 1`, affine on each `[a i, a (i + 1)]`. It moves
  the edges of one subdivision of the boundary circle onto those of another, with their affine
  parametrizations.
* The squash maps `squashUp`, `squashDown` (`x + i y ↦ x + i (y ± √(1 - x²)) / 2`) carry the disc
  homeomorphically onto its upper and lower halves; the two images meet along the diameter
  `[-1, 1]`, the image of the lower boundary semicircle under `squashUp` and of the upper one under
  `squashDown`, glued by complex conjugation (`squashUp_eq_squashDown_iff`). This is the gluing of
  two discs along a boundary arc.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

namespace TopComb.Surface

/-! ### Polar coordinates in turns -/

/-- The point of the unit circle at angle `t` turns. -/
def circ (t : ℝ) : ℂ := Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)

theorem norm_circ (t : ℝ) : ‖circ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_circ : Continuous circ := by
  unfold circ; fun_prop

theorem circ_re (t : ℝ) : (circ t).re = Real.cos (2 * π * t) := Complex.exp_ofReal_mul_I_re _

theorem circ_im (t : ℝ) : (circ t).im = Real.sin (2 * π * t) := Complex.exp_ofReal_mul_I_im _

theorem circ_eq_circ_iff {t t' : ℝ} : circ t = circ t' ↔ ∃ k : ℤ, t = t' + k := by
  unfold circ
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    have h' : ((2 * π * t : ℝ) : ℂ) = ((2 * π * (t' + k) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [h]; push_cast; ring
    have h'' := Complex.ofReal_injective h'
    exact mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h''
  · intro h
    subst h
    push_cast
    ring

theorem circ_add_int (t : ℝ) (k : ℤ) : circ (t + k) = circ t :=
  circ_eq_circ_iff.2 ⟨k, rfl⟩

theorem circ_add_one (t : ℝ) : circ (t + 1) = circ t := by
  simpa using circ_add_int t 1

theorem fract_eq_add_int (t : ℝ) : Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) := by
  unfold Int.fract; push_cast; ring

theorem circ_fract (t : ℝ) : circ (Int.fract t) = circ t := by
  rw [← circ_add_int (Int.fract t) ⌊t⌋, add_comm, Int.floor_add_fract]

theorem conj_circ (t : ℝ) : (starRingEnd ℂ) (circ t) = circ (-t) := by
  unfold circ
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Polar coordinates with the angle in turns. -/
def polar (r t : ℝ) : ℂ := (r : ℂ) * circ t

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖polar r t‖ = r := by
  simp [polar, norm_circ, abs_of_nonneg hr]

theorem continuous_polar : Continuous fun p : ℝ × ℝ => polar p.1 p.2 := by
  unfold polar
  exact (Complex.continuous_ofReal.comp continuous_fst).mul (continuous_circ.comp continuous_snd)

theorem polar_eq_polar_iff {r r' t t' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    polar r t = polar r' t' ↔ r = r' ∧ (r = 0 ∨ ∃ k : ℤ, t = t' + k) := by
  constructor
  · intro h
    have hrr : r = r' := by
      have := congrArg norm h
      rwa [norm_polar hr, norm_polar hr'] at this
    subst hrr
    refine ⟨rfl, ?_⟩
    rcases eq_or_ne r 0 with h0 | h0
    · exact Or.inl h0
    · refine Or.inr (circ_eq_circ_iff.1 ?_)
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) h
  · rintro ⟨rfl, h | ⟨k, rfl⟩⟩
    · simp [polar, h]
    · simp [polar, circ_add_int]

theorem polar_mem_disk {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    polar r t ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_polar hr.1]; exact hr.2

/-- The point of `Disk` with polar coordinates `r ∈ [0, 1]` and `t` (turns). -/
def polarD (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) : Disk := ⟨polar r t, polar_mem_disk hr t⟩

@[simp]
theorem coe_polarD (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (polarD r hr t : ℂ) = polar r t := rfl

theorem polarD_add_int (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) (k : ℤ) :
    polarD r hr (t + k) = polarD r hr t :=
  Subtype.ext (by simp [polar, circ_add_int])

theorem polarD_fract (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    polarD r hr (Int.fract t) = polarD r hr t :=
  Subtype.ext (by simp [polar, circ_fract])

theorem polarD_eq_polarD_iff {r r' t t' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hr' : r' ∈ Icc (0 : ℝ) 1) :
    polarD r hr t = polarD r' hr' t' ↔ r = r' ∧ (r = 0 ∨ ∃ k : ℤ, t = t' + k) := by
  rw [← polar_eq_polar_iff hr.1 hr'.1, Subtype.ext_iff, coe_polarD, coe_polarD]

/-- Every point of the disc has polar coordinates `r ∈ [0, 1]`, `t ∈ [0, 1]`. -/
theorem exists_polarD (z : Disk) :
    ∃ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1), ∃ t ∈ Icc (0 : ℝ) 1, z = polarD r hr t := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  refine ⟨‖(z : ℂ)‖, ⟨norm_nonneg _, hz⟩, Int.fract (Complex.arg z / (2 * π)),
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Subtype.ext ?_⟩
  rw [coe_polarD, polar, circ_fract, circ]
  have : ((2 * π * (Complex.arg z / (2 * π)) : ℝ) : ℂ) = (Complex.arg z : ℂ) := by
    congr 1; field_simp
  rw [this, Complex.norm_mul_exp_arg_mul_I]

/-- The polar coordinates `[0, 1] × [0, 1] → Disk`, a quotient map. -/
def polarQ (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : Disk := polarD p.1 p.1.2 p.2

theorem continuous_polarQ : Continuous polarQ := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_polar.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

theorem surjective_polarQ : Surjective polarQ := by
  intro z
  obtain ⟨r, hr, t, ht, rfl⟩ := exists_polarD z
  exact ⟨(⟨r, hr⟩, ⟨t, ht⟩), rfl⟩

theorem isQuotientMap_polarQ : IsQuotientMap polarQ :=
  isQuotientMap_of_compact continuous_polarQ surjective_polarQ

/-! ### Angle maps and the homeomorphisms of the disc they induce -/

/-- An angle map: an order isomorphism `g` of `ℝ` with `g (t + 1) = g t + 1`, the lift of an
orientation-preserving homeomorphism of the circle, the angle measured in turns. -/
structure AngleMap where
  /-- The underlying order isomorphism of `ℝ`. -/
  toOrderIso : ℝ ≃o ℝ
  map_add_one' : ∀ t, toOrderIso (t + 1) = toOrderIso t + 1

namespace AngleMap

instance : CoeFun AngleMap (fun _ => ℝ → ℝ) := ⟨fun g => g.toOrderIso⟩

variable (g h : AngleMap)

theorem map_add_one (t : ℝ) : g (t + 1) = g t + 1 := g.map_add_one' t

theorem map_add_nat (t : ℝ) (k : ℕ) : g (t + k) = g t + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc, map_add_one, ih, add_assoc]

theorem map_add_int (t : ℝ) (k : ℤ) : g (t + k) = g t + k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact_mod_cast g.map_add_nat t n
  · have := g.map_add_nat (t + -(n : ℝ)) n
    simp only [neg_add_cancel_right] at this
    push_cast
    linarith

theorem continuous : Continuous g := g.toOrderIso.continuous

theorem strictMono : StrictMono g := g.toOrderIso.strictMono

theorem injective : Injective g := g.toOrderIso.injective

/-- The inverse angle map. -/
def symm : AngleMap where
  toOrderIso := g.toOrderIso.symm
  map_add_one' t := by
    apply g.toOrderIso.injective
    rw [g.map_add_one]
    simp

@[simp]
theorem apply_symm_apply (t : ℝ) : g (g.symm t) = t := g.toOrderIso.apply_symm_apply t

@[simp]
theorem symm_apply_apply (t : ℝ) : g.symm (g t) = t := g.toOrderIso.symm_apply_apply t

/-- The composition of angle maps, `g` first. -/
def trans : AngleMap where
  toOrderIso := g.toOrderIso.trans h.toOrderIso
  map_add_one' t := by
    change h (g (t + 1)) = h (g t) + 1
    rw [g.map_add_one, h.map_add_one]

@[simp]
theorem trans_apply (t : ℝ) : g.trans h t = h (g t) := rfl

/-- The rotation by `c` turns. -/
def rotate (c : ℝ) : AngleMap where
  toOrderIso := OrderIso.addRight c
  map_add_one' t := by simp only [OrderIso.addRight_apply]; ring

@[simp]
theorem rotate_apply (c t : ℝ) : rotate c t = t + c := rfl

theorem map_eq_add_int_iff {t t' : ℝ} : (∃ k : ℤ, g t = g t' + k) ↔ ∃ k : ℤ, t = t' + k := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, g.injective (by rw [hk, g.map_add_int])⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, g.map_add_int t' k⟩

theorem polarD_map_fract (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    polarD r hr (g (Int.fract t)) = polarD r hr (g t) := by
  rw [fract_eq_add_int, g.map_add_int, polarD_add_int]

/-- The homeomorphism of the disc induced by an angle map: `polar r t ↦ polar r (g t)`. -/
def diskHomeomorph : Disk ≃ₜ Disk :=
  homeomorphOfFibers polarQ (fun p => polarD p.1 p.1.2 (g p.2)) isQuotientMap_polarQ
    (isQuotientMap_of_compact
      (Continuous.subtype_mk (continuous_polar.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (g.continuous.comp (continuous_subtype_val.comp continuous_snd)))) _)
      (by
        intro z
        obtain ⟨r, hr, t, -, rfl⟩ := exists_polarD z
        refine ⟨(⟨r, hr⟩, ⟨Int.fract (g.symm t),
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩), ?_⟩
        exact (g.polarD_map_fract r hr _).trans (by rw [apply_symm_apply])))
    (by
      rintro ⟨r, t⟩ ⟨r', t'⟩
      simp only [polarQ]
      rw [polarD_eq_polarD_iff, polarD_eq_polarD_iff, g.map_eq_add_int_iff])

theorem diskHomeomorph_polarD (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    g.diskHomeomorph (polarD r hr t) = polarD r hr (g t) := by
  rw [← polarD_fract r hr t]
  change g.diskHomeomorph (polarQ (⟨r, hr⟩, ⟨Int.fract t, ⟨Int.fract_nonneg _,
    (Int.fract_lt_one _).le⟩⟩)) = _
  rw [diskHomeomorph, homeomorphOfFibers_apply]
  exact g.polarD_map_fract r hr t

end AngleMap

/-! ### Piecewise linear angle maps -/

/-- The clamp of `x` to `[0, 1]`. -/
def ramp (x : ℝ) : ℝ := max 0 (min x 1)

theorem continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

theorem monotone_ramp : Monotone ramp := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 := by
  unfold ramp; exact max_eq_left (le_trans (min_le_left _ _) h)

theorem ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by
  unfold ramp; rw [min_eq_right h]; norm_num

theorem ramp_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : ramp x = x := by
  unfold ramp; rw [min_eq_left h.2, max_eq_right h.1]

theorem ramp_lt_ramp {x y : ℝ} (hxy : x < y) (hx : x < 1) (hy : 0 < y) : ramp x < ramp y := by
  unfold ramp
  rcases le_or_gt x 0 with h0 | h0
  · rw [max_eq_left (le_trans (min_le_left _ _) h0)]
    exact lt_max_of_lt_right (lt_min hy one_pos)
  · rw [min_eq_left hx.le, max_eq_right h0.le]
    exact lt_max_of_lt_right (lt_min hxy hx)

/-- The piecewise linear interpolation on `[0, 1]` with breakpoints `a 0 < … < a m` and values
`b 0 < … < b m`. -/
def plFun (m : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (b (i + 1) - b i) * ramp ((t - a i) / (a (i + 1) - a i))

theorem continuous_plFun (m : ℕ) {a : ℕ → ℝ} (b : ℕ → ℝ) : Continuous (plFun m a b) := by
  unfold plFun
  refine continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_ramp.comp ?_)
  exact (continuous_id.sub continuous_const).div_const _

theorem plFun_eq {m : ℕ} {a b : ℕ → ℝ} (ha : StrictMono a) (hb0 : b 0 = 0) {k : ℕ}
    (hk : k < m) {t : ℝ} (ht : t ∈ Icc (a k) (a (k + 1))) :
    plFun m a b t = b k + (t - a k) / (a (k + 1) - a k) * (b (k + 1) - b k) := by
  have hpos : ∀ i, 0 < a (i + 1) - a i := fun i => sub_pos.2 (ha (Nat.lt_succ_self i))
  have key : ∀ n, ∑ i ∈ Finset.range n, (b (i + 1) - b i) * ramp ((t - a i) / (a (i + 1) - a i))
      = if n ≤ k then b n else b k + (t - a k) / (a (k + 1) - a k) * (b (k + 1) - b k) := by
    intro n
    induction n with
    | zero => simp [hb0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rcases lt_trichotomy n k with hnk | rfl | hnk
      · have h1 : 1 ≤ (t - a n) / (a (n + 1) - a n) := by
          rw [le_div_iff₀ (hpos n)]
          have : a (n + 1) ≤ a k := ha.monotone hnk
          linarith [ht.1]
        simp only [hnk.le, show n + 1 ≤ k from hnk, ↓reduceIte, ramp_of_one_le h1]; ring
      · rw [ramp_of_mem ⟨div_nonneg (by linarith [ht.1]) (hpos n).le,
          (div_le_one (hpos n)).2 (by linarith [ht.2])⟩]
        simp only [le_refl, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
        ring
      · have h0 : (t - a n) / (a (n + 1) - a n) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ (hpos n).le
          have : a (k + 1) ≤ a n := ha.monotone hnk
          linarith [ht.2]
        simp only [show ¬ n ≤ k by omega, show ¬ n + 1 ≤ k by omega, ↓reduceIte,
          ramp_of_nonpos h0]
        ring
  rw [plFun, key m]
  simp only [show ¬ m ≤ k by omega, ↓reduceIte]

theorem plFun_zero {m : ℕ} {a b : ℕ → ℝ} (ha : StrictMono a) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hm : 0 < m) : plFun m a b 0 = 0 := by
  rw [plFun_eq ha hb0 hm ⟨ha0.le, ha0 ▸ (ha (Nat.lt_succ_self 0)).le⟩, ha0, hb0]; simp

theorem plFun_one {m : ℕ} {a b : ℕ → ℝ} (ha : StrictMono a) (ham : a m = 1) (hb0 : b 0 = 0)
    (hbm : b m = 1) (hm : 0 < m) : plFun m a b 1 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [plFun_eq ha hb0 (Nat.lt_succ_self k) ⟨ham ▸ (ha (Nat.lt_succ_self k)).le, ham.ge⟩, hbm]
  have : (1 - a k) / (a (k + 1) - a k) = 1 := by
    rw [ham]; exact div_self (sub_pos.2 (ham ▸ ha (Nat.lt_succ_self k))).ne'
  rw [this]; ring

theorem plFun_strictMonoOn {m : ℕ} {a b : ℕ → ℝ} (ha : StrictMono a) (hb : StrictMono b)
    (ha0 : a 0 = 0) (ham : a m = 1) : StrictMonoOn (plFun m a b) (Icc 0 1) := by
  intro t ht t' ht' htt'
  have hpos : ∀ i, 0 < a (i + 1) - a i := fun i => sub_pos.2 (ha (Nat.lt_succ_self i))
  have hex : ∃ j, t < a j := ⟨m, by rw [ham]; exact lt_of_lt_of_le htt' ht'.2⟩
  classical
  set j := Nat.find hex with hj
  have hjt : t < a j := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h; rw [h, ha0] at hjt; exact absurd ht.1 (not_le.2 hjt)
  obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hkt : a k ≤ t := not_lt.1 (Nat.find_min hex (by omega))
  have hkm : k < m := by
    have : j ≤ m := Nat.find_min' hex (by rw [ham]; exact lt_of_lt_of_le htt' ht'.2)
    omega
  rw [hk] at hjt
  unfold plFun
  apply Finset.sum_lt_sum
  · intro i _
    apply mul_le_mul_of_nonneg_left _ (sub_pos.2 (hb (Nat.lt_succ_self i))).le
    exact monotone_ramp (div_le_div_of_nonneg_right (by linarith) (hpos i).le)
  · refine ⟨k, Finset.mem_range.2 hkm, ?_⟩
    apply mul_lt_mul_of_pos_left _ (sub_pos.2 (hb (Nat.lt_succ_self k)))
    apply ramp_lt_ramp
    · exact div_lt_div_of_pos_right (by linarith) (hpos k)
    · rw [div_lt_one (hpos k)]; linarith
    · exact div_pos (by linarith) (hpos k)

/-- The data of a piecewise linear angle map: breakpoints `a 0 = 0 < a 1 < … < a m = 1` and
`b 0 = 0 < … < b m = 1` (both sequences strictly increasing on all of `ℕ`, for convenience). -/
structure PLData where
  /-- The number of pieces. -/
  m : ℕ
  /-- The source breakpoints. -/
  a : ℕ → ℝ
  /-- The target breakpoints. -/
  b : ℕ → ℝ
  m_pos : 0 < m
  a_mono : StrictMono a
  b_mono : StrictMono b
  a_zero : a 0 = 0
  a_m : a m = 1
  b_zero : b 0 = 0
  b_m : b m = 1

namespace PLData

variable (D : PLData)

/-- The piecewise linear angle map as a function: `⌊t⌋ + plFun (fract t)`. -/
def fn (t : ℝ) : ℝ := ⌊t⌋ + plFun D.m D.a D.b (Int.fract t)

theorem plFun_mem_Ico {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : plFun D.m D.a D.b u ∈ Ico (0 : ℝ) 1 := by
  have hmono := plFun_strictMonoOn (b := D.b) D.a_mono D.b_mono D.a_zero D.a_m
  constructor
  · rw [← plFun_zero D.a_mono D.a_zero D.b_zero D.m_pos]
    exact hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hu.1, hu.2.le⟩ hu.1
  · rw [← plFun_one D.a_mono D.a_m D.b_zero D.b_m D.m_pos]
    exact hmono ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu.2

theorem fn_eq (t : ℝ) : D.fn t = t + (plFun D.m D.a D.b (Int.fract t) - Int.fract t) := by
  unfold fn
  have := Int.floor_add_fract t
  linarith

theorem continuous_fn : Continuous D.fn := by
  have h : Continuous ((fun u => plFun D.m D.a D.b u - u) ∘ Int.fract) := by
    apply ContinuousOn.comp_fract''
    · exact ((continuous_plFun D.m D.b).sub continuous_id).continuousOn
    · simp [plFun_zero D.a_mono D.a_zero D.b_zero D.m_pos,
        plFun_one D.a_mono D.a_m D.b_zero D.b_m D.m_pos]
  have : D.fn = fun t => t + ((fun u => plFun D.m D.a D.b u - u) ∘ Int.fract) t :=
    funext D.fn_eq
  rw [this]
  exact continuous_id.add h

theorem fn_add_one (t : ℝ) : D.fn (t + 1) = D.fn t + 1 := by
  unfold fn
  rw [Int.floor_add_one, Int.fract_add_one]
  push_cast; ring

theorem fn_intCast (k : ℤ) : D.fn k = k := by
  unfold fn
  simp [plFun_zero D.a_mono D.a_zero D.b_zero D.m_pos]

theorem strictMono_fn : StrictMono D.fn := by
  intro t t' htt'
  have hmono := plFun_strictMonoOn (b := D.b) D.a_mono D.b_mono D.a_zero D.a_m
  unfold fn
  have hfl : ⌊t⌋ ≤ ⌊t'⌋ := Int.floor_mono htt'.le
  rcases hfl.lt_or_eq with hlt | heq
  · have h1 := (D.plFun_mem_Ico ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩).2
    have h2 := (D.plFun_mem_Ico ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩).1
    have : (⌊t⌋ : ℝ) + 1 ≤ ⌊t'⌋ := by exact_mod_cast hlt
    linarith
  · rw [heq]
    have hf : Int.fract t < Int.fract t' := by
      unfold Int.fract; rw [heq]; linarith
    have := hmono ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      ⟨Int.fract_nonneg t', (Int.fract_lt_one t').le⟩ hf
    linarith

theorem surjective_fn : Surjective D.fn := by
  intro y
  have h := intermediate_value_Icc (show (⌊y⌋ : ℝ) ≤ ⌊y⌋ + 1 by linarith)
    D.continuous_fn.continuousOn
  have h1 : D.fn ⌊y⌋ = ⌊y⌋ := D.fn_intCast _
  have h2 : D.fn ((⌊y⌋ : ℝ) + 1) = ⌊y⌋ + 1 := by rw [D.fn_add_one, h1]
  rw [h1, h2] at h
  obtain ⟨t, -, ht⟩ := h ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
  exact ⟨t, ht⟩

theorem fn_eq_plFun {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : D.fn t = plFun D.m D.a D.b t := by
  rcases ht.2.lt_or_eq with h | h
  · unfold fn
    rw [Int.floor_eq_zero_iff.2 ⟨ht.1, h⟩, Int.fract_eq_self.2 ⟨ht.1, h⟩]; simp
  · rw [h, plFun_one D.a_mono D.a_m D.b_zero D.b_m D.m_pos]
    exact_mod_cast D.fn_intCast 1

end PLData

/-- The piecewise linear angle map with breakpoints `D.a` and values `D.b`. -/
def AngleMap.pl (D : PLData) : AngleMap where
  toOrderIso := StrictMono.orderIsoOfSurjective D.fn D.strictMono_fn D.surjective_fn
  map_add_one' := D.fn_add_one

theorem AngleMap.pl_apply (D : PLData) (t : ℝ) : AngleMap.pl D t = D.fn t := rfl

/-- The piecewise linear angle map is affine on each piece `[a k, a (k + 1)]`. -/
theorem AngleMap.pl_apply_of_mem (D : PLData) {k : ℕ} (hk : k < D.m) {t : ℝ}
    (ht : t ∈ Icc (D.a k) (D.a (k + 1))) :
    AngleMap.pl D t = D.b k + (t - D.a k) / (D.a (k + 1) - D.a k) * (D.b (k + 1) - D.b k) := by
  rw [pl_apply, D.fn_eq_plFun, plFun_eq D.a_mono D.b_zero hk ht]
  constructor
  · rw [← D.a_zero]; exact le_trans (D.a_mono.monotone (Nat.zero_le k)) ht.1
  · rw [← D.a_m]; exact le_trans ht.2 (D.a_mono.monotone (by omega))

/-- The piecewise linear angle map carries the breakpoint `a k` to `b k`. -/
theorem AngleMap.pl_apply_a (D : PLData) {k : ℕ} (hk : k ≤ D.m) :
    AngleMap.pl D (D.a k) = D.b k := by
  rcases hk.lt_or_eq with hk | rfl
  · rw [AngleMap.pl_apply_of_mem D hk ⟨le_rfl, (D.a_mono (Nat.lt_succ_self k)).le⟩]; simp
  · obtain ⟨k, hk⟩ : ∃ k, D.m = k + 1 := ⟨D.m - 1, by have := D.m_pos; omega⟩
    rw [hk, AngleMap.pl_apply_of_mem D (by omega)
      ⟨(D.a_mono (Nat.lt_succ_self k)).le, le_rfl⟩,
      div_self (sub_pos.2 (D.a_mono (Nat.lt_succ_self k))).ne']
    ring


/-- The piecewise linear angle map is affine on each piece, in the affine parameter `τ` of the
piece. -/
theorem AngleMap.pl_affine (D : PLData) {k : ℕ} (hk : k < D.m) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    AngleMap.pl D (D.a k + τ * (D.a (k + 1) - D.a k)) = D.b k + τ * (D.b (k + 1) - D.b k) := by
  have hpos : 0 < D.a (k + 1) - D.a k := sub_pos.2 (D.a_mono (Nat.lt_succ_self k))
  rw [AngleMap.pl_apply_of_mem D hk ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩]
  field_simp
  ring

/-! ### The squash maps: two discs glued along a boundary arc -/

/-- The height of the disc above the point `x` of the diameter: `√(1 - x²)`. -/
def diskHeight (x : ℝ) : ℝ := √(1 - x ^ 2)

/-- The squash onto the upper half disc: `x + i y ↦ x + i (y + √(1 - x²)) / 2`. -/
def squashUp (z : ℂ) : ℂ := ⟨z.re, (z.im + diskHeight z.re) / 2⟩

/-- The squash onto the lower half disc: `x + i y ↦ x + i (y - √(1 - x²)) / 2`. -/
def squashDown (z : ℂ) : ℂ := ⟨z.re, (z.im - diskHeight z.re) / 2⟩

theorem continuous_squashUp : Continuous squashUp := by
  have : squashUp = fun z : ℂ =>
      (z.re : ℂ) + (((z.im + diskHeight z.re) / 2 : ℝ) : ℂ) * Complex.I :=
    funext fun z => Complex.ext (by simp [squashUp]) (by simp [squashUp])
  rw [this]
  unfold diskHeight
  fun_prop

theorem continuous_squashDown : Continuous squashDown := by
  have : squashDown = fun z : ℂ =>
      (z.re : ℂ) + (((z.im - diskHeight z.re) / 2 : ℝ) : ℂ) * Complex.I :=
    funext fun z => Complex.ext (by simp [squashDown]) (by simp [squashDown])
  rw [this]
  unfold diskHeight
  fun_prop

theorem abs_im_le_diskHeight {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    |z.im| ≤ diskHeight z.re := by
  unfold diskHeight
  apply Real.le_sqrt_of_sq_le
  have h := mem_closedBall_zero_iff.1 hz
  have h2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  rw [sq_abs]; linarith

theorem diskHeight_sq {x : ℝ} (hx : |x| ≤ 1) : diskHeight x ^ 2 = 1 - x ^ 2 := by
  unfold diskHeight
  rw [Real.sq_sqrt]
  nlinarith [abs_le.1 hx, sq_abs x, abs_nonneg x]

theorem abs_re_le_one {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : |z.re| ≤ 1 :=
  (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)

theorem mem_closedBall_iff_re_im {z : ℂ} :
    z ∈ Metric.closedBall (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg z), Complex.sq_norm,
    Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

theorem squashUp_mem {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    squashUp z ∈ Metric.closedBall (0 : ℂ) 1 := by
  have h1 := abs_im_le_diskHeight hz
  have h2 := diskHeight_sq (abs_re_le_one hz)
  have h3 : 0 ≤ diskHeight z.re := Real.sqrt_nonneg _
  rw [mem_closedBall_iff_re_im]
  simp only [squashUp]
  have := abs_le.1 h1
  nlinarith

theorem squashDown_mem {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    squashDown z ∈ Metric.closedBall (0 : ℂ) 1 := by
  have h1 := abs_im_le_diskHeight hz
  have h2 := diskHeight_sq (abs_re_le_one hz)
  have h3 : 0 ≤ diskHeight z.re := Real.sqrt_nonneg _
  rw [mem_closedBall_iff_re_im]
  simp only [squashDown]
  have := abs_le.1 h1
  nlinarith

theorem squashUp_injective : Injective squashUp := by
  intro z z' h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [squashUp] at h1 h2
  rw [h1] at h2
  apply Complex.ext h1 (by linarith)

theorem squashDown_injective : Injective squashDown := by
  intro z z' h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [squashDown] at h1 h2
  rw [h1] at h2
  apply Complex.ext h1 (by linarith)

theorem im_squashUp_nonneg {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    0 ≤ (squashUp z).im := by
  have := abs_le.1 (abs_im_le_diskHeight hz)
  simp only [squashUp]; linarith

theorem im_squashDown_nonpos {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (squashDown z).im ≤ 0 := by
  have := abs_le.1 (abs_im_le_diskHeight hz)
  simp only [squashDown]; linarith

/-- Every point of the disc in the closed upper half plane is in the image of `squashUp`. -/
theorem exists_squashUp {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) (him : 0 ≤ w.im) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1, squashUp z = w := by
  have h1 := abs_im_le_diskHeight hw
  have h2 := diskHeight_sq (abs_re_le_one hw)
  have h3 : 0 ≤ diskHeight w.re := Real.sqrt_nonneg _
  refine ⟨⟨w.re, 2 * w.im - diskHeight w.re⟩, ?_, ?_⟩
  · rw [mem_closedBall_iff_re_im]
    simp only
    have := abs_le.1 h1
    nlinarith
  · apply Complex.ext <;> simp [squashUp]

/-- Every point of the disc in the closed lower half plane is in the image of `squashDown`. -/
theorem exists_squashDown {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) (him : w.im ≤ 0) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1, squashDown z = w := by
  have h1 := abs_im_le_diskHeight hw
  have h2 := diskHeight_sq (abs_re_le_one hw)
  have h3 : 0 ≤ diskHeight w.re := Real.sqrt_nonneg _
  refine ⟨⟨w.re, 2 * w.im + diskHeight w.re⟩, ?_, ?_⟩
  · rw [mem_closedBall_iff_re_im]
    simp only
    have := abs_le.1 h1
    nlinarith
  · apply Complex.ext <;> simp [squashDown]

/-- The images of the two squash maps meet exactly along the diameter: `squashUp z` equals
`squashDown z'` iff `z` is on the lower boundary semicircle and `z'` is its complex conjugate. -/
theorem squashUp_eq_squashDown_iff {z z' : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1)
    (hz' : z' ∈ Metric.closedBall (0 : ℂ) 1) :
    squashUp z = squashDown z' ↔ z.im = -diskHeight z.re ∧ z' = (starRingEnd ℂ) z := by
  have h1 := abs_le.1 (abs_im_le_diskHeight hz)
  have h1' := abs_le.1 (abs_im_le_diskHeight hz')
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [squashUp, squashDown] at hre him
    rw [← hre] at him h1'
    refine ⟨by linarith, Complex.ext (by simp [hre]) ?_⟩
    simp only [Complex.conj_im]
    linarith
  · rintro ⟨hi, rfl⟩
    apply Complex.ext <;> simp [squashUp, squashDown, hi]

/-- `squashUp` fixes the upper boundary semicircle. -/
theorem squashUp_circ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : squashUp (circ t) = circ t := by
  have hs : 0 ≤ Real.sin (2 * π * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by have := ht.1; positivity) (by nlinarith [ht.2,
      Real.pi_pos])
  have hh : diskHeight (circ t).re = (circ t).im := by
    rw [diskHeight, circ_re, circ_im, ← Real.sin_sq, Real.sqrt_sq hs]
  apply Complex.ext <;> simp [squashUp, hh]

/-- `squashDown` fixes the lower boundary semicircle. -/
theorem squashDown_circ {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    squashDown (circ t) = circ t := by
  have hs : Real.sin (2 * π * t) ≤ 0 := by
    have : Real.sin (2 * π * t) = -Real.sin (2 * π * t - π) := by
      rw [Real.sin_sub_pi]; ring
    rw [this, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [ht.2, Real.pi_pos])
  have hh : diskHeight (circ t).re = -(circ t).im := by
    rw [diskHeight, circ_re, circ_im, ← Real.sin_sq, ← neg_sq, Real.sqrt_sq (by linarith)]
  apply Complex.ext <;> simp [squashDown, hh]

/-- `squashUp` maps the lower boundary semicircle onto the diameter, vertically. -/
theorem squashUp_circ_lower {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    (circ t).im = -diskHeight (circ t).re := by
  have hs : Real.sin (2 * π * t) ≤ 0 := by
    have : Real.sin (2 * π * t) = -Real.sin (2 * π * t - π) := by
      rw [Real.sin_sub_pi]; ring
    rw [this, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [ht.2, Real.pi_pos])
  rw [diskHeight, circ_re, circ_im, ← Real.sin_sq, ← neg_sq, Real.sqrt_sq (by linarith)]
  ring

/-- A point of the closed disc with `im z = -√(1 - (re z)²)` lies on the lower boundary
semicircle. -/
theorem exists_circ_of_im_eq_neg {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1)
    (h : z.im = -diskHeight z.re) : ∃ t ∈ Icc (1 / 2 : ℝ) 1, z = circ t := by
  have hn : ‖z‖ = 1 := by
    have h2 := diskHeight_sq (abs_re_le_one hz)
    have : z.re ^ 2 + z.im ^ 2 = 1 := by rw [h, neg_sq, h2]; ring
    have h3 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h3
    nlinarith [norm_nonneg z]
  have him : z.im ≤ 0 := by rw [h]; exact neg_nonpos.2 (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le him with h0 | h0
  · -- `z = ± 1`
    have hre : z.re ^ 2 = 1 := by
      have h3 := Complex.sq_norm z
      rw [Complex.normSq_apply, hn, h0] at h3
      nlinarith
    have hfac : (z.re - 1) * (z.re + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 hfac with h1 | h1
    · replace h1 : z.re = 1 := by linarith
      refine ⟨1, ⟨by norm_num, le_rfl⟩, Complex.ext ?_ ?_⟩
      · rw [circ_re, h1, mul_one, Real.cos_two_pi]
      · rw [circ_im, h0, mul_one, Real.sin_two_pi]
    · replace h1 : z.re = -1 := by linarith
      refine ⟨1 / 2, ⟨le_rfl, by norm_num⟩, Complex.ext ?_ ?_⟩
      · rw [circ_re, h1]; field_simp; simp
      · rw [circ_im, h0]; field_simp; simp
  · have hz0 : z ≠ 0 := fun h' => by simp [h'] at h0
    have harg : Complex.arg z < 0 := Complex.arg_neg_iff.2 h0
    have harg' := Complex.neg_pi_lt_arg z
    refine ⟨Complex.arg z / (2 * π) + 1, ⟨?_, ?_⟩, ?_⟩
    · have : -(1 / 2 : ℝ) < Complex.arg z / (2 * π) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    · have : Complex.arg z / (2 * π) ≤ 0 := div_nonpos_of_nonpos_of_nonneg harg.le
        (by positivity)
      linarith
    · rw [circ_add_one, circ]
      have : ((2 * π * (Complex.arg z / (2 * π)) : ℝ) : ℂ) = (Complex.arg z : ℂ) := by
        congr 1; field_simp
      rw [this]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [hn]; simp


/-- `squashUp` as a map of `Disk`. -/
def squashUpD (z : Disk) : Disk := ⟨squashUp z, squashUp_mem z.2⟩

/-- `squashDown` as a map of `Disk`. -/
def squashDownD (z : Disk) : Disk := ⟨squashDown z, squashDown_mem z.2⟩

theorem continuous_squashUpD : Continuous squashUpD :=
  (continuous_squashUp.comp continuous_subtype_val).subtype_mk _

theorem continuous_squashDownD : Continuous squashDownD :=
  (continuous_squashDown.comp continuous_subtype_val).subtype_mk _

theorem injective_squashUpD : Injective squashUpD := fun _ _ h =>
  Subtype.ext (squashUp_injective (congrArg Subtype.val h))

theorem injective_squashDownD : Injective squashDownD := fun _ _ h =>
  Subtype.ext (squashDown_injective (congrArg Subtype.val h))

end TopComb.Surface
