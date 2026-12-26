module

public import AffineTverbergType.LowDimensions
public import Mathlib.Analysis.Fourier.ZMod
import TopComb.Cyclic.JoinZeros

@[expose] public section

/-!
# The exceptional pairs for Theorem 4.5

For `(r, d) = (4, 1), (4, 2), (9, 1)` and `n ≥ (r-1)d` every continuous map `[r]^{*(n+1)} → ℝ^d`
collapses some `ℤ/r`-orbit to one point: `exists_collapsesOrbit_four_one`,
`exists_collapsesOrbit_four_two`, `exists_collapsesOrbit_nine_one`. Together with
`theorem_4_5_all_dims` this determines the range of Theorem 4.5 of arXiv:1702.05466:
`theorem_4_5_iff`.

For `z ∈ [r]^{*(n+1)}` and a coordinate of `f` consider the values of the coordinate on the orbit
of `z`, a real function on `ℤ/r`. Its Fourier coefficient at `j ∈ ℤ/r` is multiplied by
`exp(2πi j/r)` when `z` is rotated, and `f` collapses the orbit of `z` if all coefficients at
`j ≠ 0` vanish.

* For `(9, 1)` the coefficients at `1, 2, 3, 4` suffice, and `1 · 2 · 3 · 4 ≠ 0` in `ℤ/9`.
* For `(4, 2)` take the two coefficients at `1`, and combine the two coefficients at `2`, which are
  real, to one complex number; here `1 · 1 · 2 ≠ 0` in `ℤ/4`.

So the coefficients have a common zero by `TopComb.Cyclic.exists_mem_J_eq_zero`. The case `(4, 1)`
follows from `(4, 2)`: if `f : [4]^{*(n+1)} → ℝ` collapses no orbit, then the join of two copies of
`f` is a map `[4]^{*(2n+2)} → ℝ²` with the same property.
-/

noncomputable section

open Finset
open scoped ZMod

namespace AffineTverbergType
open TopComb AdmissiblePrescribable TopComb.Cyclic

variable {r d n : ℕ}

/-! ### Fourier coefficients on orbits -/

section Fourier

variable [NeZero r]

open Fin.NatCast in
theorem finRotate_pow_val_natCast (k : ℕ) :
    finRotate r ^ ((k : ZMod r).val) = finRotate r ^ k := by
  ext i
  rw [finRotate_pow_apply, finRotate_pow_apply, ZMod.val_natCast]
  simp [Fin.val_add]

/-- The values of the `t`-th coordinate of `f` on the `ℤ/r`-orbit of `z`. -/
def orbitValues (f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ) (t : Fin d)
    (z : Fin r → Fin (n + 1) → ℝ) (a : ZMod r) : ℂ :=
  f (tupAct (finRotate r ^ a.val) z) t

theorem orbitValues_rotate (f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ) (t : Fin d)
    (z : Fin r → Fin (n + 1) → ℝ) (a : ZMod r) :
    orbitValues f t (tupAct (finRotate r) z) a = orbitValues f t z (a + 1) := by
  have h : finRotate r ^ (a + 1).val = finRotate r ^ a.val * finRotate r := by
    rw [← pow_succ, ← finRotate_pow_val_natCast (a.val + 1)]
    simp
  rw [orbitValues, orbitValues, h, tupAct_mul]

/-- The Fourier coefficient at `j ∈ ℤ/r` of the `t`-th coordinate of `f` on the orbit of `z`. -/
def orbitCoeff (f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ) (t : Fin d) (j : ZMod r)
    (z : Fin r → Fin (n + 1) → ℝ) : ℂ :=
  𝓕 (orbitValues f t z) j

theorem orbitCoeff_rotate (f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ) (t : Fin d) (j : ZMod r)
    (z : Fin r → Fin (n + 1) → ℝ) :
    orbitCoeff f t j (tupAct (finRotate r) z) = ψ r j * orbitCoeff f t j z := by
  simp only [orbitCoeff, ZMod.dft_apply, smul_eq_mul, orbitValues_rotate, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod r)) fun a =>
    ψ r j * (ZMod.stdAddChar (-(a * j)) * orbitValues f t z a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, Equiv.coe_addRight]
  congr 2
  ring

theorem continuousOn_orbitCoeff {f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (J r n)) (t : Fin d) (j : ZMod r) :
    ContinuousOn (orbitCoeff f t j) (J r n) := by
  have h : orbitCoeff f t j = fun z => ∑ a, ψ r (-(a * j)) * orbitValues f t z a := by
    funext z
    simp only [orbitCoeff, ZMod.dft_apply, smul_eq_mul]
  rw [h]
  refine continuousOn_finsetSum _ fun a _ => continuousOn_const.mul ?_
  refine Complex.continuous_ofReal.comp_continuousOn
    ((continuous_apply t).comp_continuousOn (hf.comp ?_ fun z hz => tupAct_mem_J _ hz))
  exact (continuous_pi fun i => continuous_apply _).continuousOn

theorem orbitCoeff_neg (f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ) (t : Fin d) (j : ZMod r)
    (z : Fin r → Fin (n + 1) → ℝ) :
    orbitCoeff f t (-j) z = (starRingEnd ℂ) (orbitCoeff f t j z) := by
  simp only [orbitCoeff, ZMod.dft_apply, smul_eq_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conj_ψ, orbitValues, Complex.conj_ofReal, mul_neg]

/-- The orbit of `z` is collapsed if all Fourier coefficients at `j ≠ 0` vanish. -/
theorem collapsesOrbit_of_orbitCoeff {f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ}
    {z : Fin r → Fin (n + 1) → ℝ} (h : ∀ t, ∀ j ≠ 0, orbitCoeff f t j z = 0) :
    CollapsesOrbit f z := by
  have key (t : Fin d) (a : ZMod r) :
      orbitValues f t z a = (r : ℂ)⁻¹ * orbitCoeff f t 0 z := by
    have h1 : 𝓕⁻ (𝓕 (orbitValues f t z)) a = orbitValues f t z a :=
      congrFun (ZMod.dft.symm_apply_apply (orbitValues f t z)) a
    rw [← h1, ZMod.invDFT_apply, smul_eq_mul, Finset.sum_eq_single 0]
    · simp [orbitCoeff]
    · intro j _ hj
      rw [show 𝓕 (orbitValues f t z) j = 0 from h t j hj, smul_zero]
    · simp
  intro k
  funext t
  have h2 := (key t k).trans (key t 0).symm
  rw [orbitValues, orbitValues, finRotate_pow_val_natCast, ZMod.val_zero, pow_zero,
    tupAct_one] at h2
  exact_mod_cast h2

end Fourier

/-! ### The pairs `(9, 1)` and `(4, 2)` -/

/-- For `(r, d) = (9, 1)` and `n ≥ 8`, every continuous map `[9]^{*(n+1)} → ℝ` collapses some
`ℤ/9`-orbit to one point. -/
theorem exists_collapsesOrbit_nine_one (hn : 8 ≤ n) {f : (Fin 9 → Fin (n + 1) → ℝ) → Fin 1 → ℝ}
    (hf : ContinuousOn f (J 9 n)) : ∃ z ∈ J 9 n, CollapsesOrbit f z := by
  let ℓ : Fin 4 → ZMod 9 := ![1, 2, 3, 4]
  obtain ⟨z, hz, h0⟩ := exists_mem_J_eq_zero (k := 3) hn (ℓ := ℓ) (by decide)
    (φ := fun z i => orbitCoeff f 0 (ℓ i) z)
    (continuousOn_pi.2 fun i => continuousOn_orbitCoeff hf 0 (ℓ i))
    fun z _ i => orbitCoeff_rotate f 0 (ℓ i) z
  refine ⟨z, hz, collapsesOrbit_of_orbitCoeff fun t j hj => ?_⟩
  obtain rfl : t = 0 := Subsingleton.elim _ _
  have hj' : ∃ i, j = ℓ i ∨ j = -ℓ i := by
    revert j
    decide
  obtain ⟨i, rfl | rfl⟩ := hj'
  · exact congrFun h0 i
  · rw [orbitCoeff_neg, show orbitCoeff f 0 (ℓ i) z = 0 from congrFun h0 i, map_zero]

/-- For `(r, d) = (4, 2)` and `n ≥ 6`, every continuous map `[4]^{*(n+1)} → ℝ²` collapses some
`ℤ/4`-orbit to one point. -/
theorem exists_collapsesOrbit_four_two (hn : 6 ≤ n) {f : (Fin 4 → Fin (n + 1) → ℝ) → Fin 2 → ℝ}
    (hf : ContinuousOn f (J 4 n)) : ∃ z ∈ J 4 n, CollapsesOrbit f z := by
  let ℓ : Fin 3 → ZMod 4 := ![1, 1, 2]
  let φ : (Fin 4 → Fin (n + 1) → ℝ) → Fin 3 → ℂ := fun z =>
    ![orbitCoeff f 0 1 z, orbitCoeff f 1 1 z, orbitCoeff f 0 2 z + Complex.I * orbitCoeff f 1 2 z]
  have hc (t : Fin 2) (j : ZMod 4) := continuousOn_orbitCoeff hf t j
  obtain ⟨z, hz, h0⟩ := exists_mem_J_eq_zero (k := 2) hn (ℓ := ℓ) (by decide) (φ := φ)
    (by
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact hc 0 1
      · exact hc 1 1
      · exact (hc 0 2).add (continuousOn_const.mul (hc 1 2)))
    fun z _ i => by
      fin_cases i
      · exact orbitCoeff_rotate f 0 1 z
      · exact orbitCoeff_rotate f 1 1 z
      · change orbitCoeff f 0 2 _ + Complex.I * orbitCoeff f 1 2 _ =
          ψ 4 2 * (orbitCoeff f 0 2 z + Complex.I * orbitCoeff f 1 2 z)
        rw [orbitCoeff_rotate, orbitCoeff_rotate]
        ring
  have h1 (t : Fin 2) : orbitCoeff f t 1 z = 0 := by
    fin_cases t
    · exact congrFun h0 0
    · exact congrFun h0 1
  have him (t : Fin 2) : (orbitCoeff f t 2 z).im = 0 := by
    have h := orbitCoeff_neg f t 2 z
    rw [show -(2 : ZMod 4) = 2 by decide] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  have h2 : orbitCoeff f 0 2 z + Complex.I * orbitCoeff f 1 2 z = 0 := congrFun h0 2
  have h2' (t : Fin 2) : orbitCoeff f t 2 z = 0 := by
    have hre := congrArg Complex.re h2
    have him' := congrArg Complex.im h2
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, him, Complex.zero_re, Complex.zero_im] at hre him'
    fin_cases t
    · exact Complex.ext (by simpa using hre) (him 0)
    · exact Complex.ext (by simpa using him') (him 1)
  refine ⟨z, hz, collapsesOrbit_of_orbitCoeff fun t j hj => ?_⟩
  have hj' : j = 1 ∨ j = 2 ∨ j = -1 := by
    revert j
    decide
  obtain rfl | rfl | rfl := hj'
  · exact h1 t
  · exact h2' t
  · rw [orbitCoeff_neg, h1 t, map_zero]

/-! ### The pair `(4, 1)` -/

section Join

/-- The sum of the weights of `w`. -/
def mass (w : Fin r → Fin (n + 1) → ℝ) : ℝ := ∑ i, ∑ v, w i v

theorem continuous_mass : Continuous (mass (r := r) (n := n)) := by
  unfold mass
  fun_prop

theorem mass_tupAct (π : Equiv.Perm (Fin r)) (w : Fin r → Fin (n + 1) → ℝ) :
    mass (tupAct π w) = mass w :=
  Equiv.sum_comp π.symm fun i => ∑ v, w i v

/-- The cone over `J r n`: nonnegative weights with pairwise disjoint supports. -/
def coneJ (r n : ℕ) : Set (Fin r → Fin (n + 1) → ℝ) :=
  {w | (∀ i v, 0 ≤ w i v) ∧ ∀ i j, i ≠ j → ∀ v, w i v = 0 ∨ w j v = 0}

theorem mass_nonneg {w : Fin r → Fin (n + 1) → ℝ} (hw : w ∈ coneJ r n) : 0 ≤ mass w :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun v _ => hw.1 i v

theorem inv_mass_smul_mem_J {w : Fin r → Fin (n + 1) → ℝ} (hw : w ∈ coneJ r n)
    (h0 : mass w ≠ 0) : (mass w)⁻¹ • w ∈ J r n := by
  refine ⟨fun i v => mul_nonneg (inv_nonneg.2 (mass_nonneg hw)) (hw.1 i v), ?_, fun i j hij => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ h0
  · rw [disjoint_supp_iff]
    intro v
    rcases hw.2 i j hij v with h | h <;> simp [h]

/-- The radial extension of a function on `J r n` to the cone. -/
def radialExt (g : (Fin r → Fin (n + 1) → ℝ) → ℝ) (w : Fin r → Fin (n + 1) → ℝ) : ℝ :=
  mass w * g ((mass w)⁻¹ • w)

theorem continuousOn_radialExt {g : (Fin r → Fin (n + 1) → ℝ) → ℝ} (hg : ContinuousOn g (J r n)) :
    ContinuousOn (radialExt g) (coneJ r n) := by
  obtain ⟨M, hM⟩ := (isCompact_J (r := r) n).exists_bound_of_continuousOn hg
  intro w hw
  by_cases h0 : mass w = 0
  · have hb : ∀ᶠ y in nhdsWithin w (coneJ r n), ‖radialExt g y‖ ≤ mass y * M := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [radialExt, norm_mul, Real.norm_of_nonneg (mass_nonneg hy)]
      by_cases hy0 : mass y = 0
      · simp [hy0]
      · exact mul_le_mul_of_nonneg_left (hM _ (inv_mass_smul_mem_J hy hy0)) (mass_nonneg hy)
    have hl : Filter.Tendsto (fun y => mass y * M) (nhdsWithin w (coneJ r n)) (nhds 0) := by
      have : ContinuousWithinAt (fun y => mass y * M) (coneJ r n) w :=
        (continuous_mass.mul continuous_const).continuousWithinAt
      simpa [ContinuousWithinAt, h0] using this
    have h1 : radialExt g w = 0 := by rw [radialExt, h0, zero_mul]
    rw [ContinuousWithinAt, h1]
    exact squeeze_zero_norm' hb hl
  · have h1 : ContinuousWithinAt (radialExt g) (coneJ r n ∩ {y | mass y ≠ 0}) w := by
      refine continuous_mass.continuousWithinAt.mul
        (ContinuousWithinAt.comp (t := J r n) (hg _ (inv_mass_smul_mem_J hw h0)) ?_ ?_)
      · exact (continuous_mass.continuousWithinAt.inv₀ h0).smul continuousWithinAt_id
      · exact fun y hy => inv_mass_smul_mem_J hy.1 hy.2
    refine h1.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin ?_)
    exact mem_nhdsWithin_of_mem_nhds
      ((isOpen_ne.preimage (continuous_mass (r := r) (n := n))).mem_nhds h0)

theorem radialExt_tupAct (g : (Fin r → Fin (n + 1) → ℝ) → ℝ) (π : Equiv.Perm (Fin r))
    (w : Fin r → Fin (n + 1) → ℝ) :
    radialExt g (tupAct π w) = mass w * g (tupAct π ((mass w)⁻¹ • w)) := by
  rw [radialExt, mass_tupAct]
  rfl

/-- If a map `[r]^{*(n+1)} → ℝ` collapses no orbit, then the join of two copies of it is a map
`[r]^{*(2n+2)} → ℝ²` that collapses no orbit. -/
theorem exists_not_collapsesOrbit_join {f : (Fin r → Fin (n + 1) → ℝ) → Fin 1 → ℝ}
    (hf : ContinuousOn f (J r n)) (h : ∀ z ∈ J r n, ¬ CollapsesOrbit f z) :
    ∃ F : (Fin r → Fin (n + 1 + n + 1) → ℝ) → Fin 2 → ℝ, ContinuousOn F (J r (n + 1 + n)) ∧
      ∀ z ∈ J r (n + 1 + n), ¬ CollapsesOrbit F z := by
  let e : Fin 2 → Fin (n + 1) → Fin (n + 1 + n + 1) :=
    ![Fin.castAdd (n + 1), Fin.natAdd (n + 1)]
  let R : Fin 2 → (Fin r → Fin (n + 1 + n + 1) → ℝ) → Fin r → Fin (n + 1) → ℝ :=
    fun s z i v => z i (e s v)
  have hR (s : Fin 2) : Continuous (R s) :=
    continuous_pi fun i => continuous_pi fun v => by fun_prop
  have hRc (s : Fin 2) {z : Fin r → Fin (n + 1 + n + 1) → ℝ} (hz : z ∈ J r (n + 1 + n)) :
      R s z ∈ coneJ r n :=
    ⟨fun i v => hz.1 _ _, fun i j hij v => mul_eq_zero.1 (disjoint_supp_iff.1 (hz.2.2 i j hij) _)⟩
  let g : (Fin r → Fin (n + 1) → ℝ) → ℝ := fun z => f z 0
  have hg : ContinuousOn g (J r n) := (continuous_apply 0).comp_continuousOn hf
  refine ⟨fun z s => radialExt g (R s z), continuousOn_pi.2 fun s =>
    (continuousOn_radialExt hg).comp (hR s).continuousOn fun z hz => hRc s hz,
    fun z hz hcol => ?_⟩
  have hsum : mass (R 0 z) + mass (R 1 z) = 1 := by
    rw [← hz.2.1, mass, mass, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (Fin.sum_univ_add (a := n + 1) (b := n + 1) fun v => z i v).symm
  obtain ⟨s, hs⟩ : ∃ s, mass (R s z) ≠ 0 := by
    by_contra! h0
    rw [h0, h0] at hsum
    norm_num at hsum
  refine h _ (inv_mass_smul_mem_J (hRc s hz) hs) fun k => ?_
  have h1 := congrFun (hcol k) s
  change radialExt g (tupAct (finRotate r ^ k) (R s z)) = radialExt g (R s z) at h1
  rw [radialExt_tupAct, radialExt] at h1
  funext t
  obtain rfl : t = 0 := Subsingleton.elim _ _
  exact mul_left_cancel₀ hs h1

end Join

/-- For `(r, d) = (4, 1)` and `n ≥ 3`, every continuous map `[4]^{*(n+1)} → ℝ` collapses some
`ℤ/4`-orbit to one point. -/
theorem exists_collapsesOrbit_four_one (hn : 3 ≤ n) {f : (Fin 4 → Fin (n + 1) → ℝ) → Fin 1 → ℝ}
    (hf : ContinuousOn f (J 4 n)) : ∃ z ∈ J 4 n, CollapsesOrbit f z := by
  by_contra! h
  obtain ⟨F, hF, h'⟩ := exists_not_collapsesOrbit_join hf h
  obtain ⟨z, hz, hc⟩ := exists_collapsesOrbit_four_two (n := n + 1 + n) (by omega) hF
  exact h' z hz hc

/-! ### The range of Theorem 4.5 -/

/-- **The range of Theorem 4.5.** For composite `r ≥ 4`, `d ≥ 1` and `n = (r-1)d` there is a
continuous map `[r]^{*(n+1)} → ℝ^d` that collapses no `ℤ/r`-orbit to one point if and only if
`(r, d)` is none of `(4, 1)`, `(4, 2)`, `(9, 1)`. -/
theorem theorem_4_5_iff (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hd : 1 ≤ d) :
    (∃ f : (Fin r → Fin ((r - 1) * d + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn f (J r ((r - 1) * d)) ∧ ∀ z ∈ J r ((r - 1) * d), ¬ CollapsesOrbit f z) ↔
      (r, d) ∉ ({(4, 1), (4, 2), (9, 1)} : Set (ℕ × ℕ)) := by
  refine ⟨?_, theorem_4_5_all_dims hr hnp hd⟩
  rintro ⟨f, hf, h⟩ hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨z, hz, hc⟩ := exists_collapsesOrbit_four_one (by norm_num) hf
    exact h z hz hc
  · obtain ⟨z, hz, hc⟩ := exists_collapsesOrbit_four_two (by norm_num) hf
    exact h z hz hc
  · obtain ⟨z, hz, hc⟩ := exists_collapsesOrbit_nine_one (by norm_num) hf
    exact h z hz hc

end AffineTverbergType
