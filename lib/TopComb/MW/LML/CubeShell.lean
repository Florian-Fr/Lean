module

public import TopComb.MW.LinearFrame.Bridge.SwapModel

@[expose] public section

/-!
# A PL product chart on a concentric cube shell

For `r ≤ t ≤ 1` the positive part of the coordinate map is
`u ↦ max (r * u) (u + t - 1)`. Its inverse is `v ↦ min (v / r) (v + 1 - t)`.
On a face of the unit cube at least one absolute coordinate equals one, so the
sup norm of the image gives back the level `t`. The two ends are exactly the
identity and multiplication by `r`.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti SwapModel TopComb.UKCollar

variable {n : ℕ}

/-- A concentric closed shell in the sup norm. -/
def cubeShell (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

def shellPositive (r t u : ℝ) := max (r * u) (u + t - 1)

def unshellPositive (r t v : ℝ) := min (v / r) (v + 1 - t)

/-- The odd extension of a function given on the nonnegative half-line. -/
def shellOdd (f : ℝ → ℝ) (x : ℝ) := f (max x 0) - f (max (-x) 0)

private theorem odd_pos {f : ℝ → ℝ} (h0 : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) : shellOdd f x = f x := by
  simp only [shellOdd, max_eq_left hx, max_eq_right (neg_nonpos.2 hx), h0, sub_zero]

private theorem odd_neg {f : ℝ → ℝ} (h0 : f 0 = 0) {x : ℝ} (hx : x ≤ 0) : shellOdd f x = -f (-x) := by
  simp only [shellOdd, max_eq_right hx, max_eq_left (neg_nonneg.2 hx), h0, zero_sub]

private theorem abs_odd {f : ℝ → ℝ} (h0 : f 0 = 0) (hf : ∀ u, 0 ≤ u → 0 ≤ f u) (x : ℝ) :
    |shellOdd f x| = f |x| := by
  rcases le_total 0 x with h | h
  · rw [odd_pos h0 h, abs_of_nonneg h, abs_of_nonneg (hf x h)]
  · rw [odd_neg h0 h, abs_neg, abs_of_nonpos h, abs_of_nonneg (hf (-x) (neg_nonneg.2 h))]

private theorem odd_inverse {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfn : ∀ u, 0 ≤ u → 0 ≤ f u) (hinv : ∀ u, g (f u) = u) (x : ℝ) :
    shellOdd g (shellOdd f x) = x := by
  rcases le_total 0 x with h | h
  · rw [odd_pos hf0 h, odd_pos hg0 (hfn _ h), hinv]
  · rw [odd_neg hf0 h, odd_neg hg0 (neg_nonpos.2 (hfn _ (neg_nonneg.2 h))), neg_neg, hinv, neg_neg]

private theorem shell_zero {r t : ℝ} (ht : t ≤ 1) : shellPositive r t 0 = 0 := by
  simp only [shellPositive, mul_zero, zero_add, max_eq_left (sub_nonpos.2 ht)]

private theorem unshell_zero {r t : ℝ} (ht : t ≤ 1) : unshellPositive r t 0 = 0 := by
  simp only [unshellPositive, zero_div, zero_add, min_eq_left (sub_nonneg.2 ht)]

private theorem shell_nonneg {r t : ℝ} (hr : 0 ≤ r) (u : ℝ) (hu : 0 ≤ u) : 0 ≤ shellPositive r t u :=
  (mul_nonneg hr hu).trans (le_max_left _ _)

private theorem unshell_nonneg {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ 1) (v : ℝ) (hv : 0 ≤ v) :
    0 ≤ unshellPositive r t v := le_min (div_nonneg hv hr) (by linarith)

private theorem unshell_shell {r : ℝ} (hr : 0 < r) (t u : ℝ) :
    unshellPositive r t (shellPositive r t u) = u := by
  unfold unshellPositive shellPositive
  rcases le_total (r*u) (u+t-1) with h | h
  · rw [max_eq_right h, show u+t-1+1-t = u by ring]
    exact min_eq_right ((le_div_iff₀ hr).2 (by linarith [mul_comm r u]))
  · rw [max_eq_left h, show r*u/r = u by field_simp]
    exact min_eq_left (by linarith)

private theorem shell_unshell {r : ℝ} (hr : 0 < r) (t v : ℝ) :
    shellPositive r t (unshellPositive r t v) = v := by
  unfold unshellPositive shellPositive
  rcases le_total (v/r) (v+1-t) with h | h
  · rw [min_eq_left h, show r*(v/r) = v by field_simp]
    exact max_eq_left (by linarith)
  · rw [min_eq_right h, show v+1-t+t-1 = v by ring]
    exact max_eq_right (by simpa only [mul_comm r] using (le_div_iff₀ hr).1 h)

private theorem shell_one {r t : ℝ} (h : r ≤ t) : shellPositive r t 1 = t := by
  unfold shellPositive
  rw [mul_one, show 1+t-1 = t by ring, max_eq_right h]

private theorem unshell_level {r t : ℝ} (hr : 0 < r) (h : r ≤ t) : unshellPositive r t t = 1 := by
  unfold unshellPositive
  rw [show t+1-t = 1 by ring, min_eq_right ((one_le_div hr).2 h)]

private theorem shell_mono {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : Monotone (shellPositive r t) :=
  fun a b h => max_le_max (mul_le_mul_of_nonneg_left h hr) (by linarith)

private theorem unshell_mono {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : Monotone (unshellPositive r t) :=
  fun a b h => min_le_min (div_le_div_of_nonneg_right h hr) (by linarith)

/-- The angular coordinates and level map into the concentric shell. -/
def cubeShellMap (r : ℝ) (p : (Fin n → ℝ) × ℝ) : Fin n → ℝ :=
  fun i => shellOdd (shellPositive r p.2) (p.1 i)

/-- The shell norm is the level of the inverse. -/
def cubeShellInverse (r : ℝ) (y : Fin n → ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i => shellOdd (unshellPositive r ‖y‖) (y i), ‖y‖)

theorem norm_cubeShellMap {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc r 1) (x : CubeBd n) :
    ‖cubeShellMap r (x.val, t)‖ = t := by
  have hxn := mem_sphere_zero_iff_norm.1 x.property
  have hc (i : Fin n) : |cubeShellMap r (x.val,t) i| = shellPositive r t |x.val i| :=
    abs_odd (shell_zero ht.2) (shell_nonneg hr.le) _
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (hr.le.trans ht.1)).2 fun i => ?_) ?_
  · rw [Real.norm_eq_abs, hc]
    exact (shell_mono hr.le t ((abs_le_norm' x.val i).trans hxn.le)).trans_eq (shell_one ht.1)
  · obtain ⟨j, hj⟩ := exists_abs_eq_norm x.val (by rw [hxn]; norm_num)
    have e := hc j
    rw [hj, hxn, shell_one ht.1] at e
    exact e.ge.trans (abs_le_norm' _ j)

private theorem norm_inverseAngular {r : ℝ} (hr : 0 < r) {y : Fin n → ℝ} (hy : y ∈ cubeShell n r) :
    ‖(cubeShellInverse r y).1‖ = 1 := by
  have hc (i : Fin n) : |(cubeShellInverse r y).1 i| = unshellPositive r ‖y‖ |y i| :=
    abs_odd (unshell_zero hy.2) (unshell_nonneg hr.le hy.2) _
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · rw [Real.norm_eq_abs, hc, ← unshell_level hr hy.1]
    exact unshell_mono hr.le _ (abs_le_norm' y i)
  · obtain ⟨j, hj⟩ := exists_abs_eq_norm y (hr.trans_le hy.1)
    have e := hc j
    rw [hj, unshell_level hr hy.1] at e
    exact e ▸ abs_le_norm' _ j

private theorem pl_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {g : E → ℝ → ℝ} {x : E → ℝ} (hx : TauCeti.IsPLOn x S)
    (hg : ∀ v : E → ℝ, TauCeti.IsPLOn v S → TauCeti.IsPLOn (fun z => g z (v z)) S) :
    TauCeti.IsPLOn (fun z => shellOdd (g z) (x z)) S := by
  refine (isPLOn_add (hg _ (isPLOn_max hx (isPLOn_const' 0 _)))
    (isPLOn_neg (hg _ (isPLOn_max (isPLOn_neg hx) (isPLOn_const' 0 _))))).congr ?_
  intro z _
  simp [shellOdd, sub_eq_add_neg]

theorem isPLOn_cubeShellMap (r : ℝ) : TauCeti.IsPLOn (cubeShellMap (n := n) r) univ := by
  have ht : TauCeti.IsPLOn (Prod.snd : (Fin n → ℝ) × ℝ → ℝ) univ :=
    isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap _
  apply isPLOn_pi
  intro i
  change TauCeti.IsPLOn (fun z : (Fin n → ℝ) × ℝ => shellOdd (shellPositive r z.2) (z.1 i)) univ
  apply pl_odd (g := fun z : (Fin n → ℝ) × ℝ => shellPositive r z.2) (x := fun z => z.1 i)
  · exact isPLOn_continuousAffineMap ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)).toContinuousAffineMap _
  intro v hv
  refine (isPLOn_max (isPLOn_const_mul hv r) (isPLOn_add (isPLOn_add hv ht) (isPLOn_const' (-1) _))).congr ?_
  intro z _
  simp only [shellPositive, sub_eq_add_neg]

theorem isPLOn_cubeShellInverse (r : ℝ) : TauCeti.IsPLOn (cubeShellInverse (n := n) r) univ := by
  refine TauCeti.IsPLOn.prodMk (isPLOn_pi fun i => pl_odd (x := fun y : Fin n → ℝ => y i)
    (g := fun y => unshellPositive r ‖y‖)
    (isPLOn_continuousAffineMap (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toContinuousAffineMap _)
    fun v hv => ?_) (isPLOn_norm univ)
  refine (isPLOn_min (isPLOn_const_mul hv r⁻¹) (isPLOn_add (isPLOn_add hv (isPLOn_const' 1 _))
    (isPLOn_neg (isPLOn_norm _)))).congr ?_
  intro z _
  simp only [unshellPositive, div_eq_inv_mul, sub_eq_add_neg]

theorem cubeShell_inverseLaws (n : ℕ) (r : ℝ) (hr : 0 < r) :
    MapsTo (cubeShellMap r) (CubeBd n ×ˢ Icc r 1) (cubeShell n r) ∧
    MapsTo (cubeShellInverse r) (cubeShell n r) (CubeBd n ×ˢ Icc r 1) ∧
    LeftInvOn (cubeShellInverse r) (cubeShellMap r) (CubeBd n ×ˢ Icc r 1) ∧
    RightInvOn (cubeShellInverse r) (cubeShellMap r) (cubeShell n r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    change r ≤ ‖cubeShellMap r (x,t)‖ ∧ ‖cubeShellMap r (x,t)‖ ≤ 1
    rwa [norm_cubeShellMap hr ht ⟨x,hx⟩]
  · intro y hy
    exact ⟨mem_sphere_zero_iff_norm.2 (norm_inverseAngular hr hy), hy⟩
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hn := norm_cubeShellMap hr ht ⟨x,hx⟩
    refine Prod.ext (funext fun j => ?_) hn
    change shellOdd (unshellPositive r ‖cubeShellMap r (x,t)‖) (shellOdd (shellPositive r t) (x j)) = x j
    rw [hn]
    exact odd_inverse (shell_zero ht.2) (unshell_zero ht.2) (shell_nonneg hr.le) (unshell_shell hr t) _
  · intro y hy
    funext j
    exact odd_inverse (unshell_zero hy.2) (shell_zero hy.2) (unshell_nonneg hr.le hy.2) (shell_unshell hr ‖y‖) _

/-- A PL chart of the entire shell, with the prescribed values on both boundary spheres. -/
def cubeShellEquiv (n : ℕ) (r : ℝ) (hr : 0 < r) (_h1 : r < 1) :
    PLEquiv (CubeBd n ×ˢ Icc r 1) (cubeShell n r) :=
  let h := cubeShell_inverseLaws n r hr
  PLEquiv.ofInverse (cubeShellMap r) (cubeShellInverse r) ((isPLOn_cubeShellMap _).mono (subset_univ _))
    ((isPLOn_cubeShellInverse _).mono (subset_univ _)) h.1 h.2.1 h.2.2.1 h.2.2.2

theorem cubeShellEquiv_outer (n : ℕ) (r : ℝ) (hr : 0 < r) (h1 : r < 1) (x : CubeBd n) :
    ((cubeShellEquiv n r hr h1).toHomeomorph ⟨(x.val, 1), x.property, h1.le, le_rfl⟩ : Fin n → ℝ) = x.val := by
  funext j
  change shellOdd (shellPositive r 1) (x.val j) = x.val j
  have h (u : ℝ) (hu : 0 ≤ u) : shellPositive r 1 u = u := by
    rw [shellPositive, add_sub_cancel_right, max_eq_right]
    exact mul_le_of_le_one_left hu h1.le
  rcases le_total 0 (x.val j) with hx | hx
  · rw [odd_pos (shell_zero le_rfl) hx, h _ hx]
  · rw [odd_neg (shell_zero le_rfl) hx, h _ (neg_nonneg.2 hx), neg_neg]

theorem cubeShellEquiv_inner (n : ℕ) (r : ℝ) (hr : 0 < r) (h1 : r < 1) (x : CubeBd n) :
    ((cubeShellEquiv n r hr h1).toHomeomorph ⟨(x.val, r), x.property, le_rfl, h1.le⟩ : Fin n → ℝ) = r • x.val := by
  funext j
  change shellOdd (shellPositive r r) (x.val j) = r * x.val j
  have h (u : ℝ) (hu : u ≤ 1) : shellPositive r r u = r * u := by
    rw [shellPositive, max_eq_left]
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hu)]
  have hle := (abs_le_norm' x.val j).trans (mem_sphere_zero_iff_norm.1 x.property).le
  rcases le_total 0 (x.val j) with hx | hx
  · rw [odd_pos (shell_zero h1.le) hx, h _ ((le_abs_self _).trans hle)]
  · rw [odd_neg (shell_zero h1.le) hx, h _ ((neg_le_abs _).trans hle), mul_neg, neg_neg]

end TopComb.MW.LinearFrame.LML
