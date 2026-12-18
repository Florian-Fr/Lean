module

public import TopComb.PLApprox.Hat
public import TopComb.PLTop.PLKit.PLOps
public import TopComb.Homotopy.Cube
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# LF0: PL approximation on cubes, into open sets

BLUEPRINT-LINEAR-FRAME §4.3, LF0 (absolute form). The continuous results LF1, LF3
(`TopComb.MW.LinearFrame.exists_stief_extension`, `TopComb.MW.LinearFrame.exists_glPos_extension_of_stab`)
are turned into PL ones by approximation.

* `TopComb.MW.LinearFrame.kuhnInterp m f`: the **Freudenthal–Kuhn interpolation** of
  `f : [-1,1]^k → V` at mesh `1/m`: `x ↦ ∑_b hat(m x − b) • f(clamp(b/m))`, summed over the
  integer points `b` of `[-(m+1), m+1]^k`, with the hat function `TopComb.Kuhn.hat`
  of 2612.02152's `PLApprox/Hat` and `clamp` the retraction onto the cube.
* `TopComb.MW.LinearFrame.isPiecewiseAffineOn_kuhnInterp`: it is PL (`TauCeti.IsPiecewiseAffineOn`) on
  every set: `hat` is a max/min of affine functions (the kit's `IsPiecewiseAffineOn.max`,
  `finset_sum`, `smul_const`).
* `TopComb.MW.LinearFrame.sum_hat_eq_one`: on the cube the hats are a partition of unity (the Kuhn
  simplex of `x`: `hat_sub_pre`, `hat_sub_eq_zero`, `sum_μ`).
* `TopComb.MW.LinearFrame.exists_pl_approx` (**LF0, approximation**): a map continuous on the cube is
  uniformly approximated by PL maps.
* `TopComb.MW.LinearFrame.exists_pl_approx_mapsTo` (**LF0, into an open set**): if `f` maps the cube
  into an open `O`, there is a PL `g` with values in `O` and the straight-line homotopy from `f` to
  `g` stays in `O`. So, e.g., a continuous `GL⁺`- or `Stief`-valued map on a cube is homotopic in
  `GL⁺` resp. `Stief` to a PL one.

**Not covered: approximation relative to a subpolyhedron** (`g = f` where `f` is already PL, e.g.
on `∂[-1,1]^k`). The blueprint's LF0 asks for it; see the report (decision point). The Kuhn
interpolation is relative only for boundary data affine on the Kuhn simplices of the mesh.

## References

* the MWPos note `BLUEPRINT-LINEAR-FRAME` (unpublished) §4.3; 2612.02152 `PLApprox/Hat.lean` (the Freudenthal hat).
-/

namespace TopComb.MW.LinearFrame

open Set Metric Finset TopComb

variable {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The interpolation -/

/-- The integer points of `[-(m+1), m+1]^k`. -/
def latBox (k m : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-((m : ℤ) + 1)) ((m : ℤ) + 1)

/-- The retraction onto the cube `[-1,1]^k`. -/
def clampCube (x : Fin k → ℝ) : Fin k → ℝ := fun i => max (-1) (min (x i) 1)

/-- The scaled offset `m x − b`. -/
def offs (m : ℕ) (b : Fin k → ℤ) (x : Fin k → ℝ) : Fin k → ℝ := fun i => (m : ℝ) * x i - b i

/-- The Freudenthal–Kuhn interpolation of `f` at mesh `1/m`. -/
noncomputable def kuhnInterp (m : ℕ) (f : (Fin k → ℝ) → V) (x : Fin k → ℝ) : V :=
  ∑ b ∈ latBox k m, Kuhn.hat (offs m b x) • f (clampCube fun i => (b i : ℝ) / m)

/-! ### PL -/

theorem isPiecewiseAffineOn_finset_sup' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set E} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (φ : ι → E → ℝ) (h : ∀ i ∈ s, TauCeti.IsPiecewiseAffineOn (φ i) S) :
    TauCeti.IsPiecewiseAffineOn (fun x => s.sup' hs fun i => φ i x) S := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (mem_singleton_self a)
  | cons a s ha hs ih =>
    have e : ∀ x, (cons a s ha).sup' (cons_nonempty ha) (fun i => φ i x) =
        max (φ a x) (s.sup' hs fun i => φ i x) := fun x => by
      rw [Finset.sup'_cons hs]
    simp only [e]
    exact (h a (mem_cons_self a s)).max (ih fun i hi => h i (mem_cons.2 (Or.inr hi)))

theorem isPiecewiseAffineOn_offs_apply (m : ℕ) (b : Fin k → ℤ) (i : Fin k) (S : Set (Fin k → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (fun x => offs m b x i) S := by
  have h1 : TauCeti.IsPiecewiseAffineOn (fun x : Fin k → ℝ => x i) S :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).toContinuousAffineMap S
  have h2 := h1.clm_comp ((m : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  have h3 := h2.sub (TauCeti.isPiecewiseAffineOn_const (b i : ℝ) S)
  refine h3.congr fun x _ => ?_
  simp [offs]

theorem isPiecewiseAffineOn_hat_offs (m : ℕ) (b : Fin k → ℤ) (S : Set (Fin k → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (fun x => Kuhn.hat (offs m b x)) S := by
  have hext : ∀ o : Option (Fin k),
      TauCeti.IsPiecewiseAffineOn (fun x => Kuhn.ext0 (offs m b x) o) S := by
    intro o
    cases o with
    | none => simpa using TauCeti.isPiecewiseAffineOn_const (0 : ℝ) S
    | some i => simpa using isPiecewiseAffineOn_offs_apply m b i S
  have hsp : TauCeti.IsPiecewiseAffineOn (fun x => Kuhn.spread (offs m b x)) S := by
    unfold Kuhn.spread
    exact isPiecewiseAffineOn_finset_sup' _ _ _ fun p _ => (hext p.1).sub (hext p.2)
  unfold Kuhn.hat
  exact (TauCeti.isPiecewiseAffineOn_const 0 S).max
    ((TauCeti.isPiecewiseAffineOn_const 1 S).sub hsp)

/-- **The Kuhn interpolation is PL** (on every set). -/
theorem isPiecewiseAffineOn_kuhnInterp (m : ℕ) (f : (Fin k → ℝ) → V) (S : Set (Fin k → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (kuhnInterp m f) S :=
  TauCeti.IsPiecewiseAffineOn.finset_sum _ fun b _ =>
    (isPiecewiseAffineOn_hat_offs m b S).smul_const _

/-! ### Partition of unity -/

/-- On the cube, the hats of the lattice points of `latBox` sum to `1`. -/
theorem sum_hat_eq_one {m : ℕ} {x : Fin k → ℝ} (hx : x ∈ TopComb.Cube k) :
    ∑ b ∈ latBox k m, Kuhn.hat (offs m b x) = 1 := by
  classical
  -- the Kuhn simplex of `m x`
  set a : Fin k → ℤ := fun i => ⌊(m : ℝ) * x i⌋ with ha
  set t : Fin k → ℝ := fun i => (m : ℝ) * x i - a i with ht
  have ht01 : ∀ i, 0 ≤ t i ∧ t i ≤ 1 := fun i =>
    ⟨sub_nonneg.2 (Int.floor_le _), (sub_le_iff_le_add'.2 (Int.lt_floor_add_one _).le)⟩
  obtain ⟨π, hπ⟩ := Kuhn.exists_ordered ht01
  have hxi : ∀ i, |x i| ≤ 1 := fun i =>
    (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx)
  set v : ℕ → Fin k → ℤ := fun j => a + Kuhn.pre π j with hv
  have hoffs : ∀ c : Fin k → ℤ, offs m (a + c) x = t - fun i => (c i : ℝ) := fun c => by
    funext i
    simp [offs, ht]
    ring
  have hvmem : ∀ j ∈ Finset.range (k + 1), v j ∈ latBox k m := by
    intro j _
    simp only [latBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : -(m : ℝ) ≤ (m : ℝ) * x i := by
      have := (abs_le.1 (hxi i)).1
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : (m : ℝ) * x i ≤ m := by
      have := (abs_le.1 (hxi i)).2
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have ha1 : -(m : ℤ) ≤ a i := Int.le_floor.2 (by push_cast; exact h1)
    have ha2 : a i ≤ m := Int.floor_le_iff.2 (by push_cast; linarith)
    have hp : 0 ≤ Kuhn.pre π j i ∧ Kuhn.pre π j i ≤ 1 := by
      simp only [Kuhn.pre]
      split_ifs <;> simp
    simp only [hv, Pi.add_apply]
    constructor <;> omega
  have hvinj : Set.InjOn v ↑(Finset.range (k + 1)) := fun j hj j' hj' h => by
    have : Kuhn.pre π j = Kuhn.pre π j' := add_left_cancel (a := a) h
    exact Kuhn.pre_injective (by simpa [Nat.lt_succ_iff] using hj)
      (by simpa [Nat.lt_succ_iff] using hj') this
  rw [← Finset.sum_subset (s₁ := (Finset.range (k + 1)).image v) (fun b hb => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      exact hvmem j hj) ?_]
  · rw [Finset.sum_image hvinj]
    rw [← Kuhn.sum_μ (π := π) (t := t)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hv]
    simp only
    rw [hoffs, Kuhn.hat_sub_pre hπ (by simpa [Nat.lt_succ_iff] using hj)]
  · intro b _ hb
    have := Kuhn.hat_sub_eq_zero hπ (b - a) fun j hj h => hb (Finset.mem_image.2
      ⟨j, by simpa [Nat.lt_succ_iff] using hj, by rw [hv]; simp [← h]⟩)
    rwa [← hoffs, add_sub_cancel] at this

/-! ### Approximation -/

theorem clampCube_mem (x : Fin k → ℝ) : clampCube x ∈ TopComb.Cube k := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simp only [clampCube, Real.norm_eq_abs, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

theorem abs_clamp_sub_le {a b : ℝ} (hb1 : -1 ≤ b) (hb2 : b ≤ 1) :
    |max (-1) (min a 1) - b| ≤ |a - b| := by
  rcases le_or_gt a 1 with h1 | h1
  · rw [min_eq_left h1]
    rcases le_or_gt (-1) a with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2.le, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_right h1.le, max_eq_right (by norm_num), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

theorem dist_clampCube_le {x y : Fin k → ℝ} (hy : y ∈ TopComb.Cube k) :
    dist (clampCube x) y ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  have hyi : |y i| ≤ 1 := (norm_le_pi_norm y i).trans (mem_closedBall_zero_iff.1 hy)
  rw [abs_le] at hyi
  refine le_trans ?_ (dist_le_pi_dist x y i)
  simp only [clampCube, Real.dist_eq]
  exact abs_clamp_sub_le hyi.1 hyi.2

/-- **LF0, approximation**: a map continuous on the cube `[-1,1]^k` is uniformly approximated by
PL maps (Kuhn interpolations). -/
theorem exists_pl_approx (f : (Fin k → ℝ) → V) (hf : ContinuousOn f (TopComb.Cube k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ g : (Fin k → ℝ) → V, TauCeti.IsPiecewiseAffineOn g (TopComb.Cube k) ∧
      ∀ x ∈ TopComb.Cube k, dist (g x) (f x) < ε := by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Fin k → ℝ) 1).uniformContinuousOn_of_continuous hf) (ε / 2)
    (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hmδ : 1 / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm0]
    rw [div_lt_iff₀ hδ] at hm
    linarith
  refine ⟨kuhnInterp m f, isPiecewiseAffineOn_kuhnInterp m f _, fun x hx => ?_⟩
  set c : (Fin k → ℤ) → Fin k → ℝ := fun b => clampCube fun i => (b i : ℝ) / m with hc
  have hsum := sum_hat_eq_one (m := m) hx
  have heq : kuhnInterp m f x - f x =
      ∑ b ∈ latBox k m, Kuhn.hat (offs m b x) • (f (c b) - f x) := by
    simp only [hc, kuhnInterp, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  have hterm : ∀ b ∈ latBox k m,
      ‖Kuhn.hat (offs m b x) • (f (c b) - f x)‖ ≤ Kuhn.hat (offs m b x) * (ε / 2) := by
    intro b _
    rw [norm_smul, Real.norm_of_nonneg (Kuhn.hat_nonneg _)]
    rcases (Kuhn.hat_nonneg (offs m b x)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (Kuhn.hat_nonneg _)
      have hd : dist (fun i => (b i : ℝ) / m) x < δ := by
        refine lt_of_le_of_lt ?_ hmδ
        rw [dist_pi_le_iff (by positivity)]
        intro i
        have h1 := Kuhn.abs_lt_one_of_hat_pos hpos i
        simp only [offs] at h1
        rw [Real.dist_eq]
        have : (b i : ℝ) / m - x i = -(((m : ℝ) * x i - b i) / m) := by
          field_simp
          ring
        rw [this, abs_neg, abs_div, abs_of_pos hm0]
        exact (div_le_div_iff_of_pos_right hm0).2 h1.le
      have hd' : dist (c b) x < δ := lt_of_le_of_lt (dist_clampCube_le hx) hd
      rw [← dist_eq_norm]
      exact (huc _ (clampCube_mem _) _ hx hd').le
  rw [dist_eq_norm, heq]
  calc ‖∑ b ∈ latBox k m, Kuhn.hat (offs m b x) • (f (c b) - f x)‖
      ≤ ∑ b ∈ latBox k m, ‖Kuhn.hat (offs m b x) • (f (c b) - f x)‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ latBox k m, Kuhn.hat (offs m b x) * (ε / 2) := Finset.sum_le_sum hterm
    _ = ε / 2 := by rw [← Finset.sum_mul, hsum, one_mul]
    _ < ε := by linarith

/-- **LF0, into an open set**: if `f` is continuous on the cube with values in an open set `O`,
there is a PL `g` such that the straight-line homotopy from `f` to `g` stays in `O`. In
particular `g` maps the cube into `O`, and `f ≃ g` in `O`. -/
theorem exists_pl_approx_mapsTo (f : (Fin k → ℝ) → V) (hf : ContinuousOn f (TopComb.Cube k))
    {O : Set V} (hO : IsOpen O) (hfO : MapsTo f (TopComb.Cube k) O) :
    ∃ g : (Fin k → ℝ) → V, TauCeti.IsPiecewiseAffineOn g (TopComb.Cube k) ∧
      ∀ x ∈ TopComb.Cube k, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f x + t • g x ∈ O := by
  have hK : IsCompact (f '' TopComb.Cube k) :=
    (isCompact_closedBall (0 : Fin k → ℝ) 1).image_of_continuousOn hf
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hO (image_subset_iff.2 hfO)
  obtain ⟨g, hg, hgd⟩ := exists_pl_approx f hf hδ
  refine ⟨g, hg, fun x hx t ht => hsub ?_⟩
  rw [mem_thickening_iff]
  refine ⟨f x, mem_image_of_mem f hx, ?_⟩
  rw [dist_eq_norm]
  have : (1 - t) • f x + t • g x - f x = t • (g x - f x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [this, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
  calc t * dist (g x) (f x) ≤ 1 * dist (g x) (f x) :=
        mul_le_mul_of_nonneg_right ht.2 dist_nonneg
    _ < δ := by rw [one_mul]; exact hgd x hx

end TopComb.MW.LinearFrame
