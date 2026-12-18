module

public import TopComb.MW.LinearFrame.Approx
public import TopComb.PLTop.PLVocab

@[expose] public section

/-!
# Kuhn interpolation of flat maps

The Freudenthal–Kuhn interpolation `kuhnInterp m f` (`MW/LinearFrame/Approx.lean`) is the secant
map of the Kuhn triangulation of mesh `1/m`: on each Kuhn simplex it is the affine map with the
values of `f` at the vertices. On the unit cube `I^k = [0,1]^k` it uses only the values of `f` at
lattice points `b/m` in `I^k`, and:
* `kuhnInterp_eq_of_eqOn_affine`: it reproduces affine maps: if `f` agrees with an affine map `A`
  on the `1/m`-neighbourhood of `x` in `I^k`, then `kuhnInterp m f x = A x`;
* `norm_kuhnInterp_sub_le`: if `f` is `η`-flat around `x` at scale `1/m`
  (`‖f y - f x - L (y - x)‖ ≤ η ‖y - x‖`), then `‖kuhnInterp m f x - f x‖ ≤ η / m`;
* `norm_kuhnErr_sub_le`: if `f` is `η`-flat at scale `2/m` around every point of `I^k`, the
  error `kuhnInterp m f - f` is `(4^{k+1} + 2) η`-Lipschitz on `I^k`.

These are the estimates of a secant approximation in the `C¹` sense, stated without derivatives:
a `C¹` map is `η`-flat at small scales, and so is a Lipschitz-small perturbation of it.
-/

noncomputable section

open Set Metric Finset

namespace TopComb

open MW.LinearFrame

variable {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem mem_unitCube_iff_forall {x : Fin k → ℝ} : x ∈ unitCube k ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
  ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem unitCube_subset_cube (k : ℕ) : unitCube k ⊆ Cube k := fun x hx => by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have := mem_unitCube_iff_forall.1 hx i
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The lattice point `b / m`. -/
def latPt (m : ℕ) (b : Fin k → ℤ) : Fin k → ℝ := fun i => (b i : ℝ) / m

/-- The Kuhn sums over `latBox` are sums over the vertices of the Kuhn simplex of `m x`. -/
theorem sum_hat_smul_eq_kuhn {m : ℕ} {x : Fin k → ℝ} (hx : x ∈ Cube k)
    (φ : (Fin k → ℤ) → V) :
    ∃ (a : Fin k → ℤ) (π : Equiv.Perm (Fin k)) (t : Fin k → ℝ),
      (∀ i, t i = (m : ℝ) * x i - a i) ∧
      ∑ b ∈ latBox k m, Kuhn.hat (offs m b x) • φ b =
        ∑ j ∈ Finset.range (k + 1), Kuhn.μ π t j • φ (a + Kuhn.pre π j) := by
  classical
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
  refine ⟨a, π, t, fun i => rfl, ?_⟩
  rw [← Finset.sum_subset (s₁ := (Finset.range (k + 1)).image v) (fun b hb => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      exact hvmem j hj) ?_]
  · rw [Finset.sum_image hvinj]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hv]
    simp only
    rw [hoffs, Kuhn.hat_sub_pre hπ (by simpa [Nat.lt_succ_iff] using hj)]
  · intro b _ hb
    have := Kuhn.hat_sub_eq_zero hπ (b - a) fun j hj h => hb (Finset.mem_image.2
      ⟨j, by simpa [Nat.lt_succ_iff] using hj, by rw [hv]; simp [← h]⟩)
    rw [← hoffs, add_sub_cancel] at this
    rw [this, zero_smul]

/-- **The Kuhn hats reproduce the identity**: `∑_b hat (m x - b) • (b / m) = x` on the cube. -/
theorem sum_hat_smul_latPt {m : ℕ} (hm : m ≠ 0) {x : Fin k → ℝ} (hx : x ∈ Cube k) :
    ∑ b ∈ latBox k m, Kuhn.hat (offs m b x) • latPt m b = x := by
  obtain ⟨a, π, t, ht, h⟩ := sum_hat_smul_eq_kuhn (m := m) hx (latPt m)
  rw [h]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, latPt, Pi.add_apply, Int.cast_add]
  have e : ∀ j, Kuhn.μ π t j * (((a i : ℝ) + (Kuhn.pre π j i : ℝ)) / m) =
      (Kuhn.μ π t j * a i + Kuhn.μ π t j * (Kuhn.pre π j i : ℝ)) / m := fun j => by ring
  simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, Kuhn.sum_μ,
    Kuhn.sum_μ_pre, ht]
  field_simp
  ring

/-- Near `x ∈ I^k`, the lattice points with a positive hat lie in `I^k`, are not moved by the
clamp, and lie within `1/m` of `x`. -/
theorem latPt_of_hat_pos {m : ℕ} (hm : m ≠ 0) {x : Fin k → ℝ} (hx : x ∈ unitCube k)
    {b : Fin k → ℤ} (hb : 0 < Kuhn.hat (offs m b x)) :
    latPt m b ∈ unitCube k ∧ clampCube (latPt m b) = latPt m b ∧ ‖latPt m b - x‖ < 1 / m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have h1 : ∀ i, |(m : ℝ) * x i - b i| < 1 := fun i => Kuhn.abs_lt_one_of_hat_pos hb i
  have hb01 : ∀ i, 0 ≤ (b i : ℝ) / m ∧ (b i : ℝ) / m ≤ 1 := by
    intro i
    have hxi := mem_unitCube_iff_forall.1 hx i
    have h := abs_lt.1 (h1 i)
    have hlo : (-1 : ℤ) < b i := by
      have : ((-1 : ℤ) : ℝ) < b i := by push_cast; nlinarith
      exact_mod_cast this
    have hhi : b i < (m : ℤ) + 1 := by
      have : (b i : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have hlo' : (0 : ℝ) ≤ b i := by exact_mod_cast (show (0 : ℤ) ≤ b i by omega)
    have hhi' : (b i : ℝ) ≤ m := by exact_mod_cast (show b i ≤ (m : ℤ) by omega)
    exact ⟨div_nonneg hlo' hm0.le, (div_le_one hm0).2 hhi'⟩
  refine ⟨mem_unitCube_iff_forall.2 hb01, ?_, ?_⟩
  · funext i
    simp only [clampCube, latPt]
    rw [min_eq_left (hb01 i).2, max_eq_right (by linarith [(hb01 i).1])]
  · rw [pi_norm_lt_iff (by positivity)]
    intro i
    simp only [Pi.sub_apply, latPt, Real.norm_eq_abs]
    have : (b i : ℝ) / m - x i = -(((m : ℝ) * x i - b i) / m) := by field_simp; ring
    rw [this, abs_neg, abs_div, abs_of_pos hm0]
    exact (div_lt_div_iff_of_pos_right hm0).2 (h1 i)

/-- On `I^k`, the Kuhn interpolation is the hat sum of the values at the lattice points. -/
theorem kuhnInterp_eq_sum {m : ℕ} (hm : m ≠ 0) (f : (Fin k → ℝ) → V) {x : Fin k → ℝ}
    (hx : x ∈ unitCube k) :
    kuhnInterp m f x = ∑ b ∈ latBox k m, Kuhn.hat (offs m b x) • f (latPt m b) := by
  unfold kuhnInterp
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases (Kuhn.hat_nonneg (offs m b x)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_smul, zero_smul]
  · rw [← (latPt_of_hat_pos hm hx hpos).2.1]
    rfl

theorem sum_hat_smul_latPt_sub {m : ℕ} (hm : m ≠ 0) {x : Fin k → ℝ} (hx : x ∈ unitCube k) :
    ∑ b ∈ latBox k m, Kuhn.hat (offs m b x) • (latPt m b - x) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sum_hat_smul_latPt hm (unitCube_subset_cube k hx),
    sum_hat_eq_one (m := m) (unitCube_subset_cube k hx), one_smul, sub_self]

/-- The error of the Kuhn interpolation, against any linear map `L`. -/
theorem kuhnInterp_sub_eq {m : ℕ} (hm : m ≠ 0) (f : (Fin k → ℝ) → V)
    (L : (Fin k → ℝ) →L[ℝ] V) {x : Fin k → ℝ} (hx : x ∈ unitCube k) :
    kuhnInterp m f x - f x = ∑ b ∈ latBox k m,
      Kuhn.hat (offs m b x) • (f (latPt m b) - f x - L (latPt m b - x)) := by
  have h1 : ∑ b ∈ latBox k m,
      Kuhn.hat (offs m b x) • (f (latPt m b) - f x - L (latPt m b - x)) =
      ∑ b ∈ latBox k m, Kuhn.hat (offs m b x) • f (latPt m b) -
        (∑ b ∈ latBox k m, Kuhn.hat (offs m b x)) • f x -
        L (∑ b ∈ latBox k m, Kuhn.hat (offs m b x) • (latPt m b - x)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, map_sub, map_sum, map_smul]
  rw [h1, sum_hat_smul_latPt_sub hm hx, map_zero, sub_zero,
    sum_hat_eq_one (m := m) (unitCube_subset_cube k hx), one_smul, kuhnInterp_eq_sum hm f hx]

/-- **The Kuhn interpolation reproduces affine maps.** -/
theorem kuhnInterp_eq_of_eqOn_affine {m : ℕ} (hm : m ≠ 0) {f : (Fin k → ℝ) → V}
    (A : (Fin k → ℝ) →ᵃ[ℝ] V) {x : Fin k → ℝ} (hx : x ∈ unitCube k)
    (hfA : ∀ y ∈ unitCube k, ‖y - x‖ < 1 / m → f y = A y) : kuhnInterp m f x = A x := by
  have h := kuhnInterp_sub_eq hm f A.linear.toContinuousLinearMap hx
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hxx : ‖x - x‖ < 1 / m := by rw [sub_self, norm_zero]; positivity
  have h0 : ∀ b ∈ latBox k m, Kuhn.hat (offs m b x) •
      (f (latPt m b) - f x - A.linear.toContinuousLinearMap (latPt m b - x)) = 0 := by
    intro b _
    rcases (Kuhn.hat_nonneg (offs m b x)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_smul]
    · obtain ⟨hy, -, hd⟩ := latPt_of_hat_pos hm hx hpos
      rw [hfA _ hy hd, hfA x hx hxx]
      simp only [LinearMap.coe_toContinuousLinearMap']
      rw [← vsub_eq_sub (latPt m b) x, AffineMap.linear_apply_vsub, vsub_eq_sub, sub_self,
        smul_zero]
  rw [Finset.sum_eq_zero h0, sub_eq_zero] at h
  rw [h, hfA x hx hxx]

/-- **Pointwise error of the Kuhn interpolation** of a map that is `η`-flat around `x`. -/
theorem norm_kuhnInterp_sub_le {m : ℕ} (hm : m ≠ 0) {f : (Fin k → ℝ) → V}
    (L : (Fin k → ℝ) →L[ℝ] V) {η : ℝ} (hη : 0 ≤ η) {x : Fin k → ℝ} (hx : x ∈ unitCube k)
    (hflat : ∀ y ∈ unitCube k, ‖y - x‖ < 1 / m → ‖f y - f x - L (y - x)‖ ≤ η * ‖y - x‖) :
    ‖kuhnInterp m f x - f x‖ ≤ η / m := by
  rw [kuhnInterp_sub_eq hm f L hx]
  calc _ ≤ ∑ b ∈ latBox k m,
        ‖Kuhn.hat (offs m b x) • (f (latPt m b) - f x - L (latPt m b - x))‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ latBox k m, Kuhn.hat (offs m b x) * (η / m) := Finset.sum_le_sum fun b _ => ?_
    _ = η / m := by
      rw [← Finset.sum_mul, sum_hat_eq_one (m := m) (unitCube_subset_cube k hx), one_mul]
  rw [norm_smul, Real.norm_of_nonneg (Kuhn.hat_nonneg _)]
  rcases (Kuhn.hat_nonneg (offs m b x)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · obtain ⟨hy, -, hd⟩ := latPt_of_hat_pos hm hx hpos
    refine mul_le_mul_of_nonneg_left ((hflat _ hy hd).trans ?_) (Kuhn.hat_nonneg _)
    calc η * ‖latPt m b - x‖ ≤ η * (1 / m) := mul_le_mul_of_nonneg_left hd.le hη
      _ = η / m := by ring

/-- The hat function is `2`-Lipschitz for the sup norm. -/
theorem abs_hat_sub_le (w w' : Fin k → ℝ) : |Kuhn.hat w - Kuhn.hat w'| ≤ 2 * ‖w - w'‖ := by
  have hext : ∀ (w w' : Fin k → ℝ) o, |Kuhn.ext0 w o - Kuhn.ext0 w' o| ≤ ‖w - w'‖ := by
    intro w w' o
    cases o with
    | none => simp
    | some i => simpa [Real.norm_eq_abs] using norm_le_pi_norm (w - w') i
  have hsp : ∀ w w' : Fin k → ℝ, Kuhn.spread w ≤ Kuhn.spread w' + 2 * ‖w - w'‖ := by
    intro w w'
    refine Kuhn.spread_le fun o o' => ?_
    have h1 := Kuhn.le_spread w' o o'
    have h2 := (abs_le.1 (hext w w' o)).2
    have h3 := (abs_le.1 (hext w w' o')).1
    linarith
  have h1 := hsp w w'
  have h2 := hsp w' w
  rw [norm_sub_rev] at h2
  unfold Kuhn.hat
  rw [max_comm 0 (1 - Kuhn.spread w), max_comm 0 (1 - Kuhn.spread w')]
  refine (abs_max_sub_max_le_abs (1 - Kuhn.spread w) (1 - Kuhn.spread w') 0).trans ?_
  rw [abs_le]
  constructor <;> linarith

theorem norm_offs_sub_le (m : ℕ) (b : Fin k → ℤ) (x y : Fin k → ℝ) :
    ‖offs m b x - offs m b y‖ ≤ m * ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (r := (m : ℝ) * ‖x - y‖) (by positivity)).2 fun i => ?_
  simp only [Pi.sub_apply, offs, Real.norm_eq_abs]
  have : (m : ℝ) * x i - b i - ((m : ℝ) * y i - b i) = m * (x i - y i) := by ring
  rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i

/-- At most `4^k` lattice points lie within sup-distance `2` of `m x`. -/
theorem card_filter_near_le (m : ℕ) (x : Fin k → ℝ) :
    ((latBox k m).filter fun b : Fin k → ℤ => ∀ i, |(m : ℝ) * x i - b i| < 2).card ≤ 4 ^ k := by
  classical
  calc _ ≤ (Fintype.piFinset fun i =>
        Finset.Icc (⌊(m : ℝ) * x i⌋ - 1) (⌊(m : ℝ) * x i⌋ + 2)).card := by
        refine Finset.card_le_card fun b hb => ?_
        rw [Finset.mem_filter] at hb
        rw [Fintype.mem_piFinset]
        intro i
        have h := abs_lt.1 (hb.2 i)
        rw [Finset.mem_Icc]
        constructor
        · have : ((⌊(m : ℝ) * x i⌋ - 2 : ℤ) : ℝ) < b i := by
            push_cast
            linarith [Int.floor_le ((m : ℝ) * x i)]
          have := Int.cast_lt.1 this
          omega
        · have : (b i : ℝ) < ((⌊(m : ℝ) * x i⌋ + 3 : ℤ) : ℝ) := by
            push_cast
            linarith [Int.lt_floor_add_one ((m : ℝ) * x i)]
          have := Int.cast_lt.1 this
          omega
    _ = 4 ^ k := by
        have e : ∀ z : ℤ, (z + 2 + 1 - (z - 1)).toNat = 4 := fun z => by omega
        simp only [Fintype.card_piFinset, Int.card_Icc, e, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

/-- **The error of the Kuhn interpolation is Lipschitz-small.** If `f` is `η`-flat at scale
`2/m` around every point of `I^k`, then `kuhnInterp m f - f` is `(4^{k+1} + 2) η`-Lipschitz on
`I^k`. -/
theorem norm_kuhnErr_sub_le {m : ℕ} (hm : m ≠ 0) {f : (Fin k → ℝ) → V}
    (L : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] V) {η : ℝ} (hη : 0 ≤ η)
    (hflat : ∀ x₀ ∈ unitCube k, ∀ x ∈ unitCube k, ∀ y ∈ unitCube k, ‖x - x₀‖ ≤ 2 / m →
      ‖y - x₀‖ ≤ 2 / m → ‖f x - f y - L x₀ (x - y)‖ ≤ η * ‖x - y‖)
    {x y : Fin k → ℝ} (hx : x ∈ unitCube k) (hy : y ∈ unitCube k) :
    ‖(kuhnInterp m f x - f x) - (kuhnInterp m f y - f y)‖ ≤ (4 ^ (k + 1) + 2) * η * ‖x - y‖ := by
  classical
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have h12 : (1 : ℝ) / m ≤ 2 / m := div_le_div_of_nonneg_right (by norm_num) hm0.le
  have hflat1 : ∀ z ∈ unitCube k, ∀ w ∈ unitCube k, ‖w - z‖ < 1 / m →
      ‖f w - f z - L z (w - z)‖ ≤ η * ‖w - z‖ := fun z hz w hw hwz =>
    hflat z hz w hw z hz (hwz.le.trans h12) (by rw [sub_self, norm_zero]; positivity)
  have h4 : (0 : ℝ) ≤ 4 ^ (k + 1) := by positivity
  rcases le_or_gt (1 / (m : ℝ)) ‖x - y‖ with hfar | hnear
  · have h1 := norm_kuhnInterp_sub_le hm (L x) hη hx (hflat1 x hx)
    have h2 := norm_kuhnInterp_sub_le hm (L y) hη hy (hflat1 y hy)
    calc _ ≤ ‖kuhnInterp m f x - f x‖ + ‖kuhnInterp m f y - f y‖ := norm_sub_le _ _
      _ ≤ η / m + η / m := add_le_add h1 h2
      _ = 2 * η * (1 / m) := by ring
      _ ≤ 2 * η * ‖x - y‖ := by gcongr
      _ ≤ (4 ^ (k + 1) + 2) * η * ‖x - y‖ := by gcongr; linarith
  -- the near case: subtract the linear part at `x`
  set hx' := fun b => Kuhn.hat (offs m b x) with hhx
  set hy' := fun b => Kuhn.hat (offs m b y) with hhy
  set G : (Fin k → ℤ) → V := fun b => f (latPt m b) - f x - L x (latPt m b - x) with hG
  set H : V := f x - f y - L x (x - y) with hH
  have hX := kuhnInterp_sub_eq hm f (L x) hx
  have hY := kuhnInterp_sub_eq hm f (L x) hy
  have hYG : ∀ b, f (latPt m b) - f y - L x (latPt m b - y) = G b + H := fun b => by
    simp only [hG, hH, map_sub]
    abel
  simp only [hYG] at hY
  have hD : (kuhnInterp m f x - f x) - (kuhnInterp m f y - f y) =
      ∑ b ∈ latBox k m, (hx' b - hy' b) • G b - H := by
    rw [hX, hY]
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, sub_smul,
      Finset.sum_sub_distrib, sum_hat_eq_one (m := m) (unitCube_subset_cube k hy), one_smul, hhx,
      hhy, hG]
    abel
  have hHle : ‖H‖ ≤ η * ‖x - y‖ := by
    have := hflat x hx x hx y hy (by rw [sub_self, norm_zero]; positivity)
      (by rw [← norm_neg, neg_sub]; exact hnear.le.trans h12)
    simpa [hH] using this
  -- the lattice points near `m x`
  set N := (latBox k m).filter fun b : Fin k → ℤ => ∀ i, |(m : ℝ) * x i - b i| < 2 with hN
  have hxy_i : ∀ i, |(m : ℝ) * x i - m * y i| < 1 := by
    intro i
    have : |x i - y i| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
    rw [← mul_sub, abs_mul, abs_of_pos hm0]
    calc (m : ℝ) * |x i - y i| ≤ m * ‖x - y‖ := mul_le_mul_of_nonneg_left this hm0.le
      _ < m * (1 / m) := mul_lt_mul_of_pos_left hnear hm0
      _ = 1 := by field_simp
  have hout : ∀ b ∈ latBox k m, b ∉ N → (hx' b - hy' b) • G b = 0 := by
    intro b hb hbN
    have hxb : hx' b = 0 := by
      by_contra hne
      have hpos : 0 < hx' b := lt_of_le_of_ne (Kuhn.hat_nonneg _) (Ne.symm hne)
      exact hbN (Finset.mem_filter.2 ⟨hb, fun i =>
        (Kuhn.abs_lt_one_of_hat_pos hpos i).trans (by norm_num)⟩)
    have hyb : hy' b = 0 := by
      by_contra hne
      have hpos : 0 < hy' b := lt_of_le_of_ne (Kuhn.hat_nonneg _) (Ne.symm hne)
      refine hbN (Finset.mem_filter.2 ⟨hb, fun i => ?_⟩)
      have h1 := Kuhn.abs_lt_one_of_hat_pos hpos i
      have h2 := hxy_i i
      calc |(m : ℝ) * x i - b i| = |((m : ℝ) * x i - m * y i) + (m * y i - b i)| := by ring_nf
        _ ≤ |(m : ℝ) * x i - m * y i| + |(m : ℝ) * y i - b i| := abs_add_le _ _
        _ < 2 := by simp only [offs] at h1; linarith
    rw [hxb, hyb, sub_self, zero_smul]
  have hsum : ∑ b ∈ latBox k m, (hx' b - hy' b) • G b = ∑ b ∈ N, (hx' b - hy' b) • G b :=
    (Finset.sum_subset (Finset.filter_subset _ _) hout).symm
  have hterm : ∀ b ∈ N, ‖(hx' b - hy' b) • G b‖ ≤ 4 * η * ‖x - y‖ := by
    intro b _
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hpos : 0 < hx' b ∨ 0 < hy' b
    · -- `b / m` is a point of `I^k` within `2/m` of `x`
      have hmem : latPt m b ∈ unitCube k ∧ ‖latPt m b - x‖ ≤ 2 / m := by
        rcases hpos with hpos | hpos
        · obtain ⟨h1, -, h2⟩ := latPt_of_hat_pos hm hx hpos
          exact ⟨h1, h2.le.trans h12⟩
        · obtain ⟨h1, -, h2⟩ := latPt_of_hat_pos hm hy hpos
          refine ⟨h1, ?_⟩
          calc ‖latPt m b - x‖ = ‖(latPt m b - y) + (y - x)‖ := by abel_nf
            _ ≤ ‖latPt m b - y‖ + ‖y - x‖ := norm_add_le _ _
            _ ≤ 1 / m + 1 / m := by
              rw [norm_sub_rev y x]
              exact add_le_add h2.le hnear.le
            _ = 2 / m := by ring
      have hGb : ‖G b‖ ≤ η * (2 / m) := by
        have := hflat x hx (latPt m b) hmem.1 x hx hmem.2
          (by rw [sub_self, norm_zero]; positivity)
        exact this.trans (mul_le_mul_of_nonneg_left hmem.2 hη)
      have hhat : |hx' b - hy' b| ≤ 2 * (m * ‖x - y‖) :=
        (abs_hat_sub_le _ _).trans (mul_le_mul_of_nonneg_left (norm_offs_sub_le m b x y)
          (by norm_num))
      calc |hx' b - hy' b| * ‖G b‖ ≤ (2 * (m * ‖x - y‖)) * (η * (2 / m)) :=
            mul_le_mul hhat hGb (norm_nonneg _) (by positivity)
        _ = 4 * η * ‖x - y‖ := by field_simp; ring
    · rw [not_or, not_lt, not_lt] at hpos
      have h1 : hx' b = 0 := le_antisymm hpos.1 (Kuhn.hat_nonneg _)
      have h2 : hy' b = 0 := le_antisymm hpos.2 (Kuhn.hat_nonneg _)
      rw [h1, h2, sub_self, abs_zero, zero_mul]
      positivity
  have hcard : (N.card : ℝ) ≤ 4 ^ k := by exact_mod_cast card_filter_near_le m x
  rw [hD]
  calc ‖∑ b ∈ latBox k m, (hx' b - hy' b) • G b - H‖
      ≤ ‖∑ b ∈ latBox k m, (hx' b - hy' b) • G b‖ + ‖H‖ := norm_sub_le _ _
    _ ≤ ∑ b ∈ N, ‖(hx' b - hy' b) • G b‖ + η * ‖x - y‖ := by
      rw [hsum]
      exact add_le_add (norm_sum_le _ _) hHle
    _ ≤ ∑ b ∈ N, 4 * η * ‖x - y‖ + η * ‖x - y‖ := by gcongr with b hb; exact hterm b hb
    _ = N.card * (4 * η * ‖x - y‖) + η * ‖x - y‖ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 ^ k * (4 * η * ‖x - y‖) + η * ‖x - y‖ := by gcongr
    _ ≤ (4 ^ (k + 1) + 2) * η * ‖x - y‖ := by
      have : (0 : ℝ) ≤ η * ‖x - y‖ := by positivity
      rw [pow_succ]
      nlinarith

end TopComb
