module

public import TopComb.MW.PLB.Finger.Setup
public import TopComb.MW.PLB.Finger.Axes

@[expose] public section

/-!
# Existence of a finger configuration

`TopComb.MW.L4.Finger.exists_setup`: for a proper PL `r`-fold-free family (`r = q + 1 ≥ 2`) with
`nᵢ + 2 ≤ d` and a linear model `L`, the data of `TopComb.MW.L4.Finger.Setup` exist, with the fixed
sheets modelled on `L`. The choices, in order:
1. base points `xᵢ` in affine cells of `Fᵢ` (`exists_affine_ball`), `pᵢ = Fᵢ xᵢ`;
2. axes and model coordinates (`exists_axes`);
3. `z₀` off the images `Aⱼ` and off the hyperplanes `{z_{axᵢ} = (pᵢ)_{axᵢ}}` (dimension `≤ d − 1`);
4. `R`: `closedBall z₀ (4R)` inside the open cube and off the images, `2R ≤ |(pᵢ − z₀)_{axᵢ}|`;
5. corners `cᵢ` near `z₀ + 2R σᵢ e_{axᵢ}`, generic for `d ≥ 3` (`exists_corners`);
6. the margins `η` (the paths in the open cube) and `μ` (the Lebesgue number of the cover of the
   far region by the complements of `Aⱼ ∪ Γⱼ`); then `ρ`, then `w`.
-/

noncomputable section

namespace TopComb.MW.L4.Finger

open Set Metric Function Module
open TopComb (DimLE DimLE.biUnion DimLE.union DimLE.mono)

/-! ### Paths -/

theorem mem_path2_cases {d : ℕ} {p c m u : Fin d → ℝ} (hu : u ∈ path2 p c m) :
    u = p ∨ u = m ∨ (∃ t ∈ Ioc (0 : ℝ) 1, u = AffineMap.lineMap p c t) ∨
      ∃ t ∈ Ico (0 : ℝ) 1, u = AffineMap.lineMap c m t := by
  rcases hu with hu | hu
  · rw [segment_eq_image_lineMap] at hu
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hu
    rcases eq_or_lt_of_le ht0 with h | h
    · left; rw [← h, AffineMap.lineMap_apply_zero]
    · exact Or.inr (Or.inr (Or.inl ⟨t, ⟨h, ht1⟩, rfl⟩))
  · rw [segment_eq_image_lineMap] at hu
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hu
    rcases eq_or_lt_of_le ht1 with h | h
    · right; left; rw [h, AffineMap.lineMap_apply_one]
    · exact Or.inr (Or.inr (Or.inr ⟨t, ⟨ht0, h⟩, rfl⟩))

theorem lineMap_coord {d : ℕ} (x y : Fin d → ℝ) (t : ℝ) (a : Fin d) :
    AffineMap.lineMap x y t a = (1 - t) * x a + t * y a := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **The path stays `R`-far from `z₀` in the axis coordinate**, except at its end `m`. -/
theorem path2_coord {d : ℕ} {p c m z₀ : Fin d → ℝ} {a : Fin d} {σ R : ℝ} (hσ : |σ| = 1)
    (hR : 0 < R) (hp : 2 * R ≤ σ * (p a - z₀ a)) (hc : 3 / 2 * R ≤ σ * (c a - z₀ a))
    (hm : σ * (m a - z₀ a) = R) {u : Fin d → ℝ} (hu : u ∈ path2 p c m) :
    u = m ∨ R < |u a - z₀ a| := by
  have habs : ∀ x : ℝ, σ * x ≤ |x| := fun x => by
    calc σ * x ≤ |σ * x| := le_abs_self _
      _ = |x| := by rw [abs_mul, hσ, one_mul]
  rcases hu with hu | hu
  · rw [segment_eq_image_lineMap] at hu
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hu
    right
    refine lt_of_lt_of_le ?_ (habs _)
    rw [lineMap_coord]
    nlinarith
  · rw [segment_eq_image_lineMap] at hu
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hu
    rcases eq_or_lt_of_le ht1 with h | h
    · left; rw [h, AffineMap.lineMap_apply_one]
    · right
      refine lt_of_lt_of_le ?_ (habs _)
      rw [lineMap_coord]
      nlinarith

theorem isCompact_path2 {d : ℕ} (p c m : Fin d → ℝ) : IsCompact (path2 p c m) := by
  refine IsCompact.union ?_ ?_ <;> rw [segment_eq_image_lineMap] <;>
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)

theorem path2_subset {d : ℕ} {p c m : Fin d → ℝ} {U : Set (Fin d → ℝ)} (hU : Convex ℝ U)
    (hp : p ∈ U) (hc : c ∈ U) (hm : m ∈ U) : path2 p c m ⊆ U :=
  union_subset (hU.segment_subset hp hc) (hU.segment_subset hc hm)

/-- `r`-fold freeness of the images: no point lies on all of them. -/
theorem exists_not_mem_image {q d : ℕ} {n : Fin (q + 1) → ℕ} {F : CubeFamily (q + 1) d n}
    (hRF : RFoldFree F) (z : Fin d → ℝ) : ∃ j, z ∉ F j '' closedBall 0 1 := by
  by_contra h
  push Not at h
  choose y hy hyz using h
  obtain ⟨i, j, hij⟩ := hRF y (mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simpa using hy i))
  exact hij ((hyz i).trans (hyz j).symm)

/-! ### The existence of a configuration -/

variable {q d : ℕ} {n : Fin (q + 1) → ℕ}

/-- **A finger configuration exists.** -/
theorem exists_setup (F : CubeFamily (q + 1) d n) (hP : IsProperFamily F)
    (hPL : ∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i))) (hRF : RFoldFree F)
    (hn : ∀ i, n i + 2 ≤ d) (L : L4.LinModel q d (fun i : Fin q => n i.succ)) (hq : 1 ≤ q) :
    ∃ S : Setup q d n, S.F = F ∧ (∀ (l : Fin q) k, S.e l.succ k = L.coord l k) ∧
      (∀ l : Fin q, S.o l.succ = 0) ∧ L.blk (S.ax 0) ≠ none := by
  classical
  have hd2 : 2 ≤ d := by have := hn 0; omega
  -- 1. base points
  choose x ε B hε hxball haff using fun i => exists_affine_ball (hPL i)
  -- 2. axes
  obtain ⟨ax, e, hax, he, he_ax, he1, hax01, hes, hblk⟩ := exists_axes L hn hq
  -- the images
  set A : Fin (q + 1) → Set (Fin d → ℝ) := fun j => F j '' closedBall 0 1 with hAdef
  have hAc : ∀ j, IsCompact (A j) := fun j =>
    (isCompact_closedBall 0 1).image_of_continuousOn (hP j).1
  have hAdim : ∀ j, DimLE (A j) (d - 2 : ℕ) := fun j =>
    (dimLE_image (hPL j)).mono subset_rfl (by have := hn j; omega)
  set p : Fin (q + 1) → Fin d → ℝ := fun i => F i (x i) with hpdef
  have hpA : ∀ i, p i ∈ A i := fun i => ⟨x i, ball_subset_closedBall (hxball i
    (mem_closedBall_self (hε i).le)), rfl⟩
  have hpB : ∀ i, p i ∈ ball (0 : Fin d → ℝ) 1 := fun i => by
    have hx : x i ∈ ball (0 : Fin (n i) → ℝ) 1 := hxball i (mem_closedBall_self (hε i).le)
    have h1 := (hP i).2.1 (ball_subset_closedBall hx)
    have h2 : p i ∉ sphere (0 : Fin d → ℝ) 1 := fun h => by
      have := ((hP i).2.2 _ (ball_subset_closedBall hx)).1 h
      rw [mem_sphere_zero_iff_norm] at this
      rw [mem_ball_zero_iff] at hx
      linarith
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_sphere_zero_iff_norm] at h2
    exact lt_of_le_of_ne h1 h2
  -- 3. the centre `z₀`
  have hbad : DimLE ((⋃ j ∈ (univ : Set (Fin (q + 1))), A j) ∪
      ⋃ i ∈ (univ : Set (Fin (q + 1))), {z : Fin d → ℝ | z (ax i) = p i (ax i)}) (d - 1 : ℕ) :=
    (DimLE.biUnion finite_univ fun j _ => (hAdim j).mono subset_rfl (by omega)).union
      (DimLE.biUnion finite_univ fun i _ => dimLE_hyperplane _ _)
  obtain ⟨z₀, hz₀B, hz₀S⟩ := exists_mem_ball_not_mem hbad (by omega) 0 one_pos
  simp only [mem_union, mem_iUnion, mem_univ, mem_ofPred_eq, not_or, not_exists]
    at hz₀S
  obtain ⟨hz₀A, hz₀H⟩ := hz₀S
  -- 4. the scale `R`
  have hU : IsOpen (ball (0 : Fin d → ℝ) 1 ∩ (⋃ j, A j)ᶜ) :=
    isOpen_ball.inter (isClosed_iUnion_of_finite fun j => (hAc j).isClosed).isOpen_compl
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z₀ ⟨hz₀B, by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun j => hz₀A j trivial⟩
  set P : Fin (q + 1) → ℝ := fun i => |p i (ax i) - z₀ (ax i)| with hPdef
  have hP0 : ∀ i, 0 < P i := fun i => abs_pos.2 (sub_ne_zero.2 (Ne.symm (hz₀H i trivial)))
  set Pmin := Finset.univ.inf' Finset.univ_nonempty P with hPmin
  have hPmin0 : 0 < Pmin := (Finset.lt_inf'_iff _).2 fun i _ => hP0 i
  have hPle : ∀ i, Pmin ≤ P i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  set R := min (r / 8) (Pmin / 2) with hRdef
  have hR : 0 < R := lt_min (by linarith) (by linarith)
  have hRr : R ≤ r / 8 := min_le_left _ _
  have hRP : R ≤ Pmin / 2 := min_le_right _ _
  have hball4' : closedBall z₀ (4 * R) ⊆ ball 0 1 ∩ (⋃ j, A j)ᶜ :=
    (closedBall_subset_ball (by linarith)).trans hrU
  have hball4 : closedBall z₀ (4 * R) ⊆ ball 0 1 := fun z hz => (hball4' hz).1
  have hFfar : ∀ j, ∀ y ∈ closedBall (0 : Fin (n j) → ℝ) 1, F j y ∉ closedBall z₀ (4 * R) :=
    fun j y hy hFy => (hball4' hFy).2 (mem_iUnion.2 ⟨j, y, hy, rfl⟩)
  have hAR : ∀ j, ∀ z ∈ A j, z ∉ closedBall z₀ (4 * R) := fun j z ⟨y, hy, hyz⟩ =>
    hyz ▸ hFfar j y hy
  -- signs
  set σ : Fin (q + 1) → ℝ := fun i => if z₀ (ax i) < p i (ax i) then 1 else -1 with hσdef
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    simp only [hσdef]; split_ifs <;> simp
  have habsσ : ∀ i, |σ i| = 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  have hσP : ∀ i, σ i * (p i (ax i) - z₀ (ax i)) = P i := fun i => by
    simp only [hσdef, hPdef]
    split_ifs with h
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [abs_of_nonpos (by push Not at h; linarith)]; ring
  -- the ends `m` and the corner regions
  set m : Fin (q + 1) → Fin d → ℝ := fun i => z₀ + (R * σ i) • ev (ax i) with hmdef
  set cc : Fin (q + 1) → Fin d → ℝ := fun i => z₀ + (2 * R * σ i) • ev (ax i) with hccdef
  set O : Fin (q + 1) → Set (Fin d → ℝ) := fun i => ball (cc i) (R / 2) with hOdef
  have hmz : ∀ i, ‖m i - z₀‖ = R := fun i => by
    simp only [hmdef, add_sub_cancel_left, norm_smul, norm_ev, Real.norm_eq_abs, abs_mul,
      habsσ, abs_of_pos hR, mul_one]
  have hm_coord : ∀ i, σ i * (m i (ax i) - z₀ (ax i)) = R := fun i => by
    simp only [hmdef, Pi.add_apply, Pi.smul_apply, ev, Pi.single_eq_same, smul_eq_mul, mul_one,
      add_sub_cancel_left]
    rcases hσ i with h | h <;> rw [h] <;> ring
  have hc_coord : ∀ i, ∀ c ∈ O i, 3 / 2 * R ≤ σ i * (c (ax i) - z₀ (ax i)) := fun i c hc => by
    have h1 := norm_le_pi_norm (c - cc i) (ax i)
    rw [mem_ball, dist_eq_norm] at hc
    have h2 : |c (ax i) - cc i (ax i)| < R / 2 := by
      rw [← Real.norm_eq_abs]; exact lt_of_le_of_lt h1 hc
    have h3 : cc i (ax i) - z₀ (ax i) = 2 * R * σ i := by
      simp [hccdef, ev]
    have h4 : σ i * (c (ax i) - z₀ (ax i)) = σ i * (c (ax i) - cc i (ax i)) + 2 * R := by
      have hs : σ i * σ i = 1 := by rcases hσ i with h | h <;> rw [h] <;> norm_num
      rw [show c (ax i) - z₀ (ax i) = (c (ax i) - cc i (ax i)) + (cc i (ax i) - z₀ (ax i)) by
        ring, h3, mul_add]
      nlinarith
    have h5 : -(R / 2) ≤ σ i * (c (ax i) - cc i (ax i)) := by
      have := abs_le.1 (le_of_lt (lt_of_le_of_lt (le_of_eq (by
        rw [abs_mul, habsσ i, one_mul])) h2) : |σ i * (c (ax i) - cc i (ax i))| ≤ R / 2)
      linarith [this.1]
    linarith
  have hO_sub : ∀ i, O i ⊆ closedBall z₀ (4 * R) := fun i c hc => by
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖cc i - z₀‖ = 2 * R := by
      simp only [hccdef, add_sub_cancel_left, norm_smul, norm_ev, Real.norm_eq_abs, abs_mul,
        habsσ, abs_of_pos hR, mul_one]
      ring_nf
    rw [mem_ball, dist_eq_norm] at hc
    have := norm_sub_le_norm_sub_add_norm_sub c (cc i) z₀
    linarith
  -- 5. the corners
  set j₀ : Fin (q + 1) → Fin (q + 1) := fun i => if i = 0 then 1 else 0 with hj₀def
  have hj₀ : ∀ i, j₀ i ≠ i := fun i => by
    simp only [hj₀def]
    split_ifs with h
    · rw [h]; exact fun h' => absurd (congrArg Fin.val h') (by
        rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)]; omega)
    · exact Ne.symm h
  set Sav : Fin (q + 1) → Set (Fin d → ℝ) := fun i => A (j₀ i) ∪ range p with hSavdef
  have hc_ex : ∃ c : Fin (q + 1) → Fin d → ℝ, (∀ i, c i ∈ O i) ∧ (3 ≤ d → ∀ i,
      (∀ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap (p i) (c i) t ∉
        Sav i ∪ ⋃ i' ∈ {i' : Fin (q + 1) | i' < i}, path2 (p i') (c i') (m i')) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap (c i) (m i) t ∉
        Sav i ∪ ⋃ i' ∈ {i' : Fin (q + 1) | i' < i}, path2 (p i') (c i') (m i')) := by
    by_cases hd3 : 3 ≤ d
    · have hrange : DimLE (range p) (d - 2 : ℕ) :=
        (DimLE.biUnion finite_univ fun i _ => dimLE_singleton (p i)).mono
          (by rintro z ⟨i, rfl⟩; exact mem_biUnion (mem_univ i) rfl) (by omega)
      have hSav : ∀ i, DimLE (Sav i) (d - 2 : ℕ) := fun i => (hAdim (j₀ i)).union hrange
      obtain ⟨c, hc⟩ := exists_corners hd3 p m O (fun _ => isOpen_ball)
        (fun i => nonempty_ball.2 (by linarith)) Sav hSav
      exact ⟨c, fun i => (hc i).1, fun _ i => (hc i).2⟩
    · exact ⟨cc, fun i => mem_ball_self (by linarith), fun h => absurd h hd3⟩
  obtain ⟨c, hcO, hcgen⟩ := hc_ex
  -- the paths
  have hpath : ∀ i, ∀ u ∈ path2 (p i) (c i) (m i), u = m i ∨ R < |u (ax i) - z₀ (ax i)| :=
    fun i u hu => path2_coord (habsσ i) hR (by rw [hσP]; linarith [hPle i])
      (hc_coord i (c i) (hcO i)) (hm_coord i) hu
  set Rad : Fin (q + 1) → Set (Fin d → ℝ) := fun i =>
    segment ℝ (z₀ + (R / 4 * σ i) • ev (ax i)) (m i) with hRaddef
  set Γ : Fin (q + 1) → Set (Fin d → ℝ) := fun i =>
    if 3 ≤ d then path2 (p i) (c i) (m i) ∪ Rad i else ∅ with hΓdef
  -- points of the radial segments
  have hRad : ∀ i, ∀ u ∈ Rad i, ∃ s, R / 4 ≤ s ∧ s ≤ R ∧ u = z₀ + (s * σ i) • ev (ax i) := by
    intro i u hu
    change u ∈ segment ℝ _ _ at hu
    rw [segment_eq_image_lineMap] at hu
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hu
    refine ⟨(1 - t) * (R / 4) + t * R, by nlinarith, by nlinarith, ?_⟩
    rw [AffineMap.lineMap_apply_module, hmdef]
    simp only [smul_add, smul_smul]
    module
  have hRad_ball : ∀ i, Rad i ⊆ closedBall z₀ R := fun i u hu => by
    obtain ⟨s, hs1, hs2, rfl⟩ := hRad i u hu
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have : ‖(s * σ i) • ev (ax i)‖ = s := by
      rw [norm_smul, norm_ev, mul_one, Real.norm_eq_abs, abs_mul, habsσ, mul_one,
        abs_of_pos (by linarith)]
    rw [this]
    exact hs2
  have hm_Rad : ∀ i, m i ∈ Rad i := fun i => right_mem_segment ℝ _ _
  have hAR' : ∀ j, ∀ z ∈ A j, z ∉ closedBall z₀ R := fun j z hz hz' =>
    hAR j z hz (closedBall_subset_closedBall (by linarith) hz')
  -- a point of a radial segment is on no other path
  have hRad_other : 3 ≤ d → ∀ i j, i ≠ j → ∀ u ∈ Rad i, u ∉ Γ j := by
    intro hd3 i j hij u hu hu'
    obtain ⟨s, hs1, hs2, rfl⟩ := hRad i u hu
    have hcoord : ((z₀ + (s * σ i) • ev (ax i)) - z₀) (ax j) = 0 := by
      simp [ev, (hax.ne hij).symm]
    simp only [hΓdef, ite_eq_left hd3] at hu'
    rcases hu' with hu' | hu'
    · rcases hpath j _ hu' with h | h
      · have := congrArg (fun v => (v - z₀) (ax i)) h
        simp only [hmdef, add_sub_cancel_left, Pi.smul_apply, ev, Pi.single_apply,
          hax.ne hij, ite_false, ite_true, smul_eq_mul, mul_one, mul_zero] at this
        rcases hσ i with h' | h' <;> rw [h'] at this <;> linarith
      · rw [Pi.sub_apply] at hcoord
        rw [hcoord, abs_zero] at h
        linarith
    · obtain ⟨s', -, -, h⟩ := hRad j _ hu'
      have := congrArg (fun v => (v - z₀) (ax i)) h
      simp only [add_sub_cancel_left, Pi.smul_apply, ev, Pi.single_apply, hax.ne hij,
        ite_false, ite_true, smul_eq_mul, mul_one, mul_zero] at this
      rcases hσ i with h' | h' <;> rw [h'] at this <;> linarith
  -- 6a. the combinatorial core: no point lies on all `Aⱼ ∪ Γⱼ`
  have hGcomb : ∀ z, ∃ j, z ∉ A j ∪ Γ j := by
    intro z
    by_contra hcon
    push Not at hcon
    obtain ⟨i₁, hi₁⟩ := exists_not_mem_image hRF z
    have hz₁ := hcon i₁
    have hd3 : 3 ≤ d := by
      by_contra hd3
      simp only [hΓdef, ite_eq_right hd3, union_empty] at hz₁
      exact hi₁ hz₁
    simp only [hΓdef, ite_eq_left hd3] at hcon
    -- the radial case
    have hrad_case : ∀ i, z ∈ Rad i → False := fun i hz => by
      have hzA : ∀ j, z ∉ A j := fun j hj => hAR' j z hj (hRad_ball i hz)
      have hne := hj₀ i
      rcases hcon (j₀ i) with h | h
      · exact hzA _ h
      · exact hRad_other hd3 i (j₀ i) hne.symm z hz (by simp only [hΓdef, ite_eq_left hd3]; exact h)
    rcases (hcon i₁).resolve_left hi₁ with hP2 | hR1
    swap
    · exact hrad_case i₁ hR1
    rcases mem_path2_cases hP2 with h | h | ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · -- `z = p i₁`
      obtain ⟨j, hj⟩ := exists_not_mem_image hRF (p i₁)
      rw [← h] at hj
      rcases (hcon j).resolve_left hj with hP2' | hR'
      · rcases mem_path2_cases hP2' with h' | h' | ⟨t', ht', h'⟩ | ⟨t', ht', h'⟩
        · exact hj (h' ▸ hpA j)
        · exact hAR' i₁ z (h ▸ hpA i₁) (h' ▸ (hRad_ball j (hm_Rad j)))
        · exact (hcgen hd3 j).1 t' ht' (by rw [← h']; exact Or.inl (Or.inr ⟨i₁, h.symm⟩))
        · exact (hcgen hd3 j).2 t' ht' (by rw [← h']; exact Or.inl (Or.inr ⟨i₁, h.symm⟩))
      · exact hAR' i₁ z (h ▸ hpA i₁) (hRad_ball j hR')
    · exact hrad_case i₁ (h ▸ hm_Rad i₁)
    all_goals
      -- `z` is an interior point of the path of `i₁`
      have hzS : z ∉ Sav i₁ ∪ ⋃ i' ∈ {i' : Fin (q + 1) | i' < i₁},
          path2 (p i') (c i') (m i') := by
        first
          | exact h ▸ (hcgen hd3 i₁).1 t ht
          | exact h ▸ (hcgen hd3 i₁).2 t ht
      have hzR : R < |z (ax i₁) - z₀ (ax i₁)| :=
        (hpath i₁ z hP2).resolve_left fun hm => hrad_case i₁ (hm ▸ hm_Rad i₁)
      have hzball : z ∉ closedBall z₀ R := fun hz => by
        rw [mem_closedBall, dist_eq_norm] at hz
        have := norm_le_pi_norm (z - z₀) (ax i₁)
        rw [Pi.sub_apply, Real.norm_eq_abs] at this
        linarith
      set j := j₀ i₁
      rcases hcon j with hA | hP2' | hR'
      · exact hzS (Or.inl (Or.inl hA))
      · rcases lt_or_gt_of_ne (hj₀ i₁) with hlt | hgt
        · exact hzS (Or.inr (mem_biUnion hlt hP2'))
        · rcases mem_path2_cases hP2' with h' | h' | ⟨t', ht', h'⟩ | ⟨t', ht', h'⟩
          · exact hzS (Or.inl (Or.inr ⟨j, h'.symm⟩))
          · exact hzball (h' ▸ hRad_ball j (hm_Rad j))
          · exact (hcgen hd3 j).1 t' ht' (h' ▸ Or.inr (mem_biUnion hgt hP2))
          · exact (hcgen hd3 j).2 t' ht' (h' ▸ Or.inr (mem_biUnion hgt hP2))
      · exact hzball (hRad_ball j hR')
  -- 6b. the margin `μ` (Lebesgue number)
  have hTc : ∀ j, IsClosed (A j ∪ Γ j) := fun j => by
    refine (hAc j).isClosed.union ?_
    simp only [hΓdef]
    split_ifs
    · exact ((isCompact_path2 _ _ _).union (by
        change IsCompact (segment ℝ _ _)
        rw [segment_eq_image_lineMap]
        exact isCompact_Icc.image AffineMap.lineMap_continuous)).isClosed
    · exact isClosed_empty
  have hKfar : IsCompact (closedBall (0 : Fin d → ℝ) 1 ∩ {z | R / 2 ≤ ‖z - z₀‖}) :=
    (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hKfar
    (fun j => (hTc j).isOpen_compl) (fun z _ => by
      obtain ⟨j, hj⟩ := hGcomb z
      exact mem_iUnion.2 ⟨j, hj⟩)
  -- 6c. the margin `η`
  have hKpath : IsCompact (⋃ i, path2 (p i) (c i) (m i)) :=
    isCompact_iUnion fun i => isCompact_path2 _ _ _
  have hKsub : (⋃ i, path2 (p i) (c i) (m i)) ⊆ ball 0 1 := iUnion_subset fun i =>
    path2_subset (convex_ball 0 1) (hpB i) (hball4 (hO_sub i (hcO i)))
      (hball4 (closedBall_subset_closedBall (show R ≤ 4 * R by linarith) (by
        rw [mem_closedBall, dist_eq_norm, hmz])))
  obtain ⟨η₀, hη₀, hthick⟩ := hKpath.exists_thickening_subset_open isOpen_ball hKsub
  -- 6d. the small scales
  set ρ := min (R / 100) (min (δ / 7) (η₀ / 14)) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  set εmin := Finset.univ.inf' Finset.univ_nonempty ε with hεmin
  have hεmin0 : 0 < εmin := (Finset.lt_inf'_iff _).2 fun i _ => hε i
  have hεle : ∀ i, εmin ≤ ε i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  set Bs := ∑ i, ‖B i‖ with hBs
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hBle : ∀ i, ‖B i‖ ≤ Bs := fun i =>
    Finset.single_le_sum (f := fun i => ‖B i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  set w := min (εmin / 6) (ρ / (80 * (Bs + 1))) with hwdef
  have hw : 0 < w := lt_min (by linarith) (div_pos hρ (by positivity))
  have hw6 : ∀ i, 6 * w ≤ ε i := fun i => by
    have := min_le_left (εmin / 6) (ρ / (80 * (Bs + 1)))
    linarith [hεle i]
  -- the offsets
  set o : Fin (q + 1) → Fin d → ℝ :=
    fun i => Fin.cases ((σ 0 / 2) • ev (ax 0)) (fun _ => 0) i with hodef
  have ho0 : o 0 = (σ 0 / 2) • ev (ax 0) := rfl
  have hos : ∀ l : Fin q, o l.succ = 0 := fun _ => rfl
  refine ⟨
    { F := F, x := x, B := B, e := e, o := o, ax := ax, σ := σ, z₀ := z₀, c := c,
      Gp := Γ, R := R, ρ := ρ, w := w, μ := δ, η := η₀ / 2,
      hw := hw, hρ := hρ, hR := hR, hρR := ?_, hμ := ?_, hη := ?_, hB := ?_, aff := ?_,
      hxball := ?_, he := he, he_ax := he_ax, hσ := hσ, ho_e := ?_, ho_ax := ?_, ho_ax' := ?_,
      hball4 := hball4, hFfar := hFfar, hpath := hpath, hpath_ball := ?_, hΓ := ?_, hq := hq,
      he1 := he1, hax01 := hax01, ho0 := ?_, hG := ?_ }, rfl, hes, hos, hblk⟩
  · linarith [min_le_left (R / 100) (min (δ / 7) (η₀ / 14))]
  · have := (min_le_right (R / 100) (min (δ / 7) (η₀ / 14))).trans (min_le_left _ _)
    linarith
  · have := (min_le_right (R / 100) (min (δ / 7) (η₀ / 14))).trans (min_le_right _ _)
    linarith
  · intro i
    have h1 : w ≤ ρ / (80 * (Bs + 1)) := min_le_right _ _
    have h2 : 8 * w * ‖B i‖ ≤ 8 * (ρ / (80 * (Bs + 1))) * (Bs + 1) :=
      mul_le_mul (by linarith) (by linarith [hBle i]) (norm_nonneg _) (by positivity)
    calc 8 * w * ‖B i‖ ≤ 8 * (ρ / (80 * (Bs + 1))) * (Bs + 1) := h2
      _ = ρ / 10 := by field_simp; ring
  · intro i y hy
    exact haff i y (mem_closedBall_iff_norm.2 (hy.trans (hw6 i)))
  · intro i
    exact (closedBall_subset_closedBall (hw6 i)).trans (hxball i)
  · intro i k
    induction i using Fin.cases with
    | zero => simp [ho0, ev, he_ax 0 k]
    | succ l => simp [hos]
  · intro i j hj
    induction i using Fin.cases with
    | zero => simp [ho0, ev, hj]
    | succ l => simp [hos]
  · intro i
    induction i using Fin.cases with
    | zero =>
      simp only [ho0, Pi.smul_apply, ev, Pi.single_eq_same, smul_eq_mul, mul_one]
      rcases hσ 0 with h | h <;> rw [h] <;> norm_num
    | succ l => simp [hos]
  · intro i u hu
    refine (closedBall_subset_ball (by linarith : η₀ / 2 < η₀)).trans ?_
    intro v hv
    exact hthick (mem_thickening_iff.2 ⟨u, mem_iUnion.2 ⟨i, hu⟩, hv⟩)
  · intro i hni
    simp only [hΓdef]
    rw [ite_eq_left (by by_contra h; have := hn i; omega)]
  · simp only [ho0, Pi.smul_apply, ev, Pi.single_eq_same, smul_eq_mul, mul_one, abs_div,
      habsσ 0]
    norm_num
  · intro z hz hzf
    obtain ⟨j, hj⟩ := hleb z ⟨hz, hzf⟩
    refine ⟨j, fun u hu => ?_⟩
    by_contra h
    push Not at h
    exact hj (mem_ball_comm.1 (mem_ball.2 h)) hu

end TopComb.MW.L4.Finger
