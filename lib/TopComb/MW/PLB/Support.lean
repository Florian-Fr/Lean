module

public import TopComb.MW.PLB.Product
public import TopComb.PLMfd.Sphere

@[expose] public section

/-!
# Auxiliary facts for the fan step

* the cube and its boundary sphere are compact polyhedra;
* an injective PL map of a cube has a PL inverse on its image (`exists_plInverse`);
* the level arithmetic: two sheets of a family in the range of local disjunction have
  dimensions adding up to at least `d + 2w + 3` (`pair_ge`);
* `ExtOff.of_htpy`: `ExtOff` moves along a homotopy of proper families whose `r`-point maps stay
  off the diagonal on `∂N^×`;
* the spread margin (`exists_spread_margin`).
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

theorem cube_eq_pi (m : ℕ) : Cube m = Set.pi univ fun _ : Fin m => Icc (-1 : ℝ) 1 := by
  ext x
  simp only [Cube, mem_closedBall_zero_iff, Set.mem_pi, mem_univ, true_implies, mem_Icc]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs, abs_le]

theorem isCompactPolyhedron_cube (m : ℕ) : IsCompactPolyhedron (Cube m) := by
  rw [cube_eq_pi]
  exact IsConvexCell.isCompactPolyhedron ⟨TauCeti.isConvexPolyhedron_pi_Icc _ _, isCompact_univ_pi
    fun _ => isCompact_Icc⟩

theorem sphere_eq_iUnion (m : ℕ) : sphere (0 : Fin m → ℝ) 1 =
    ⋃ p : Fin m × Bool, Set.pi univ fun i : Fin m =>
      if i = p.1 then {if p.2 then (1 : ℝ) else -1} else Icc (-1 : ℝ) 1 := by
  ext x
  simp only [mem_iUnion, Set.mem_pi, mem_univ, true_implies, Prod.exists]
  constructor
  · intro hx
    have hxc : x ∈ Cube m := sphere_subset_closedBall hx
    rw [cube_eq_pi] at hxc
    have h1 := mem_sphere_zero_iff_norm.1 hx
    -- some coordinate has absolute value `1`
    obtain ⟨i, hi⟩ : ∃ i, |x i| = 1 := by
      by_contra h
      push Not at h
      have hlt : ∀ i, |x i| < 1 := fun i =>
        lt_of_le_of_ne (abs_le.2 ⟨(hxc i (mem_univ _)).1, (hxc i (mem_univ _)).2⟩) (h i)
      rcases isEmpty_or_nonempty (Fin m) with he | hne
      · rw [Subsingleton.elim x 0, norm_zero] at h1; exact zero_ne_one h1
      · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
          Finset.univ_nonempty
        have : ‖x‖ < 1 := lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
          fun i => by rw [Real.norm_eq_abs]; exact hj i (Finset.mem_univ _)) (hlt j)
        linarith
    refine ⟨i, decide (0 < x i), fun k => ?_⟩
    by_cases hk : k = i
    · subst hk
      simp only [↓reduceIte, mem_singleton_iff]
      rcases abs_eq (zero_le_one) |>.1 hi with e | e <;> simp [e]
    · simp only [hk, ↓reduceIte]; exact hxc k (mem_univ _)
  · rintro ⟨i, b, hx⟩
    have hxc : x ∈ Cube m := by
      rw [cube_eq_pi]; intro k _
      by_cases hk : k = i
      · subst hk; have := hx k; simp only [↓reduceIte, mem_singleton_iff] at this
        rw [this]; cases b <;> simp
      · have := hx k; simp only [hk, ↓reduceIte] at this; exact this
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.1 hxc) ?_
    have := hx i
    simp only [↓reduceIte, mem_singleton_iff] at this
    have h := norm_le_pi_norm x i
    rw [this] at h
    cases b <;> simpa using h

theorem isCompactPolyhedron_sphere (m : ℕ) : IsCompactPolyhedron (sphere (0 : Fin m → ℝ) 1) := by
  rw [sphere_eq_iUnion]
  refine IsCompactPolyhedron.iUnion fun p => ?_
  have : (Set.pi univ fun i : Fin m =>
      if i = p.1 then {if p.2 then (1 : ℝ) else -1} else Icc (-1 : ℝ) 1) =
      Set.pi univ fun i : Fin m => Icc (if i = p.1 then (if p.2 then (1 : ℝ) else -1) else -1)
        (if i = p.1 then (if p.2 then (1 : ℝ) else -1) else 1) := by
    congr 1; funext i; split_ifs <;> simp
  rw [this]
  exact IsConvexCell.isCompactPolyhedron ⟨TauCeti.isConvexPolyhedron_pi_Icc _ _, isCompact_univ_pi
    fun _ => isCompact_Icc⟩

/-- **PL inverse** of an injective PL map of a cube, on its image. -/
theorem exists_plInverse {m d : ℕ} {f : (Fin m → ℝ) → Fin d → ℝ}
    (hf : TauCeti.IsPiecewiseAffineOn f (Cube m)) (hinj : InjOn f (Cube m)) :
    ∃ g : (Fin d → ℝ) → Fin m → ℝ, TauCeti.IsPiecewiseAffineOn g (f '' Cube m) ∧
      ∀ x ∈ Cube m, g (f x) = x := by
  obtain ⟨g, hg, hge⟩ := (PLEquiv.ofInjOn (isCompactPolyhedron_cube m) hf.isPLOn hinj).exists_isPLOn_invFun
  refine ⟨g, hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    ((isCompact_closedBall 0 1).image_of_continuousOn hf.continuousOn), fun x hx => ?_⟩
  have := hge ⟨f x, mem_image_of_mem f hx⟩
  rw [this]
  exact congrArg Subtype.val ((PLEquiv.ofInjOn (isCompactPolyhedron_cube m) hf.isPLOn
    hinj).toHomeomorph.symm_apply_apply ⟨x, hx⟩)

/-! ### Level arithmetic -/

/-- Two distinct sheets of a family in the range of local disjunction: `nⱼ + nₖ ≥ d + 2w + 3`,
`w = ∑ n - (r - 1)d`. -/
theorem pair_ge {r d : ℕ} {n : Fin r → ℕ} (hr3 : 3 ≤ r) (hW : WhitneyRange r d n)
    (hw : (r - 1) * d ≤ ∑ i, n i) {j k : Fin r} (hjk : j ≠ k) :
    d + 2 * (∑ i, n i - (r - 1) * d) + 3 ≤ n j + n k := by
  classical
  set P := ∑ i, n i with hP
  have hr : 2 ≤ r := by
    have := Fintype.card_le_of_injective (fun b : Bool => if b then j else k) (by
      intro a b h; cases a <;> cases b <;> simp_all [eq_comm])
    simpa using this
  set T := (Finset.univ.erase j).erase k
  have hsplit : P = n j + n k + ∑ l ∈ T, n l := by
    rw [hP, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩)]; ring
  have hcard : T.card = r - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  have hle : ∑ l ∈ T, n l ≤ T.card * (r * d - P - 3) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_).trans_eq (by rw [smul_eq_mul])
    have := hW l; omega
  rw [hcard] at hle
  -- `n j + n k ≥ P - (r - 2)(rd - P - 3)`, computed in `ℤ`
  have hWj := hW j
  have hd : (r - 1) * d + (P - (r - 1) * d) = P := by omega
  zify [hw, show (3 : ℕ) ≤ r * d - P from by omega, show P ≤ r * d from by omega,
    show (2 : ℕ) ≤ r from hr, show (1 : ℕ) ≤ r by omega] at hle hsplit ⊢
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hwz : ((r : ℤ) - 1) * d ≤ P := by
    have := hw; zify [show 1 ≤ r by omega] at this; linarith
  have hr3' : (3 : ℤ) ≤ r := by exact_mod_cast hr3
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (r : ℤ) - 3 by linarith)
    (show (0 : ℤ) ≤ P - ((r : ℤ) - 1) * d + 3 by linarith)]

/-! ### `ExtOff` along homotopies and the spread margin -/

variable {r d : ℕ} {n : Fin r → ℕ}

/-- `ExtOff` moves along a homotopy whose `r`-point maps stay off the diagonal on `∂N^×`. -/
theorem ExtOff.of_htpy {F F' : CubeFamily r d n} (Φ : ℝ → CubeFamily r d n)
    (hΦc : IsHtpy (fun t => tup (Φ t)) (CubeProdBd n) (OffDiag r d (Cube d)))
    (h0 : ∀ x ∈ CubeProdBd n, tup (Φ 0) x = tup F x)
    (h1 : ∀ x ∈ CubeProdBd n, tup (Φ 1) x = tup F' x) (h : ExtOff F) : ExtOff F' := by
  obtain ⟨G, hGc, hGm, hGb⟩ := h
  obtain ⟨H, hH, -, hHb⟩ := exists_hep_closedBall (E := CubeSp n) one_pos hGc hGm hΦc
    (fun x hx => by rw [h0 x hx]; exact (hGb hx).symm)
  refine ⟨H 1, hH.continuousOn_slice ⟨zero_le_one, le_rfl⟩, hH.mapsTo 1 ⟨zero_le_one, le_rfl⟩,
    fun x hx => ?_⟩
  rw [hHb 1 ⟨zero_le_one, le_rfl⟩ x hx, h1 x hx]

/-- The spread `max ‖yᵢ - yⱼ‖` of a tuple. -/
def spread (y : Fin r → Fin d → ℝ) : ℝ := ‖fun p : Fin r × Fin r => y p.1 - y p.2‖

theorem continuous_spread : Continuous (spread (r := r) (d := d)) := by
  unfold spread; fun_prop

theorem spread_pos_iff {y : Fin r → Fin d → ℝ} : 0 < spread y ↔ ∃ i j, y i ≠ y j := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : (fun p : Fin r × Fin r => y p.1 - y p.2) = 0 := funext fun p => by
      simp [hc p.1 p.2]
    simp [spread, this] at h
  · rintro ⟨i, j, hij⟩
    refine lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 hij)) ?_
    exact norm_le_pi_norm (fun p : Fin r × Fin r => y p.1 - y p.2) (i, j)

theorem spread_sub_le (y y' : Fin r → Fin d → ℝ) : spread y - spread y' ≤ 2 * ‖y - y'‖ := by
  have heq : (fun p : Fin r × Fin r => y p.1 - y p.2) = (fun p : Fin r × Fin r => y' p.1 - y' p.2)
      + (fun p : Fin r × Fin r => (y - y') p.1 - (y - y') p.2) := by
    funext p; simp only [Pi.add_apply, Pi.sub_apply]; abel
  have h1 : spread y ≤ spread y' + ‖fun p : Fin r × Fin r => (y - y') p.1 - (y - y') p.2‖ := by
    simp only [spread]; rw [heq]; exact norm_add_le _ _
  have h2 : ‖fun p : Fin r × Fin r => (y - y') p.1 - (y - y') p.2‖ ≤ 2 * ‖y - y'‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
    calc ‖(y - y') p.1 - (y - y') p.2‖ ≤ ‖(y - y') p.1‖ + ‖(y - y') p.2‖ := norm_sub_le _ _
      _ ≤ ‖y - y'‖ + ‖y - y'‖ := add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
      _ = 2 * ‖y - y'‖ := by ring
  linarith

/-- **Spread margin**: if `F^r` maps `∂N^×` off the diagonal, its spread there is bounded below by
some `μ > 0`. -/
theorem exists_spread_margin {F : CubeFamily r d n} (hF : IsProperFamily F)
    (hbd : MapsTo (tup F) (CubeProdBd n) (OffDiag r d (Cube d))) :
    ∃ μ > 0, ∀ x ∈ CubeProdBd n, μ ≤ spread (tup F x) := by
  rcases (CubeProdBd n).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact absurd hx (notMem_empty x)⟩
  · have hc : ContinuousOn (fun x => spread (tup F x)) (CubeProdBd n) :=
      continuous_spread.comp_continuousOn (continuousOn_pi.2 fun i => (hF i).1.comp
        ((continuous_apply i).continuousOn) fun x hx =>
          mem_cube_of_mem_cubeProd (sphere_subset_closedBall hx) i)
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : CubeSp n) 1).exists_isMinOn hne hc
    exact ⟨_, spread_pos_iff.2 (hbd hx₀).2, fun x hx => hmin hx⟩

end TopComb.MW.L4
