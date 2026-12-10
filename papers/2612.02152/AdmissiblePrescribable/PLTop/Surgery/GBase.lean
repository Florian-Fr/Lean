module

public import AdmissiblePrescribable.PLTop.Surgery.FrameCompl
public import AdmissiblePrescribable.PLTop.Surgery.PathParam
public import AdmissiblePrescribable.PLTop.Whitney.WallFrame

@[expose] public section

/-!
# The `G`-domain base (C1♭)

The new intersection of C1♭ is `G(W(t, y_M))`, where `W(s, m)` runs along the two-segment path
`γ = apexPath v_X c v_Y` (`PLTop/Whitney/Path.lean`) in `G`'s domain, with `M`-directions `β_X` near
`s = 0` and `β_Y` near `s = 1`. As for the `F`-domain box (`Shear.exists_twist`), `W` is the
restriction of a **global PL bijection** `Ψ` of `ℝ^q` to box coordinates `ι s z`:

`Ψ x = bend (v_X + [Q | d₁] Φ x)`,

* `d₁ = 2 (c - v_X)`, and `bend x = x + max 0 (2 ℓ(x - v_X) - 1) • w'` with `w' = v_Y - 2c + v_X`,
  `ℓ(d₁) = 1`, `ℓ(w') = 0`: it bends the line `v_X + s d₁` into `γ` (`bend_line`), and it is a
  bijection because `ℓ ∘ bend = ℓ`;
* `Φ` is the shear twist from `Q = [β_X | R₁]` to `Q' = T⁻¹ [β_Y | R₂]`, `T` the linear part of
  the bend on `ℓ ≥ 1/2`; `R₁`, `R₂` are free complements, chosen with positive orientation
  (`exists_compl_det_pos`), so **no orientation condition** is needed in `G`'s domain.

`exists_gbase`: `Ψ` is PL and injective, equals `γ s + [β_X | R₁] z` for `s ≤ lo` and
`γ s + [β_Y | R₂] z` for `s ≥ hi` (`‖z‖ ≤ ε`), is `γ` on the core, and stays within `K ε` of `γ`.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace GBase

variable {q : ℕ}

/-- The bend. -/
def bend (v₀ w ℓ : Fin q → ℝ) (x : Fin q → ℝ) : Fin q → ℝ :=
  x + max 0 (2 * (ℓ ⬝ᵥ (x - v₀)) - 1) • w

variable {v₀ w ℓ : Fin q → ℝ}

theorem dot_bend (hℓw : ℓ ⬝ᵥ w = 0) (x : Fin q → ℝ) :
    ℓ ⬝ᵥ (bend v₀ w ℓ x - v₀) = ℓ ⬝ᵥ (x - v₀) := by
  simp [bend, add_sub_right_comm, dotProduct_add, dotProduct_smul, hℓw]

theorem bend_injective (hℓw : ℓ ⬝ᵥ w = 0) : Function.Injective (bend v₀ w ℓ) := by
  intro x x' hxx
  have h := dot_bend (v₀ := v₀) hℓw x
  rw [hxx, dot_bend hℓw] at h
  have : bend v₀ w ℓ x = x + max 0 (2 * (ℓ ⬝ᵥ (x' - v₀)) - 1) • w := by rw [bend, h]
  rw [this, bend] at hxx
  exact add_right_cancel hxx

theorem bend_of_le {x : Fin q → ℝ} (h : 2 * (ℓ ⬝ᵥ (x - v₀)) ≤ 1) : bend v₀ w ℓ x = x := by
  rw [bend, max_eq_left (by linarith), zero_smul, add_zero]

theorem bend_of_ge {x : Fin q → ℝ} (h : 1 ≤ 2 * (ℓ ⬝ᵥ (x - v₀))) :
    bend v₀ w ℓ x = x + (2 * (ℓ ⬝ᵥ (x - v₀)) - 1) • w := by
  rw [bend, max_eq_right (by linarith)]

theorem isPL_bend (v₀ w ℓ : Fin q → ℝ) : TauCeti.IsPiecewiseAffineOn (bend v₀ w ℓ) univ := by
  have hid : TauCeti.IsPiecewiseAffineOn (fun x : Fin q → ℝ => x) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (Fin q → ℝ)) univ
  have hl : TauCeti.IsPiecewiseAffineOn (fun x : Fin q → ℝ => 2 * (ℓ ⬝ᵥ (x - v₀)) - 1) univ := by
    have := TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (((2 : ℝ) • dotL ℓ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (Fin q → ℝ) (-(2 * (ℓ ⬝ᵥ v₀)) - 1)) univ
    refine this.congr fun x _ => ?_
    simp [dotL_apply, dotProduct_sub]
    ring
  exact hid.vadd (((TauCeti.isPiecewiseAffineOn_const 0 _).max hl).smul_const w)

theorem norm_bend_sub_le (x x' : Fin q → ℝ) :
    ‖bend v₀ w ℓ x - bend v₀ w ℓ x'‖ ≤ (1 + 2 * (∑ i, |ℓ i|) * ‖w‖) * ‖x - x'‖ := by
  have hm : |max 0 (2 * (ℓ ⬝ᵥ (x - v₀)) - 1) - max 0 (2 * (ℓ ⬝ᵥ (x' - v₀)) - 1)| ≤
      2 * ((∑ i, |ℓ i|) * ‖x - x'‖) := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [show 2 * (ℓ ⬝ᵥ (x - v₀)) - 1 - (2 * (ℓ ⬝ᵥ (x' - v₀)) - 1) = 2 * (ℓ ⬝ᵥ (x - x')) by
      simp only [dotProduct_sub]; ring, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (abs_dotProduct_le ℓ _) zero_le_two
  calc ‖bend v₀ w ℓ x - bend v₀ w ℓ x'‖
      = ‖(x - x') + (max 0 (2 * (ℓ ⬝ᵥ (x - v₀)) - 1) - max 0 (2 * (ℓ ⬝ᵥ (x' - v₀)) - 1)) • w‖ := by
        simp only [bend, sub_smul]; congr 1; abel
    _ ≤ ‖x - x'‖ + 2 * ((∑ i, |ℓ i|) * ‖x - x'‖) * ‖w‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    _ = _ := by ring

/-- A functional with `ℓ d = 1` and `ℓ w = 0`, for independent `d`, `w`. -/
theorem exists_dual {d w : Fin q → ℝ} (hind : ∀ a b : ℝ, a • d + b • w = 0 → a = 0 ∧ b = 0) :
    ∃ ℓ : Fin q → ℝ, ℓ ⬝ᵥ d = 1 ∧ ℓ ⬝ᵥ w = 0 := by
  have hw : w ≠ 0 := fun h => by
    have := (hind 0 1 (by simp [h])).2
    exact one_ne_zero this
  have hww : 0 < w ⬝ᵥ w := by
    rcases (show 0 ≤ w ⬝ᵥ w from Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_or_eq
      with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hw
  set ρ := d - ((d ⬝ᵥ w) / (w ⬝ᵥ w)) • w
  have hρw : ρ ⬝ᵥ w = 0 := by
    simp only [ρ, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp
    ring
  have hρ : ρ ≠ 0 := fun h => by
    have := (hind 1 (-((d ⬝ᵥ w) / (w ⬝ᵥ w))) (by
      rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact h)).1
    exact one_ne_zero this
  have hρρ : 0 < ρ ⬝ᵥ ρ := by
    rcases (show 0 ≤ ρ ⬝ᵥ ρ from Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_or_eq
      with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hρ
  have hρd : ρ ⬝ᵥ d = ρ ⬝ᵥ ρ := by
    have : d = ρ + ((d ⬝ᵥ w) / (w ⬝ᵥ w)) • w := by simp [ρ]
    conv_lhs => rw [this]
    rw [dotProduct_add, dotProduct_smul, hρw, smul_zero, add_zero]
  refine ⟨(ρ ⬝ᵥ ρ)⁻¹ • ρ, ?_, ?_⟩
  · rw [smul_dotProduct, hρd, smul_eq_mul, inv_mul_cancel₀ hρρ.ne']
  · rw [smul_dotProduct, hρw, smul_zero]

/-- The bend takes the line `v₀ + s d` to the apex path. -/
theorem bend_line {vX c vY : Fin q → ℝ} {ℓ : Fin q → ℝ} (hℓd : ℓ ⬝ᵥ ((2 : ℝ) • (c - vX)) = 1)
    (s : ℝ) :
    bend vX (vY - (2 : ℝ) • c + vX) ℓ (vX + s • ((2 : ℝ) • (c - vX))) = apexPath vX c vY s := by
  have hl : ℓ ⬝ᵥ (vX + s • ((2 : ℝ) • (c - vX)) - vX) = s := by
    rw [add_sub_cancel_left, dotProduct_smul, hℓd, smul_eq_mul, mul_one]
  rcases le_or_gt s (1 / 2) with hs | hs
  · rw [bend_of_le (by rw [hl]; linarith)]
    simp only [apexPath, hs, ↓reduceIte, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, smul_smul]
    rw [mul_comm s 2, add_comm]
  · rw [bend_of_ge (by rw [hl]; linarith), hl]
    simp only [apexPath, not_le.2 hs, ↓reduceIte, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- A matrix is bounded. -/
theorem exists_mulVec_bound {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ v, ‖A *ᵥ v‖ ≤ C * ‖v‖ :=
  ⟨‖(Matrix.toLin' A).toContinuousLinearMap‖, norm_nonneg _, fun v =>
    (Matrix.toLin' A).toContinuousLinearMap.le_opNorm v⟩

theorem blk_mul {p r d : ℕ} (h : p + r = d) (A : Matrix (Fin d) (Fin d) ℝ)
    (N : Matrix (Fin d) (Fin p) ℝ) (L : Matrix (Fin d) (Fin r) ℝ) :
    blk h (A * N) (A * L) = A * blk h N L := by
  ext a c
  simp only [blk, submatrix_apply, id_eq, Matrix.mul_apply]
  rcases (blkEquiv h) c with i | i <;> simp [fromCols, Matrix.mul_apply]

theorem colOf_mulVec_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    colOf (A *ᵥ v) = A * colOf v := by
  ext a j
  simp [colOf, mulVec, dotProduct, Matrix.mul_apply]

theorem norm_ι_sub_le {n q : ℕ} (hn : n + 1 = q) (s : ℝ) (z : Fin n → ℝ) :
    ‖Shear.ι hn s z - Shear.ι hn s 0‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  obtain ⟨i, rfl⟩ := (blkEquiv hn).symm.surjective i
  rcases i with i | i
  · simpa [Shear.ι] using norm_le_pi_norm z i
  · simp [Shear.ι]

/-- **The `G`-domain base.** -/
theorem exists_gbase {n k r : ℕ} (hn : n + 1 = q) (hkr : k + r = n) (hr : 0 < r)
    {vX c vY : Fin q → ℝ} {βX βY : Matrix (Fin q) (Fin k) ℝ}
    (hcl : ∀ a b : ℝ, a • (c - vX) + b • (vY - c) = 0 → a = 0 ∧ b = 0)
    (hX : ∀ (z : Fin k → ℝ) (a : ℝ), βX *ᵥ z + a • (c - vX) = 0 → z = 0 ∧ a = 0)
    (hY : ∀ (z : Fin k → ℝ) (a : ℝ), βY *ᵥ z + a • (vY - c) = 0 → z = 0 ∧ a = 0)
    {lo hi : ℝ} (hlo : lo < 1 / 2) (hhi : 1 / 2 < hi) :
    ∃ R₁ R₂ : Matrix (Fin q) (Fin r) ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ ε ∈ Ioc 0 ε₀,
      ∃ Ψ : (Fin q → ℝ) → Fin q → ℝ, TauCeti.IsPiecewiseAffineOn Ψ univ ∧
        Function.Injective Ψ ∧ (∀ s, Ψ (Shear.ι hn s 0) = apexPath vX c vY s) ∧
        (∀ s z, ‖z‖ ≤ ε → dist (Ψ (Shear.ι hn s z)) (apexPath vX c vY s) ≤ K * ε) ∧
        (∀ s z, s ≤ lo → ‖z‖ ≤ ε →
          Ψ (Shear.ι hn s z) = apexPath vX c vY s + catC hkr βX R₁ *ᵥ z) ∧
        ∀ s z, hi ≤ s → ‖z‖ ≤ ε →
          Ψ (Shear.ι hn s z) = apexPath vX c vY s + catC hkr βY R₂ *ᵥ z := by
  classical
  set d₁ : Fin q → ℝ := (2 : ℝ) • (c - vX)
  set d₂ : Fin q → ℝ := (2 : ℝ) • (vY - c)
  set w' : Fin q → ℝ := vY - (2 : ℝ) • c + vX
  have hw' : w' = (vY - c) - (c - vX) := by simp only [w']; module
  have hd₂ : d₂ = d₁ + (2 : ℝ) • w' := by simp only [d₁, d₂, w']; module
  obtain ⟨ℓ, hℓd, hℓw⟩ := exists_dual (d := d₁) (w := w') fun a b hab => by
    have : (2 * a - b) • (c - vX) + b • (vY - c) = 0 := by
      rw [← hab, hw']; simp only [d₁]; module
    obtain ⟨h1, h2⟩ := hcl _ _ this
    constructor <;> linarith
  have hℓd₂ : ℓ ⬝ᵥ d₂ = 1 := by
    rw [hd₂, dotProduct_add, hℓd, dotProduct_smul, hℓw]; simp
  obtain ⟨R₁, hR₁⟩ := exists_compl_det_pos hkr hn hr (B := βX) (e := d₁) fun z a h => by
    obtain ⟨h1, h2⟩ := hX z (2 * a) (by rw [← h]; simp only [d₁, smul_smul, mul_comm])
    exact ⟨h1, by linarith⟩
  obtain ⟨R₂, hR₂⟩ := exists_compl_det_pos hkr hn hr (B := βY) (e := d₂) fun z a h => by
    obtain ⟨h1, h2⟩ := hY z (2 * a) (by rw [← h]; simp only [d₂, smul_smul, mul_comm])
    exact ⟨h1, by linarith⟩
  set Q₀ := catC hkr βX R₁
  set P := catC hkr βY R₂
  set T' : Matrix (Fin q) (Fin q) ℝ := 1 + vecMulVec (-(2 : ℝ) • w') ℓ
  set Q' := T' * P
  have hT'v : ∀ v, T' *ᵥ v = v - (2 * (ℓ ⬝ᵥ v)) • w' := by
    intro v
    simp only [T', add_mulVec, one_mulVec, vecMulVec_mulVec]
    ext i; simp [mul_comm]; ring
  have hT'd₂ : T' *ᵥ d₂ = d₁ := by rw [hT'v, hℓd₂, hd₂]; simp
  have hdetT : T'.det = 1 := by
    rw [det_one_add_vecMulVec, dotProduct_smul, hℓw]; simp
  have hQ' : 0 < (blk hn Q' (colOf d₁)).det := by
    rw [← hT'd₂, colOf_mulVec_eq, blk_mul, det_mul, hdetT, one_mul]
    exact hR₂
  have hn0 : 0 < n := by omega
  obtain ⟨ε₁, hε₁, K₁, hK₁, htw⟩ := Shear.exists_twist hn hn0 hR₁ hQ' (by linarith : lo < hi)
  set M := blk hn Q₀ (colOf d₁)
  have hMdet : M.det ≠ 0 := hR₁.ne'
  obtain ⟨CQ, hCQ, hCQb⟩ := exists_mulVec_bound Q₀
  obtain ⟨CQ', hCQ', hCQ'b⟩ := exists_mulVec_bound Q'
  obtain ⟨CM, hCM, hCMb⟩ := exists_mulVec_bound M
  set Lℓ := ∑ i, |ℓ i|
  have hLℓ : 0 ≤ Lℓ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ε₂ := min ((1 - 2 * lo) / (2 * Lℓ * CQ + 1)) ((2 * hi - 1) / (2 * Lℓ * CQ' + 1))
  have hε₂ : 0 < ε₂ := lt_min (div_pos (by linarith) (by positivity))
    (div_pos (by linarith) (by positivity))
  set Lb := 1 + 2 * Lℓ * ‖w'‖
  refine ⟨R₁, R₂, min ε₁ ε₂, lt_min hε₁ hε₂, Lb * CM * (K₁ + 1), by positivity,
    fun ε hε => ?_⟩
  have hεε₁ : ε ∈ Ioc 0 ε₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεε₂ : ε ≤ ε₂ := hε.2.trans (min_le_right _ _)
  obtain ⟨Φ, hΦpl, hΦbij, hΦd, hΦlo, hΦ0, hΦhi⟩ := htw ε hεε₁
  set Ψ : (Fin q → ℝ) → Fin q → ℝ := fun x => bend vX w' ℓ (vX + M *ᵥ Φ x)
  have hline : ∀ s, apexPath vX c vY s = bend vX w' ℓ (vX + s • d₁) := fun s =>
    (bend_line hℓd s).symm
  have hdot : ∀ s v, ℓ ⬝ᵥ (vX + (v + s • d₁) - vX) = s + ℓ ⬝ᵥ v := fun s v => by
    rw [add_sub_cancel_left, dotProduct_add, dotProduct_smul, hℓd]; simp [add_comm]
  refine ⟨Ψ, ?_, ?_, fun s => ?_, fun s z hz => ?_, fun s z hs hz => ?_, fun s z hs hz => ?_⟩
  · have hA : TauCeti.IsPiecewiseAffineOn (fun x : Fin q → ℝ => vX + M *ᵥ x) univ :=
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((LinearMap.toContinuousLinearMap (Matrix.toLin' M)).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ (Fin q → ℝ) vX) univ |>.congr fun x _ => by
            simp [add_comm]
    exact (isPL_bend vX w' ℓ).comp (hA.comp hΦpl (mapsTo_univ _ _)) (mapsTo_univ _ _)
  · have hMinj : Function.Injective M.mulVec :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hMdet))
    intro x x' hxx
    exact hΦbij.1 (hMinj (add_left_cancel (bend_injective hℓw hxx)))
  · simp only [Ψ, hΦ0, hline]
    congr 2
    simp only [M]
    rw [Shear.blk_mulVec_ι, mulVec_zero, zero_add]
  · rw [hline]
    have h1 := norm_bend_sub_le (v₀ := vX) (w := w') (ℓ := ℓ) (vX + M *ᵥ Φ (Shear.ι hn s z))
      (vX + s • d₁)
    have h2 : vX + M *ᵥ Φ (Shear.ι hn s z) - (vX + s • d₁) =
        M *ᵥ (Φ (Shear.ι hn s z) - Shear.ι hn s 0) := by
      rw [mulVec_sub, Shear.blk_mulVec_ι, mulVec_zero, zero_add]; abel
    have h3 : ‖Φ (Shear.ι hn s z) - Shear.ι hn s 0‖ ≤ K₁ * ε + ε := by
      have := hΦd (Shear.ι hn s z)
      have := norm_ι_sub_le hn s z
      calc ‖Φ (Shear.ι hn s z) - Shear.ι hn s 0‖
          = ‖(Φ (Shear.ι hn s z) - Shear.ι hn s z) + (Shear.ι hn s z - Shear.ι hn s 0)‖ := by
            congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    rw [dist_eq_norm]
    calc ‖Ψ (Shear.ι hn s z) - bend vX w' ℓ (vX + s • d₁)‖ ≤ Lb * ‖M *ᵥ (Φ (Shear.ι hn s z) -
          Shear.ι hn s 0)‖ := by rw [← h2]; exact h1
      _ ≤ Lb * (CM * (K₁ * ε + ε)) := by
          refine mul_le_mul_of_nonneg_left ((hCMb _).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h3 hCM
      _ = Lb * CM * (K₁ + 1) * ε := by ring
  · have hΦx := hΦlo s z hs
    simp only [Ψ, hΦx]
    rw [Shear.blk_mulVec_ι, hline, bend_of_le, bend_of_le]
    · abel
    · rw [add_sub_cancel_left, dotProduct_smul, hℓd]; simp; linarith
    · rw [hdot]
      have := (abs_dotProduct_le ℓ (Q₀ *ᵥ z)).trans
        (mul_le_mul_of_nonneg_left ((hCQb z).trans (mul_le_mul_of_nonneg_left hz hCQ)) hLℓ)
      have hε' : ε * (2 * Lℓ * CQ + 1) ≤ 1 - 2 * lo := by
        have := hεε₂.trans (min_le_left _ _)
        rwa [le_div_iff₀ (by positivity)] at this
      have e : 2 * (Lℓ * (CQ * ε)) = ε * (2 * Lℓ * CQ + 1) - ε := by ring
      linarith [(abs_le.1 this).2, hε.1]
  · have hΦx := hΦhi s z hs hz
    simp only [Ψ]
    rw [hΦx, hline, bend_of_ge, bend_of_ge]
    · rw [hdot]
      have hQ'z : Q' *ᵥ z = P *ᵥ z - (2 * (ℓ ⬝ᵥ (P *ᵥ z))) • w' := by
        rw [← mulVec_mulVec, hT'v]
      have hℓQ' : ℓ ⬝ᵥ (Q' *ᵥ z) = ℓ ⬝ᵥ (P *ᵥ z) := by
        rw [hQ'z, dotProduct_sub, dotProduct_smul, hℓw]; simp
      rw [hℓQ', add_sub_cancel_left, dotProduct_smul, hℓd, hQ'z]
      simp only [smul_eq_mul, mul_one]
      module
    · rw [add_sub_cancel_left, dotProduct_smul, hℓd]; simp; linarith
    · rw [hdot]
      have := (abs_dotProduct_le ℓ (Q' *ᵥ z)).trans
        (mul_le_mul_of_nonneg_left ((hCQ'b z).trans (mul_le_mul_of_nonneg_left hz hCQ')) hLℓ)
      have hε' : ε * (2 * Lℓ * CQ' + 1) ≤ 2 * hi - 1 := by
        have := hεε₂.trans (min_le_right _ _)
        rwa [le_div_iff₀ (by positivity)] at this
      have e : 2 * (Lℓ * (CQ' * ε)) = ε * (2 * Lℓ * CQ' + 1) - ε := by ring
      linarith [(abs_le.1 this).1, hε.1]

end GBase

end AdmissiblePrescribable
