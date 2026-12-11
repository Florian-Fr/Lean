module

public import TopComb.MW.LinearFrame.GLBlock

@[expose] public section

/-!
# `GL⁺_n` is path-connected

`TopComb.MW.LinearFrame.glPos_joinedIn_one`: every `A` with `det A > 0` is joined to `1` inside
`GL⁺_n` (column induction with the lifting lemma `exists_lift`; not in Mathlib), and
`exists_glPos_path`, the path as a map `ℝ → Matrix`. Moved here from `Step3.lean` unchanged, so
that its users need not import `π₂(GL⁺₃) = 0` (`TopComb/Homotopy/GLPos.lean`).
-/

namespace TopComb.MW.LinearFrame

open Set Metric Matrix

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-! ### `GL⁺_n` is path-connected -/

theorem one_mem_glPos (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ GLPos n := by
  simp [GLPos]

/-- `lowerBlock 1 0 = 1`. -/
theorem lowerBlock_one_zero (n : ℕ) : lowerBlock (1 : Matrix (Fin n) (Fin n) ℝ) 0 = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [lowerBlock, Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

/-- **`GL⁺_n` is path-connected**: every `A` with `det A > 0` is joined to `1` inside `GL⁺_n`. -/
theorem glPos_joinedIn_one : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A ∈ GLPos n →
    JoinedIn (GLPos n) A 1 := by
  intro n
  induction n with
  | zero =>
    intro A hA
    rw [Subsingleton.elim A 1]
    exact JoinedIn.refl (one_mem_glPos 0)
  | succ n ih =>
    intro A hA
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- `GL⁺_1`: the straight line
      refine JoinedIn.ofLine (f := fun s => (1 - s) • A + s • 1) (by fun_prop) (by simp)
        (by simp) ?_
      rintro _ ⟨s, hs, rfl⟩
      have ha : 0 < A 0 0 := by
        have : 0 < Matrix.det (A : Matrix (Fin 1) (Fin 1) ℝ) := hA
        rwa [Matrix.det_fin_one] at this
      show 0 < Matrix.det (((1 - s) • A + s • 1 : Matrix (Fin 1) (Fin 1) ℝ))
      rw [Matrix.det_fin_one]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rcases hs with ⟨h0, h1⟩
      rcases h1.lt_or_eq with h1 | rfl
      · nlinarith [mul_pos (sub_pos.2 h1) ha]
      · norm_num
    · -- move the last column to `e_{n+1}` along a path, then split off the block
      have hA0 : A.det ≠ 0 := (show 0 < A.det from hA).ne'
      set v := lastColumn A
      have hv : v ≠ 0 := lastColumn_ne_zero hA0
      have he : eLast n ≠ 0 := by
        intro h
        have := congr_fun h (Fin.last n)
        simp [eLast] at this
      have hrank : 1 < Module.rank ℝ (Fin (n + 1) → ℝ) := by
        rw [rank_fin_fun]
        exact_mod_cast (by omega : 1 < n + 1)
      have hJ := (isPathConnected_compl_singleton_of_one_lt_rank hrank
        (0 : Fin (n + 1) → ℝ)).joinedIn v hv (eLast n) he
      set γ := hJ.somePath
      have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.extend t ≠ 0 := fun t ht => by
        rw [γ.extend_apply ht]
        exact hJ.somePath_mem _
      have hmul : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, t * x ∈ Icc (0 : ℝ) 1 :=
        fun t ht x hx => ⟨mul_nonneg ht.1 hx.1, by nlinarith [ht.1, ht.2, hx.1, hx.2]⟩
      obtain ⟨G, hGc, hGd, hGm, hG1⟩ := exists_lift (X := ℝ) (S := Icc 0 1) isCompact_Icc
        (fun t x => colMat (γ.extend (t * x)))
        ((continuous_colMat.comp (γ.continuous_extend.comp
          (continuous_fst.mul continuous_snd))).continuousOn)
        (fun t ht x hx => colMat_mem_stief (hγ _ (hmul t ht x hx)))
      have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hG0 : G 0 = 1 := hG1 0 h0I fun t _ => by simp
      -- `G 1 · v = e_{n+1}`
      have hGv : lastColumn (G 1 * A) = eLast n := by
        have h := hGm 1 h1I
        simp only [zero_mul, one_mul, Path.extend_zero, Path.extend_one, mul_colMat] at h
        funext i
        have := congr_fun (congr_fun h i) 0
        simp only [colMat, Matrix.of_apply] at this
        rw [← this]
        simp [lastColumn, Matrix.mul_apply, mulVec, dotProduct, v]
      set A₁ := G 1 * A
      have hA₁ : A₁ ∈ GLPos (n + 1) := by
        show 0 < A₁.det
        rw [Matrix.det_mul]; exact mul_pos (hGd 1 h1I) hA
      have hA₁eq := eq_lowerBlock hGv
      set A' := topLeft A₁
      set ρ := bottomRow A₁
      have hA' : A' ∈ GLPos n := by
        show 0 < A'.det
        rw [← det_lowerBlock A' ρ, ← hA₁eq]; exact hA₁
      -- (i) `A ⇝ A₁`
      have hp1 : JoinedIn (GLPos (n + 1)) A A₁ := by
        refine JoinedIn.ofLine (f := fun x => G x * A) (hGc.matMul continuousOn_const)
          (by simp [hG0]) rfl ?_
        rintro _ ⟨x, hx, rfl⟩
        show 0 < (G x * A).det
        rw [Matrix.det_mul]; exact mul_pos (hGd x hx) hA
      -- (ii) `A₁ ⇝ lowerBlock A' 0`
      have hp2 : JoinedIn (GLPos (n + 1)) A₁ (lowerBlock A' 0) := by
        refine JoinedIn.ofLine (f := fun s => lowerBlock A' ((1 - s) • ρ))
          ((continuous_lowerBlock.comp (continuous_const.prodMk
            ((continuous_const.sub continuous_id).smul continuous_const))).continuousOn)
          (by simp [hA₁eq]) (by simp) ?_
        rintro _ ⟨s, -, rfl⟩
        show 0 < (lowerBlock A' _).det
        rw [det_lowerBlock]; exact hA'
      -- (iii) `lowerBlock A' 0 ⇝ 1`
      have hp3 : JoinedIn (GLPos (n + 1)) (lowerBlock A' 0) 1 := by
        have hJ' := ih A' hA'
        rw [← lowerBlock_one_zero n]
        refine JoinedIn.ofLine (f := fun s => lowerBlock (hJ'.somePath.extend s) 0)
          ((continuous_lowerBlock.comp (hJ'.somePath.continuous_extend.prodMk
            continuous_const)).continuousOn) (by simp) (by simp) ?_
        rintro _ ⟨s, hs, rfl⟩
        show 0 < (lowerBlock _ _).det
        rw [det_lowerBlock, hJ'.somePath.extend_apply hs]
        exact hJ'.somePath_mem _
      exact (hp1.trans hp2).trans hp3

/-- A path in `GL⁺_n` from `A` to `1`, as a map `ℝ → Matrix` (continuous, `GL⁺` on `[0, 1]`). -/
theorem exists_glPos_path {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ GLPos n) :
    ∃ β : ℝ → Matrix (Fin n) (Fin n) ℝ, Continuous β ∧ β 0 = A ∧ β 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ GLPos n := by
  have hJ := glPos_joinedIn_one n A hA
  refine ⟨hJ.somePath.extend, hJ.somePath.continuous_extend, by simp, by simp, fun t ht => ?_⟩
  rw [hJ.somePath.extend_apply ht]
  exact hJ.somePath_mem _

end TopComb.MW.LinearFrame
