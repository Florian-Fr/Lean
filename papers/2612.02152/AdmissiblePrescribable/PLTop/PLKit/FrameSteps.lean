module

public import AdmissiblePrescribable.PLTop.Whitney.FramePath
public import AdmissiblePrescribable.PLTop.Surgery.DispSecant
public import AdmissiblePrescribable.PLTop.Surgery.Margin

@[expose] public section

/-!
# Step frames between two complementary frames (C1♭)

C1♭ needs PL families of frames in three places: the twist `H(t, ·)` of the `F`-domain box
(frames complementary to `e`), the `M`-frames `V(s, ·)` in `G`'s domain, and the fibre frame
along the path `γ`. The last one is built from a cell chain along `γ`, as in the proof of C2♭
(`Whitney/CellList.lean`). The first two only need one fixed complement `L`, and this file gives
them:

* `frames_stepsOfCells`: for a chain with increasing breakpoints, every frame that the step frame
  uses at *any* `t` interpolates two consecutive frames of the chain;
* `exists_steps_of_blk`: two frames `Q`, `Q'` with `det [Q | L] > 0` and `det [Q' | L] > 0` are
  joined by a step frame with steps inside a given interval `(lo, hi)`, all of whose frames
  `N` keep `det [N | L] > 0`, with a uniform margin `‖z‖ + ‖w‖ ≤ C ‖N z + L w‖`;
* `Steps.injOn_disp`: if every frame at `s` is injective, then `Disp(s, ·)` is injective on the
  unit box (secant lemma).
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

variable {p q d : ℕ}

/-- **The frames of a chain step frame interpolate consecutive frames, at every `t`.** -/
theorem frames_stepsOfCells {R : ℕ} (hR : 0 < R) {σ : ℕ → ℝ} {M : ℕ → Matrix (Fin d) (Fin p) ℝ}
    {col : ℕ → Fin p} (hσ : ∀ k < R, σ k < σ (k + 1))
    (hcol : ∀ k < R, EqOffCol (M k) (M (k + 1)) (col k)) (t : ℝ) :
    ∀ N ∈ (stepsOfCells R σ M col).frames t,
      ∃ k < R, ∃ μ ∈ Icc (0 : ℝ) 1, N = (1 - μ) • M k + μ • M (k + 1) := by
  classical
  set aR : ℕ → ℝ := fun k => σ k + (σ (k + 1) - σ k) / 3
  set bR : ℕ → ℝ := fun k => σ k + 2 * (σ (k + 1) - σ k) / 3
  have haR : ∀ k < R, σ k < aR k ∧ aR k < bR k ∧ bR k < σ (k + 1) := by
    intro k hk
    have := hσ k hk
    refine ⟨?_, ?_, ?_⟩ <;> simp only [aR, bR] <;> linarith
  -- the cell of `t`: steps before it are done, steps after it not started
  obtain ⟨k, hk, hlo, hhi⟩ : ∃ k < R, (k = 0 ∨ bR (k - 1) ≤ t) ∧ (k + 1 = R ∨ t ≤ aR (k + 1)) := by
    by_cases h0 : t ≤ σ 0
    · refine ⟨0, hR, .inl rfl, ?_⟩
      by_cases h1 : 1 = R
      · exact .inl (by omega)
      · exact .inr (h0.trans ((le_of_chain hσ (Nat.zero_le 1) (by omega)).trans
          (haR 1 (by omega)).1.le))
    by_cases hRt : σ R ≤ t
    · refine ⟨R - 1, by omega, ?_, .inl (by omega)⟩
      by_cases h1 : R - 1 = 0
      · exact .inl h1
      · refine .inr ((haR (R - 1 - 1) (by omega)).2.2.le.trans ?_)
        rw [show R - 1 - 1 + 1 = R - 1 by omega]
        exact (le_of_chain hσ (by omega) le_rfl).trans hRt
    obtain ⟨k, hk, hsk⟩ := exists_cell (σ := σ) hR ⟨(not_le.1 h0).le, (not_le.1 hRt).le⟩
    refine ⟨k, hk, ?_, ?_⟩
    · by_cases hk0 : k = 0
      · exact .inl hk0
      · refine .inr ((haR (k - 1) (by omega)).2.2.le.trans ?_)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
        exact hsk.1
    · by_cases hk1 : k + 1 = R
      · exact .inl hk1
      · exact .inr (hsk.2.trans (haR (k + 1) (by omega)).1.le)
  rintro N ⟨μ, hμ, h1, h0, rfl⟩
  have hμ1 : ∀ k' : Fin R, (k' : ℕ) < k → μ k' = 1 := by
    intro k' hk'
    refine h1 k' ?_
    change bR k' ≤ t
    rcases hlo with hk0 | hlo
    · omega
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk') with he | hlt
    · rw [he]; exact hlo
    · exact (((haR k' k'.2).2.2.le.trans (le_of_chain hσ (by omega) (by omega))).trans
        (haR (k - 1) (by omega)).1.le |>.trans (haR (k - 1) (by omega)).2.1.le).trans hlo
  have hμ0 : ∀ k' : Fin R, k < (k' : ℕ) → μ k' = 0 := by
    intro k' hk'
    refine h0 k' ?_
    change t ≤ aR k'
    rcases hhi with hk1 | hhi
    · omega
    rcases eq_or_lt_of_le (show k + 1 ≤ k' by omega) with he | hlt
    · rw [← he]; exact hhi
    · exact hhi.trans ((haR (k + 1) (by omega)).2.1.le.trans ((haR (k + 1) (by omega)).2.2.le.trans
        ((le_of_chain hσ (by omega) (by omega)).trans (haR k' k'.2).1.le)))
  exact ⟨k, hk, μ ⟨k, hk⟩, hμ ⟨k, hk⟩, mix_stepsOfCells (σ := σ) hcol hk μ hμ1 hμ0⟩

/-- **A step frame between two frames complementary to `L`.** The steps lie in `(lo, hi)`, and
every frame `N` that it uses keeps `det [N | L] > 0`. -/
theorem exists_steps_of_blk (h : p + q = d) {L : Matrix (Fin d) (Fin q) ℝ}
    {Q Q' : Matrix (Fin d) (Fin p) ℝ} (hQ : 0 < (blk h Q L).det) (hQ' : 0 < (blk h Q' L).det)
    {lo hi : ℝ} (hlh : lo < hi) :
    ∃ S : Steps d p, S.N₀ = Q ∧ S.Nend = Q' ∧ (∀ k, lo < S.a k ∧ S.a k < S.b k ∧ S.b k < hi) ∧
      (∀ s, ∀ N ∈ S.frames s, 0 < (blk h N L).det) ∧
      ∃ C, 0 ≤ C ∧ ∀ s, ∀ N ∈ S.frames s, ∀ z w, ‖z‖ + ‖w‖ ≤ C * ‖N *ᵥ z + L *ᵥ w‖ := by
  classical
  obtain ⟨r, M, hM0, hMr, hstep, hdet⟩ := exists_frameChain h hQ hQ'
  rcases Nat.eq_zero_or_pos r with hr | hr
  · -- no step
    subst hr
    obtain ⟨C, hC, hb⟩ := exists_blk_margin h (isCompact_singleton (x := (0 : ℝ)))
      (N := fun _ => Q) (L := fun _ => L) continuousOn_const continuousOn_const
      (fun _ _ => hQ.ne')
    refine ⟨⟨0, Q, finZeroElim, finZeroElim, finZeroElim, finZeroElim⟩, rfl, ?_,
      fun k => absurd k.2 (Nat.not_lt_zero _), ?_, C, hC, ?_⟩
    · simp [Steps.Nend, Steps.mix, ← hM0, ← hMr]
    · rintro s _ ⟨μ, -, -, -, rfl⟩
      simpa [Steps.mix] using hQ
    · rintro s _ ⟨μ, -, -, -, rfl⟩ z w
      simpa [Steps.mix] using hb 0 rfl z w
  have : Nonempty (Fin p) := ⟨(hstep 0 hr).choose⟩
  choose! col hcol using hstep
  set σ : ℕ → ℝ := fun k => lo + (hi - lo) * ((k + 1 : ℝ) / (r + 2)) with hσdef
  have hr2 : (0 : ℝ) < r + 2 := by positivity
  have hσ : ∀ k < r, σ k < σ (k + 1) := by
    intro k _
    simp only [hσdef]
    have : ((k : ℝ) + 1) / (r + 2) < ((k + 1 : ℕ) + 1 : ℝ) / (r + 2) := by
      rw [div_lt_div_iff_of_pos_right hr2]; push_cast; linarith
    nlinarith [sub_pos.2 hlh]
  have hσlo : lo < σ 0 := by
    simp only [hσdef]; push_cast
    have : (0 : ℝ) < (0 + 1) / (r + 2) := by positivity
    nlinarith [sub_pos.2 hlh]
  have hσhi : σ r < hi := by
    simp only [hσdef]
    have : ((r : ℝ) + 1) / (r + 2) < 1 := by rw [div_lt_one hr2]; linarith
    nlinarith [sub_pos.2 hlh]
  set S := stepsOfCells r σ M col
  have hseg : ∀ k < r, ∀ μ ∈ Icc (0 : ℝ) 1,
      0 < (blk h ((1 - μ) • M k + μ • M (k + 1)) L).det := fun k hk μ hμ => by
    rw [blk_lineMap_left]
    exact det_pos_lineMap_of_eqOff (blk_eqOff_left h (hcol k hk) _) (hdet k hk.le)
      (hdet (k + 1) hk) hμ.1 hμ.2
  have hmar : ∀ k : Fin r, ∃ C, 0 ≤ C ∧ ∀ μ ∈ Icc (0 : ℝ) 1, ∀ z w,
      ‖z‖ + ‖w‖ ≤ C * ‖((1 - μ) • M k + μ • M (k + 1)) *ᵥ z + L *ᵥ w‖ := fun k =>
    exists_blk_margin h isCompact_Icc (N := fun μ => (1 - μ) • M k + μ • M (k + 1))
      (L := fun _ => L) (by fun_prop) continuousOn_const fun μ hμ => (hseg k k.2 μ hμ).ne'
  choose Ck hCk hCkb using hmar
  refine ⟨S, hM0, ?_, fun k => ⟨?_, ?_, ?_⟩, ?_, ∑ k, Ck k,
    Finset.sum_nonneg fun k _ => hCk k, ?_⟩
  · have := mix_stepsOfCells (σ := σ) hcol (show r - 1 < r by omega) (fun _ => 1)
      (fun _ _ => rfl) (fun k' hk' => absurd hk' (by omega))
    rw [sub_self, zero_smul, zero_add, one_smul, Nat.sub_add_cancel hr, hMr] at this
    exact this
  · change lo < σ k + (σ (k + 1) - σ k) / 3
    have := hσ k k.2
    have h0 : σ 0 ≤ σ k := le_of_chain hσ (Nat.zero_le _) k.2.le
    linarith
  · change σ k + (σ (k + 1) - σ k) / 3 < σ k + 2 * (σ (k + 1) - σ k) / 3
    have := hσ k k.2
    linarith
  · change σ k + 2 * (σ (k + 1) - σ k) / 3 < hi
    have := hσ k k.2
    have h1 : σ (k + 1) ≤ σ r := le_of_chain hσ (Nat.succ_le_of_lt k.2) le_rfl
    linarith
  · intro s N hN
    obtain ⟨k, hk, μ, hμ, rfl⟩ := frames_stepsOfCells hr hσ hcol s N hN
    exact hseg k hk μ hμ
  · intro s N hN z w
    obtain ⟨k, hk, μ, hμ, rfl⟩ := frames_stepsOfCells hr hσ hcol s N hN
    have h2 : Ck ⟨k, hk⟩ ≤ ∑ k, Ck k :=
      Finset.single_le_sum (f := Ck) (fun k _ => hCk k) (Finset.mem_univ _)
    exact (hCkb ⟨k, hk⟩ μ hμ z w).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

namespace Steps

/-- **Injective frames give an injective displacement on the unit box.** -/
theorem injOn_disp {S : Steps d p} (hab : ∀ k, S.a k < S.b k) {s : ℝ}
    (hN : ∀ N ∈ S.frames s, ∀ z, N *ᵥ z = 0 → z = 0) :
    InjOn (S.disp s) {z | ∀ i, |z i| ≤ 1} := by
  intro z hz z' hz' heq
  obtain ⟨N, hNm, hsub⟩ := S.exists_disp_sub hab s hz hz'
  rw [heq, sub_self] at hsub
  exact (sub_eq_zero.1 (hN N hNm _ hsub.symm)).symm

end Steps

end AdmissiblePrescribable
