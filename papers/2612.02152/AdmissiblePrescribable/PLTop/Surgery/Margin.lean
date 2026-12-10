module

public import AdmissiblePrescribable.PLTop.Whitney.CellList

@[expose] public section

/-!
# The uniform local margin of a thin tube (C1♭)

`injective_thin_tube` (`Surgery/TubeInj.lean`) needs a *uniform local margin*: two base points
`b, b'` near the path `γ` at distance `< ρ` satisfy `G b' - G b = L (b' - b)` for a linear `L`
such that `‖w‖ + ‖z‖ ≤ C' ‖L w + M z‖` for every frame `M` that the displacement uses at `σ b'`.

* `exists_mulVec_margin`: a continuous family of invertible matrices over a compact set has
  uniformly bounded inverses (in the form `‖v‖ ≤ C ‖A x v‖`).
* `CellGood.exists_margin`: in a good cell, the blocks `[(1-μ) M₀ + μ M₁ | L_l]`,
  `μ, l ∈ [0, 1]`, have this uniformly.
* `local_of_cells`: along a good cell chain, with a continuous `π` such that `π (γ s) = s`, a
  Lebesgue number of the cover of `γ [0, 1]` by the cells (cut down by `π` to the frame window of
  each cell) gives balls `B(γ s, η)` inside two-piece balls of `G`, with a uniform margin.
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace AdmissiblePrescribable

/-- **A compact family of invertible matrices has uniformly bounded inverses.** -/
theorem exists_mulVec_margin {P : Type*} [TopologicalSpace P] {n : Type*} [Fintype n]
    [DecidableEq n] {K : Set P} (hK : IsCompact K) {A : P → Matrix n n ℝ}
    (hA : ContinuousOn A K) (hdet : ∀ x ∈ K, (A x).det ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : n → ℝ, ‖v‖ ≤ C * ‖A x *ᵥ v‖ := by
  set S : Set (n → ℝ) := sphere 0 1
  have hS : IsCompact S := isCompact_sphere 0 1
  set f : P × (n → ℝ) → ℝ := fun x => ‖A x.1 *ᵥ x.2‖
  have hf : ContinuousOn f (K ×ˢ S) := by
    refine continuous_norm.comp_continuousOn ?_
    have h1 : ContinuousOn (fun x : P × (n → ℝ) => (A x.1, x.2)) (K ×ˢ S) :=
      (hA.comp continuousOn_fst fun x (hx : x ∈ K ×ˢ S) => hx.1).prodMk continuousOn_snd
    have h2 : Continuous fun y : Matrix n n ℝ × (n → ℝ) => y.1 *ᵥ y.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    exact h2.comp_continuousOn h1
  rcases (K ×ˢ S).eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · exfalso
      have : (x, ‖v‖⁻¹ • v) ∈ K ×ˢ S := ⟨hx, by
        simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
      rw [he] at this
      exact this
  obtain ⟨y, hy, hmin⟩ := (hK.prod hS).exists_isMinOn hne hf
  have hc : 0 < f y := by
    refine norm_pos_iff.2 fun h0 => ?_
    have hy2 : y.2 ≠ 0 := by
      intro h; have := hy.2; simp [S, h] at this
    have hu : IsUnit (A y.1) := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hdet _ hy.1))
    exact hy2 (mulVec_injective_iff_isUnit.2 hu (by rw [h0, mulVec_zero]))
  refine ⟨(f y)⁻¹, inv_nonneg.2 hc.le, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : (x, ‖v‖⁻¹ • v) ∈ K ×ˢ S := ⟨hx, by
    simp [S, norm_smul, inv_mul_cancel₀ hnv.ne']⟩
  have h1 : f y ≤ f (x, ‖v‖⁻¹ • v) := isMinOn_iff.1 hmin _ hmem
  simp only [f, mulVec_smul, norm_smul, norm_inv, norm_norm] at h1
  rw [le_inv_mul_iff₀ hnv] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith [mul_comm (f y) ‖v‖]

variable {p q d : ℕ}

/-- The two halves of a block vector are bounded by it. -/
theorem norm_add_norm_le_blk (h : p + q = d) (z : Fin p → ℝ) (w : Fin q → ℝ) :
    ‖z‖ + ‖w‖ ≤ 2 * ‖Sum.elim z w ∘ blkEquiv h‖ := by
  have hz : ‖z‖ ≤ ‖Sum.elim z w ∘ blkEquiv h‖ := by
    refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun i => ?_
    have := norm_le_pi_norm (Sum.elim z w ∘ blkEquiv h) ((blkEquiv h).symm (Sum.inl i))
    simpa using this
  have hw : ‖w‖ ≤ ‖Sum.elim z w ∘ blkEquiv h‖ := by
    refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun i => ?_
    have := norm_le_pi_norm (Sum.elim z w ∘ blkEquiv h) ((blkEquiv h).symm (Sum.inr i))
    simpa using this
  linarith

/-- **Block margin.** A compact family of blocks `[N x | L x]` with nonzero determinants gives
`‖z‖ + ‖w‖ ≤ C ‖N x z + L x w‖` uniformly. -/
theorem exists_blk_margin (h : p + q = d) {P : Type*} [TopologicalSpace P] {K : Set P}
    (hK : IsCompact K) {N : P → Matrix (Fin d) (Fin p) ℝ} {L : P → Matrix (Fin d) (Fin q) ℝ}
    (hN : ContinuousOn N K) (hL : ContinuousOn L K) (hdet : ∀ x ∈ K, (blk h (N x) (L x)).det ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ z w, ‖z‖ + ‖w‖ ≤ C * ‖N x *ᵥ z + L x *ᵥ w‖ := by
  have hc : ContinuousOn (fun x => blk h (N x) (L x)) K := by
    have : Continuous fun NL : Matrix (Fin d) (Fin p) ℝ × Matrix (Fin d) (Fin q) ℝ =>
        blk h NL.1 NL.2 := by
      unfold blk
      refine Continuous.matrix_submatrix ?_ id (blkEquiv h)
      refine continuous_pi fun i => continuous_pi fun j => ?_
      rcases j with j | j
      · simp only [fromCols_apply_inl]
        exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
      · simp only [fromCols_apply_inr]
        exact (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    exact this.comp_continuousOn (hN.prodMk hL)
  obtain ⟨C, hC, hb⟩ := exists_mulVec_margin hK hc hdet
  refine ⟨2 * C, by positivity, fun x hx z w => ?_⟩
  have := hb x hx (Sum.elim z w ∘ blkEquiv h)
  rw [blk_mulVec] at this
  calc ‖z‖ + ‖w‖ ≤ 2 * ‖Sum.elim z w ∘ blkEquiv h‖ := norm_add_norm_le_blk h z w
    _ ≤ 2 * (C * ‖N x *ᵥ z + L x *ᵥ w‖) := by gcongr
    _ = _ := by ring

/-- **Margin in a good cell.** The blocks `[(1-μ) M₀ + μ M₁ | (1-l) L₁ + l L₂]`, `μ, l ∈ [0, 1]`,
are uniformly invertible. -/
theorem CellGood.exists_margin {h : p + q = d} {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}
    {s₀ s₁ : ℝ} {M₀ M₁ : Matrix (Fin d) (Fin p) ℝ} {C : CellData d q}
    (hc : CellGood h G γ s₀ s₁ M₀ M₁ C) {j : Fin p} (hj : EqOffCol M₀ M₁ j) :
    ∃ C', 0 ≤ C' ∧ ∀ μ ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w, ‖z‖ + ‖w‖ ≤
      C' * ‖((1 - μ) • M₀ + μ • M₁) *ᵥ z + ((1 - l) • linMat C.A₁ + l • linMat C.A₂) *ᵥ w‖ := by
  obtain ⟨δ, ℓ, hδ⟩ := hc.rank
  have hL : ∀ l : ℝ, (1 - l) • linMat C.A₁ + l • linMat C.A₂ =
      linMat C.A₁ + l • vecMulVec δ ℓ := fun l => by
    rw [hδ, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  have hdet : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (blk h ((1 - x.1) • M₀ + x.1 • M₁) ((1 - x.2) • linMat C.A₁ + x.2 • linMat C.A₂)).det ≠
        0 := by
    rintro ⟨μ, l⟩ ⟨hμ, hl⟩
    have hpos : ∀ M, 0 < (blk h M (linMat C.A₁)).det → 0 < (blk h M (linMat C.A₂)).det →
        0 < (blk h M (linMat C.A₁ + l • vecMulVec δ ℓ)).det := by
      intro M h1 h2
      rw [hδ] at h2
      exact det_blk_mix_pos h h1 h2 hl.1 hl.2
    refine ne_of_gt ?_
    dsimp only
    rw [hL, blk_lineMap_left]
    exact det_pos_lineMap_of_eqOff (blk_eqOff_left h hj _) (hpos _ hc.det₀₁ hc.det₀₂)
      (hpos _ hc.det₁₁ hc.det₁₂) hμ.1 hμ.2
  obtain ⟨C', hC', hb⟩ := exists_blk_margin h (isCompact_Icc.prod isCompact_Icc)
    (N := fun x : ℝ × ℝ => (1 - x.1) • M₀ + x.1 • M₁)
    (L := fun x : ℝ × ℝ => (1 - x.2) • linMat C.A₁ + x.2 • linMat C.A₂)
    (by fun_prop) (by fun_prop) hdet
  exact ⟨C', hC', fun μ hμ l hl z w => hb (μ, l) ⟨hμ, hl⟩ z w⟩

/-- **The uniform local structure along a good cell chain.** Let `π` be continuous with
`π (γ s) = s` on `[0, 1]`. Then there are `η > 0` and `C'` such that each ball `B(γ s, η)` lies
in a ball on which `G` is two affine maps `A₁`, `A₂` across a wall, and
`‖w‖ + ‖z‖ ≤ C' ‖L_l w + N z‖` for every `L_l = (1 - l) A₁ + l A₂`, `l ∈ [0, 1]`, and every frame
`N` that the step frame of the chain uses at `π x`, `x ∈ B(γ s, η)`. -/
theorem local_of_cells (h : p + q = d) {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) {R : ℕ} {σ : ℕ → ℝ} {M : ℕ → Matrix (Fin d) (Fin p) ℝ}
    {col : ℕ → Fin p} {C : ℕ → CellData d q}
    (hσ0 : σ 0 = 0) (hσR : σ R = 1) (hσ : ∀ k < R, σ k < σ (k + 1))
    (hcol : ∀ k < R, EqOffCol (M k) (M (k + 1)) (col k))
    (hcell : ∀ k < R, CellGood h G γ (σ k) (σ (k + 1)) (M k) (M (k + 1)) (C k))
    {π : (Fin q → ℝ) → ℝ} (hπ : Continuous π) (hπγ : ∀ s ∈ Icc (0 : ℝ) 1, π (γ s) = s) :
    ∃ η > 0, ∃ C', 0 ≤ C' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c : Fin q → ℝ) (r : ℝ)
      (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ) (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)),
      ball (γ s) η ⊆ ball c r ∧
      (∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
      ∀ x ∈ ball (γ s) η, ∀ N ∈ (stepsOfCells R σ M col).frames (π x), ∀ l ∈ Icc (0 : ℝ) 1,
        ∀ z w, ‖w‖ + ‖z‖ ≤ C' * ‖((1 - l) • linMat A₁ + l • linMat A₂) *ᵥ w + N *ᵥ z‖ := by
  classical
  set S := stepsOfCells R σ M col with hS
  have hR : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0; rw [hσ0] at hσR; norm_num at hσR
    · exact h0
  set aR : ℕ → ℝ := fun k => σ k + (σ (k + 1) - σ k) / 3
  set bR : ℕ → ℝ := fun k => σ k + 2 * (σ (k + 1) - σ k) / 3
  have haR : ∀ k < R, σ k < aR k ∧ aR k < bR k ∧ bR k < σ (k + 1) := by
    intro k hk
    have := hσ k hk
    refine ⟨?_, ?_, ?_⟩ <;> simp only [aR, bR] <;> linarith
  -- the frame window of cell `k`
  set lo : ℕ → ℝ := fun k => if k = 0 then σ 0 - 1 else bR (k - 1)
  set hi : ℕ → ℝ := fun k => if k + 1 = R then σ R + 1 else aR (k + 1)
  have hlo : ∀ k < R, lo k < σ k := by
    intro k hk
    simp only [lo]
    split_ifs with h0
    · subst h0; linarith
    · have := (haR (k - 1) (by omega)).2.2
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at this
  have hhi : ∀ k < R, σ (k + 1) < hi k := by
    intro k hk
    simp only [hi]
    split_ifs with h0
    · rw [h0]; linarith
    · exact (haR (k + 1) (by omega)).1
  -- in the window of cell `k`, the frames interpolate `M k` and `M (k + 1)`
  have hwin : ∀ k (hk : k < R), ∀ t ∈ Ioo (lo k) (hi k), ∀ N ∈ S.frames t,
      ∃ μ ∈ Icc (0 : ℝ) 1, N = (1 - μ) • M k + μ • M (k + 1) := by
    intro k hk t ht N hN
    obtain ⟨μ, hμ, h1, h0, rfl⟩ := hN
    have hμ1 : ∀ k' : Fin R, (k' : ℕ) < k → μ k' = 1 := by
      intro k' hk'
      refine h1 k' ?_
      change bR k' ≤ t
      have : bR k' ≤ lo k := by
        have hk0 : k ≠ 0 := by omega
        simp only [lo, hk0, ite_false]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk') with he | hlt
        · rw [he]
        · exact ((haR k' k'.2).2.2.le.trans (le_of_chain hσ (by omega) (by omega))).trans
            (haR (k - 1) (by omega)).1.le |>.trans (haR (k - 1) (by omega)).2.1.le
      linarith [ht.1]
    have hμ0 : ∀ k' : Fin R, k < (k' : ℕ) → μ k' = 0 := by
      intro k' hk'
      refine h0 k' ?_
      change t ≤ aR k'
      have : hi k ≤ aR k' := by
        have hk1 : k + 1 ≠ R := by omega
        simp only [hi, hk1, ite_false]
        rcases eq_or_lt_of_le (show k + 1 ≤ k' by omega) with he | hlt
        · rw [he]
        · exact (haR (k + 1) (by omega)).2.1.le.trans ((haR (k + 1) (by omega)).2.2.le.trans
            ((le_of_chain hσ (by omega) (by omega)).trans (haR k' k'.2).1.le))
      linarith [ht.2]
    exact ⟨μ ⟨k, hk⟩, hμ ⟨k, hk⟩, mix_stepsOfCells (σ := σ) hcol hk μ hμ1 hμ0⟩
  -- the cover of the path by the cells, cut down to their windows
  set O : Fin R → Set (Fin q → ℝ) := fun k =>
    ball (C k).c (C k).r ∩ π ⁻¹' Ioo (lo k) (hi k) with hOdef
  have hO : ∀ k, IsOpen (O k) := fun k => isOpen_ball.inter (isOpen_Ioo.preimage hπ)
  have hcov : γ '' Icc 0 1 ⊆ ⋃ k, O k := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨k, hk, hsk⟩ := exists_cell (σ := σ) hR (by rw [hσ0, hσR]; exact hs)
    refine mem_iUnion.2 ⟨⟨k, hk⟩, (hcell k hk).mem s hsk, ?_⟩
    change π (γ s) ∈ Ioo (lo k) (hi k)
    rw [hπγ s hs]
    exact ⟨(hlo k hk).trans_le hsk.1, hsk.2.trans_lt (hhi k hk)⟩
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.image_of_continuousOn hγ) hO hcov
  -- the margin constants of the cells
  have hmar : ∀ k : Fin R, ∃ C', 0 ≤ C' ∧ ∀ μ ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w,
      ‖z‖ + ‖w‖ ≤ C' * ‖((1 - μ) • M k + μ • M (k + 1)) *ᵥ z +
        ((1 - l) • linMat (C k).A₁ + l • linMat (C k).A₂) *ᵥ w‖ :=
    fun k => (hcell k k.2).exists_margin (hcol k k.2)
  choose Ck hCk hCkb using hmar
  refine ⟨η, hη, ∑ k, Ck k, Finset.sum_nonneg fun k _ => hCk k, fun s hs => ?_⟩
  obtain ⟨k, hk⟩ := hleb _ ⟨s, hs, rfl⟩
  refine ⟨(C k).c, (C k).r, (C k).φ, (C k).A₁, (C k).A₂, fun x hx => (hk hx).1,
    (hcell k k.2).two, fun x hx N hN l hl z w => ?_⟩
  obtain ⟨μ, hμ, rfl⟩ := hwin k k.2 _ (hk hx).2 N hN
  have h1 := hCkb k μ hμ l hl z w
  have h2 : Ck k ≤ ∑ k, Ck k :=
    Finset.single_le_sum (f := Ck) (fun k _ => hCk k) (Finset.mem_univ k)
  calc ‖w‖ + ‖z‖ = ‖z‖ + ‖w‖ := add_comm _ _
    _ ≤ Ck k * _ := h1
    _ ≤ (∑ k, Ck k) * _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = _ := by rw [add_comm]

end AdmissiblePrescribable
