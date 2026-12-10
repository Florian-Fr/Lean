module

public import AdmissiblePrescribable.PLTop.Whitney.Collar
public import AdmissiblePrescribable.PLTop.Whitney.WallFrame
public import AdmissiblePrescribable.PLTop.PLKit.StepFrame

@[expose] public section

/-!
# The push-off frame along the path (C2♭)

A *cell chain* is a partition `0 = σ 0 < σ 1 < ⋯ < σ R = 1` of the path parameter, frames
`M 0, …, M R` (consecutive ones differ in one column), and for each cell `[σ k, σ (k+1)]` a local
two-piece structure of `G` on a ball containing `γ` of the cell, whose two linear parts differ by
rank one and are complementary (with positive orientation) to `M k` and `M (k+1)`.

`collar_of_cells`: the step frame that performs the step `M k → M (k+1)` in the middle third of
cell `k` makes the pushed collar miss `G(K)`.
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace AdmissiblePrescribable

variable {p q d : ℕ}

/-- The data of one cell: a ball and a two-piece structure of `G` on it. -/
structure CellData (d q : ℕ) where
  c : Fin q → ℝ
  r : ℝ
  φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ
  A₁ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)
  A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)

/-- The linear part of an affine map of coordinate spaces, as a matrix. -/
def linMat {m n : ℕ} (A : (Fin m → ℝ) →ᴬ[ℝ] (Fin n → ℝ)) : Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.toMatrix' (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)).linear

/-- A cell `[s₀, s₁]` with frames `M₀ → M₁` is good. -/
structure CellGood (h : p + q = d) (G : (Fin q → ℝ) → Fin d → ℝ) (γ : ℝ → Fin q → ℝ)
    (s₀ s₁ : ℝ) (M₀ M₁ : Matrix (Fin d) (Fin p) ℝ) (C : CellData d q) : Prop where
  mem : ∀ s ∈ Icc s₀ s₁, γ s ∈ ball C.c C.r
  two : ∀ x ∈ ball C.c C.r, (C.φ x ≤ 0 → G x = C.A₁ x) ∧ (0 ≤ C.φ x → G x = C.A₂ x)
  rank : ∃ (δ : Fin d → ℝ) (ℓ : Fin q → ℝ), linMat C.A₂ = linMat C.A₁ + vecMulVec δ ℓ
  det₀₁ : 0 < (blk h M₀ (linMat C.A₁)).det
  det₀₂ : 0 < (blk h M₀ (linMat C.A₂)).det
  det₁₁ : 0 < (blk h M₁ (linMat C.A₁)).det
  det₁₂ : 0 < (blk h M₁ (linMat C.A₂)).det

theorem linMat_linMix (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)) (l : ℝ) :
    LinearMap.toMatrix' (Collar.linMix A₁ A₂ l) = (1 - l) • linMat A₁ + l • linMat A₂ := by
  simp [Collar.linMix, linMat, map_add, map_smul]

/-- In a good cell, every interpolated frame is complementary to every `L_λ`. -/
theorem CellGood.inj {h : p + q = d} {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}
    {s₀ s₁ : ℝ} {M₀ M₁ : Matrix (Fin d) (Fin p) ℝ} {C : CellData d q}
    (hc : CellGood h G γ s₀ s₁ M₀ M₁ C) {j : Fin p} (hj : EqOffCol M₀ M₁ j) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (z : Fin p → ℝ)
    (w : Fin q → ℝ)
    (hzw : ((1 - μ) • M₀ + μ • M₁) *ᵥ z + Collar.linMix C.A₁ C.A₂ l w = 0) : z = 0 := by
  obtain ⟨δ, ℓ, hδ⟩ := hc.rank
  have hL : (1 - l) • linMat C.A₁ + l • linMat C.A₂ = linMat C.A₁ + l • vecMulVec δ ℓ := by
    rw [hδ, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  have hpos : ∀ M, 0 < (blk h M (linMat C.A₁)).det → 0 < (blk h M (linMat C.A₂)).det →
      0 < (blk h M (linMat C.A₁ + l • vecMulVec δ ℓ)).det := by
    intro M h1 h2
    rw [hδ] at h2
    exact det_blk_mix_pos h h1 h2 hl.1 hl.2
  have hdet : 0 < (blk h ((1 - μ) • M₀ + μ • M₁) (linMat C.A₁ + l • vecMulVec δ ℓ)).det := by
    rw [blk_lineMap_left]
    exact det_pos_lineMap_of_eqOff (blk_eqOff_left h hj _) (hpos _ hc.det₀₁ hc.det₀₂)
      (hpos _ hc.det₁₁ hc.det₁₂) hμ.1 hμ.2
  have hw : Collar.linMix C.A₁ C.A₂ l w = (linMat C.A₁ + l • vecMulVec δ ℓ) *ᵥ w := by
    rw [← hL, ← linMat_linMix, LinearMap.toMatrix'_mulVec]
  rw [hw] at hzw
  exact (eq_zero_of_det_blk_ne_zero h hdet.ne' hzw).1

/-- The step frame of a cell chain: step `k` in the middle third of cell `k`. -/
def stepsOfCells (R : ℕ) (σ : ℕ → ℝ) (M : ℕ → Matrix (Fin d) (Fin p) ℝ) (col : ℕ → Fin p) :
    Steps d p where
  n := R
  N₀ := M 0
  col k := col k
  w k a := M (k + 1) a (col k) - M k a (col k)
  a k := σ k + (σ (k + 1) - σ k) / 3
  b k := σ k + 2 * (σ (k + 1) - σ k) / 3

theorem colMat_eq_sub {M M' : Matrix (Fin d) (Fin p) ℝ} {j : Fin p} (hj : EqOffCol M M' j) :
    colMat j (fun a => M' a j - M a j) = M' - M := by
  ext a b
  by_cases hb : b = j
  · subst hb; simp [colMat]
  · simp [colMat, hb, hj a b hb]

theorem sum_fin_telescope {E : Type*} [AddCommGroup E] [Module ℝ E] {R k : ℕ} (hk : k < R)
    (μ : Fin R → ℝ) (h1 : ∀ k' : Fin R, (k' : ℕ) < k → μ k' = 1)
    (h0 : ∀ k' : Fin R, k < (k' : ℕ) → μ k' = 0) (M : ℕ → E) :
    ∑ k' : Fin R, μ k' • (M (k' + 1) - M k') = (M k - M 0) + μ ⟨k, hk⟩ • (M (k + 1) - M k) := by
  classical
  set D : ℕ → E := fun i => M (i + 1) - M i
  have hterm : ∀ k' : Fin R, μ k' • D k' =
      (if (k' : ℕ) < k then D k' else 0) + (if (k' : ℕ) = k then μ ⟨k, hk⟩ • D k' else 0) := by
    intro k'
    rcases lt_trichotomy (k' : ℕ) k with hlt | heq | hgt
    · simp [hlt, hlt.ne, h1 k' hlt]
    · have : k' = ⟨k, hk⟩ := Fin.ext heq
      subst this
      simp
    · simp [hgt.ne', not_lt.2 hgt.le, h0 k' hgt]
  change ∑ k' : Fin R, μ k' • D k' = _
  rw [Finset.sum_congr rfl fun k' _ => hterm k', Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun i => if i < k then D i else 0),
    Fin.sum_univ_eq_sum_range (fun i => if i = k then μ ⟨k, hk⟩ • D i else 0),
    Finset.sum_ite_eq' (Finset.range R) k, ite_eq_left (Finset.mem_range.2 hk),
    ← Finset.sum_filter, show (Finset.range R).filter (· < k) = Finset.range k by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    Finset.sum_range_sub (fun i => M i) k]

/-- The mixture with the first `k` steps done and step `k` at `μ k`. -/
theorem mix_stepsOfCells {R : ℕ} {σ : ℕ → ℝ} {M : ℕ → Matrix (Fin d) (Fin p) ℝ}
    {col : ℕ → Fin p} (hcol : ∀ k < R, EqOffCol (M k) (M (k + 1)) (col k)) {k : ℕ} (hk : k < R)
    (μ : Fin R → ℝ) (h1 : ∀ k' : Fin R, (k' : ℕ) < k → μ k' = 1)
    (h0 : ∀ k' : Fin R, k < (k' : ℕ) → μ k' = 0) :
    (stepsOfCells R σ M col).mix μ = (1 - μ ⟨k, hk⟩) • M k + μ ⟨k, hk⟩ • M (k + 1) := by
  change M 0 + ∑ k' : Fin R, μ k' • colMat (col k') (fun a => M (k' + 1) a (col k') -
    M k' a (col k')) = _
  rw [Finset.sum_congr rfl fun k' _ => by rw [colMat_eq_sub (hcol k' k'.2)],
    sum_fin_telescope hk μ h1 h0 M]
  simp only [smul_sub, sub_smul, one_smul]
  abel

theorem le_of_chain {σ : ℕ → ℝ} {R : ℕ} (hσ : ∀ k < R, σ k < σ (k + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ R) : σ i ≤ σ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hσ j (by omega)).le

theorem exists_cell {σ : ℕ → ℝ} {R : ℕ} (hR : 0 < R) {s : ℝ}
    (hs : s ∈ Icc (σ 0) (σ R)) : ∃ k < R, s ∈ Icc (σ k) (σ (k + 1)) := by
  classical
  set k := Nat.findGreatest (fun k => σ k ≤ s) (R - 1)
  have hk : σ k ≤ s := Nat.findGreatest_spec (P := fun k => σ k ≤ s) (Nat.zero_le _) hs.1
  have hkR : k ≤ R - 1 := Nat.findGreatest_le _
  refine ⟨k, by omega, hk, ?_⟩
  by_cases hk1 : k + 1 ≤ R - 1
  · by_contra hlt
    exact Nat.findGreatest_is_greatest (P := fun k => σ k ≤ s) (Nat.lt_succ_self k) hk1
      (le_of_lt (not_le.1 hlt))
  · have : k + 1 = R := by omega
    rw [this]
    exact hs.2

/-- **The pushed collar of a cell chain misses `G(K)`.** -/
theorem collar_of_cells (h : p + q = d) {G : (Fin q → ℝ) → Fin d → ℝ} {K : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hGc : ContinuousOn G K) (hinj : InjOn G K) {γ : ℝ → Fin q → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγK : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K) {R : ℕ}
    {σ : ℕ → ℝ} {M : ℕ → Matrix (Fin d) (Fin p) ℝ} {col : ℕ → Fin p} {C : ℕ → CellData d q}
    (hσ0 : σ 0 = 0) (hσR : σ R = 1) (hσ : ∀ k < R, σ k < σ (k + 1))
    (hcol : ∀ k < R, EqOffCol (M k) (M (k + 1)) (col k))
    (hcell : ∀ k < R, CellGood h G γ (σ k) (σ (k + 1)) (M k) (M (k + 1)) (C k)) :
    (∀ k : Fin (stepsOfCells R σ M col).n, 0 < (stepsOfCells R σ M col).a k ∧
      (stepsOfCells R σ M col).a k < (stepsOfCells R σ M col).b k ∧
      (stepsOfCells R σ M col).b k < 1) ∧
    ∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Fin p → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ → (∀ i, |z i| ≤ 1) →
      ∀ v ∈ K, G v ≠ G (γ s) + (stepsOfCells R σ M col).disp s z := by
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
  have hσ01 : ∀ k < R, 0 ≤ σ k ∧ σ (k + 1) ≤ 1 := fun k hk =>
    ⟨hσ0 ▸ le_of_chain hσ (Nat.zero_le k) hk.le, hσR ▸ le_of_chain hσ (show k + 1 ≤ R by omega) le_rfl⟩
  have hab : ∀ k : Fin S.n, S.a k < S.b k := fun k => (haR k k.2).2.1
  refine ⟨fun k => ⟨?_, hab k, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (hσ01 k k.2).1 (haR k k.2).1
  · exact lt_of_lt_of_le (haR k k.2).2.2 (hσ01 k k.2).2
  obtain ⟨Cb, hCb0, hCb⟩ := S.exists_bound
  set 𝓜 : ℝ → Set ((Fin p → ℝ) →L[ℝ] (Fin d → ℝ)) := fun s =>
    (fun M : Matrix (Fin d) (Fin p) ℝ => LinearMap.toContinuousLinearMap (Matrix.toLin' M)) ''
      S.frames s
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ M ∈ 𝓜 s, ‖M‖ ≤ Cb := by
    rintro s - _ ⟨M, ⟨μ, hμ, -, -, rfl⟩, rfl⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hCb0 fun z => ?_
    simpa using hCb μ hμ z
  have hloc : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∃ r > 0, ∃ (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ)
      (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)),
      (∀ x ∈ ball (γ s₀) r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
      ∀ᶠ s in 𝓝[Icc 0 1] s₀, ∀ M ∈ 𝓜 s, ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w,
        M z + Collar.linMix A₁ A₂ l w = 0 → z = 0 := by
    intro s₀ hs₀
    obtain ⟨k, hk, hsk⟩ := exists_cell (σ := σ) hR (by rw [hσ0, hσR]; exact hs₀)
    have hc := hcell k hk
    have hmem := hc.mem s₀ hsk
    refine ⟨(C k).r - dist (γ s₀) (C k).c, sub_pos.2 (mem_ball.1 hmem), (C k).φ, (C k).A₁,
      (C k).A₂, fun x hx => hc.two x (ball_subset_ball' (by linarith [dist_comm (γ s₀) (C k).c]) hx),
      ?_⟩
    -- the frames near `s₀` interpolate `M k` and `M (k + 1)`
    set lo : ℝ := if k = 0 then σ 0 - 1 else bR (k - 1)
    set hi : ℝ := if k + 1 = R then σ R + 1 else aR (k + 1)
    have hlo : lo < σ k := by
      simp only [lo]
      split_ifs with h0
      · subst h0; linarith
      · have := (haR (k - 1) (by omega)).2.2
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at this
    have hhi : σ (k + 1) < hi := by
      simp only [hi]
      split_ifs with h0
      · rw [h0]; linarith
      · exact (haR (k + 1) (by omega)).1
    have hev : ∀ᶠ s in 𝓝[Icc 0 1] s₀, s ∈ Ioo lo hi :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [hsk.1]) (by linarith [hsk.2]))
    filter_upwards [hev] with s hs
    rintro _ ⟨M', ⟨μ, hμ, h1, h0, rfl⟩, rfl⟩ l hl z w hzw
    -- the weights
    have hμ1 : ∀ k' : Fin R, (k' : ℕ) < k → μ k' = 1 := by
      intro k' hk'
      refine h1 k' ?_
      change bR k' ≤ s
      have : bR k' ≤ lo := by
        have hk0 : k ≠ 0 := by omega
        simp only [lo, hk0, ite_false]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk') with he | hlt
        · rw [he]
        · exact ((haR k' k'.2).2.2.le.trans (le_of_chain hσ (by omega) (by omega))).trans
            (haR (k - 1) (by omega)).1.le |>.trans (haR (k - 1) (by omega)).2.1.le
      linarith [hs.1]
    have hμ0 : ∀ k' : Fin R, k < (k' : ℕ) → μ k' = 0 := by
      intro k' hk'
      refine h0 k' ?_
      change s ≤ aR k'
      have : hi ≤ aR k' := by
        have hk1 : k + 1 ≠ R := by omega
        simp only [hi, hk1, ite_false]
        rcases eq_or_lt_of_le (show k + 1 ≤ k' by omega) with he | hlt
        · rw [he]
        · exact (haR (k + 1) (by omega)).2.1.le.trans ((haR (k + 1) (by omega)).2.2.le.trans
            ((le_of_chain hσ (by omega) (by omega)).trans (haR k' k'.2).1.le))
      linarith [hs.2]
    have hmix := mix_stepsOfCells (σ := σ) hcol hk μ hμ1 hμ0
    refine hc.inj (hcol k hk) (hμ ⟨k, hk⟩) hl z w ?_
    have e : S.mix μ = (1 - μ ⟨k, hk⟩) • M k + μ ⟨k, hk⟩ • M (k + 1) := hmix
    rw [← e]
    simpa using hzw

  obtain ⟨r₀, hr₀, hcollar⟩ := Collar.collar (Z := Fin p → ℝ) hK hGc hinj isCompact_Icc hγ hγK
    hbd hloc
  refine ⟨r₀, hr₀, fun s hs z hz hzr hz1 v hv => ?_⟩
  obtain ⟨M, hM, hdisp⟩ := S.disp_mem hab s hz1
  rw [hdisp]
  simpa using hcollar s hs _ ⟨M, hM, rfl⟩ z hz hzr v hv

end AdmissiblePrescribable
