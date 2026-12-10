module

public import AdmissiblePrescribable.PLTop.Surgery.Par.PushChain

@[expose] public section

/-!
# The tracking chain (C1♭ for `q = d − 2`)

`Push.exists_chainOK_track`: `exists_chainOK` (`Whitney/CellExist.lean`), with the first column of
every frame within `ε` of a continuous target `t(s)` on its cell. The proof follows that of
`exists_chainOK`:
single-sheet parameters `τ i` near `i / N`, coarse two-piece cells between them, transitions
around them. The differences:
* the cover: a point `s*` carries a wall frame `[t(s*) | W*]` (`exists_wall_frame_col`), and its
  cover set is where `γ` stays in the two-piece ball and `det [t(u) | W* | L_i] > 0`;
* the mesh is also finer than the uniform continuity modulus of `t` for `ε`;
* the coarse cell `i` has the frame `[t(τ i) | W*_i]`; the transition at `τ i` changes the first
  column from `t(τ (i − 1))` to `t(τ i)` and then the rest (`exists_chainOK_transition_col`).
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

namespace Push

variable {d q n : ℕ} {h : n + 1 + q = d} {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}

/-- **A good cell chain whose first column tracks `t`.** -/
theorem exists_chainOK_track (hn : 0 < n) (h' : n + (q + 1) = d) {K : Set (Fin q → ℝ)}
    (hγc : Continuous γ) {t : ℝ → Fin d → ℝ} (htc : Continuous t)
    (hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c : Fin q → ℝ) (r : ℝ) (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ)
      (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < r ∧ γ s ∈ ball c r ∧ ball c r ⊆ K ∧
        φ c = 0 ∧ (∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
        ∀ l ∈ Icc (0 : ℝ) 1,
          Function.Injective (consCol (t s) ((1 - l) • linMat A₁ + l • linMat A₂)).mulVec)
    (hdense : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ s ∈ Ioo a b, ∃ ρ > 0,
      ∃ A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ), ∀ x ∈ ball (γ s) ρ, G x = A x)
    {A₀ A₁ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁)
    (hA₀ : ∀ x ∈ ball (γ 0) ρ₀, G x = A₀ x) (hA₁ : ∀ x ∈ ball (γ 1) ρ₁, G x = A₁ x)
    {P₀ P₁ : Matrix (Fin d) (Fin (n + 1)) ℝ} (hP₀ : 0 < (blk h P₀ (linMat A₀)).det)
    (hP₁ : 0 < (blk h P₁ (linMat A₁)).det) (hP₀t : col0 P₀ = t 0) (hP₁t : col0 P₁ = t 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l, ChainOK h G γ l 0 1 P₀ P₁ ∧
      ∀ cl ∈ l, ∀ s ∈ Icc cl.s₀ cl.s₁, ‖col0 cl.M₀ - t s‖ ≤ ε ∧ ‖col0 cl.M₁ - t s‖ ≤ ε := by
  classical
  -- a wall frame with first column `t s` at every point
  have hW : ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c : Fin q → ℝ) (r : ℝ) (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ)
      (B₁ B₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)) (W : Matrix (Fin d) (Fin n) ℝ), 0 < r ∧
      γ s ∈ ball c r ∧ ball c r ⊆ K ∧ φ c = 0 ∧
      (∀ x ∈ ball c r, (φ x ≤ 0 → G x = B₁ x) ∧ (0 ≤ φ x → G x = B₂ x)) ∧
      0 < (blk h (consCol (t s) W) (linMat B₁)).det ∧
      0 < (blk h (consCol (t s) W) (linMat B₂)).det := by
    intro s hs
    obtain ⟨c, r, φ, B₁, B₂, hr, hm, hK, hφ, htw, hinjl⟩ := hloc s hs
    obtain ⟨δ', ℓ, hδ⟩ := two_piece_rank hr htw hφ
    obtain ⟨W, h1, h2⟩ := exists_wall_frame_col hn h h' (t := t s) (L := linMat B₁) (δ := δ')
      (ℓ := ℓ) fun l hl => by
        have e : linMat B₁ + l • vecMulVec δ' ℓ = (1 - l) • linMat B₁ + l • linMat B₂ := by
          rw [hδ, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
        rw [e]; exact hinjl l hl
    exact ⟨c, r, φ, B₁, B₂, W, hr, hm, hK, hφ, htw, h1, hδ ▸ h2⟩
  choose! cc rr φφ B₁ B₂ WW hrr hmem hKK hφφ htwo hW1 hW2 using hW
  -- the cover and its Lebesgue number
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun s : Icc (0 : ℝ) 1 => γ ⁻¹' ball (cc s) (rr s) ∩
      {u | 0 < (blk h (consCol (t u) (WW s)) (linMat (B₁ s))).det ∧
        0 < (blk h (consCol (t u) (WW s)) (linMat (B₂ s))).det})
    (fun s => (isOpen_ball.preimage hγc).inter ((isOpen_lt continuous_const
      (continuous_det_consCol htc _ _)).inter (isOpen_lt continuous_const
      (continuous_det_consCol htc _ _))))
    (fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, hmem s hs, hW1 s hs, hW2 s hs⟩)
  -- uniform continuity of `t`
  obtain ⟨δu, hδu, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous htc.continuousOn) ε hε
  set δ₀ := min δ δu
  have hδ₀ : 0 < δ₀ := lt_min hδ hδu
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ₀)
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (div_pos two_pos hδ₀) hN
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNδ : 2 / (N : ℝ) < δ₀ := by
    rw [div_lt_iff₀ hNR]
    rw [div_lt_iff₀ hδ₀] at hN
    linarith
  have hNδ' : 2 / (N : ℝ) < δ := hNδ.trans_le (min_le_left _ _)
  have hNδu : 2 / (N : ℝ) < δu := hNδ.trans_le (min_le_right _ _)
  -- single-sheet points near `i / N`
  have hτex : ∀ i : ℕ, 0 < i → i < N → ∃ s ∈ Ioo ((i : ℝ) / N - 1 / (4 * N)) (i / N + 1 / (4 * N)),
      ∃ ρ > 0, ∃ A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ), ∀ x ∈ ball (γ s) ρ, G x = A x := by
    intro i hi0 hin
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
    have hin' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hin
    refine hdense _ _ ?_ ?_ ?_
    · rw [div_sub_div _ _ hNR.ne' (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    · have : (0 : ℝ) < 1 / (4 * N) := by positivity
      linarith
    · rw [div_add_div _ _ hNR.ne' (by positivity), div_le_one (by positivity)]
      nlinarith
  choose! τ' hτ' ρ' hρ' A' hA' using hτex
  set τ : ℕ → ℝ := fun i => if i = 0 then 0 else if i = N then 1 else τ' i
  set ρτ : ℕ → ℝ := fun i => if i = 0 then ρ₀ else if i = N then ρ₁ else ρ' i
  set Aτ : ℕ → (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ) :=
    fun i => if i = 0 then A₀ else if i = N then A₁ else A' i
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτN : τ N = 1 := by simp [τ, hN0.ne']
  have hρτ : ∀ i ≤ N, 0 < ρτ i := by
    intro i hi
    simp only [ρτ]
    split_ifs with h1 h2
    · exact hρ₀
    · exact hρ₁
    · exact hρ' i (Nat.pos_of_ne_zero h1) (lt_of_le_of_ne hi h2)
  have hAτ : ∀ i ≤ N, ∀ x ∈ ball (γ (τ i)) (ρτ i), G x = Aτ i x := by
    intro i hi
    simp only [τ, ρτ, Aτ]
    split_ifs with h1 h2
    · exact hA₀
    · exact hA₁
    · exact hA' i (Nat.pos_of_ne_zero h1) (lt_of_le_of_ne hi h2)
  have hτnear : ∀ i ≤ N, |τ i - i / N| ≤ 1 / (4 * N) := by
    intro i hi
    simp only [τ]
    split_ifs with h1 h2
    · subst h1; simp
    · subst h2; simp [hNR.ne']
    · have := hτ' i (Nat.pos_of_ne_zero h1) (lt_of_le_of_ne hi h2)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hgap : ∀ i < N, 1 / (2 * N) ≤ τ (i + 1) - τ i ∧ τ (i + 1) - τ i ≤ 3 / (2 * N) := by
    intro i hi
    have h1 := abs_le.1 (hτnear i hi.le)
    have h2 := abs_le.1 (hτnear (i + 1) hi)
    have e : ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / N := by
      push_cast; field_simp; ring
    have e2 : (1 : ℝ) / N = 2 * (1 / (4 * N)) + 1 / (2 * N) := by field_simp; ring
    have e3 : (3 : ℝ) / (2 * N) = 1 / N + 2 * (1 / (4 * N)) := by field_simp; ring
    constructor <;> linarith
  have hτI : ∀ i ≤ N, τ i ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hτ0]; exact ⟨le_rfl, zero_le_one⟩
    · constructor
      · have := hgap 0 hN0
        have hmono : ∀ j ≤ N, 0 < j → τ 1 ≤ τ j := by
          intro j hj hj0
          induction j, hj0 using Nat.le_induction with
          | base => exact le_rfl
          | succ j hj1 ih => exact (ih (by omega)).trans (by linarith [(hgap j (by omega)).1,
              (show (0 : ℝ) < 1 / (2 * N) by positivity)])
        rw [hτ0] at this
        linarith [hmono i hi hi0, (show (0 : ℝ) < 1 / (2 * N) by positivity)]
      · have hmono : ∀ j ≤ N, τ (N - j) ≤ 1 := by
          intro j hj
          induction j with
          | zero => simp [hτN]
          | succ j ih =>
            have := hgap (N - (j + 1)) (by omega)
            rw [show N - (j + 1) + 1 = N - j by omega] at this
            linarith [ih (by omega), (show (0 : ℝ) < 1 / (2 * N) by positivity)]
        have := hmono (N - i) (by omega)
        rwa [Nat.sub_sub_self hi] at this
  have h3N : (3 : ℝ) / (2 * N) < 2 / N := by
    rw [div_lt_div_iff₀ (by positivity) hNR]; nlinarith
  -- coarse cells: inside one cover set
  have hcell : ∀ i < N, ∃ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (τ i) (τ (i + 1)),
      γ u ∈ ball (cc s) (rr s) ∧ 0 < (blk h (consCol (t u) (WW s)) (linMat (B₁ s))).det ∧
        0 < (blk h (consCol (t u) (WW s)) (linMat (B₂ s))).det := by
    intro i hi
    obtain ⟨⟨s, hs⟩, hball⟩ := hleb (τ i) (hτI i hi.le)
    refine ⟨s, hs, fun u hu => ?_⟩
    have hu' : u ∈ ball (τ i) δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := (hgap i hi).2
      constructor <;> linarith [hu.1, hu.2]
    obtain ⟨h1, h2, h3⟩ := hball hu'
    exact ⟨h1, h2, h3⟩
  choose! sc hscI hsc using hcell
  -- the frames
  set T : ℕ → Fin d → ℝ := fun i => t (τ i)
  set Wc : ℕ → Matrix (Fin d) (Fin n) ℝ := fun i => WW (sc i)
  set R₀ : Matrix (Fin d) (Fin n) ℝ := fun a i => P₀ a i.succ
  set R₁ : Matrix (Fin d) (Fin n) ℝ := fun a i => P₁ a i.succ
  have hP₀e : P₀ = consCol (T 0) R₀ := by
    rw [show T 0 = t 0 by simp [T, hτ0], ← hP₀t]; exact eq_consCol P₀
  have hP₁e : P₁ = consCol (T N) R₁ := by
    rw [show T N = t 1 by simp [T, hτN], ← hP₁t]; exact eq_consCol P₁
  set FR : ℕ → Matrix (Fin d) (Fin (n + 1)) ℝ := fun i => if i = 0 then P₀ else
    if i = N + 1 then P₁ else consCol (T (i - 1)) (Wc (i - 1))
  set Wa : ℕ → Matrix (Fin d) (Fin n) ℝ := fun i => if i = 0 then R₀ else Wc (i - 1)
  set Wb : ℕ → Matrix (Fin d) (Fin n) ℝ := fun i => if i = N then R₁ else Wc i
  have hFRa : ∀ i ≤ N, FR i = consCol (T (i - 1)) (Wa i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [FR, Wa, hP₀e]
    · simp [FR, Wa, hi0.ne', show i ≠ N + 1 by omega]
  have hFRb : ∀ i ≤ N, FR (i + 1) = consCol (T i) (Wb i) := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hin
    · simp [FR, Wb, hP₁e]
    · simp [FR, Wb, show i ≠ N by omega]
  set Cl : ℕ → CellData d q := fun i => ⟨cc (sc i), rr (sc i), φφ (sc i), B₁ (sc i), B₂ (sc i)⟩
  -- positivity at the transitions
  have hpos : ∀ i ≤ N, 0 < (blk h (consCol (T (i - 1)) (Wa i)) (linMat (Aτ i))).det ∧
      0 < (blk h (consCol (T i) (Wa i)) (linMat (Aτ i))).det ∧
      0 < (blk h (consCol (T i) (Wb i)) (linMat (Aτ i))).det := by
    intro i hi
    -- the coarse cell `i` at `τ i`
    have hr : ∀ i < N, 0 < (blk h (consCol (T i) (Wc i)) (linMat (Aτ i))).det := by
      intro i hin
      obtain ⟨hm, h1, h2⟩ := hsc i hin (τ i) ⟨le_rfl, by linarith [(hgap i hin).1,
        (show (0 : ℝ) < 1 / (2 * N) by positivity)]⟩
      exact det_pos_of_single (C := Cl i) (htwo _ (hscI i hin)) h1 h2 hm (hρτ i hin.le)
        (hAτ i hin.le)
    -- the coarse cell `i - 1` at `τ i`, with first column `t u`, `u ∈ {τ (i-1), τ i}`
    have hl : ∀ i ≤ N, 0 < i → ∀ u ∈ ({τ (i - 1), τ i} : Set ℝ),
        0 < (blk h (consCol (t u) (Wc (i - 1))) (linMat (Aτ i))).det := by
      intro i hi hi0 u hu
      have hI : ∀ u ∈ ({τ (i - 1), τ i} : Set ℝ), u ∈ Icc (τ (i - 1)) (τ (i - 1 + 1)) := by
        rw [Nat.sub_add_cancel hi0]
        have := (hgap (i - 1) (by omega)).1
        rw [Nat.sub_add_cancel hi0] at this
        rintro u (rfl | rfl)
        · exact ⟨le_rfl, by linarith [(show (0 : ℝ) < 1 / (2 * N) by positivity)]⟩
        · exact ⟨by linarith [(show (0 : ℝ) < 1 / (2 * N) by positivity)], le_rfl⟩
      obtain ⟨-, h1, h2⟩ := hsc (i - 1) (by omega) u (hI u hu)
      obtain ⟨hm, -, -⟩ := hsc (i - 1) (by omega) (τ i) (hI _ (Or.inr rfl))
      exact det_pos_of_single (C := Cl (i - 1)) (htwo _ (hscI _ (by omega))) h1 h2 hm (hρτ i hi)
        (hAτ i hi)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h0 : 0 < (blk h (consCol (T 0) R₀) (linMat (Aτ 0))).det := by
        rw [← hP₀e]; simpa [Aτ] using hP₀
      refine ⟨by simpa [Wa] using h0, by simpa [Wa] using h0, ?_⟩
      rcases eq_or_lt_of_le hi with h0N | hN'
      · exact absurd h0N hN0.ne
      · simpa [Wb, hN0.ne] using hr 0 hN'
    · refine ⟨?_, ?_, ?_⟩
      · simpa [Wa, hi0.ne'] using hl i hi hi0 _ (Or.inl rfl)
      · simpa [Wa, hi0.ne'] using hl i hi hi0 _ (Or.inr rfl)
      · rcases eq_or_lt_of_le hi with hiN | hin
        · have : 0 < (blk h P₁ (linMat (Aτ N))).det := by simpa [Aτ, hN0.ne'] using hP₁
          rw [hP₁e] at this
          simpa [Wb, hiN] using this
        · simpa [Wb, show i ≠ N by omega] using hr i hin
  -- parameter radii of the single-sheet balls
  have hθ : ∀ i, ∃ θ > 0, ∀ u, |u - τ i| < θ → γ u ∈ ball (γ (τ i)) (ρτ i) ∨ ¬ i ≤ N := by
    intro i
    by_cases hi : i ≤ N
    · obtain ⟨θ, hθ, hθγ⟩ := Metric.continuous_iff.1 hγc (τ i) (ρτ i) (hρτ i hi)
      exact ⟨θ, hθ, fun u hu => Or.inl (hθγ u (by rwa [Real.dist_eq]))⟩
    · exact ⟨1, one_pos, fun _ _ => Or.inr hi⟩
  choose θ hθpos hθγ using hθ
  set θm := (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ θ
  have hθm : 0 < θm := (Finset.lt_inf'_iff _).2 fun i _ => hθpos i
  have hθmi : ∀ i ≤ N, θm ≤ θ i := fun i hi =>
    Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set η : ℝ := min (1 / (8 * (N : ℝ))) (θm / 2)
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hη8 : η ≤ 1 / (8 * N) := min_le_left _ _
  have hηθ : ∀ i ≤ N, η < θ i := fun i hi => (min_le_right _ _).trans_lt
    ((half_lt_self hθm).trans_le (hθmi i hi))
  have hη4 : 4 * η ≤ 1 / (2 * N) := by
    have : 4 * (1 / (8 * (N : ℝ))) = 1 / (2 * N) := by field_simp; ring
    linarith
  -- the windows: transitions around `τ i`, coarse cells in between
  set eL : ℕ → ℝ := fun i => if i = 0 then 0 else τ i - η
  set eR : ℕ → ℝ := fun i => if i = N then 1 else τ i + η
  have heL : ∀ i ≤ N, τ i - η ≤ eL i ∧ eL i ≤ τ i := by
    intro i hi
    simp only [eL]
    split_ifs with h0
    · subst h0; rw [hτ0]; constructor <;> linarith
    · constructor <;> linarith
  have heR : ∀ i ≤ N, τ i ≤ eR i ∧ eR i ≤ τ i + η := by
    intro i hi
    simp only [eR]
    split_ifs with h0
    · subst h0; rw [hτN]; constructor <;> linarith
    · constructor <;> linarith
  have hwin : ∀ i ≤ N, eL i < eR i := by
    intro i hi
    simp only [eL, eR]
    split_ifs with h0 h1 h1
    · subst h0; exact absurd h1 hN0.ne
    · rw [h0, hτ0]; linarith
    · rw [h1, hτN]; linarith
    · linarith
  have htr : ∀ i ≤ N, ∃ l, ChainOK h G γ l (eL i) (eR i) (FR i) (FR (i + 1)) ∧
      ∀ cl ∈ l, (col0 cl.M₀ = T (i - 1) ∨ col0 cl.M₀ = T i) ∧
        (col0 cl.M₁ = T (i - 1) ∨ col0 cl.M₁ = T i) := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hpos i hi
    rw [hFRa i hi, hFRb i hi]
    refine exists_chainOK_transition_col hn h' (hAτ i hi) (hwin i hi) (fun u hu => ?_) h1 h2 h3
    refine (hθγ i u ?_).resolve_right (not_not.2 hi)
    rw [abs_lt]
    constructor <;> linarith [hu.1, hu.2, heL i hi, heR i hi, hηθ i hi]
  choose! trl htrl htrc using htr
  have hFRc : ∀ i < N, FR (i + 1) = consCol (T i) (Wc i) := by
    intro i hi
    simp [FR, show i ≠ N by omega]
  have hco : ∀ i < N, ChainOK h G γ [⟨eR i, eL (i + 1), FR (i + 1), FR (i + 1), 0, Cl i⟩] (eR i)
      (eL (i + 1)) (FR (i + 1)) (FR (i + 1)) := by
    intro i hi
    have h1 := heR i hi.le
    have h2 := heL (i + 1) hi
    have hg := (hgap i hi).1
    have hlt : eR i < eL (i + 1) := by linarith
    obtain ⟨-, hd1, hd2⟩ := hsc i hi (τ i) ⟨le_rfl, by linarith [(show (0 : ℝ) < 1 / (2 * N) by
      positivity)]⟩
    rw [hFRc i hi]
    exact chainOK_coarse (C := Cl i) (Nat.succ_pos n) (hrr _ (hscI i hi)) (hφφ _ (hscI i hi))
      (htwo _ (hscI i hi)) hd1 hd2 hlt fun u hu =>
        (hsc i hi u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1
  -- assemble
  set e : ℕ → ℝ := fun j => if j % 2 = 0 then eL (j / 2) else eR (j / 2)
  set F : ℕ → Matrix (Fin d) (Fin (n + 1)) ℝ := fun j => if j % 2 = 0 then FR (j / 2) else
    FR (j / 2 + 1)
  set seg : ℕ → List (Cell d (n + 1) q) := fun j => if j % 2 = 0 then trl (j / 2) else
    [⟨eR (j / 2), eL (j / 2 + 1), FR (j / 2 + 1), FR (j / 2 + 1), 0, Cl (j / 2)⟩]
  have hseg : ∀ j < 2 * N + 1, ChainOK h G γ (seg j) (e j) (e (j + 1)) (F j) (F (j + 1)) := by
    intro j hj
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · have h1 : 2 * i % 2 = 0 := by omega
      have h2 : (2 * i + 1) % 2 = 1 := by omega
      have h3 : 2 * i / 2 = i := by omega
      have h4 : (2 * i + 1) / 2 = i := by omega
      simp only [seg, e, F, h1, h2, h3, h4, ite_true, one_ne_zero, ite_false]
      exact htrl i (by omega)
    · have h1 : (2 * i + 1) % 2 = 1 := by omega
      have h2 : (2 * i + 1 + 1) % 2 = 0 := by omega
      have h3 : (2 * i + 1) / 2 = i := by omega
      have h4 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
      simp only [seg, e, F, h1, h2, h3, h4, ite_true, one_ne_zero, ite_false]
      exact hco i (by omega)
  have hall := ChainOK.flatMap_range hseg
  have e0 : e 0 = 0 := by simp [e, eL]
  have eN : e (2 * N + 1) = 1 := by
    simp only [e, show (2 * N + 1) % 2 = 1 by omega, show (2 * N + 1) / 2 = N by omega, eR]
    simp
  have F0 : F 0 = P₀ := by simp [F, FR]
  have FN : F (2 * N + 1) = P₁ := by
    simp only [F, show (2 * N + 1) % 2 = 1 by omega, show (2 * N + 1) / 2 = N by omega, FR]
    simp
  rw [e0, eN, F0, FN] at hall
  refine ⟨_, hall, ?_⟩
  -- tracking
  have hclose : ∀ k ≤ N, ∀ s ∈ Icc (0 : ℝ) 1, |s - τ k| < δu → ‖T k - t s‖ ≤ ε := by
    intro k hk s hs hsk
    have := hunif (τ k) (hτI k hk) s hs (by rw [Real.dist_eq, abs_sub_comm]; exact hsk)
    rw [← dist_eq_norm]; exact this.le
  have h2N : (1 : ℝ) / (8 * N) + 3 / (2 * N) < 2 / N := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) hNR]
    nlinarith
  intro cl hcl s hs
  have hs01 : s ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨-, hb⟩ := ChainOK.bounds hall
    have := hb cl hcl
    exact ⟨this.1.trans hs.1, hs.2.trans this.2⟩
  obtain ⟨j, hj, hclj⟩ := List.mem_flatMap.1 hcl
  rw [List.mem_range] at hj
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · -- a transition cell
    have h1 : 2 * i % 2 = 0 := by omega
    have h3 : 2 * i / 2 = i := by omega
    simp only [seg, h1, h3, ite_true] at hclj
    have hi : i ≤ N := by omega
    obtain ⟨-, hb⟩ := ChainOK.bounds (htrl i hi)
    have hsw : eL i ≤ s ∧ s ≤ eR i := ⟨(hb cl hclj).1.trans hs.1, hs.2.trans (hb cl hclj).2⟩
    have hsi : |s - τ i| ≤ η := by
      rw [abs_le]; constructor <;> linarith [heL i hi, heR i hi, hsw.1, hsw.2]
    have hηu : η < δu := by
      have : (1 : ℝ) / (8 * N) < 2 / N := by
        rw [div_lt_div_iff₀ (by positivity) hNR]; nlinarith
      linarith
    have hTb : ‖T i - t s‖ ≤ ε := hclose i hi s hs01 (by linarith)
    have hTa : ‖T (i - 1) - t s‖ ≤ ε := by
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · subst hi0; exact hTb
      · have hg := (hgap (i - 1) (by omega)).2
        have hg' := (hgap (i - 1) (by omega)).1
        rw [Nat.sub_add_cancel hi0] at hg hg'
        have hpos' : (0 : ℝ) < 1 / (2 * N) := by positivity
        refine hclose (i - 1) (by omega) s hs01 ?_
        have : |s - τ (i - 1)| ≤ η + 3 / (2 * N) := by
          rw [abs_le]; constructor <;> linarith [heL i hi, heR i hi, hsw.1, hsw.2]
        linarith
    have hT : ∀ k ∈ ({i - 1, i} : Set ℕ), ‖T k - t s‖ ≤ ε := by
      intro k hk
      rcases hk with hk | hk
      · rw [hk]; exact hTa
      · rw [show k = i from hk]; exact hTb
    obtain ⟨hc0, hc1⟩ := htrc i hi cl hclj
    constructor
    · rcases hc0 with e' | e' <;> rw [e']
      · exact hT _ (Or.inl rfl)
      · exact hT _ (Or.inr rfl)
    · rcases hc1 with e' | e' <;> rw [e']
      · exact hT _ (Or.inl rfl)
      · exact hT _ (Or.inr rfl)
  · -- a coarse cell
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h3 : (2 * i + 1) / 2 = i := by omega
    simp only [seg, h1, h3, one_ne_zero, ite_false, List.mem_singleton] at hclj
    have hi : i < N := by omega
    subst hclj
    have hc : col0 (FR (i + 1)) = T i := by rw [hFRc i hi]; exact col0_consCol _ _
    have hsi : |s - τ i| < δu := by
      have h1 := heR i hi.le
      have h2 := heL (i + 1) hi
      have hg := (hgap i hi).2
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    exact ⟨by rw [hc]; exact hclose i hi.le s hs01 hsi, by rw [hc]; exact hclose i hi.le s hs01 hsi⟩

end Push

end AdmissiblePrescribable
