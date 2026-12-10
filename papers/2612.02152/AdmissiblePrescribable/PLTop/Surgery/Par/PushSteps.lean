module

public import AdmissiblePrescribable.PLTop.Surgery.ChartPush
public import AdmissiblePrescribable.PLTop.Surgery.Par.PushChain

@[expose] public section

/-!
# The step frame of a tracking chain (C1♭ for `q = d − 2`)

`Push.exists_steps_track`: `exists_steps_margin_of_chainOK` (`Surgery/ChartPush.lean`, with the same
proof), plus: if the first columns of the chain's cells are within `ε` of `t(s)` on each cell, then
every frame of `S.frames s` (all mixtures the ramps produce; the push `S.disp s (Fin.cons μ 0)` is
`μ` times the first column of one of them) has its first column within `ε` of `t(s)`.
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

namespace Push

variable {d q n : ℕ} {h : n + 1 + q = d} {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}

theorem mulVec_cons_one (M : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    M *ᵥ (Fin.cons 1 0 : Fin (n + 1) → ℝ) = col0 M := by
  ext a
  simp [mulVec, dotProduct, Fin.sum_univ_succ, col0]

theorem _root_.AdmissiblePrescribable.Steps.ramp_le_one {p : ℕ} (S : Steps d p) (k : Fin S.n)
    (s : ℝ) : S.ramp k s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- On `Fin.cons 1 0` the displacement is the mixture frame at the ramps. -/
theorem disp_cons_one (S : Steps d (n + 1)) (s : ℝ) :
    S.disp s (Fin.cons 1 0) = S.mix (fun k => S.ramp k s) *ᵥ Fin.cons 1 0 := by
  rw [Steps.mix_mulVec, Steps.disp]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have h0 := S.ramp_nonneg k s
  have h1 := S.ramp_le_one k s
  set r := S.ramp k s
  cases hc : S.col k using Fin.cases with
  | zero => simp [clampS, min_eq_right h1, max_eq_right (by linarith : -r ≤ r)]
  | succ i => simp [clampS, min_eq_left h0, max_eq_right (by linarith : -r ≤ 0)]

/-- **The step frame of a tracking chain.** -/
theorem exists_steps_track {K : Set (Fin q → ℝ)} (hK : IsCompact K)
    (hGc : ContinuousOn G K) (hinj : InjOn G K) (hγ : ContinuousOn γ (Icc 0 1))
    (hγK : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K) {l : List (Cell d (n + 1) q)}
    {P₀ P₁ : Matrix (Fin d) (Fin (n + 1)) ℝ} (hl : ChainOK h G γ l 0 1 P₀ P₁)
    {t : ℝ → Fin d → ℝ} {ε : ℝ}
    (htr : ∀ cl ∈ l, ∀ s ∈ Icc cl.s₀ cl.s₁, ‖col0 cl.M₀ - t s‖ ≤ ε ∧ ‖col0 cl.M₁ - t s‖ ≤ ε) :
    ∃ S : Steps d (n + 1), S.N₀ = P₀ ∧ S.Nend = P₁ ∧
      (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
      (∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Fin (n + 1) → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ →
        (∀ i, |z i| ≤ 1) → ∀ v ∈ K, G v ≠ G (γ s) + S.disp s z) ∧
      (∀ π : (Fin q → ℝ) → ℝ, Continuous π → (∀ s ∈ Icc (0 : ℝ) 1, π (γ s) = s) →
        ∃ η > 0, ∃ C', 0 ≤ C' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c : Fin q → ℝ) (r : ℝ)
          (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ) (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)),
          ball (γ s) η ⊆ ball c r ∧
          (∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
          ∀ x ∈ ball (γ s) η, ∀ N ∈ S.frames (π x), ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w,
            ‖w‖ + ‖z‖ ≤ C' * ‖((1 - l) • linMat A₁ + l • linMat A₂) *ᵥ w + N *ᵥ z‖) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ A ∈ S.frames s, ‖col0 A - t s‖ ≤ ε := by
  obtain ⟨hk, h0, hnil⟩ := hl.get
  have hlen : 0 < l.length := by
    rcases Nat.eq_zero_or_pos l.length with h' | h'
    · have := (hnil (List.eq_nil_of_length_eq_zero h')).1
      norm_num at this
    · exact h'
  set R := l.length
  let σ : ℕ → ℝ := fun k => if hk : k < R then l[k].s₀ else 1
  let M : ℕ → Matrix (Fin d) (Fin (n + 1)) ℝ := fun k => if hk : k < R then l[k].M₀ else P₁
  let col : ℕ → Fin (n + 1) := fun k => if hk : k < R then l[k].col else l[0].col
  let C : ℕ → CellData d q := fun k => if hk : k < R then l[k].C else l[0].C
  have hσ1 : ∀ k (hk : k < R), σ (k + 1) = l[k].s₁ ∧ M (k + 1) = l[k].M₁ := by
    intro k hk'
    obtain ⟨-, -, -, a4, a5⟩ := hk k hk'
    by_cases hk1 : k + 1 < R
    · simp only [σ, M, hk1, dite_true]
      exact ⟨(a4 hk1).1.symm, (a4 hk1).2.symm⟩
    · have := a5 (by omega)
      simp only [σ, M, hk1, dite_false]
      exact ⟨this.1.symm, this.2.symm⟩
  have hσk : ∀ k (hk : k < R), σ k = l[k].s₀ ∧ M k = l[k].M₀ ∧ col k = l[k].col ∧
      C k = l[k].C := by
    intro k hk'
    simp [σ, M, col, C, hk']
  have hσ0 : σ 0 = 0 := by rw [(hσk 0 hlen).1, (h0 hlen).1]
  have hM0 : M 0 = P₀ := by rw [(hσk 0 hlen).2.1, (h0 hlen).2]
  have hσR : σ R = 1 := by simp [σ]
  have hMR : M R = P₁ := by simp [M]
  have hσ : ∀ k < R, σ k < σ (k + 1) := by
    intro k hk'
    rw [(hσk k hk').1, (hσ1 k hk').1]
    exact (hk k hk').1
  have hcol : ∀ k < R, EqOffCol (M k) (M (k + 1)) (col k) := by
    intro k hk'
    rw [(hσk k hk').2.1, (hσ1 k hk').2, (hσk k hk').2.2.1]
    exact (hk k hk').2.1
  have hcell : ∀ k < R, CellGood h G γ (σ k) (σ (k + 1)) (M k) (M (k + 1)) (C k) := by
    intro k hk'
    rw [(hσk k hk').1, (hσ1 k hk').1, (hσk k hk').2.1, (hσ1 k hk').2, (hσk k hk').2.2.2]
    exact (hk k hk').2.2.1
  obtain ⟨hab, r₀, hr₀, hcol'⟩ := collar_of_cells h hK hGc hinj hγ hγK hσ0 hσR hσ hcol hcell
  refine ⟨stepsOfCells R σ M col, hM0, ?_, hab, ⟨r₀, hr₀, hcol'⟩, fun π hπ hπγ =>
    local_of_cells h hγ hσ0 hσR hσ hcol hcell hπ hπγ, ?_⟩
  · have := mix_stepsOfCells (σ := σ) hcol (show R - 1 < R by omega) (fun _ => 1)
      (fun _ _ => rfl) (fun k' hk' => absurd hk' (by omega))
    rw [sub_self, zero_smul, zero_add, one_smul, Nat.sub_add_cancel hlen, hMR] at this
    exact this
  -- tracking of the push, for every frame at `s`
  intro s hs A hA
  have hmono : ∀ i j, i ≤ j → j ≤ R → σ i ≤ σ j := by
    intro i j hij hjR
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hσ j (by omega)).le
  have hex : ∃ j, s ≤ σ (j + 1) := ⟨R - 1, by rw [Nat.sub_add_cancel hlen, hσR]; exact hs.2⟩
  set k := Nat.find hex
  have hk1 : s ≤ σ (k + 1) := Nat.find_spec hex
  have hkR : k < R := by
    have := Nat.find_min' hex (show s ≤ σ (R - 1 + 1) by rw [Nat.sub_add_cancel hlen, hσR]; exact hs.2)
    omega
  have hk0 : σ k ≤ s := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, hσ0]; exact hs.1
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rw [Nat.sub_add_cancel hk] at this
      exact (not_le.1 this).le
  set S := stepsOfCells R σ M col
  have hab' : ∀ j, S.a j < S.b j := fun j => (hab j).2.1
  obtain ⟨μ, hμI, hμ1, hμ0, rfl⟩ := hA
  have h1 : ∀ j : Fin R, (j : ℕ) < k → μ j = 1 := by
    intro j hj
    refine hμ1 j ?_
    have hlt := hσ j (by omega)
    have : σ ((j : ℕ) + 1) ≤ σ k := hmono _ _ (by omega) hkR.le
    show σ j + 2 * (σ (j + 1) - σ j) / 3 ≤ s
    linarith
  have h0 : ∀ j : Fin R, k < (j : ℕ) → μ j = 0 := by
    intro j hj
    refine hμ0 j ?_
    have hlt := hσ j j.2
    have : σ (k + 1) ≤ σ j := hmono _ _ (by omega) (by omega)
    show s ≤ σ j + (σ (j + 1) - σ j) / 3
    linarith
  rw [← mulVec_cons_one, mix_stepsOfCells hcol hkR μ h1 h0, add_mulVec, smul_mulVec, smul_mulVec,
    mulVec_cons_one, mulVec_cons_one]
  have hmk := hσk k hkR
  have hmk1 := hσ1 k hkR
  rw [hmk.2.1, hmk1.2]
  have hmem : l[k] ∈ l := List.getElem_mem _
  have hsI : s ∈ Icc l[k].s₀ l[k].s₁ := ⟨hmk.1 ▸ hk0, hmk1.1 ▸ hk1⟩
  obtain ⟨ha, hb⟩ := htr l[k] hmem s hsI
  have hμ : μ ⟨k, hkR⟩ ∈ Icc (0 : ℝ) 1 := hμI _
  have key : ∀ m ∈ Icc (0 : ℝ) 1,
      ‖(1 - m) • col0 l[k].M₀ + m • col0 l[k].M₁ - t s‖ ≤ ε := by
    intro m hμ
    have e : (1 - m) • col0 l[k].M₀ + m • col0 l[k].M₁ - t s =
        (1 - m) • (col0 l[k].M₀ - t s) + m • (col0 l[k].M₁ - t s) := by module
    rw [e]
    calc ‖(1 - m) • (col0 l[k].M₀ - t s) + m • (col0 l[k].M₁ - t s)‖
        ≤ (1 - m) * ‖col0 l[k].M₀ - t s‖ + m * ‖col0 l[k].M₁ - t s‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hμ.2]),
            Real.norm_of_nonneg hμ.1]
      _ ≤ (1 - m) * ε + m * ε := by
          gcongr
          · linarith [hμ.2]
          · exact hμ.1
      _ = ε := by ring
  exact key _ hμ

end Push

end AdmissiblePrescribable
